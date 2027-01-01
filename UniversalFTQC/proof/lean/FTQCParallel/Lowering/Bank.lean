module
public import FTQCParallel.Lowering.Selector

@[expose] public section
noncomputable section
namespace FTQC.Lowering
open Flagship.Converse Flagship.Converse.Online Flagship.Converse.Precision
open scoped Classical BigOperators
variable {L m n s h w d e : ℕ}

open Capacity (State Grid Inputs Head Addr width addGrid productLayer gateGrid store)
variable {r : ℕ}
abbrev Cell (s h : ℕ) := Fin s × Fin h
abbrev Bank (m s h r : ℕ) :=
  Control m ⊕ (Cell s h ⊕ Cell s h) ⊕ (Cell s h ⊕ Cell s h) ⊕ Fin r

def bankView (x : Word (Bank m s h r)) : State m s h × Bits r :=
  (⟨control (fun j => x (.inl j)),
    fun i => (fun j => x (.inr (.inl (.inl (i,j)))),fun j => x (.inr (.inl (.inr (i,j))))),
    fun i j => x (.inr (.inr (.inl (.inl (i,j))))),
    fun i j => x (.inr (.inr (.inl (.inr (i,j)))))⟩,
    fun k => x (.inr (.inr (.inr k))))

def bankWrite (out : Bool) (v : Word (Bank m s h r) → Cell s h → Bit)
    (x : Word (Bank m s h r)) (i : Bank m s h r) :=
  match i with
  | .inr (.inr (.inl (.inl k))) => if out then x i + v x k else x i
  | .inr (.inr (.inl (.inr k))) => if out then x i else x i + v x k
  | _ => x i

def port (out : Bool) (k : Cell s h) : Bank m s h r :=
  .inr (.inr (.inl (if out then .inl k else .inr k)))

theorem port_inj (out : Bool) :
    Function.Injective (port (m:=m) (s:=s) (h:=h) (r:=r) out) := by
  intro i j; cases out <;> simp [port]

theorem bankWrite_on (out : Bool) (v : Word (Bank m s h r) → Cell s h → Bit) (x j) :
    bankWrite out v x (port out j) = x (port out j) + v x j := by
  cases out <;> rfl

theorem bankWrite_off (out : Bool) (v : Word (Bank m s h r) → Cell s h → Bit) (x i)
    (z : ∀ j, i ≠ port out j) : bankWrite out v x i = x i := by
  rcases i with i | i | (i | i) | i <;> cases out <;> simp [port,bankWrite] at *

theorem lowerBank {f : State m s h → State m s h} (c : Capacity.Cost m s h d f) :
    Realizes (bankView (r:=r)) d (fun z => (f z.1,z.2)) := by
  induction c with
  | empty => exact ⟨_,Runs.skip,fun _ => rfl⟩
  | seq _ _ a b => exact a.seq b
  | slack _ le a => exact a.bound le
  | layer out a b =>
    let A : Cell s h → Bank m s h r := fun k => .inr (.inl (.inl (k.1,a k.2)))
    let B : Cell s h → Bank m s h r := fun k => .inr (.inl (.inr (k.1,b k.2)))
    let v := fun (x : Word (Bank m s h r)) j => x (A j) * x (B j)
    have z := products A B (port out)
      (by rintro ⟨i,j⟩ ⟨i',j'⟩; simp [A]) (by rintro ⟨i,j⟩ ⟨i',j'⟩; simp [B])
      (port_inj out) (by simp [A,B]) (by simp [A,port]) (by simp [B,port])
      (bankWrite_on out v) (bankWrite_off out v)
    refine ⟨_,z,fun x => ?_⟩
    cases out <;> rfl
  | transfer =>
    let flag : Bank m s h r := .inl (.inr 3)
    let v := fun (x : Word (Bank m s h r)) (j : Cell s h) => x flag * x (port false j)
    have z := serial (d:=1) (port true) (port_inj true) v
      (fun j => bitCC (i:=flag) (j:=port false j) (k:=port true j)
        (by simp [flag,port]) (by simp [flag,port]) (by simp [port]))
      (by
        intro x y e; funext j; unfold v
        rw [e flag (by simp [flag,port]),e (port false j) (by simp [port])])
      (bankWrite_on true v) (bankWrite_off true v)
    simp only [Cell,Fintype.card_prod,Fintype.card_fin,mul_one] at z
    exact ⟨_,z,fun x => rfl⟩
  | control c =>
    obtain ⟨g,t,p⟩ := lowerSelect c
    let q : Control m ↪ Bank m s h r := ⟨Sum.inl, Sum.inl_injective⟩
    obtain ⟨F,a,u,b⟩ := t.lift q
    have o (x) (j) : F x (.inr j) = x (.inr j) := b _ _ (by simp [q])
    refine ⟨F,a,fun x => ?_⟩
    have y := p (bitsAt q x)
    rw [← u] at y
    simp only [bankView,o]
    rw [show control (fun j => F x (.inl j)) = _ from y]
    rfl

abbrev BankIn (m s h : ℕ) := Addr m × Inputs s h
abbrev BankAux (s h r : ℕ) := Grid s h × Bits 4 × Bits r

def bankSplit (x : State m s h × Bits r) : BankIn m s h × Grid s h × BankAux s h r :=
  ((x.1.ctrl.addr,x.1.data), x.1.y,x.1.tmp,
    ![x.1.ctrl.l,x.1.ctrl.r,x.1.ctrl.spare,x.1.ctrl.mark],x.2)

def bankRegisters : Word (Bank m s h r) ≃ BankIn m s h × Grid s h × BankAux s h r where
  toFun := fun x => bankSplit (bankView x)
  invFun := fun ⟨⟨⟨a,b⟩,z⟩,y,t,u,v⟩ =>
    Sum.elim (Sum.elim (Sum.elim a b) u)
      (Sum.elim (Sum.elim (fun k => (z k.1).1 k.2) (fun k => (z k.1).2 k.2))
        (Sum.elim (Sum.elim (fun k => y k.1 k.2) (fun k => t k.1 k.2)) v))
  left_inv := by
    intro x; funext i
    rcases i with ((i | i) | i) | (i | i) | (i | i) | i <;> try rfl
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨⟨⟨a,b⟩,z⟩,y,t,u,v⟩
    have e : ![u 0,u 1,u 2,u 3] = u := by funext i; fin_cases i <;> rfl
    exact congrArg (fun k => (((a,b),z),y,t,k,v)) e

variable {I X Y V : Type}
def numbered (p : I ≃ Fin L) (e : Word I ≃ X × Y × V) : Bits L ≃ X × Y × V :=
  (p.symm.arrowCongr (Equiv.refl Bit)).trans e

theorem realizeXor [Add Y] (p : I ≃ Fin L) (e : Word I ≃ X × Y × V)
    (f : X → Y) {g : Word I → Word I} (a : Runs d g)
    (b : ∀ x, e (g x) = ((e x).1,(e x).2.1 + f (e x).1,(e x).2.2)) :
    Cost d (xorMap (numbered p e) f) := by
  apply a.numbered p
  intro x
  apply e.injective
  rw [b]
  exact xorMap_eq (numbered p e) f x

def bankInput : Bank m s h r → Bool
  | .inl (.inl _) | .inr (.inl _) => true
  | _ => false

theorem bank_zero (p : Bank m s h r ≃ Fin L) :
    ZeroSlice (numbered p bankRegisters) (Finset.univ.filter (fun i => bankInput (p.symm i))) := by
  intro x
  have e : (∀ j ∉ Finset.univ.filter (fun i => bankInput (p.symm i)), x j = 0) ↔
      (∀ i, bankInput i = false → x (p i) = 0) := by
    rw [← p.forall_congr_right]; simp
  rw [e]
  change _ ↔ ((fun i j => x (p (port true (i,j)))),
    (fun i j => x (p (port false (i,j)))),
    ![x (p (.inl (.inr 0))), x (p (.inl (.inr 1))),x (p (.inl (.inr 2))),x (p (.inl (.inr 3)))],
    (fun i => x (p (.inr (.inr (.inr i)))))) = (0,0,0,0)
  simp only [Prod.mk.injEq,funext_iff,Pi.zero_apply]
  constructor
  · intro h
    refine ⟨fun i j => h _ rfl,fun i j => h _ rfl,?_,fun i => h _ rfl⟩
    intro i; fin_cases i <;> exact h _ rfl
  rintro ⟨a,b,c,v⟩ i hi
  rcases i with (i | i) | i | (i | i) | i
  · cases hi
  · fin_cases i
    · exact c 0
    · exact c 1
    · exact c 2
    · exact c 3
  · cases hi
  · exact a i.1 i.2
  · exact b i.1 i.2
  · exact v i

/-- One placement works for every table and every bank schedule. -/
theorem bank (le : width m s h ≤ L) :
    ∃ (e : Bits L ≃ BankIn m s h × Grid s h × BankAux s h (L - width m s h))
      (S : Finset (Fin L)), ZeroSlice e S ∧
      ∀ {d} (f : Addr m → Inputs s h → Grid s h),
        Capacity.Cost m s h d (store f) → Cost d (xorMap e (fun x => f x.1 x.2)) := by
  let r := L - width m s h
  have card : Fintype.card (Bank m s h r) = L := by
    unfold Bank Control Key Cell
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
        Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
    simp only [Fintype.card_prod, Fintype.card_fin]
    unfold r
    unfold Capacity.width at *
    omega
  let p := Fintype.equivFinOfCardEq card
  refine ⟨_,_,bank_zero p,?_⟩
  intro d f c
  obtain ⟨g,t,u⟩ := lowerBank (r:=r) c
  exact realizeXor p bankRegisters (fun x => f x.1 x.2) t
    (fun x => congrArg bankSplit (u x))

end FTQC.Lowering
end
end
