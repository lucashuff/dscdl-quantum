module
public import FTQCParallel.Banks

/-! Saturation: clean-on-a-slice register accounting. Each Prep step
writes to a new zero bit by at most four layers of X, CX and CCX,
charging X as four H,S,S,H gates. Append the inverse after use. -/
@[expose] public section
noncomputable section
namespace Capacity.Lookup
open scoped Classical BigOperators
open Finset
variable {X : Type} {n u t m w : ℕ}

abbrev Pool (X : Type) := Set (X → Bit)

inductive Fresh (S : Pool X) : (X → Bit) → Prop
  | zero : Fresh S (fun _ => 0)
  | one : Fresh S (fun _ => 1)
  | copy {a} : a ∈ S → Fresh S a
  | plus {a b} : a ∈ S → b ∈ S → Fresh S (fun x => a x + b x)
  | and {a b} : a ∈ S → b ∈ S → Fresh S (fun x => a x * b x)
  | neg {a b} : a ∈ S → b ∈ S → Fresh S (fun x => a x * b x + a x)

inductive Prep (X : Type) : Pool X → ℕ → Pool X → Prop
  | batch {S : Pool X} {I : Type} [Fintype I] (v : I → X → Bit) :
      (∀ i, Fresh S (v i)) → Prep X S (Fintype.card I) (S ∪ Set.range v)
  | seq {A B C r s} : Prep X A r B → Prep X B s C → Prep X A (r+s) C
  | slack {A B r s} : Prep X A r B → r ≤ s → Prep X A s B

theorem more {A B : Pool X} (w : Prep X A n B) : A ⊆ B := by
  induction w with
  | batch => exact Set.subset_union_left
  | seq _ _ h k => exact h.trans k
  | slack _ _ h => exact h

theorem tree (S : Pool X) (v : X → Bits n) (av : ∀ j, (fun x => v x j) ∈ S) :
    ∃ P, Prep X S (2*2^n-1) P ∧ ∀ y : Bits n, (fun x => delta (v x) y) ∈ P := by
  induction n generalizing S with
  | zero =>
    let f := fun (_ : Unit) (_ : X) => (1:Bit)
    refine ⟨_,(Prep.batch f (S:=S) (fun _ => .one)).slack (by simp),fun y => Or.inr ⟨(),?_⟩⟩
    funext x; simp [f,delta,Subsingleton.elim (v x) y]
  | succ n ih =>
    let tail := fun x (j : Fin n) => v x j.succ
    obtain ⟨P,r,h⟩ := ih S tail (fun j => av j.succ)
    let f := fun (y : Bits (n+1)) x => delta (v x) y
    have gates (y : Bits (n+1)) : Fresh P (f y) := by
      let z : Bits n := fun j => y j.succ
      have eq (x) : f y x = delta (tail x) z * delta (v x 0) (y 0) := by
        have b : v x = y ↔ tail x = z ∧ v x 0 = y 0 := by
          constructor
          · intro a; simp [tail,z,a]
          rintro ⟨a,b⟩; funext j; cases j using Fin.cases with
          | zero => exact b
          | succ i => exact congrFun a i
        by_cases t : tail x = z <;> by_cases u : v x 0 = y 0 <;> simp [f,delta,b,t,u]
      have q := more r (av 0)
      have bit (a : Bit) : a = 0 ∨ a = 1 := by fin_cases a; exact .inl rfl; exact .inr rfl
      rcases bit (y 0) with e|e
      · convert Fresh.neg (h z) q using 1
        funext x; rw [eq]; rcases bit (v x 0) with l|l <;> simp [delta,e,l,CharTwo.add_self_eq_zero]
      · convert Fresh.and (h z) q using 1
        funext x; rw [eq]; rcases bit (v x 0) with l|l <;> simp [delta,e,l]
    refine ⟨_,(r.seq (.batch f gates)).slack ?_,fun y => Or.inr ⟨y,rfl⟩⟩
    simp only [Bits,Bit,Fintype.card_fun,ZMod.card,Fintype.card_fin,pow_succ]
    have : 0 < 2^n := by positivity
    omega

theorem sums (S : Pool X) (v : X → Bits n) (av : ∀ j, (fun x => v x j) ∈ S) :
    ∃ P, Prep X S (2*2^n-1) P ∧ ∀ y : Bits n, (fun x => ∑ j, y j * v x j) ∈ P := by
  induction n generalizing S with
  | zero =>
    let f := fun (_ : Unit) (_ : X) => (0:Bit)
    refine ⟨_,(Prep.batch f (S:=S) (fun _ => .zero)).slack (by simp),fun y => Or.inr ⟨(),?_⟩⟩
    funext x; simp [f]
  | succ n ih =>
    let tail := fun x (j : Fin n) => v x j.succ
    obtain ⟨P,r,h⟩ := ih S tail (fun j => av j.succ)
    let f := fun (y : Bits (n+1)) x => ∑ j, y j * v x j
    have gates (y : Bits (n+1)) : Fresh P (f y) := by
      let z : Bits n := fun j => y j.succ
      have bit (a : Bit) : a = 0 ∨ a = 1 := by fin_cases a; exact .inl rfl; exact .inr rfl
      rcases bit (y 0) with e|e
      · convert Fresh.copy (h z) using 1
        funext x; simp [f,Fin.sum_univ_succ,e,z,tail]
      · convert Fresh.plus (more r (av 0)) (h z) using 1
        funext x; simp [f,Fin.sum_univ_succ,e,z,tail]
    refine ⟨_,(r.seq (.batch f gates)).slack ?_,fun y => Or.inr ⟨y,rfl⟩⟩
    simp only [Bits,Bit,Fintype.card_fun,ZMod.card,Fintype.card_fin,pow_succ]
    have : 0 < 2^n := by positivity
    omega

abbrev Query (t u : ℕ) := Bits t × Bits t × Bits u
abbrev Label (u t : ℕ) := (Bits u → Bit) × Bits (t+1-2^u)
def initial (t u : ℕ) : Pool (Query t u) :=
  (Set.range fun i x => x.1 i) ∪ (Set.range fun j x => x.2.1 j) ∪
    (Set.range fun k x => x.2.2 k)

def hotA (a : Bits t) (x : Query t u) := delta x.1 a
def hotB (a : Bits t) (x : Query t u) := delta x.2.1 a
def digit (z : Label u t) (x : Query t u) := z.1 x.2.2
def mapped (P : Pool (Query t u)) :=
  (∀ a, hotA a ∈ P) ∧ (∀ a, hotB a ∈ P) ∧ (∀ z, digit z ∈ P)

theorem prepared (ht : 2^u ≤ t) :
    ∃ P, Prep (Query t u) (initial t u) (8*2^t) P ∧ mapped P := by
  obtain ⟨P,r,a⟩ := tree (initial t u) (fun x => x.1) (fun i => Or.inl (Or.inl ⟨i,rfl⟩))
  obtain ⟨Q,s,b⟩ := tree P (fun x => x.2.1) (fun i => more r (Or.inl (Or.inr ⟨i,rfl⟩)))
  obtain ⟨R,d,c⟩ := tree Q (fun x => x.2.2) (fun i => more s (more r (Or.inr ⟨i,rfl⟩)))
  have card : Fintype.card (Bits u) = 2^u := by simp [Bits,Bit,ZMod.card]
  let e : Bits u ≃ Fin (2^u) := Fintype.equivFinOfCardEq card
  obtain ⟨W,f,y⟩ := sums R (fun x i => delta x.2.2 (e.symm i)) (fun i => c _)
  refine ⟨W,(((r.seq s).seq d).seq f).slack ?_,fun i => more f (more d (more s (a i))),
    fun i => more f (more d (b i)),fun z => ?_⟩
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have ll := Nat.pow_le_pow_right (by decide : 0 < 2) ((Nat.lt_two_pow_self (n:=u)).le.trans ht)
    omega
  have q := y (fun i => z.1 (e.symm i))
  convert q using 1
  ext x
  change z.1 x.2.2 = ∑ j, z.1 (e.symm j) * delta x.2.2 (e.symm j)
  rw [← Equiv.sum_comp e]
  simp [delta]

/-! Each paired product is a CCX into lane j. For fixed i the first
addresses i+j and the label addresses P i j are both injective. -/
def lut (P : Bits t → Bits t ↪ Label u t) (x : Query t u) (j : Bits t) :=
  ∑ i, hotA (i+j) x * digit (P i j) x

def bitOut (P Q : Bits t → Bits t ↪ Label u t) (x : Query t u) :=
  ∑ j, hotB j x * (lut P x j + lut Q x j)

theorem readBit (P : Bits t → Bits t ↪ Label u t) (x : Query t u) (j : Bits t) :
    lut P x j = (P (x.1-j) j).1 x.2.2 := by
  have e (i) : x.1 = i+j ↔ i = x.1 - j := by rw [eq_sub_iff_add_eq,eq_comm]
  simp only [lut,hotA,delta,e,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,digit]

theorem packing (ht : 2^u ≤ t) (f : Query t u → Bit) :
    ∃ P Q : Bits t → Bits t ↪ Label u t, bitOut P Q = f := by
  have space : 2 * Fintype.card (Bits t) ≤ Fintype.card (Label u t) := by
    simp only [Label,Bits,Bit,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin]
    rw [← pow_add,Nat.add_sub_of_le (by omega),pow_succ,mul_comm]
  let D : Bits t → Bits t → Label u t := fun i j => (fun k => f (i+j,j,k),0)
  choose P Q eq using fun i => twoBanks space (D i)
  refine ⟨P,Q,?_⟩
  funext x
  simp only [bitOut,hotB,delta,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,readBit]
  have e := congrArg (fun z : Label u t => z.1 x.2.2) (eq (x.1-x.2.1) x.2.1)
  simp only [D,Prod.fst_sub,Pi.sub_apply,sub_add_cancel,Prod.mk.eta] at e
  rwa [CharTwo.sub_eq_add] at e

/-! Addressed circuit template. The prefix has 2*m bits. Complementing a zero
match costs at most 8*m layers. On that slice all its bits are now zero.
The 8h prepared slots feed 4h distinct copies (A, B, digit), h accumulators
and one parity bit. Running backwards restores even a nonmatching input. -/
def fit (m t : ℕ) := 14 * 2^t ≤ 2*m
def sliceTime (m t w : ℕ) :=
  2*(32*m+44) + 2*w*(2*(8*m+4*(8*2^t)+4*2^t+2*2^t+2^t)+1)

abbrev Shape (t u : ℕ) := Bits t → Bits t ↪ Label u t

structure Plan (m t u w : ℕ) where
  space : fit m t
  shape : 2^u ≤ t
  pool : Pool (Query t u)
  prep : Prep (Query t u) (initial t u) (8*2^t) pool
  wires : mapped pool
  P : Addr m → Fin w → Shape t u
  Q : Addr m → Fin w → Shape t u

def Plan.bits (C : Plan m t u w) (a : Addr m) (x : Query t u) (j : Fin w) :=
  bitOut (C.P a j) (C.Q a j) x

def Plan.cost (_ : Plan m t u w) := pages m * sliceTime m t w

def tap (f : Addr m → Bits w) (x : Head m × Bits w) : Head m × Bits w :=
  (x.1,x.2 + (fun j => x.1.mark * f x.1.addr j))

def pulse (a : Addr m) (f : Addr m → Bits w) (x : Head m × Bits w) :=
  tap f (toggle a x.1,x.2)

/-- Any dirty off-slice calculation works, provided the address is restored
after each controlled tap. -/
theorem clean (a : Addr m) (f : Addr m → Bits w) (x : Head m × Bits w) :
    pulse a f (pulse a f x) =
      (x.1,x.2 + if x.1.addr = a then f a else 0) := by
  simp only [pulse,tap,toggle,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  congr 2
  funext j
  simp only [Pi.add_apply,add_mul]
  rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  by_cases e : x.1.addr = a <;> simp [delta,e]

def applyList (s : List (Addr m)) (D : Addr m → Addr m → Bits w) (x : Head m × Bits w) :=
  s.foldl (fun z a => pulse a (D a) (pulse a (D a) z)) x

theorem evaluateList (s : List (Addr m)) (nd : s.Nodup)
    (D : Addr m → Addr m → Bits w) (x : Head m × Bits w) :
    applyList s D x = (x.1,x.2 + if x.1.addr ∈ s then D x.1.addr x.1.addr else 0) := by
  induction s generalizing x with
  | nil => simp [applyList]
  | cons a s ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    unfold applyList at *
    rw [List.foldl_cons,clean,ih nd]
    by_cases e : x.1.addr = a <;> simp [e,fresh]

def implements (C : Plan m t u w) (D : Addr m → Query t u → Bits w) :=
  ∀ (s : List (Addr m)), s.Nodup → (∀ a, a ∈ s) →
  ∀ (x : Query t u) (f : Addr m → Addr m → Bits w), (∀ a, f a a = C.bits a x) →
  ∀ z : Head m × Bits w, applyList s f z = (z.1,z.2 + D z.1.addr x)

theorem oracle (space : fit m t) (ht : 2^u ≤ t) (D : Addr m → Query t u → Bits w) :
    ∃ C : Plan m t u w, C.bits = D ∧ implements C D ∧
      C.cost = 2^(2*m) * sliceTime m t w ∧
      ∀ a : Addr m, SelectCost m (32*m+44) (toggle a) := by
  obtain ⟨S,prep,wire⟩ := prepared ht
  choose P Q e using fun a j => packing ht (fun x => D a x j)
  let C : Plan m t u w := ⟨space,ht,S,prep,wire,P,Q⟩
  have h : C.bits = D := by
    funext a x j
    exact congrFun (e a j) x
  refine ⟨C,h,?_,rfl,selectCost⟩
  intro s nd all x f z y
  rw [evaluateList s nd,ite_eq_left (all _),z,h]

def size (m t u : ℕ) := 2*m+2*t+u
def weight (n : ℕ) := n * Nat.log 2 n
def tariff (w : ℕ) := 67108864 * w

structure Layout (n m t u : ℕ) : Prop where
  room : fit m t
  pay : 2^u ≤ t
  bits : n ≤ size m t u
  pad : size m t u ≤ n+1
  hle : 64*2^t ≤ n
  hge : n ≤ 128*2^t
  large : Nat.log 2 n ≤ 4*2^u

theorem arrange (hn : 1024 ≤ n) : ∃ m t u, Layout n m t u := by
  let v := Nat.log 2 n
  have vn : 10 ≤ v := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n ≠ 0)).mpr hn
  let t := v - 6
  let u := Nat.log 2 t
  let m := (n+1-(2*t+u))/2
  have vt : v = t+6 := by unfold t; omega
  have nl : 64*2^t ≤ n := by
    have h : 2^v ≤ n := Nat.pow_log_le_self _ (by omega)
    rw [vt,pow_add,mul_comm] at h
    exact h
  have nh : n ≤ 128*2^t := by
    have h : n < 2^(v+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [vt,add_assoc,pow_add,mul_comm] at h
    exact h.le
  have tu : 2^u ≤ t := Nat.pow_log_le_self _ (by omega)
  have a : t < 2^u*2 := by rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) _
  have b : u ≤ t := Nat.log_le_self _ _
  have c := Nat.lt_two_pow_self (n:=t)
  refine ⟨m,t,u,?_,tu,?_,?_,nl,nh,?_⟩
  · unfold fit m; omega
  · unfold size m; omega
  · unfold size m; omega
  change v ≤ _
  omega

theorem price (L : Layout n m t u) (hw : 1 ≤ w) :
    pages m * sliceTime m t w * weight n ≤ tariff w * 2^n := by
  have ns := L.bits
  have sn := L.pad
  unfold size at ns sn
  have a := L.hle
  have b := L.hge
  have c := L.large
  have E : sliceTime m t w ≤ 512*w*n := by
    have hz : 0 < 2^t := by positivity
    unfold sliceTime
    have r : 32*m+44 ≤ 64*n := by omega
    have q : 2*(8*m+4*(8*2^t)+4*2^t+2*2^t+2^t)+1 ≤ 64*n := by omega
    nlinarith [Nat.mul_le_mul_left (2*w) q, Nat.mul_le_mul_right n hw]
  have U : n*n*Nat.log 2 n ≤ 65536 * 2^(2*t+u) := by
    have y := Nat.mul_le_mul (Nat.mul_le_mul b b) c
    rw [pow_add,mul_comm 2 t,pow_mul]
    exact y.trans (by apply le_of_eq; ring)
  have P : pages m * 2^(2*t+u) ≤ 2*2^n := by
    rw [pages,← pow_add,mul_comm 2 (2^n),← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ pages m * (512*w*n) * weight n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ E)
    _ = 512*w*(pages m*(n*n*Nat.log 2 n)) := by unfold weight; ring
    _ ≤ 512*w*(pages m*(65536*2^(2*t+u))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ U)
    _ = 33554432*w*(pages m*2^(2*t+u)) := by ring
    _ ≤ 33554432*w*(2*2^n) := Nat.mul_le_mul_left _ P
    _ = _ := by unfold tariff; ring

abbrev Domain (m t u : ℕ) := Addr m × Query t u
theorem domain_card : Fintype.card (Domain m t u) = 2^size m t u := by
  simp only [Domain,Query,size,Addr,Bits,Bit,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,two_mul,pow_add]
  ring

theorem synthesis (hn : 1024 ≤ n) (hw : 1 ≤ w) :
    ∃ m t u, Layout n m t u ∧ ∀ D : Domain m t u → Bits w,
      ∃ C : Plan m t u w, (∀ a x, C.bits a x = D (a,x)) ∧
        implements C (fun a x => D (a,x)) ∧ C.cost * weight n ≤ tariff w * 2^n := by
  obtain ⟨m,t,u,L⟩ := arrange hn
  refine ⟨m,t,u,L,fun D => ?_⟩
  obtain ⟨C,h,e,_,_⟩ := oracle L.room L.pay (fun a x => D (a,x))
  exact ⟨C,by rw [h]; intros; rfl,e,price L hw⟩

theorem saturation {p : ℕ} (hn : 1024 ≤ n) (large : factor p ≤ w) :
    ∃ m t u, Layout n m t u ∧
      (∀ D : Domain m t u → Bits w, ∃ C : Plan m t u w, (∀ a x, C.bits a x = D (a,x)) ∧
        implements C (fun a x => D (a,x)) ∧ C.cost * weight n ≤ tariff w * 2^n) ∧
      ∃ k, 2^n ≤ k ∧
        Strong (I:=Domain m t u) (symbol (J:=Bits w)) p k ∧
        Strong (I:=Domain m t u) (extend (Bits 4) (symbol (J:=Bits w))) p k := by
  have f : 0 < factor p := by unfold factor; positivity
  obtain ⟨m,t,u,L,G⟩ := synthesis hn (show 1 ≤ w by omega)
  have card : 2^w ≤ Fintype.card (Bits w) := by simp [Bits,Bit,ZMod.card]
  have h := distinct (J:=Bits w) p
  refine ⟨m,t,u,L,G,_,?_,capacityBound h card large,capacityBound (extend_sep h) card large⟩
  rw [gain,domain_card,Nat.le_div_iff_mul_le f]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) L.bits) large

end Capacity.Lookup
end
