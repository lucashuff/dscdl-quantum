module
public import FTQCParallel.Precision

/-! A description records both the order and all operands. A missing layer
is distinct from a present layer with no gates. -/
@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open FTQC FTQC.Grouped FTQC.Flagship.Converse FTQC.Flagship.Converse.Online
open scoped Classical
variable {L d : ℕ} {A B : Type}

def tape (f : A → B) : (n : ℕ) → List A → Fin n → Option B
  | 0, _ => Fin.elim0
  | _+1, [] => fun _ => none
  | n+1, x::xs => Fin.cons (some (f x)) (tape f n xs)

theorem tape_eq {f : A → B} {P : A → Prop}
    (sep : ∀ a b, P a → P b → f a = f b → a = b)
    {n : ℕ} {xs ys : List A} (hx : ∀ a ∈ xs, P a) (hy : ∀ a ∈ ys, P a)
    (lx : xs.length ≤ n) (ly : ys.length ≤ n) (e : tape f n xs = tape f n ys) :
    xs = ys := by
  induction n generalizing xs ys with
  | zero => simp_all
  | succ n ih =>
    have h := congrFun e 0
    cases xs <;> cases ys <;> simp [tape] at h
    · rfl
    rename_i x xs y ys
    simp only [List.forall_mem_cons] at hx hy
    simp only [List.length_cons,Nat.succ_le_succ_iff] at lx ly
    exact congrArg₂ List.cons (sep _ _ hx.1 hy.1 h)
      (ih hx.2 hy.2 lx ly (funext fun i => by simpa [tape] using congrFun e i.succ))

abbrev Tag (L : ℕ) := Fin 5 × Fin L × Fin L × Fin L

def tag : Gate (Fin L) → Tag L
  | .had i => (0,i,i,i)
  | .rot k i => (if k = 2 then 1 else 2,i,i,i)
  | .cx i j _ => (3,i,i,j)
  | .ccx i j t .. => (4,i,j,t)

theorem tag_eq (x y : Gate (Fin L)) (hx : x.allowed .cliffordT false)
    (hy : y.allowed .cliffordT false) (e : tag x = tag y) : x = y := by
  cases x <;> cases y <;> simp [Gate.allowed] at hx hy <;>
    (try rcases hx with rfl|rfl) <;> (try rcases hy with rfl|rfl) <;>
    simp_all [tag]

theorem gateBound (u : Request L) : u.ops.length ≤ L := by
  have nd : (u.ops.map dock).Nodup := by
    apply List.pairwise_map.mpr
    refine u.disjoint.imp ?_
    intro a b hd eq
    exact Finset.disjoint_left.mp hd (docked a) (eq.symm ▸ docked b)
  simpa using nd.length_le_card

def layer (u : Request L) := tape tag L u.ops
def encode (d : ℕ) (us : List (Request L)) := tape layer d us

theorem encode_eq {us vs : List (Request L)}
    (gu : Good .cliffordT us) (gv : Good .cliffordT vs)
    (du : us.length ≤ d) (dv : vs.length ≤ d) (e : encode d us = encode d vs) : us = vs := by
  refine tape_eq (P:=fun u : Request L => u.layer.logical .cliffordT) ?_ gu gv du dv e
  intro u v hu hv h
  have k := tape_eq (P:=fun a : Gate (Fin L) => a.allowed .cliffordT false)
    tag_eq hu hv (gateBound u) (gateBound v) h
  cases u; cases v; congr

abbrev Book (L d : ℕ) := Fin d → Option (Fin L → Option (Tag L))

theorem book_bound (hL : 1 ≤ L) (d : ℕ) :
    Fintype.card (Book L d) ≤ 2^(d*L*(7+3*Nat.log 2 L)) := by
  let r := Nat.log 2 L
  have upper : L ≤ 2^(r+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have atom : Fintype.card (Option (Tag L)) ≤ 2^(6+3*r) := by
    simp only [Tag,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    calc
      _ ≤ 8*L^3 := by nlinarith [Nat.pow_le_pow_left hL 3]
      _ ≤ 8*(2^(r+1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _)
      _ = _ := by rw [← pow_mul,show 6+3*r=3+(r+1)*3 by omega,pow_add]; rfl
  simp only [Book,Fintype.card_fun,Fintype.card_fin,Fintype.card_option] at *
  rw [show d*L*(7+3*r) = (L*(7+3*r))*d by ring,pow_mul]
  apply Nat.pow_le_pow_left
  apply Nat.succ_le_of_lt
  calc
    _ ≤ (2^(6+3*r))^L := Nat.pow_le_pow_left atom _
    _ < _ := by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by omega) hL)

theorem count {T : Type} [Fintype T] (hL : 1 ≤ L) (us : T → List (Request L))
    (good : ∀ t, Good .cliffordT (us t)) (depth : ∀ t, (us t).length ≤ d)
    (inj : Function.Injective us) : Fintype.card T ≤ 2^(d*L*(7+3*Nat.log 2 L)) := by
  exact (Fintype.card_le_of_injective (fun t => encode d (us t))
    (fun i j e => inj (encode_eq (good i) (good j) (depth i) (depth j) e))).trans
    (book_bound hL d)

theorem enumerated (hL : 1 ≤ L) (d : ℕ) :
    ∃ S : Finset (List (Request L)), S.card ≤ 2^(d*L*(7+3*Nat.log 2 L)) ∧
      ∀ us, us ∈ S ↔ Good .cliffordT us ∧ us.length ≤ d := by
  let T := {us : List (Request L) // Good .cliffordT us ∧ us.length ≤ d}
  let _ : Fintype T := Fintype.ofInjective (fun u : T => encode d u.val)
    (fun u v e => Subtype.ext (encode_eq u.2.1 v.2.1 u.2.2 v.2.2 e))
  refine ⟨Finset.univ.image (fun u : T => u.val),Finset.card_image_le.trans ?_,?_⟩
  · rw [Finset.card_univ]
    exact count hL (fun u : T => u.val) (fun u => u.2.1) (fun u => u.2.2) Subtype.val_injective
  · intro us
    simp [T]

end FTQCParallel.Entropy
end
