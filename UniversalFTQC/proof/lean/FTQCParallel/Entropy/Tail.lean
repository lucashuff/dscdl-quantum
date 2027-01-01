module
public import FTQCParallel.Banks

/-! One and the same overlap estimate pays for a single center and a
menu of arbitrary multilinear families. No synthesis hypotheses here. -/
@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open Capacity Finset
open scoped Classical BigOperators
variable {T X Y R I J U : Type} [Fintype T] [Fintype X] [Fintype Y] [Fintype R]
  [Fintype I] [Fintype J] [Fintype U] {F : T → X → Y} {p k m : ℕ}

def Budget (F : T → X → Y) (p k : ℕ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ tail F (tol p/4) B ∧
    4*B ≤ (Fintype.card T:ℝ)*((tol p/2)^k)^2*tol p

omit [Fintype Y] in
theorem tableBudget [Nonempty I] [Nonempty J] [Nonempty X]
    {E : J → X → Y} (sep : distant E (tol p/8)) (card : 2^m ≤ Fintype.card J)
    (mat : factor p ≤ m) : Budget (read (I:=I) E) p (gain p (Fintype.card I) m) :=
  ⟨_,by unfold listCost; positivity,
    read_tail (by unfold tol; positivity) sep _ (cutoff_bound _ _),
    budget card (credit mat (Fintype.card_pos (α:=I))).1⟩

theorem Budget.rare [Nonempty X] (b : Budget F p k)
    (Ks : U → Network I J X Y R)
    (cap : Fintype.card U * (k+1) ^ (2 * Fintype.card I * Fintype.card J) ≤ 2^k) :
    (attainable Ks F (tol p)).card * 2^k ≤ 2 * Fintype.card T := by
  obtain ⟨_,hb,h,s⟩ := b
  exact Capacity.rare (by unfold tol; positivity) hb h Ks k cap s

theorem Budget.list [Nonempty X] (b : Budget F p k) (v : Vec X Y R) :
    (univ.filter fun t => tol p/2 ≤ prob (F t) v).card * 2^(2*k) ≤ Fintype.card T := by
  obtain ⟨B,hb,h,s⟩ := b
  have u : 0 < tol p := by unfold tol; positivity
  let S := univ.filter fun t => tol p/2 ≤ prob (F t) v
  have e : (S.card:ℝ) * (tol p/4) ≤ B :=
    graph_bound F v (by positivity) hb h S (fun t ht => by linarith [(mem_filter.mp ht).2])
  have w : ((tol p/2)^k)^2 * (2:ℝ)^(2*k) ≤ 1 := by
    rw [mul_comm 2 k,pow_mul,← mul_pow,← mul_pow,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact pow_le_one₀ (by positivity)
      (pow_le_one₀ u.le (by unfold tol; exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))))
  have e' := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 4)).trans s)
    (show (0:ℝ) ≤ 2^(2*k) by positivity)
  suffices (S.card:ℝ) * 2^(2*k) ≤ Fintype.card T by exact_mod_cast this
  apply le_of_mul_le_mul_right _ u
  linarith only [e',mul_le_mul_of_nonneg_left w
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card T)) u.le)]

omit [Fintype Y] in
theorem Budget.transport {X' Y' : Type} [Fintype X'] {G : T → X' → Y'}
    (b : Budget F p k) (e : ∀ i j, tol p/4 * Fintype.card X' < coll (G i) (G j) →
      tol p/4 * Fintype.card X < coll (F i) (F j)) : Budget G p k := by
  obtain ⟨B,hb,h,s⟩ := b
  refine ⟨B,hb,fun i => le_trans ?_ (h i),s⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,e i j (mem_filter.mp hj).2⟩

omit [Fintype Y] in
theorem Budget.duplicate {V : Type} [Fintype V] [Nonempty V] (b : Budget F p k) :
    Budget (fun t (z : X × V) => F t z.1) p k := by
  apply b.transport
  intro i j h
  rw [Fintype.card_prod,Nat.cast_mul,← mul_assoc,coll,Fintype.sum_prod_type] at h
  refine lt_of_mul_lt_mul_right (h.trans_le ?_) (by positivity)
  rw [coll,sum_mul]
  apply sum_le_sum
  intro x _
  by_cases eq : F i x = F j x <;> simp [eq]

end FTQCParallel.Entropy
end
