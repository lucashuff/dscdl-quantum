module
public import FTQCParallel.Outputs.Metric
public import FTQCParallel.Entropy.Tail

/-! A fixed catalogue of short records, allowing free independent randomness.
No conditioning on the projection and no minimum positive success rate. -/
@[expose] public section
noncomputable section
namespace FTQC.Outputs
open Finset FTQCParallel.Entropy
open scoped Classical BigOperators ComplexOrder

variable {W X Y R U T B H : Type} [Fintype W] [Fintype X] [Fintype Y] [Fintype R]
  [Fintype U] [Fintype T] [Fintype B] [Fintype H]
  {F : T → X → Y} {p k : ℕ} {ε : ℝ}

/-- The short path may have a different purification or an extra coin factor. -/
def Represents (v : U → W → R → ℂ) (u : W → H → ℂ) : Prop :=
  ∃ i c, 0 ≤ (c : ℝ) ∧ density u = (c : ℂ) • density (v i)

def exceptions (e : X × Y ↪ W) (F : T → X → Y) (p : ℕ) (v : U → W → R → ℂ) : Finset T :=
  univ.filter fun t => ∃ i, Capacity.tol p / 2 ≤ Capacity.prob (F t) (project e (v i))

omit [Fintype W] in
theorem exception_bound [Nonempty X] (e : X × Y ↪ W) (b : Budget F p k)
    (v : U → W → R → ℂ) (cap : Fintype.card U ≤ 2^k) :
    (exceptions e F p v).card * 2^k ≤ Fintype.card T := by
  let A := fun i => univ.filter fun t => Capacity.tol p/2 ≤ Capacity.prob (F t) (project e (v i))
  have h : exceptions e F p v = univ.biUnion A := by ext; simp [exceptions,A]
  have r : (exceptions e F p v).card * 2^(2*k) ≤ Fintype.card U * Fintype.card T := by
    rw [h]
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    simpa only [sum_const,card_univ,smul_eq_mul] using
      sum_le_sum (s:=univ) fun i _ => b.list (project e (v i))
  rw [two_mul,pow_add,← mul_assoc] at r
  exact Nat.le_of_mul_le_mul_right (r.trans ((Nat.mul_le_mul_right _ cap).trans
    (Nat.mul_comm _ _).le)) (by positivity)

theorem short_pass [Nonempty X] (e : X × Y ↪ W) (v : U → W → R → ℂ) {t : T}
    (good : t ∉ exceptions e F p v) {u : W → H → ℂ} (rep : Represents v u) :
    expect (pure (graph e (F t))) (density u) ≤ Capacity.tol p/2 * weight u := by
  obtain ⟨i,c,hc,r⟩ := rep
  have z : weight u = c * weight (v i) := by
    apply Complex.ofReal_injective
    rw [← trace_density, r, Matrix.trace_smul, trace_density,smul_eq_mul,Complex.ofReal_mul]
  have a : Capacity.prob (F t) (project e (v i)) ≤ Capacity.tol p/2 :=
    (lt_of_not_ge fun h => good (mem_filter.mpr ⟨mem_univ _,i,h⟩)).le
  rw [r,expect_scale,z,mul_left_comm,mul_comm (Capacity.tol p/2)]
  exact mul_le_mul_of_nonneg_left ((pass_le _ _ _).trans
    (mul_le_mul_of_nonneg_left a (weight_nonneg _))) hc

/-- A lower bound on the long mass *before* division by total success weight. -/
theorem long_mass [Nonempty X] (e : X × Y ↪ W) (v : U → W → R → ℂ) {t : T}
    (good : t ∉ exceptions e F p v) (a : Capacity.tol p ≤ 1-ε)
    (u : B → W → H → ℂ) (long : B → Prop) (short : ∀ i, ¬long i → Represents v (u i))
    (pos : 0 < ∑ i, weight (u i)) (close : Close (mix u) (pure (graph e (F t))) ε) :
    (1-ε) * (∑ i, weight (u i)) ≤ (1+ε) * ∑ i with long i, weight (u i) := by
  let A := pure (graph e (F t))
  have h := close_pass (graph_unit e (F t)) close
  rw [mix,expect_scale,expect_sum,← div_eq_inv_mul] at h
  have low := (le_div_iff₀ pos).mp h
  have q (i : B) : expect A (density (u i)) ≤ ((1-ε)/2)*weight (u i) +
      ((1+ε)/2)*(if long i then weight (u i) else 0) := by
    split
    · have bound := (pass_le e (F t) (u i)).trans
        (mul_le_of_le_one_right (weight_nonneg _) (Capacity.bounds _ _).2)
      change expect A _ ≤ _ at bound
      linarith
    next h =>
      rw [mul_zero,add_zero]
      exact (short_pass e v good (short i h)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (weight_nonneg _))
  have hi := low.trans (sum_le_sum (s:=univ) fun i _ => q i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter] at hi
  linarith

theorem long_fraction [Nonempty X] (e : X × Y ↪ W) (v : U → W → R → ℂ) {t : T}
    (good : t ∉ exceptions e F p v) (a : Capacity.tol p ≤ 1-ε) (nonneg : 0 ≤ ε)
    (u : B → W → H → ℂ) (long : B → Prop) (short : ∀ i, ¬long i → Represents v (u i))
    (pos : 0 < ∑ i, weight (u i)) (close : Close (mix u) (pure (graph e (F t))) ε) :
    0 < (1-ε)/(1+ε) ∧ (1-ε)/(1+ε) ≤ (∑ i with long i, weight (u i)) / ∑ i, weight (u i) := by
  have ha : 0 < Capacity.tol p := by unfold Capacity.tol; positivity
  refine ⟨div_pos (ha.trans_le a) (by positivity),?_⟩
  rw [div_le_div_iff₀ (by positivity) pos,mul_comm _ (1+ε)]
  exact long_mass e v good a u long short pos close

end FTQC.Outputs
end
