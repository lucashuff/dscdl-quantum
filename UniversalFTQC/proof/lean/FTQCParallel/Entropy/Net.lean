module
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Finite packing in the real ambient space. Uses the open-ball argument
of Mathlib's Besicovitch.card_le_of_separated with variable radii. -/
@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open MeasureTheory Metric Module
open scoped Classical BigOperators ENNReal Function
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ε : ℝ}

theorem packing_bound (he : 0 < ε) (s : Finset E) (u : ∀ x ∈ s, ‖x‖ = 1)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y) :
    (s.card:ℝ) ≤ (1+2/ε)^finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let r := ε/2
  have hr : 0 < r := by unfold r; positivity
  have hR : 0 < r+1 := by positivity
  have d : Set.Pairwise (s : Set E) (Disjoint on fun x => ball x r) := by
    intro x hx y hy ne
    apply ball_disjoint_ball
    exact (show r+r=ε by unfold r; ring).le.trans (sep _ hx _ hy ne)
  have sub : (⋃ x ∈ s, ball x r) ⊆ ball (0:E) (r+1) := by
    refine Set.iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right,u x hx]
  have b := measure_mono (μ:=μ) sub
  rw [measure_biUnion_finset d (fun _ _ => measurableSet_ball)] at b
  simp only [μ.addHaar_ball_of_pos _ hr,μ.addHaar_ball_of_pos _ hR,
    Finset.sum_const,nsmul_eq_mul,← mul_assoc] at b
  have c := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0:E) zero_lt_one).ne'
    measure_ball_lt_top.ne).mp b
  have z := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR.le _) c
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)] at z
  rw [show 1+2/ε = (r+1)/r by unfold r; field_simp,div_pow]
  exact (le_div_iff₀ (by positivity)).mpr z

theorem sphere_net (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (he : 0 < ε) :
    ∃ s : Finset E, (s.card:ℝ) ≤ (1+2/ε)^finrank ℝ E ∧ (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ ε := by
  let P (k : ℕ) := ∃ s : Finset E, s.card = k ∧ (∀ x ∈ s, ‖x‖ = 1) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y
  let N := ⌈(1+2/ε)^finrank ℝ E⌉₊
  have zero : P 0 := ⟨∅,by simp⟩
  obtain ⟨s,eq,u,sep⟩ := (show P (Nat.findGreatest P N) from
    Nat.findGreatest_spec (Nat.zero_le _) zero)
  refine ⟨s,packing_bound he s u sep,u,?_⟩
  intro x hx
  by_contra! bad
  have new : x ∉ s := fun h => (bad x h).not_ge (by simpa using he.le)
  have unit : ∀ y ∈ insert x s, ‖y‖ = 1 := by simp [hx]; exact u
  have sep' : ∀ a ∈ insert x s, ∀ b ∈ insert x s, a ≠ b → ε ≤ dist a b := by
    intro a ha b hb ne
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · exact (ne rfl).elim
    · exact (bad _ hb).le
    · rw [dist_comm]; exact (bad _ ha).le
    · exact sep _ ha _ hb ne
  have le : (insert x s).card ≤ N := by
    exact_mod_cast (packing_bound he _ unit sep').trans (Nat.le_ceil _)
  have hi := Nat.le_findGreatest le (show P (insert x s).card from ⟨_,rfl,unit,sep'⟩)
  rw [Finset.card_insert_of_notMem new,eq] at hi
  omega

theorem complex_net (W : Type) [Fintype W] (he : 0 < ε) :
    ∃ s : Finset (EuclideanSpace ℂ W), (s.card:ℝ) ≤ (1+2/ε)^(2*Fintype.card W) ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧ ∀ x : EuclideanSpace ℂ W, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ ε := by
  have h := sphere_net (EuclideanSpace ℂ W) he
  rwa [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,finrank_euclideanSpace] at h

end FTQCParallel.Entropy
end
