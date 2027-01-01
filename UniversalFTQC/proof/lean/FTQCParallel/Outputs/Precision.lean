module
public import FTQCParallel.Outputs.Circuits
public import FTQCParallel.Outputs.Metric

/-! Choi vectors use (input,output) order. Precision.test pairs corresponding
entries, so its matrix is the transpose of the usual effect, scaled by N. -/
@[expose] public section
noncomputable section
namespace FTQC.Outputs
open Matrix Flagship.Converse
open scoped Classical BigOperators ComplexConjugate ComplexOrder
variable {W J : Type} [Fintype W] [Fintype J]

def vec (K : Mat W) (p : W × W) := K p.2 p.1

theorem expect_test (A : Mat (W × W)) (K : Mat W) :
    expect Aᵀ (pure (vec K)) = Precision.test A K := by
  simp only [expect, Fintype.sum_prod_type,transpose_apply,pure,of_apply,vec,Precision.test]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

theorem expect_left (A ρ : Mat W) (a : ℝ) :
    expect ((a : ℂ) • A) ρ = a * expect A ρ := by
  simp only [expect,Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,Complex.re_ofReal_mul]

theorem choi_pure (K : Mat W) :
    pure (choi K) = (↑((Fintype.card W : ℝ)⁻¹) : ℂ) • pure (vec K) := by
  ext i j
  simp only [pure,choi,vec,of_apply,Matrix.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal,
    ← amp_sq (X:=W),Complex.ofReal_pow]
  ring

theorem choi_trace (K : Mat W) :
    (pure (choi K)).trace = (↑(Precision.mass K / (Fintype.card W : ℝ)) : ℂ) := by
  rw [choi_pure,Matrix.trace_smul,smul_eq_mul,trace_pure,div_eq_inv_mul,Complex.ofReal_mul]
  rfl

variable [Nonempty W]
theorem scaled_effect (A : Mat (W × W))
    (h : ∀ K, 0 ≤ Precision.test A K ∧ Precision.test A K ≤ Fintype.card W * Precision.mass K) :
    Effect ((↑((Fintype.card W : ℝ)⁻¹) : ℂ) • Aᵀ) := by
  intro v
  let K : Mat W := Matrix.of fun y x => v (x,y)
  have e : vec K = v := rfl
  rw [expect_left,← e,expect_test]
  have pos : 0 < (Fintype.card W : ℝ) := by positivity
  exact ⟨mul_nonneg (by positivity) (h K).1,(inv_mul_le_iff₀ pos).mpr (h K).2⟩

theorem precision_of_close (F : J → Mat W) (U : Mat W)
    (norm : (∑ i, pure (choi (F i))).trace = 1)
    (h : Close (∑ i, pure (choi (F i))) (pure (choi U)) (1/16)) :
    Precision.Close F U := by
  let N : ℝ := Fintype.card W
  have pos : 0 < N := by unfold N; positivity
  constructor
  · simp only [Matrix.trace_sum,choi_trace,← Complex.ofReal_sum] at norm
    have r := Complex.ofReal_injective (norm.trans Complex.ofReal_one.symm)
    simp only [div_eq_mul_inv] at r
    rw [← Finset.sum_mul,← div_eq_mul_inv] at r
    exact (div_eq_one_iff_eq (ne_of_gt pos)).mp r
  intro A ha
  have k := h _ (scaled_effect A ha)
  rw [expect_left,expect_left,expect_sum] at k
  simp_rw [choi_pure,expect_scale,expect_test] at k
  rw [← Finset.mul_sum,← mul_sub,← mul_sub,← mul_assoc,← sq,inv_pow,abs_mul,
    abs_of_pos (by positivity : 0 < ((Fintype.card W : ℝ)^2)⁻¹)] at k
  have q := (inv_mul_le_iff₀ (sq_pos_of_pos pos)).mp k
  unfold N at q
  linarith

/-- This is the sufficient direction for the physical lower bound F.
Both traces are for the normalized (not raw vectorized) Choi matrices. -/
theorem precision_of_trace [DecidableEq W] (F : J → Mat W) (U : Mat W)
    (norm : (∑ i, pure (choi (F i))).trace = 1) (goal : (pure (choi U)).trace = 1)
    (h : ((∑ i, pure (choi (F i))) - pure (choi U)).IsHermitian)
    (le : halfTrace h ≤ 1/16) : Precision.Close F U :=
  precision_of_close F U norm (trace_to_close h (norm.trans goal.symm) le)

end FTQC.Outputs
end
