module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Variance.Gaussian
open scoped ComplexConjugate InnerProductSpace Nat
open Set Metric

abbrev Modes := lp (fun _ : ℕ => ℂ) 2

def basis (z : ℂ) (n : ℕ) := z^n / (Real.sqrt (n.factorial : ℝ) : ℂ)

private lemma norm_basis (z : ℂ) (n : ℕ) :
    ‖basis z n‖ = ‖z‖^n / Real.sqrt (n.factorial : ℝ) := by
  rw [basis, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma basis_mem (z : ℂ) : Memℓp (basis z) 2 := by
  apply memℓp_gen
  refine (NormedSpace.expSeries_div_hasSum_exp (‖z‖^2)).summable.congr ?_
  intro n
  change (‖z‖^2)^n / (n.factorial:ℝ) = ‖basis z n‖ ^ _
  rw [norm_basis]
  norm_cast
  rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, mul_comm 2]

def bare (z : ℂ) : Modes := ⟨basis z, basis_mem z⟩

/-- Analytic realization of the real Gaussian exponential vectors. -/
def vector (z : ℂ) : Modes := Complex.exp (z^2/2) • bare z

private lemma bare_inner (z w : ℂ) : inner ℂ (bare z) (bare w) = Complex.exp (conj z * w) := by
  rw [lp.inner_eq_tsum, Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq]
  apply tsum_congr
  intro n
  change inner ℂ (basis z n) (basis w n) = _
  rw [RCLike.inner_apply, basis, basis, map_div₀, map_pow, Complex.conj_ofReal, div_mul_div_comm,
    ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast,
    mul_comm (w^n), mul_pow]

theorem kernel (z w : ℂ) :
    inner ℂ (vector z) (vector w) = Complex.exp ((conj z + w)^2/2) := by
  rw [vector, vector, inner_smul_left, inner_smul_right, bare_inner, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.exp_add, map_div₀, map_pow, map_ofNat]
  congr 1
  ring

theorem real_kernel (s t : ℝ) :
    inner ℂ (vector s) (vector t) = (Real.exp ((s+t)^2/2) : ℂ) := by
  rw [kernel, Complex.conj_ofReal, Complex.ofReal_exp]
  push_cast
  rfl

theorem vector_norm (z : ℂ) : ‖vector z‖ = Real.exp (z.re^2) := by
  have h := kernel z z
  rw [inner_self_eq_norm_sq_to_K, add_comm, Complex.add_conj] at h
  change (‖vector z‖ : ℂ)^2 = Complex.exp (((2*z.re:ℝ):ℂ)^2/2) at h
  have he : ‖vector z‖^2 = Real.exp (z.re^2)^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, h, Complex.ofReal_pow, Complex.ofReal_exp, sq (Complex.exp _), ← Complex.exp_add]
    push_cast
    congr 1
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp he

private lemma bare_scalar_diff (y : Modes) :
    Differentiable ℂ (fun z => inner ℂ y (bare z)) := by
  intro z
  let R := ‖z‖+1
  have hR : z ∈ ball (0:ℂ) R := by simp [R]
  have hu := lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) y (bare R)
  have hsum : DifferentiableOn ℂ
      (fun w => ∑' n, inner ℂ (y n) (basis w n)) (ball (0:ℂ) R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n w => inner ℂ (y n) (basis w n)) hu ?_ isOpen_ball ?_
    · intro n
      simp only [RCLike.inner_apply, basis]
      fun_prop
    intro n w hw
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    change ‖basis w n‖ ≤ ‖basis (R:ℂ) n‖
    rw [norm_basis, norm_basis, Complex.norm_real, Real.norm_of_nonneg
      (by unfold R; positivity : 0 ≤ R)]
    rw [mem_ball, dist_zero_right] at hw
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw.le n)
      (Real.sqrt_nonneg _)
  exact hsum.differentiableAt (isOpen_ball.mem_nhds hR)

/-- Every continuous linear test of the kernel vectors is entire. -/
theorem scalar_diff (L : Modes →L[ℂ] ℂ) : Differentiable ℂ (fun z => L (vector z)) := by
  have he : (fun z => L (vector z)) =
      fun z => Complex.exp (z^2/2) *
        inner ℂ ((InnerProductSpace.toDual ℂ Modes).symm L) (bare z) := by
    funext z
    rw [vector, map_smul, smul_eq_mul, InnerProductSpace.toDual_symm_apply]
  rw [he]
  exact Differentiable.mul (by fun_prop) (bare_scalar_diff _)

end Variance.Gaussian
end
