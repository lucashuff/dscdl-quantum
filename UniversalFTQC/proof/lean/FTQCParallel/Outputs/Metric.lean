module
public import FTQCParallel.Outputs.Test
public import Mathlib.Analysis.Matrix.PosDef

/-! Mixed states and the spectral half trace norm on Hermitian differences. -/
@[expose] public section
noncomputable section
namespace FTQC.Outputs
open Matrix Finset
open scoped Classical BigOperators ComplexConjugate ComplexOrder

variable {W X Y R B : Type} [Fintype W] [Fintype X] [Fintype Y] [Fintype R] [Fintype B]

theorem trace_pure (v : W → ℂ) : (pure v).trace = (energy v : ℂ) := by
  simp [trace, pure,energy,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem trace_density (u : W → R → ℂ) : (density u).trace = (weight u : ℂ) := by
  simp [density,weight,Matrix.trace_sum,trace_pure]

theorem density_psd (u : W → R → ℂ) : (density u).PosSemidef := by
  have h : density u = Matrix.of u * (Matrix.of u)ᴴ := by
    ext p q
    simp [density,pure,Matrix.sum_apply,Matrix.mul_apply]
  rw [h]
  exact posSemidef_self_mul_conjTranspose _

variable {ρ σ : Mat W} [DecidableEq W]

theorem spectral (h : ρ.IsHermitian) :
    ρ = ∑ i, (h.eigenvalues i : ℂ) • pure (fun p => h.eigenvectorUnitary p i) := by
  ext p q
  conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,pure,of_apply,smul_eq_mul,
    diagonal_apply, mul_ite,mul_zero,sum_ite_eq',
    mem_univ,ite_true,star_eq_conjTranspose,conjTranspose_apply,Complex.star_def]
  refine sum_congr rfl fun i _ => ?_
  change _ * (h.eigenvalues i : ℂ) * _ = _
  ring

theorem column_one (U : Matrix.unitaryGroup W ℂ) (i : W) :
    energy (fun p => U p i) = 1 := by
  have h := congrArg (fun A : Mat W => A i i) (Unitary.coe_star_mul_self U)
  simp only [star_eq_conjTranspose,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum,Matrix.one_apply,ite_true] at h
  exact_mod_cast h

/-- An arbitrary mixed center has a purification with the fixed hidden basis W. -/
theorem purify (h : ρ.PosSemidef) (one : ρ.trace = 1) :
    ∃ u : W → W → ℂ, weight u = 1 ∧ density u = ρ := by
  let u (p i : W) := (Real.sqrt (h.1.eigenvalues i) : ℂ) * h.1.eigenvectorUnitary p i
  have k : density u = ρ := by
    refine Eq.trans ?_ (spectral h.1).symm
    refine sum_congr rfl fun i _ => ?_
    ext p q
    have sqr : (Real.sqrt (h.1.eigenvalues i) : ℂ)^2 = h.1.eigenvalues i := by
      exact_mod_cast Real.sq_sqrt (h.eigenvalues_nonneg i)
    simp only [pure,of_apply, u, map_mul,Complex.conj_ofReal,Matrix.smul_apply,smul_eq_mul]
    linear_combination (h.1.eigenvectorUnitary p i * conj (h.1.eigenvectorUnitary q i)) * sqr
  refine ⟨u,?_,k⟩
  have q := trace_density u
  rw [k,one] at q
  exact Complex.ofReal_injective (q.symm.trans Complex.ofReal_one.symm)

omit [DecidableEq W] in
theorem expect_sub (A : Mat W) : expect A (ρ - σ) = expect A ρ - expect A σ := by
  simp only [expect, Matrix.sub_apply, mul_sub, sum_sub_distrib,Complex.sub_re]

/-- Half the trace norm of a Hermitian matrix is half the sum of the absolute eigenvalues. -/
def halfTrace (h : ρ.IsHermitian) : ℝ := (∑ i, |h.eigenvalues i|) / 2

theorem trace_to_close (h : (ρ - σ).IsHermitian) (eq : ρ.trace = σ.trace)
    {ε : ℝ} (le : halfTrace h ≤ ε) : Close ρ σ ε := by
  have z : ∑ i, h.eigenvalues i = 0 := by
    have k := h.trace_eq_sum_eigenvalues
    rw [Matrix.trace_sub, eq,sub_self] at k
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero]
    exact k.symm
  intro A hA
  rw [← expect_sub, spectral h,expect_sum]
  simp_rw [expect_scale]
  let P (i : W) := expect A (pure (fun p => h.eigenvectorUnitary p i))
  have b (i : W) : |2 * (h.eigenvalues i * P i) - h.eigenvalues i| ≤ |h.eigenvalues i| := by
    have q := hA (fun p => h.eigenvectorUnitary p i)
    rw [column_one] at q
    have a : |2*P i-1| ≤ 1 := by unfold P; rw [abs_le]; constructor <;> linarith
    rw [show 2 * (h.eigenvalues i * P i) - h.eigenvalues i =
      h.eigenvalues i * (2*P i-1) by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) a
  have c := (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun i _ => b i)
  rw [sum_sub_distrib,z,sub_zero,← mul_sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at c
  apply le_trans _ le
  unfold halfTrace
  linarith

end FTQC.Outputs
end
