module
public import FTQCParallel.Outputs.Metric
public import FTQCParallel.Entropy.Net

/-! The spectral distance used for both upper and lower bounds. -/
@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open FTQC FTQC.Outputs Matrix Finset
open scoped Classical BigOperators ComplexConjugate ComplexOrder
variable {W : Type} [Fintype W] {ε : ℝ}

def IsState (ρ : Mat W) := ρ.PosSemidef ∧ ρ.trace = 1
def Within [DecidableEq W] (ρ σ : Mat W) (ε : ℝ) : Prop :=
  ∃ h : (ρ - σ).IsHermitian, halfTrace h ≤ ε

theorem pure_state {x : W → ℂ} (h : energy x = 1) : IsState (Outputs.pure x) := by
  refine ⟨?_,by rw [trace_pure,h,Complex.ofReal_one]⟩
  simpa [density] using density_psd (fun p (_ : Unit) => x p)

theorem within_self [DecidableEq W] (ρ : Mat W) (he : 0 ≤ ε) : Within ρ ρ ε := by
  rw [Within,sub_self]
  refine ⟨Matrix.isHermitian_zero,?_⟩
  have z := (Matrix.isHermitian_zero (n:=W) (α:=ℂ)).eigenvalues_eq_zero_iff.mpr rfl
  simpa [halfTrace,z] using he

variable [DecidableEq W]
def coords (U : Matrix.unitaryGroup W ℂ) (x : W → ℂ) : W → ℂ :=
  (U.val)ᴴ *ᵥ x

theorem pure_coords (U : Matrix.unitaryGroup W ℂ) (x : W → ℂ) :
    Outputs.pure (coords U x) = U.valᴴ * Outputs.pure x * U.val := by
  ext i j
  simp only [coords,Outputs.pure,of_apply,mulVec,dotProduct,conjTranspose_apply,Complex.star_def,
    map_sum,map_mul,starRingEnd_self_apply,Matrix.mul_apply,sum_mul,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem energy_coords (U : Matrix.unitaryGroup W ℂ) (x : W → ℂ) :
    energy (coords U x) = energy x := by
  apply Complex.ofReal_injective
  rw [← trace_pure,← trace_pure,pure_coords,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    show U.val * U.valᴴ = 1 from Unitary.coe_mul_star_self U,one_mul]

omit [DecidableEq W] in
theorem tv_bound (x y : W → ℂ) (hx : energy x = 1) (hy : energy y = 1)
    (he : 0 ≤ ε) (hd : energy (x-y) ≤ ε^2) :
    (∑ i, |‖x i‖^2-‖y i‖^2|) / 2 ≤ ε := by
  let a i := ‖x i - y i‖
  let b i := ‖x i‖ + ‖y i‖
  have le : (∑ i, |‖x i‖^2-‖y i‖^2|) ≤ ∑ i, a i * b i := by
    apply sum_le_sum
    intro i _
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x i‖+‖y i‖),mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  have hb : ∑ i, b i ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ i, (2*‖x i‖^2 + 2*‖y i‖^2) := by
        apply sum_le_sum
        intro i _
        unfold b
        nlinarith [sq_nonneg (‖x i‖-‖y i‖)]
      _ = 2*energy x + 2*energy y := by rw [sum_add_distrib,← mul_sum,← mul_sum]; rfl
      _ = 4 := by rw [hx,hy]; norm_num
  have sqle := (sum_mul_sq_le_sq_mul_sq univ a b).trans
    (mul_le_mul (show (∑ i, a i^2) ≤ ε^2 from hd) hb (by positivity) (sq_nonneg _))
  nlinarith [sq_nonneg (∑ i, a i*b i - 2*ε)]

theorem pure_bound (x y : W → ℂ) (hx : energy x = 1) (hy : energy y = 1)
    (he : 0 ≤ ε) (hd : energy (x-y) ≤ ε^2) : Within (Outputs.pure x) (Outputs.pure y) ε := by
  let h := (pure_state hx).1.1.sub (pure_state hy).1.1
  let U := h.eigenvectorUnitary
  have diag : Outputs.pure (coords U x) - Outputs.pure (coords U y) = diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    rw [pure_coords,pure_coords,← Matrix.sub_mul,← Matrix.mul_sub]
    have a := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at a
    simpa only [star_eq_conjTranspose,Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using! a
  have val (i : W) : h.eigenvalues i = ‖coords U x i‖^2-‖coords U y i‖^2 := by
    have a := congrArg (fun M : Mat W => M i i) diag.symm
    apply Complex.ofReal_injective
    simpa [Outputs.pure,Complex.mul_conj,Complex.normSq_eq_norm_sq] using a
  refine ⟨h,?_⟩
  unfold halfTrace
  simp_rw [val]
  apply tv_bound _ _ ((energy_coords _ _).trans hx) ((energy_coords _ _).trans hy) he
  rw [show coords U x - coords U y = coords U (x-y) by rw [coords,coords,coords,mulVec_sub],
    energy_coords]
  exact hd

end FTQCParallel.Entropy
end
