module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Variance.Normal

open Real MeasureTheory Set
open scoped ComplexConjugate

/-- Centered Gaussian density with variance y. -/
def density (y t : ℝ) := (sqrt (2*π*y))⁻¹ * exp (-(1/(2*y))*t^2)

def window (η t : ℝ) := (sqrt (sqrt (2*π*η)))⁻¹ * exp (-(1/(4*η))*t^2)

variable {η y : ℝ}

lemma window_sq (η t : ℝ) : (window η t)^2 = density η t := by
  rw [window, density, mul_pow, inv_pow, sq_sqrt (sqrt_nonneg _), sq, ← exp_add]
  congr 2
  rw [← add_mul, ← neg_add]
  ring_nf

lemma int_density (hy : 0 < y) : Integrable (density y) :=
  (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(2*y))).const_mul _

lemma density_mass (hy : 0 < y) : (∫ x, density y x) = 1 := by
  unfold density
  rw [integral_const_mul, integral_gaussian, one_div, div_inv_eq_mul, ← mul_assoc, mul_comm π,
    inv_mul_cancel₀ (by positivity)]

lemma density_nonneg (y x : ℝ) : 0 ≤ density y x := by unfold density; positivity

lemma density_even (y x : ℝ) : density y (-x) = density y x := by
  simp only [density, neg_sq]

lemma density_max (y x : ℝ) : density y x ≤ (sqrt (2*π*y))⁻¹ := by
  by_cases h : 0 ≤ y
  · exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)))
  · simp [density, sqrt_eq_zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*π) (le_of_not_ge h))]

lemma density_half (hy : 0 < y) : (∫ x in Ioi 0, density y x) = 1/2 := by
  unfold density
  rw [integral_const_mul, integral_gaussian_Ioi, one_div (2*y), div_inv_eq_mul, ← mul_assoc,
    mul_comm π, ← mul_div_assoc, inv_mul_cancel₀ (by positivity)]

lemma window_cont (η : ℝ) : Continuous (window η) := by
  unfold window
  fun_prop

def pulse (η c x : ℝ) : ℂ := window η (x-c)

lemma pulse_cont (η c : ℝ) : Continuous (pulse η c) :=
  Complex.continuous_ofReal.comp ((window_cont η).comp (continuous_id'.sub continuous_const))

lemma pulse_sq (η c x : ℝ) : ‖pulse η c x‖^2 = density η (x-c) := by
  simp only [pulse, Complex.norm_real, Real.norm_eq_abs, sq_abs, window_sq]

lemma pulse_int (hη : 0 < η) (c : ℝ) : Integrable (fun x => ‖pulse η c x‖^2) := by
  simp only [pulse_sq]
  exact (int_density hη).comp_sub_right c

lemma pulse_mass (hη : 0 < η) (c : ℝ) : (∫ x, ‖pulse η c x‖^2) = 1 := by
  simp only [pulse_sq]
  rw [integral_sub_right_eq_self, density_mass hη]

lemma translate_right (q : ℝ) (f : ℝ → ℝ) :
    (∫ x in Ioi q, f x) = ∫ x in Ioi 0, f (x+q) := by
  have h : MeasurableEmbedding fun x : ℝ => x+q := (Homeomorph.addRight q).measurableEmbedding
  have hs : (fun x : ℝ => x+q) ⁻¹' Ioi q = Ioi 0 := by ext; simp
  have hi := h.setIntegral_map (μ := volume) f (Ioi q)
  rwa [map_add_right_eq_self, hs] at hi

lemma density_tail (hy : 0 < y) {q : ℝ} (hq : 0 ≤ q) :
    (∫ x in Ioi q, density y x) ≤ exp (-(1/(2*y))*q^2)/2 := by
  let r := exp (-(1/(2*y))*q^2)
  have he : r/2 = ∫ x in Ioi 0, r*density y x := by
    rw [integral_const_mul, density_half hy]
    ring
  rw [translate_right, he]
  apply setIntegral_mono_on ((int_density hy).comp_add_right q).integrableOn
    ((int_density hy).const_mul r).integrableOn measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  unfold density r
  rw [mul_left_comm (exp _), ← exp_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by nlinarith)
    (neg_nonpos.mpr (by positivity)))

lemma half_capture (hy : 0 < y) {q : ℝ} (hq : 0 ≤ q) :
    1/2-exp (-(1/(2*y))*q^2)/2 ≤ ∫ x in (0:ℝ)..q, density y x := by
  have h := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := q)
    (int_density hy).integrableOn (int_density hy).integrableOn
  rw [density_half hy] at h
  linarith [density_tail hy hq]

lemma capture (hy : 0 < y) {q L : ℝ} (hq : 0 ≤ q) (hL : q ≤ L) :
    1 - exp (-(1/(2*y))*q^2)/2 - exp (-(1/(2*y))*(L-q)^2)/2 ≤
      ∫ x in (0:ℝ)..L, density y (x-q) := by
  rw [intervalIntegral.integral_comp_sub_right, zero_sub,
    ← intervalIntegral.integral_add_adjacent_intervals
      (b := 0) (int_density hy).intervalIntegrable (int_density hy).intervalIntegrable]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := q) (density y)
  simp only [density_even, neg_zero] at h
  rw [← h]
  linarith [half_capture hy hq, half_capture hy (sub_nonneg.mpr hL)]

lemma characteristic (hy : 0 < y) (s : ℝ) :
    (∫ x, (density y x : ℂ) * Complex.exp ((s*x : ℝ) * Complex.I)) =
    (exp (-y*s^2/2) : ℂ) := by
  let b := 1/(2*y)
  have hb : 0 < b := by unfold b; positivity
  have hb' : (-(b:ℂ)).re < 0 := by simp [hb]
  have hc (x : ℝ) : (density y x : ℂ) * Complex.exp ((s*x : ℝ) * Complex.I) =
      (↑(sqrt (2*π*y)) : ℂ)⁻¹ * Complex.exp (-(b:ℂ)*x^2 + s * Complex.I * x + 0) := by
    unfold density b
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp, mul_assoc,
      ← Complex.exp_add]
    push_cast
    ring_nf
  have hp : ((π:ℂ) / -(-(b:ℂ))) ^ (1/2 : ℂ) = (sqrt (2*π*y) : ℂ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    unfold b
    push_cast
    simp only [neg_neg, one_div, div_inv_eq_mul]
    ring
  have hs : 0 - ((s:ℂ)*Complex.I)^2/(4 * -(b:ℂ)) = ((-y*s^2/2:ℝ) : ℂ) := by
    unfold b
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring_nf
    rw [inv_inv]
  simp only [hc]
  rw [integral_const_mul, integral_cexp_quadratic hb', hp, hs, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (by positivity : sqrt (2*π*y) ≠ 0)), one_mul,
    Complex.ofReal_exp]

lemma square_complete (hη : 0 < η) (a x t : ℝ) :
    density 1 t * density η (x-a*t) =
    density (η+a^2) x * density (η/(η+a^2)) (t - a*x/(η+a^2)) := by
  have hs : 0 < η+a^2 := by positivity
  unfold density
  rw [mul_mul_mul_comm, mul_mul_mul_comm (sqrt _)⁻¹ (exp _) _ _,
    ← mul_inv, ← mul_inv, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity),
    ← exp_add, ← exp_add]
  congr 1
  · congr 2
    field_simp
  · congr 1
    field_simp
    ring

/-- Smearing by a normal of any nonnegative variance. The standard
normal variable stays nonsingular even when the noise scale is zero. -/
lemma smear (hη : 0 < η) (a x : ℝ) :
    (∫ t, density 1 t * density η (x-a*t)) = density (η+a^2) x := by
  simp only [square_complete hη]
  rw [integral_const_mul, integral_sub_right_eq_self, density_mass (by positivity), mul_one]

lemma translate_tail (hy : 0 < y) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ q in Ioi (c+t), density y (q-c)) ≤ exp (-(1/(2*y))*t^2)/2 := by
  rw [translate_right]
  have h := density_tail hy ht
  rw [translate_right] at h
  simpa only [show ∀ x : ℝ, x+(c+t)-c = x+t by intro; ring] using h

lemma translate_left_tail (hy : 0 < y) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ q in Iic (c-t), density y (q-c)) ≤ exp (-(1/(2*y))*t^2)/2 := by
  rw [show c-t = -(-c+t) by ring, ← integral_comp_neg_Ioi]
  have h := translate_tail hy (-c) ht
  simpa only [show ∀ x : ℝ, -x-c = -(x- -c) by intro; ring, density_even] using h

end Variance.Normal
end
