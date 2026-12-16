module

public import Variance.Frequency
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section
namespace Variance.Regularity

open Real Set MeasureTheory Variance.Normal Frequency
variable {M S η : ℝ}

lemma amplitude_bound (h : 1 ≤ M) (hη : 1/M ≤ η) :
    (sqrt (sqrt (2*π*η)))⁻¹ ≤ M := by
  have hp : 0 < M := by linarith
  have hηp : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hs : 1/M ≤ 1 := (div_le_one hp).mpr h
  have ha : 1/M ≤ sqrt (sqrt (2*π*η)) := by
    apply le_sqrt_of_sq_le
    apply le_trans (by nlinarith [show 0 ≤ 1/M by positivity] : (1/M)^2 ≤ 1/M)
    apply le_sqrt_of_sq_le
    nlinarith [show 0 ≤ 1/M by positivity, mul_le_mul_of_nonneg_right
      (by linarith [Real.pi_gt_three] : 1 ≤ 2*π) hηp.le]
  rw [← one_div, div_le_iff₀ (by positivity)]
  linarith [(div_le_iff₀ hp).mp ha]

lemma window_derivative (η x : ℝ) :
    HasDerivAt (window η) (window η x * (-(1/(4*η)) * (2*x))) x := by
  have h := ((((hasDerivAt_id' x).pow 2).const_mul (-(1/(4*η)))).exp).const_mul
    ((sqrt (sqrt (2*π*η)))⁻¹)
  unfold window
  simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, mul_assoc] using! h

lemma window_nonneg (η x : ℝ) : 0 ≤ window η x := by unfold window; positivity

lemma window_max (h : 1 ≤ M) (hη : 1/M ≤ η) (x : ℝ) : window η x ≤ M := by
  have hp : 0 < M := by linarith
  have hηp : 0 < η := lt_of_lt_of_le (by positivity) hη
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ (sqrt (sqrt (2*π*η)))⁻¹)
    (show exp (-(1/(4*η))*x^2) ≤ 1 from exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (sq_nonneg x)))).trans
    (amplitude_bound h hη)

lemma window_lip (h : 1 ≤ M) (hη : 1/M ≤ η) (hη' : η ≤ 1) (x y : ℝ) :
    |window η x - window η y| ≤ M^2 * |x-y| := by
  have hp : 0 < M := by linarith
  have hηp : 0 < η := lt_of_lt_of_le (by positivity) hη
  have h₁ : 1/(2*η) ≤ M := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hp).mp hη]
  have hb (t : ℝ) : |t| * exp (-(1/(4*η))*t^2) ≤ 1 := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    have ht : t^2/4 ≤ 1/(4*η)*t^2 := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hη' (sq_nonneg t)]
    nlinarith [add_one_le_exp (1/(4*η)*t^2), sq_nonneg (|t|-2), sq_abs t]
  have hc (t : ℝ) : ‖window η t * (-(1/(4*η))*(2*t))‖ ≤ M^2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (window_nonneg _ _), abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < 1/(4*η)), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold window
    calc
      _ = (sqrt (sqrt (2*π*η)))⁻¹ * (|t| * exp (-(1/(4*η))*t^2)) * (1/(2*η)) := by ring
      _ ≤ M * 1 * M := mul_le_mul (mul_le_mul (amplitude_bound h hη) (hb t)
        (by positivity) hp.le) h₁ (by positivity) (by positivity)
      _ = _ := by ring
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (window_derivative η t).hasDerivWithinAt) (fun t _ => hc t)
    (mem_univ y) (mem_univ x)

theorem regular_window (h : 1 ≤ M) (hη : 1/M ≤ η) (hη' : η ≤ 1)
    (hS : 100*M^2 ≤ S) (c : ℝ) :
    Regular S (fun x => (window η (c-x) : ℂ)) := by
  have hp : 0 < M := by linarith
  have hηp : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hi : Integrable (window η) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(4*η))).const_mul _
  have hM : M ≤ S := by nlinarith
  constructor
  · exact Complex.continuous_ofReal.comp ((window_cont η).comp
      (continuous_const.sub continuous_id'))
  · exact (hi.comp_sub_left c).ofReal
  · simp only [Complex.norm_real, Real.norm_of_nonneg (window_nonneg _ _)]
    rw [integral_sub_left_eq_self]
    unfold window
    rw [integral_const_mul, integral_gaussian, one_div, div_inv_eq_mul]
    have ht : sqrt (π*(4*η)) ≤ 4 := by
      rw [sqrt_le_iff]
      constructor
      · norm_num
      nlinarith [Real.pi_lt_four, Real.pi_pos]
    exact (mul_le_mul (amplitude_bound h hη) ht (sqrt_nonneg _) hp.le).trans (by nlinarith)
  · intro x
    rw [Complex.norm_real, Real.norm_of_nonneg (window_nonneg _ _)]
    exact (window_max h hη _).trans hM
  · intro x y
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply (window_lip h hη hη' _ _).trans
    rw [sub_sub_sub_cancel_left, abs_sub_comm y x]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)

end Variance.Regularity
end
