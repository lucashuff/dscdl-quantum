module

public import Variance.Words
public import Variance.Control

@[expose] public section

noncomputable section
namespace Variance.Regularity

open Scales Words Budget Comparison Real Frequency
variable {M a : ℝ}

/-- An auxiliary exponential to collect the elementary constants. -/
def base (M : ℝ) := exp (M*(cutoff M)^2)

lemma base_ge (h : 10000 ≤ M) : M ≤ base M := by
  have hc : 1 ≤ (cutoff M)^2 := one_le_pow₀ (cutoff_ge M)
  unfold base
  nlinarith [add_one_le_exp (M*(cutoff M)^2)]

lemma base_reach (h : 10000 ≤ M) : reach M ≤ base M := by
  unfold reach base
  have hc := cutoff_ge M
  nlinarith [add_one_le_exp (M*(cutoff M)^2), mul_le_mul_of_nonneg_right h
    (sq_nonneg (cutoff M))]

lemma base_width (h : 10000 ≤ M) : 1/slitWidth M ≤ base M := by
  unfold slitWidth base
  rw [exp_neg, one_div, inv_inv, exp_le_exp]
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)

lemma base_power (h : 10000 ≤ M) : (base M)^40 ≤ size M := by
  unfold base size
  rw [← exp_nat_mul, exp_le_exp]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right (by nlinarith : 40*M ≤ 100*M^2) (sq_nonneg (cutoff M))]

lemma base_growth (h : 10000 ≤ M) (ha : a ≤ M) :
    exp ((1+a)/4*(reach M)^2) ≤ (base M)^4 := by
  have hc := cutoff_ge M
  have hp : 0 ≤ M := by linarith
  have h₁ : (reach M)^2 ≤ 4*(cutoff M)^2 := by unfold reach; nlinarith
  unfold base
  rw [← exp_nat_mul, exp_le_exp]
  norm_num
  linarith [mul_le_mul_of_nonneg_right (by linarith : (1+a)/4 ≤ M) (sq_nonneg (reach M)),
    mul_le_mul_of_nonneg_left h₁ hp]

lemma ramp_control {E : ℝ} (he : 6 ≤ E) : Control E ramp := by
  constructor
  · intro x
    rw [abs_of_nonneg (ramp_range x).1]
    exact (ramp_range x).2.trans (by linarith)
  · exact fun x y => (cubic_lip x y).trans
      (mul_le_mul_of_nonneg_right he (abs_nonneg _))

lemma base_two (h : 10000 ≤ M) : 2 ≤ base M := by linarith [base_ge h]

lemma positive_control (h : 10000 ≤ M) : Control ((base M)^5) (positive M) := by
  have he := base_ge h
  have hc := ramp_control (show 6 ≤ base M by linarith)
  have hh : base M ≤ (base M)^2 := by nlinarith
  have hw : 0 < slitWidth M := exp_pos _
  apply Control.times (i := 2) (j := 2) (f := fun x => ramp (x/slitWidth M))
    (g := fun x => ramp (reach M-x)) (base_two h)
  · refine ⟨fun _ => (hc.sup _).trans hh, fun x y => ?_⟩
    apply le_trans (hc.lip _ _)
    rw [← sub_div,abs_div,abs_of_pos hw,
      show base M*(|x-y| / slitWidth M) = base M*(1/slitWidth M)*|x-y| by ring, sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (base_width h) (by linarith)) (abs_nonneg _)
  · refine ⟨fun _ => (hc.sup _).trans hh, fun x y => ?_⟩
    apply le_trans (hc.lip _ _)
    rw [sub_sub_sub_cancel_left, abs_sub_comm y x]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

lemma both_control (h : 10000 ≤ M) : Control ((base M)^6) (both M) := by
  have hc := positive_control h
  apply (hc.add hc.reflect).inc
  rw [pow_succ, ← two_mul, mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (base_two h) (pow_nonneg (show 0 ≤ base M by linarith [base_two h]) 5)

lemma envelope_control {χ : ℝ → ℝ} (h : 10000 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ M)
    (hc : Control ((base M)^6) χ) (hout : ∀ x, reach M ≤ |x| → χ x = 0) :
    Control ((base M)^16) (envelope a χ) := by
  have he := base_ge h
  have ht := base_two h
  have hp : 0 ≤ reach M := by unfold reach; linarith [cutoff_ge M]
  have hg := growth_control ht hp (base_reach h) (by linarith : 0 ≤ (1+a)/4)
    (by linarith) (base_growth h ha')
  have hf : Control ((base M)^1) (fun _ => sqrt (sqrt (2*π))) := by
    rw [pow_one]
    constructor
    · intro x
      rw [abs_of_nonneg (sqrt_nonneg _), sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      have : sqrt (2*π) ≤ 4 := (sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_four]⟩)
      nlinarith
    · intro x y
      rw [sub_self, abs_zero]
      exact mul_nonneg (by linarith) (abs_nonneg _)
  have hh := Control.times ht hc (Control.times ht hf hg)
  have hid : envelope a χ =
      fun x => χ x * (sqrt (sqrt (2*π)) * growth (reach M) ((1+a)/4) x) := by
    funext x
    unfold envelope growth
    by_cases hx : |x| ≤ reach M
    · rw [clamp, max_eq_right (abs_le.mp hx).1, min_eq_right (abs_le.mp hx).2,
        show (1+a)/4*x^2 = (1+a)*x^2/4 by ring]
      ring
    · simp [hout _ (le_of_not_ge hx)]
  rw [hid]
  exact hh

lemma support_pos (M x : ℝ) (hx : reach M ≤ |x|) : positive M x = 0 := by
  rcases le_total x 0 with h | h
  · exact pos_left M h
  · rw [abs_of_nonneg h] at hx
    exact pos_right M hx

lemma support_neg (M x : ℝ) (hx : reach M ≤ |x|) : negative M x = 0 :=
  support_pos M _ (by rw [abs_neg]; exact hx)

lemma support_both (M x : ℝ) (hx : reach M ≤ |x|) : both M x = 0 := by
  rw [both_abs, pos_right M hx]

lemma support_word {χ : ℝ → ℝ} (a : ℝ) (hout : ∀ x, reach M ≤ |x| → χ x = 0)
    (x : ℝ) (hx : reach M ≤ |x|) : envelope a χ x = 0 := by simp [envelope,hout x hx]

lemma regular_small {B : ℝ → ℝ} (h : 10000 ≤ M)
    (hc : Control ((base M)^33) B) (hout : ∀ x, reach M ≤ |x| → B x = 0) :
    Regular (size M) (fun x => (B x : ℂ)) := by
  have he := base_two h
  have hp : 1 ≤ base M := by linarith
  have hr : 1 ≤ reach M := by unfold reach; linarith [cutoff_ge M]
  apply hc.compact hr _ hout
  apply le_trans _ (base_power h)
  calc
    _ ≤ base M * base M * (base M)^33 :=
      mul_le_mul_of_nonneg_right (mul_le_mul he (base_reach h) (by linarith) (by linarith))
        (pow_nonneg (show 0 ≤ base M by linarith) 33)
    _ = (base M)^35 := by ring
    _ ≤ _ := pow_le_pow_right₀ hp (by decide)

theorem regular_plus (h : 10000 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ M) :
    Regular (size M) (fun x => (plus M a x : ℂ)) := by
  have hp : 1 ≤ base M := by linarith [base_two h]
  have hc := (positive_control h).inc (pow_le_pow_right₀ hp (by decide : 5 ≤ 6))
  exact regular_small h
    ((envelope_control h ha ha' hc (support_pos M)).inc (pow_le_pow_right₀ hp (by decide)))
    (support_word a (support_pos M))

theorem regular_minus (h : 10000 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ M) :
    Regular (size M) (fun x => (minus M a x : ℂ)) := by
  have hp : 1 ≤ base M := by linarith [base_two h]
  have hc := (positive_control h).reflect.inc (pow_le_pow_right₀ hp (by decide : 5 ≤ 6))
  exact regular_small h
    ((envelope_control h ha ha' hc (support_neg M)).inc (pow_le_pow_right₀ hp (by decide)))
    (support_word a (support_neg M))

theorem regular_joint (h : 10000 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ M) :
    Regular (size M) (fun x => (Words.joint M a x : ℂ)) := by
  have hp : 1 ≤ base M := by linarith [base_two h]
  have hc := envelope_control h ha ha' (both_control h) (support_both M)
  exact regular_small h (hc.inc (pow_le_pow_right₀ hp (by decide))) (support_word a (support_both M))

theorem regular_mass (h : 10000 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ M) :
    Regular (size M) (fun x => ((Words.joint M a x ^ 2 : ℝ) : ℂ)) := by
  have hc := envelope_control h ha ha' (both_control h) (support_both M)
  simp only [sq]
  apply regular_small h (Control.times (base_two h) hc hc)
  intro x hx
  rw [support_word a (support_both M) x hx, zero_mul]

end Variance.Regularity
end
