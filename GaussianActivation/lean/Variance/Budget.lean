module

public import Variance.Scales
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section
namespace Variance.Budget

open Scales Real
variable {M r A y j x u D v : ℝ}

def slack (M : ℝ) := (cutoff M)^2/(64*M)
def error (M : ℝ) := 1/(size M)^10
def slitWidth (M : ℝ) := exp (-(cutoff M)^2)
def reach (M : ℝ) := cutoff M+1

lemma size_lower (_h : 10000 ≤ M) : 100*M^2*(cutoff M)^2 ≤ size M :=
  le_trans (by linarith) (add_one_le_exp _)

lemma cutoff_ge_M (h : 10000 ≤ M) : M ≤ cutoff M := by
  unfold cutoff
  nlinarith [add_one_le_exp (2060*M^2)]

lemma size_ge_cutoff (h : 10000 ≤ M) : 100*cutoff M ≤ size M := by
  apply le_trans _ (size_lower h)
  have hc := cutoff_ge M
  have hp : 1 ≤ M^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (cutoff M))]

lemma size_large (h : 10000 ≤ M) : 10000 ≤ size M := by
  linarith [size_ge_cutoff h, cutoff_ge_M h]

lemma error_pos (M : ℝ) : 0 < error M := by
  unfold error size
  positivity

lemma error_small (h : 10000 ≤ M) : error M ≤ 1/2 := by
  have hs := size_large h
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by linarith : 2 ≤ size M)
    (le_self_pow₀ (by linarith) (by decide)))

lemma restricted_error (h : 10000 ≤ M) : (8*reach M+1)*error M ≤ 1/2 := by
  have hs := size_large h
  have hc := cutoff_ge M
  unfold reach error
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [size_ge_cutoff h, le_self_pow₀ (by linarith : 1 ≤ size M) (by decide : 10 ≠ 0)]

lemma total_upper (h : 10000 ≤ M) {a : ℝ} (ha : a ≤ M) :
    2*(reach M * exp (a*(reach M)^2/2)) + error M ≤ size M := by
  let b := 50*M^2*(cutoff M)^2
  have hc := cutoff_ge M
  have hm : 0 < M := by linarith
  have he : (exp b)^2 = size M := by unfold b size; rw [sq, ← exp_add]; congr 1; ring
  have hx : a*(reach M)^2/2 ≤ b := by
    have h₁ := pow_le_pow_left₀ (by linarith : 0 ≤ cutoff M+1)
      (by linarith : cutoff M+1 ≤ 2*cutoff M) 2
    unfold reach b
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hm.le,
      mul_le_mul_of_nonneg_right ha (sq_nonneg (cutoff M+1)),
      mul_le_mul_of_nonneg_right (by nlinarith : 2*M ≤ 50*M^2) (sq_nonneg (cutoff M))]
  have hb : 2 * reach M + 1 ≤ exp b := by
    apply le_trans _ (add_one_le_exp b)
    unfold reach b
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ M^2) (sq_nonneg (cutoff M))]
  have hp : 0 ≤ reach M := by unfold reach; linarith
  nlinarith only [he, mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) hp,
    error_small h, mul_le_mul_of_nonneg_right hb (exp_pos b).le, hb, hp]

lemma slack_large (h : 10000 ≤ M) : 10*M + 10*M*(radius M)^2 ≤ slack M := by
  have hp : 0 < M := by linarith
  have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ (radius_ge M) (n := 2)) hp.le
  unfold slack
  linarith [room h, mul_le_mul_of_nonneg_right
    (by nlinarith : 20*M ≤ 100*M^2) (sq_nonneg (radius M))]

lemma slack_positive (h : 10000 ≤ M) : 100 ≤ slack M := by
  linarith [slack_large h, mul_nonneg (by linarith : 0 ≤ M) (sq_nonneg (radius M))]

lemma error_slack (h : 10000 ≤ M) : error M ≤ exp (-6*slack M) := by
  have hp : 0 < M := by linarith
  have hc := sq_nonneg (cutoff M)
  unfold error size slack
  rw [one_div, ← exp_nat_mul, ← exp_neg, exp_le_exp]
  norm_num
  have hh : 6/(64*M) ≤ 1000*M^2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg M), show 1 ≤ M^2 by nlinarith]
  convert mul_le_mul_of_nonneg_right hh hc using 1 <;> ring

lemma slit_small (h : 10000 ≤ M) : slitWidth M ≤ exp (-8*slack M) := by
  have hp : 0 < M := by linarith
  unfold slitWidth slack
  rw [exp_le_exp, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (cutoff M))]

lemma max_density (h : 10000 ≤ M) (hy : 1/M ≤ y) :
    (sqrt (2*π*y))⁻¹ ≤ sqrt M := by
  have hp : 0 < M := by linarith
  have hyp : 0 < y := lt_of_lt_of_le (by positivity) hy
  have he : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  rw [← Real.sqrt_inv, Real.sqrt_le_sqrt_iff (by positivity)]
  rw [← one_div, div_le_iff₀ (by positivity)]
  have hy' := (div_le_iff₀ hp).mp hy
  nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ y*M by positivity)]

lemma inv_sqrt (h : 10000 ≤ M) (hr : 1/M ≤ r) : (sqrt r)⁻¹ ≤ sqrt M := by
  have hp : 0 < M := by linarith
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  rw [← Real.sqrt_inv, Real.sqrt_le_sqrt_iff hp.le, ← one_div, div_le_iff₀ hrp]
  linarith [(div_le_iff₀ hp).mp hr]

lemma max_error (h : 10000 ≤ M) (hy : 1/M ≤ y) (hy' : y ≤ M) :
    4*slitWidth M*(sqrt (2*π*y))⁻¹ +
    exp (-(1/(2*y))*(cutoff M/2)^2) ≤ exp (-7*slack M) := by
  have hp : 0 < M := by linarith
  have hyp : 0 < y := lt_of_lt_of_le (by positivity) hy
  have ht : -(1/(2*y))*(cutoff M/2)^2 ≤ -8*slack M := by
    unfold slack
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hy' (sq_nonneg (cutoff M))]
  have ha : 4*sqrt M + 1 ≤ exp (slack M) := by
    have hs : sqrt M ≤ M := sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩
    linarith [add_one_le_exp (slack M), slack_large h, mul_nonneg hp.le (sq_nonneg (radius M))]
  calc
    _ ≤ 4*exp (-8*slack M)*sqrt M + exp (-8*slack M) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (slit_small h) (by norm_num)) (max_density h hy)
        (by positivity) (by positivity)) (exp_le_exp.mpr ht)
    _ = (4*sqrt M+1) * exp (-8*slack M) := by ring
    _ ≤ exp (slack M)*exp (-8*slack M) := mul_le_mul_of_nonneg_right ha (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

lemma tolerance_finish (h : 10000 ≤ M) :
    error M + exp (slack M)*exp (-7*slack M) ≤ exp (-(cutoff M)^2/(32*M)) := by
  rw [← exp_add, show slack M + -7*slack M = -6*slack M by ring]
  have hc : 2 ≤ exp (4*slack M) := by linarith [slack_positive h, add_one_le_exp (4*slack M)]
  have he : -(cutoff M)^2/(32*M) = 4*slack M + -6*slack M := by unfold slack; ring
  rw [he, exp_add]
  linarith [error_slack h, mul_le_mul_of_nonneg_right hc (exp_pos (-6*slack M)).le]

lemma geometry (h : 10000 ≤ M) (hr : 1/M ≤ r) (hj : 1/M ≤ j)
    (hx : |x| ≤ radius M) (hu : |u| ≤ radius M) :
    |((x+u)/2)/r| + |(u-x)/(2*j)| + cutoff M/2 ≤ cutoff M := by
  have hp : 0 < M := by linarith
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hjp : 0 < j := lt_of_lt_of_le (by positivity) hj
  have ha : 0 < radius M := exp_pos _
  have h₁ : |((x+u)/2)/r| ≤ M*radius M := by
    rw [abs_div, abs_of_pos hrp, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), div_le_iff₀ hrp]
    linarith [abs_add_le x u, mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hr) ha.le]
  have h₂ : |(u-x)/(2*j)| ≤ M*radius M := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*j), div_le_iff₀ (by positivity)]
    linarith [abs_sub u x, mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hj) ha.le]
  have h₃ : 4*M ≤ 100*M^3 := by
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg M)]
  linarith [cutoff_length h, mul_le_mul_of_nonneg_right h₃ ha.le,
    show 0 ≤ M^3 by positivity]

lemma exponent_bound (h : 10000 ≤ M) (hd : D ≤ M) (hv : v ≤ M)
    (hx : |x| ≤ radius M) (hu : |u| ≤ radius M) :
    sqrt M * exp (D*(x^2+u^2)/2 + v*(x+u)^2/2) ≤ exp (slack M) := by
  have hp : 0 < M := by linarith
  have h₁ : x^2 ≤ (radius M)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ : u^2 ≤ (radius M)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have he : D*(x^2+u^2)/2 + v*(x+u)^2/2 ≤ 3*M*(radius M)^2 := by
    have h₃ : (x+u)^2 ≤ 4*(radius M)^2 := by nlinarith [sq_nonneg (x-u)]
    linarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ x^2+u^2 by positivity),
      mul_le_mul_of_nonneg_right hv (sq_nonneg (x+u)),
      mul_le_mul_of_nonneg_left h₁ hp.le, mul_le_mul_of_nonneg_left h₂ hp.le,
      mul_le_mul_of_nonneg_left h₃ hp.le]
  have hs : sqrt M ≤ exp M :=
    (sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩ : sqrt M ≤ M).trans (by linarith [add_one_le_exp M])
  apply le_trans (mul_le_mul hs (exp_le_exp.mpr he) (exp_pos _).le (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  linarith [slack_large h, mul_nonneg hp.le (sq_nonneg (radius M))]

end Variance.Budget
end
