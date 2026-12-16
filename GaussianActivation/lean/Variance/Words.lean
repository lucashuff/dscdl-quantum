module

public import Variance.Comparison

@[expose] public section

noncomputable section
namespace Variance.Words

open Real Set MeasureTheory Scales Budget Comparison Cutoff
variable {M a : ℝ}

def ramp (x : ℝ) :=
  let t := min 1 (max 0 x)
  3*t^2 - 2*t^3

def positive (M x : ℝ) := ramp (x/slitWidth M) * ramp (reach M-x)
def negative (M x : ℝ) := positive M (-x)
def both (M x : ℝ) := positive M x + negative M x

def plus (M a : ℝ) := envelope a (positive M)
def minus (M a : ℝ) := envelope a (negative M)
def joint (M a : ℝ) := envelope a (both M)

lemma ramp_cont : Continuous ramp := by
  unfold ramp
  fun_prop

lemma ramp_low {x : ℝ} (h : x ≤ 0) : ramp x = 0 := by
  simp [ramp, max_eq_left h]

lemma ramp_high {x : ℝ} (h : 1 ≤ x) : ramp x = 1 := by
  rw [ramp, max_eq_right (by linarith : 0 ≤ x), min_eq_left h]
  norm_num

lemma ramp_range (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ 1 := by
  let t := min 1 (max 0 x)
  have ht : 0 ≤ t := le_min zero_le_one (le_max_left _ _)
  have ht' : t ≤ 1 := min_le_left _ _
  change 0 ≤ 3*t^2-2*t^3 ∧ 3*t^2-2*t^3 ≤ 1
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg t)]
  · nlinarith [mul_nonneg (sq_nonneg (1-t)) (by linarith : 0 ≤ 1+2*t)]

lemma pos_cont (M : ℝ) : Continuous (positive M) :=
  (ramp_cont.comp (continuous_id'.div_const _)).mul (ramp_cont.comp (continuous_const.sub continuous_id'))

lemma pos_range (M x : ℝ) : 0 ≤ positive M x ∧ positive M x ≤ 1 := by
  have hx := ramp_range (x/slitWidth M)
  have hy := ramp_range (reach M-x)
  exact ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

lemma pos_left (M : ℝ) {x : ℝ} (hx : x ≤ 0) : positive M x = 0 := by
  have hw : 0 < slitWidth M := exp_pos _
  rw [positive, ramp_low (div_nonpos_of_nonpos_of_nonneg hx hw.le), zero_mul]

lemma pos_right (M : ℝ) {x : ℝ} (hx : reach M ≤ x) : positive M x = 0 := by
  rw [positive, ramp_low (sub_nonpos.mpr hx), mul_zero]

lemma pos_plateau {x : ℝ} (hx : slitWidth M ≤ x) (hx' : x ≤ cutoff M) : positive M x = 1 := by
  have hw : 0 < slitWidth M := exp_pos _
  rw [positive, ramp_high ((one_le_div hw).mpr hx),
    ramp_high (show 1 ≤ reach M-x by unfold reach; linarith), one_mul]

lemma disjoint (M x : ℝ) : positive M x * negative M x = 0 := by
  rcases le_total x 0 with h | h
  · rw [pos_left M h, zero_mul]
  · rw [negative, pos_left M (neg_nonpos.mpr h), mul_zero]

lemma both_abs (M x : ℝ) : both M x = positive M |x| := by
  unfold both negative
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, pos_left M h, zero_add]
  · rw [abs_of_nonneg h, pos_left M (neg_nonpos.mpr h), add_zero]

lemma profile (M : ℝ) : Profile (slitWidth M) (cutoff M) (both M) where
  cont := (pos_cont M).add ((pos_cont M).comp continuous_neg)
  range x := by rw [both_abs]; exact pos_range _ _
  plateau x h h' := by rw [both_abs]; exact pos_plateau h h'

lemma letter (M a : ℝ) : Sign.Letter a (reach M) (weight a (positive M)) where
  cont := by
    unfold weight
    exact ((pos_cont M).pow 2).mul (by fun_prop)
  bounds q := by
    have hp := pos_range M q
    exact ⟨by unfold weight; positivity,
      mul_le_of_le_one_left (exp_pos _).le (by nlinarith [hp.1,hp.2])⟩
  support q h := by
    constructor
    · by_contra! hq
      simp [weight, pos_left M hq.le] at h
    · by_contra! hq
      simp [weight, pos_right M hq.le] at h

lemma weight_lower (h : 10000 ≤ M) (ha : 0 ≤ a) :
    2 ≤ ∫ q, weight a (positive M) q := by
  apply Sign.lower (letter M a)
  intro q hq
  have hs : slitWidth M ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  rw [weight, pos_plateau (hs.trans hq.1) (hq.2.trans (by linarith [cutoff_ge_M h])),
    one_pow, one_mul]
  exact Real.one_le_exp (by positivity)

lemma plus_minus (M a q : ℝ) : plus M a q + minus M a q = joint M a q := by
  simp only [plus, minus, joint, envelope, both]
  ring

lemma reflected (M a q : ℝ) : minus M a q = plus M a (-q) := by
  simp only [minus, plus, negative, envelope, neg_sq]

lemma zero_product (M a q : ℝ) : plus M a q * minus M a q = 0 := by
  have he : positive M q = 0 ∨ negative M q = 0 := mul_eq_zero.mp (disjoint M q)
  rcases he with he | he <;> simp [plus, minus, envelope, he]

lemma reflected_weight (M a q : ℝ) : weight a (negative M) q = weight a (positive M) (-q) := by
  simp only [weight, negative, neg_sq]

lemma mass (M a : ℝ) : (∫ q, Variance.Normal.density 1 q * (joint M a q)^2) =
    2 * (∫ q, weight a (positive M) q) := by
  have he (q) : Variance.Normal.density 1 q * (joint M a q)^2 =
      weight a (positive M) q + weight a (positive M) (-q) := by
    rw [← reflected_weight, ← envelope_mass, ← envelope_mass, ← plus_minus]
    change _ = _ * (plus M a q)^2 + _ * (minus M a q)^2
    linear_combination 2 * Variance.Normal.density 1 q * zero_product M a q
  simp only [he]
  rw [integral_add (letter M a).int (letter M a).int.comp_neg, integral_neg_eq_self, two_mul]

theorem bounds (h : 10000 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ M) {W : ℝ}
    (hw : |W - ∫ q, Variance.Normal.density 1 q * (joint M a q)^2| ≤ error M) :
    2 ≤ W ∧ W ≤ size M := by
  rw [mass, abs_le] at hw
  have hR : 0 ≤ reach M := by unfold reach; linarith [cutoff_ge M]
  constructor
  · linarith [error_small h, weight_lower h ha]
  · linarith [Sign.upper (letter M a) ha hR, total_upper h ha']

lemma plus_score (M a y z j x : ℝ) :
    kernel (plus M a) y z (difference j x x) (center x x) =
      Sign.score (weight a (positive M)) y x := by
  rw [difference, sub_self, zero_div, show center x x = x by unfold Comparison.center; ring,
    plus, Comparison.diagonal]

lemma minus_score (M a y z j x : ℝ) :
    kernel (minus M a) y z (difference j (-x) (-x)) (center (-x) (-x)) =
      Sign.score (weight a (positive M)) y x := by
  rw [difference, sub_self, zero_div, show center (-x) (-x) = -x by unfold Comparison.center; ring,
    minus, Comparison.diagonal, show weight a (negative M) = fun t => weight a (positive M) (-t)
      by funext t; exact reflected_weight _ _ _, Sign.score_reflect]

def conforms {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M y z j : ℝ) (B : ℝ → ℝ) (Z : ℝ → E) : Prop :=
  ∀ x : ℝ, |x| ≤ 4*reach M → ∀ u : ℝ, |u| ≤ 4*reach M →
    ‖inner ℂ (Z x) (Z u) - (kernel B y z (difference j x u) (center x u) : ℂ)‖ ≤ error M

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {X Y : ℝ → E} {y z j r d v : ℝ}

lemma diag_estimate {G : ℝ → ℝ} (hc : conforms M y z j G X)
    (x : ℝ) (hx : |x| ≤ 4*reach M) :
    kernel G y z (difference j x x) (center x x) ≤ ‖X x‖^2 + error M := by
  have hh := hc x hx x hx
  rw [show inner ℂ (X x) (X x) = ((‖X x‖^2 : ℝ) : ℂ) by
        rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K _,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at hh
  linarith

theorem correct (h : 10000 ≤ M) (hy : 0 < y) (hy' : y ≤ 1) (hr : 0 < r)
    (ht : y/r ≤ M) (he : r = 1-a*y)
    {W : ℝ} (hw : |W - ∫ q, Variance.Normal.density 1 q * (joint M a q)^2| ≤ error M)
    (hx : Continuous X) (hyc : Continuous Y)
    (hX : conforms M y z j (plus M a) X) (hY : conforms M y z j (minus M a) Y) :
    W - (∫ x : ℝ in 0..4*reach M, ‖X x‖^2) -
        (∫ x : ℝ in 0..4*reach M, ‖Y (-x)‖^2) ≤ 4*M := by
  rw [mass, abs_le] at hw
  apply Sign.transfer (by linarith) (letter M a) hy hy' hr ht he
    (by unfold reach; linarith [cutoff_ge M]) (restricted_error h) (by linarith)
    (hx.norm.pow 2) ((hyc.comp continuous_neg).norm.pow 2)
  · intro x hx
    rw [← plus_score M a y z j x]
    exact diag_estimate hX x (by rw [abs_of_nonneg hx.1]; exact hx.2)
  · intro x hx
    rw [← minus_score M a y z j x]
    exact diag_estimate hY (-x) (by rw [abs_neg, abs_of_nonneg hx.1]; exact hx.2)

lemma restrict_radius (_h : 10000 ≤ M) : radius M ≤ 4*reach M := by
  have hh : radius M ≤ cutoff M := exp_le_exp.mpr
    (by nlinarith [sq_nonneg M] : 2054*M^2 ≤ 2060*M^2)
  unfold reach
  linarith [cutoff_ge M]

theorem ideal (h : 10000 ≤ M) (hr : 1/M ≤ r) (hj : 1/M ≤ j)
    (hy : 0 < y) (ht : 1/M ≤ y/r) (ht' : y/r ≤ M)
    (he : r = 1-a*y)
    (hd : d = (a-z)/(2*j^2)) (hv : v = (a/r-(a-z)/j^2)/4) (hd' : d ≤ M) (hv' : v ≤ M)
    (hp : 0 < v) (hc : conforms M y z j (joint M a) X) :
    ∀ x ∈ Icc (-(radius M)) (radius M), ∀ u ∈ Icc (-(radius M)) (radius M),
      ‖inner ℂ (X x) (X u) - Detection.ideal (1/sqrt (sqrt r)) (d/v) (sqrt v) x u‖ ≤
        exp (-(cutoff M)^2/(32*M)) := by
  intro x hx u hu
  have hx' := abs_le.mpr hx
  have hu' := abs_le.mpr hu
  exact approximate_ideal h hr hj hy ht ht' he hd hv hd' hv' hp (profile M) hx' hu'
    (hc x (hx'.trans (restrict_radius h)) u (hu'.trans (restrict_radius h)))

end Variance.Words
end
