module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Set Complex Metric
open scoped Real Interval

namespace Variance.Scalar

variable {D B a : ℝ} {z w : ℂ} {H F : ℂ → ℂ}

/-- On the upper half plane the logarithm below stays in its analytic branch. -/
private def barrier (a B : ℝ) (w : ℂ) : ℂ :=
  ((-8 / B : ℝ) : ℂ) * (w * w) + 16 * I * w +
    (a : ℂ) * (w * ((1/2 : ℝ) : ℂ) + ((1/8 : ℝ) : ℂ) * (I * w) *
    (Complex.log (1 - I * w) - (Real.log B : ℂ)))

private lemma barrier_re (a B : ℝ) (w : ℂ) :
    (barrier a B w).re = -8 * (w.re^2 - w.im^2) / B - 16 * w.im +
      a * (w.re * (1/2 - (1 - I * w).arg / 8) +
        w.im * (Real.log B - Real.log ‖1 - I * w‖) / 8) := by
  simp only [barrier, add_re, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im,
    I_re, I_im, log_re, log_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma rephase (w : ℂ) :
    0 ≤ 1/2 - w.arg/8 ∧ 1/2 - w.arg/8 ≤ 1 := by
  obtain ⟨h,h'⟩ := abs_le.mp (abs_arg_le_pi w)
  constructor <;> linarith [Real.pi_lt_four]

private lemma norm_id (w : ℂ) : w.re^2 + w.im^2 = ‖w‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma arc_barrier (ha : 0 < a) (ha' : a ≤ 1) (hB : 0 < B)
    (hy : 0 ≤ w.im) (hw : ‖w‖ = B) : (barrier a B w).re ≤ -7 * B := by
  have hid := norm_id w
  rw [hw] at hid
  have hN : B ≤ ‖1 - I * w‖ := by
    have h := norm_id (1 - I * w)
    simp only [sub_re, sub_im, one_re, one_im, I_mul_re, I_mul_im] at h
    nlinarith [norm_nonneg (1 - I * w)]
  have hx := (abs_le.mp (abs_re_le_norm w)).2.trans hw.le
  have hy' := (abs_le.mp (abs_im_le_norm w)).2.trans hw.le
  obtain ⟨h0,h1⟩ := rephase (1 - I * w)
  have hJ : w.re * (1/2 - (1-I*w).arg / 8) +
      w.im * (Real.log B - Real.log ‖1-I*w‖)/8 ≤ B := by
    have h₁ := mul_le_mul_of_nonneg_right hx h0
    have h₂ := mul_le_mul_of_nonneg_left h1 hB.le
    have h₃ := mul_le_mul_of_nonneg_left (Real.log_le_log hB hN) hy
    linarith
  have hc : -8 * (w.re^2 - w.im^2) / B ≤ -8 * B + 16 * w.im := by
    rw [div_le_iff₀ hB]
    nlinarith [mul_le_mul_of_nonneg_left hy' hy]
  rw [barrier_re]
  linarith [mul_le_mul_of_nonneg_left hJ ha.le, mul_le_mul_of_nonneg_right ha' hB.le]

private lemma barrier_lower (ha : 0 < a) (ha' : a ≤ 1) (hD : 4 ≤ D)
    (hB : 2*D ≤ B) (hlog : 4096 ≤ a * (Real.log B - Real.log (1+2*D)))
    (hy : D/2 ≤ w.im) (hw : ‖w‖ ≤ 2*D) : 190*D ≤ (barrier a B w).re := by
  have hp : 0 < B := by linarith
  have hD' : 0 ≤ 2*D := by linarith
  obtain ⟨hx,hx'⟩ := abs_le.mp ((abs_re_le_norm w).trans hw)
  have hy' := (abs_le.mp (abs_im_le_norm w)).2.trans hw
  have hn : ‖1-I*w‖ ≤ 1 + 2*D := by
    refine (norm_sub_le _ _).trans ?_
    simpa [norm_mul] using add_le_add_right hw 1
  have hnp : 0 < ‖1-I*w‖ := by
    have h := (abs_le.mp (abs_re_le_norm (1-I*w))).2
    simp only [sub_re, one_re, I_mul_re] at h
    linarith
  have hlog' := mul_le_mul_of_nonneg_left (Real.log_le_log hnp hn) ha.le
  have hlog'' : 4096 ≤ a * (Real.log B - Real.log ‖1-I*w‖) := by linarith
  have hmul := mul_le_mul hy hlog'' (by norm_num) (by linarith)
  obtain ⟨h0,h1⟩ := rephase (1-I*w)
  have hj : -(2*D) ≤ w.re * (1/2 - (1-I*w).arg/8) := by
    linarith [mul_le_mul_of_nonneg_right hx h0, mul_le_mul_of_nonneg_left h1 hD']
  have hc : -16*D ≤ -8 * (w.re^2 - w.im^2) / B := by
    rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg w.im, mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_right hB hD']
  rw [barrier_re]
  linarith [mul_le_mul_of_nonneg_left hj ha.le, mul_le_mul_of_nonneg_right ha' hD']

private def quad (B : ℝ) : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ ‖z‖^2 < B}

private lemma closed_quad (hz : z ∈ closure (quad B)) :
    0 ≤ z.re ∧ 0 ≤ z.im ∧ ‖z‖^2 ≤ B := by
  refine closure_minimal (s := quad B)
    (t := {p : ℂ | 0 ≤ p.re ∧ 0 ≤ p.im ∧ ‖p‖^2 ≤ B}) ?_ ?_ hz
  · exact fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  · exact (isClosed_le continuous_const continuous_re).inter
      ((isClosed_le continuous_const continuous_im).inter
        (isClosed_le (continuous_id.norm.pow 2) continuous_const))

private lemma quad_open (B : ℝ) : IsOpen (quad B) :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt (continuous_id.norm.pow 2) continuous_const))

private lemma diff_barrier (a B : ℝ) (hz : z ∈ closure (quad B)) :
    DifferentiableAt ℂ (fun u => barrier a B (u^2)) z := by
  obtain ⟨hr,hi,_⟩ := closed_quad hz
  have hs : 1-I*(z^2) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simp only [sub_re, one_re, I_mul_re, pow_two, mul_im]
    nlinarith [mul_nonneg hr hi]
  have hd : DifferentiableAt ℂ (fun u => Complex.log (1-I*(u^2))) z :=
    DifferentiableAt.clog (f := fun u => 1-I*(u^2)) (by fun_prop) hs
  unfold barrier
  fun_prop

private lemma exp_major {u v : ℂ} {s t : ℝ} (hu : ‖u‖ ≤ Real.exp s) (ht : s + v.re ≤ t) :
    ‖u * Complex.exp v‖ ≤ Real.exp t := by
  rw [norm_mul, norm_exp]
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr ht

private lemma boundary (ha : 0 < a) (ha' : a ≤ 1) (hD : 4 ≤ D) (hB : 2*D ≤ B)
    (hg : ∀ u, ‖H u‖ ≤ Real.exp (4*u.re^2 + 1))
    (ht : ∀ t : ℝ, 0 ≤ t → t^2 ≤ B → ‖H t‖ ≤ Real.exp (D - a * t^2))
    (hz : z ∈ frontier (quad B)) : ‖H z * Complex.exp (barrier a B (z^2))‖ ≤ Real.exp D := by
  rw [IsOpen.frontier_eq (quad_open B)] at hz
  obtain ⟨hr,hi,hn⟩ := closed_quad hz.1
  have hp : 0 < B := by linarith
  by_cases h₁ : z.re = 0
  · apply exp_major (hg z)
    have h := (rephase (1-I*z^2)).1
    have hre : (z^2).re = -(z.im^2) := by simp [pow_two, h₁]
    have him : (z^2).im = 0 := by simp [pow_two, h₁]
    have hc : -8 * ((-(z.im^2))^2 - 0^2) / B ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (-(z.im^2))]) hp.le
    rw [barrier_re, hre, him, h₁]
    linarith [mul_nonneg ha.le (mul_nonneg (sq_nonneg z.im) h)]
  by_cases h₂ : z.im = 0
  · have hrn : z.re^2 ≤ B := by nlinarith [norm_id z]
    have h := ht z.re hr hrn
    rw [show (z.re : ℂ) = z by apply Complex.ext <;> simp [h₂] ] at h
    apply exp_major h
    have hre : (z^2).re = z.re^2 := by simp [pow_two, h₂]
    have him : (z^2).im = 0 := by simp [pow_two, h₂]
    have hc : -8 * ((z.re^2)^2 - 0^2) / B ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (z.re^2)]) hp.le
    have hph := (rephase (1-I*z^2)).2
    rw [barrier_re, hre, him]
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hph (sq_nonneg z.re)) ha.le]
  have he : ‖z‖^2 = B := hn.eq_or_lt.resolve_right fun h =>
    hz.2 ⟨lt_of_le_of_ne hr (Ne.symm h₁), lt_of_le_of_ne hi (Ne.symm h₂), h⟩
  have him : 0 ≤ (z^2).im := by
    simp only [pow_two, mul_im]
    positivity
  have hbar := arc_barrier ha ha' hp him (by rw [norm_pow, he])
  apply exp_major (hg z)
  nlinarith [norm_id z, sq_nonneg z.im]

/-- The barrier exploits a strongly weighted upper bound on one real radius. -/
theorem quadrant_decay (ha : 0 < a) (ha' : a ≤ 1) (hD : 4 ≤ D) (hB : 2*D < B)
    (hlog : 4096 ≤ a * (Real.log B - Real.log (1+2*D)))
    (hd : Differentiable ℂ H) (hg : ∀ u, ‖H u‖ ≤ Real.exp (4*u.re^2 + 1))
    (ht : ∀ t : ℝ, 0 ≤ t → t^2 ≤ B → ‖H t‖ ≤ Real.exp (D - a * t^2))
    (hr : 0 < z.re) (hi : 0 < z.im) (hy : D/2 ≤ (z^2).im) (hn : ‖z‖^2 ≤ 2*D) :
    ‖H z‖ ≤ Real.exp (-150*D) := by
  have hdiff : DifferentiableOn ℂ (fun u => H u * Complex.exp (barrier a B (u^2)))
      (closure (quad B)) := by
    intro u hu
    exact ((hd u).mul ((diff_barrier a B hu).cexp)).differentiableWithinAt
  have hb : Bornology.IsBounded (quad B) := by
    refine (isBounded_ball (x := (0 : ℂ)) (r := Real.sqrt B)).subset ?_
    intro u hu
    rw [mem_ball, dist_zero_right]
    exact (Real.lt_sqrt (norm_nonneg _)).mpr hu.2.2
  have hu : z ∈ quad B := ⟨hr,hi,hn.trans_lt hB⟩
  have hm := norm_le_of_forall_mem_frontier_norm_le hb hdiff.diffContOnCl
    (fun _ h => boundary ha ha' hD hB.le hg ht h) (subset_closure hu)
  rw [norm_mul, norm_exp] at hm
  have hp := barrier_lower ha ha' hD hB.le hlog hy (by rw [norm_pow]; exact hn)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (barrier a B (z^2)).re)
  rw [← Real.exp_add]
  exact hm.trans (Real.exp_le_exp.mpr (by linarith))

private def two (H : ℂ → ℂ) (z : ℂ) := H z * H (-z)
private def four (H : ℂ → ℂ) (z : ℂ) := two H z * two H (I*z)
private def eight (H : ℂ → ℂ) (z : ℂ) := four H z * four H ((1+I)*z)

private lemma product_exp {u v : ℂ} {b c r : ℝ} (hu : ‖u‖ ≤ Real.exp b)
    (hv : ‖v‖ ≤ Real.exp c) (he : b+c = r) : ‖u*v‖ ≤ Real.exp r := by
  rw [norm_mul, ← he, Real.exp_add]
  exact mul_le_mul hu hv (norm_nonneg _) (Real.exp_pos _).le

private lemma square_sum (z : ℂ) : ‖(1 + I) * z‖^2 = 2 * ‖z‖^2 := by
  rw [Complex.sq_norm, normSq_mul, Complex.sq_norm]
  norm_num [Complex.normSq_apply]

private lemma eight_bound (hD : 4 ≤ D) (hg : ∀ u, ‖H u‖ ≤ Real.exp (4*u.re^2 + 1))
    (hc : ∀ u : ℂ, 0 < u.re → 0 < u.im → D/2 ≤ (u^2).im → ‖u‖^2 ≤ 2*D →
      ‖H u‖ ≤ Real.exp (-150*D)) (hz : ‖z‖^2 = D) : ‖eight H z‖ ≤ Real.exp (-87 * D) := by
  have single : ∀ u, ‖u‖^2 ≤ 2*D → ‖H u‖ ≤ Real.exp (9 * D) := by
    intro u hu
    exact (hg u).trans (Real.exp_le_exp.mpr (by nlinarith [norm_id u, sq_nonneg u.im]))
  have pair : ∀ u, ‖u‖^2 ≤ 2*D → ‖two H u‖ ≤ Real.exp (18 * D) := by
    intro u hu
    exact product_exp (single u hu) (single (-u) (by simpa)) (by ring)
  have pair' : ∀ u : ℂ, D/2 ≤ (u^2).im → ‖u‖^2 ≤ 2*D →
      ‖two H u‖ ≤ Real.exp (-141 * D) := by
    intro u h hu
    have hpos : 0 < u.re * u.im := by
      simp only [pow_two, mul_im] at h
      nlinarith
    have hn : ‖-u‖^2 ≤ 2*D := by simpa
    rcases mul_pos_iff.mp hpos with ⟨hr,hi⟩ | ⟨hr,hi⟩
    · exact product_exp (hc u hr hi h hu) (single (-u) hn) (by ring)
    · exact product_exp (single u hu)
        (hc (-u) (by simpa) (by simpa) (by simpa [neg_sq]) hn) (by ring)
  have quartet : ∀ u, ‖u‖^2 ≤ 2*D → ‖four H u‖ ≤ Real.exp (36 * D) := by
    intro u hu
    exact product_exp (pair u hu) (pair (I*u) (by simpa [norm_mul])) (by ring)
  have quartet' : ∀ u : ℂ, D/2 ≤ |(u^2).im| → ‖u‖^2 ≤ 2*D →
      ‖four H u‖ ≤ Real.exp (-123 * D) := by
    intro u h hu
    have hi : ‖I*u‖^2 ≤ 2*D := by simpa [norm_mul]
    rcases le_abs.mp h with h | h
    · exact product_exp (pair' u h hu) (pair (I*u) hi) (by ring)
    · have h' : D/2 ≤ ((I*u)^2).im := by
        rw [mul_pow, I_sq, neg_one_mul, neg_im]
        linarith
      exact product_exp (pair u hu) (pair' (I*u) h' hi) (by ring)
  have hz' : ‖z‖^2 ≤ 2*D := by linarith
  have hw : ‖(1+I)*z‖^2 ≤ 2*D := by rw [square_sum, hz]
  by_cases h : D/2 ≤ |(z^2).im|
  · exact product_exp (quartet' z h hz') (quartet _ hw) (by ring)
  have h' : D/2 ≤ |(((1+I)*z)^2).im| := by
    rw [mul_pow, show (1+I)^2 = 2*I by rw [add_sq, I_sq]; ring]
    simp only [mul_im, mul_re, I_re, I_im, re_ofNat, im_ofNat, mul_zero, mul_one, sub_zero,
      zero_mul, zero_add, add_zero]
    by_contra! he
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (not_le.mp h)
    obtain ⟨h₃,h₄⟩ := abs_lt.mp he
    have hid := norm_id (z^2)
    rw [norm_pow, hz] at hid
    nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂),
      mul_pos (sub_pos.mpr h₃) (sub_pos.mpr h₄)]
  exact product_exp (quartet z hz') (quartet' _ h' hw) (by ring)

/-- Eight rotations allow the ordinary maximum principle to be used without
any logarithmic singularities at zeros of the entire function. -/
theorem impossible_decay (ha : 0 < a) (ha' : a ≤ 1) (hD : 4 ≤ D) (hB : 2*D < B)
    (hlog : 4096 ≤ a * (Real.log B - Real.log (1+2*D)))
    (hd : Differentiable ℂ H) (hg : ∀ u, ‖H u‖ ≤ Real.exp (4*u.re^2 + 1))
    (h0 : 1/1600 ≤ ‖H 0‖)
    (ht : ∀ t : ℝ, 0 ≤ t → t^2 ≤ B → ‖H t‖ ≤ Real.exp (D - a * t^2)) : False := by
  have hc := fun (u : ℂ) => quadrant_decay (z := u) ha ha' hD hB hlog hd hg ht
  have he : Differentiable ℂ (eight H) := by
    unfold eight four two
    fun_prop
  have hu : (0 : ℂ) ∈ ball 0 (Real.sqrt D) := mem_ball_self (Real.sqrt_pos_of_pos (by linarith))
  have hfront : ∀ u ∈ frontier (ball (0 : ℂ) (Real.sqrt D)), ‖eight H u‖ ≤ Real.exp (-87*D) := by
    intro u h
    have hs := frontier_ball_subset_sphere h
    rw [mem_sphere, dist_zero_right] at hs
    exact eight_bound hD hg hc (by rw [hs, Real.sq_sqrt (by linarith) ])
  have hm := norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    he.diffContOnCl hfront (subset_closure hu)
  have hzero : ‖eight H 0‖ = ‖H 0‖^8 := by
    simp only [eight, four, two, neg_zero, mul_zero, norm_mul]
    ring
  have hexp : Real.exp (-11) ≤ ‖H 0‖ := by
    refine le_trans ?_ h0
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ Real.exp 1 by
      linarith [Real.add_one_le_exp 1]) 11
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have he' := pow_le_pow_left₀ (Real.exp_pos _).le hexp 8
  rw [← hzero, ← Real.exp_nat_mul] at he'
  have hbad := Real.exp_le_exp.mp (he'.trans hm)
  norm_num at hbad
  linarith

/-- Complex square, with no conjugation, to preserve analyticity. -/
private def smooth (F : ℂ → ℂ) (z : ℂ) :=
  ∫ t : ℝ in 0..(1/200:ℝ), F (z+t)^2

private lemma smooth_diff (hf : Differentiable ℂ F) :
    Differentiable ℂ (smooth F) := by
  obtain ⟨P,hP⟩ := (hf.pow 2).isExactOn_univ
  have hp : Differentiable ℂ P := fun z => (hP z (mem_univ z)).differentiableAt
  have he : smooth F = fun z => P (z + ((1/200:ℝ):ℂ)) - P z := by
    funext z
    have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => P (z+x)) (F (z+t)^2) t := by
      intro t
      have h := (hP (z+t) (mem_univ _)).comp (t:ℂ)
        ((hasDerivAt_id' (t:ℂ)).const_add z)
      rw [mul_one] at h
      exact h.comp_ofReal
    have hi : Continuous (fun t : ℝ => F (z+t)^2) := by
      have h := hf.continuous
      fun_prop
    unfold smooth
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hi.intervalIntegrable _ _)]
    simp
  rw [he]
  fun_prop

private lemma square_major (hg : ∀ u, ‖F u‖ ≤ Real.exp (u.re^2)) (u : ℂ) :
    ‖F u^2‖ ≤ Real.exp (2*u.re^2) := by
  rw [norm_pow, two_mul, Real.exp_add, sq]
  exact mul_self_le_mul_self (norm_nonneg _) (hg u)

private lemma smooth_major (hg : ∀ u, ‖F u‖ ≤ Real.exp (u.re^2)) (z : ℂ) :
    ‖smooth F z‖ ≤ Real.exp (4*z.re^2 + 1) := by
  unfold smooth
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (4*z.re^2 + 1)) ?_).trans ?_
  · intro t ht
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/200)] at ht
    obtain ⟨ht₁,ht₂⟩ := ht
    apply (square_major hg _).trans
    rw [Real.exp_le_exp, add_re, ofReal_re]
    nlinarith [sq_nonneg (z.re - t)]
  · rw [sub_zero, abs_of_pos (by norm_num : (0:ℝ) < 1/200)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (by norm_num)

private lemma smooth_zero (hf : Differentiable ℂ F)
    (hg : ∀ u, ‖F u‖ ≤ Real.exp (u.re^2)) (h0 : 1/2 ≤ ‖F 0‖) :
    1/1600 ≤ ‖smooth F 0‖ := by
  have maps : MapsTo (fun z => F z^2) (ball (0:ℂ) 1) (closedBall (F 0^2) 10) := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    have hr : z.re^2 < 1 := by nlinarith [norm_id z, sq_nonneg z.im, norm_nonneg z]
    have hx : ‖F z^2‖ ≤ 9 := by
      apply (square_major hg z).trans
      have h := Real.exp_le_exp.mpr (show 2*z.re^2 ≤ 1+1 by linarith)
      rw [Real.exp_add] at h
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    have hx₀ : ‖F 0^2‖ ≤ 1 := (square_major hg 0).trans (by norm_num)
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le (F z^2) (F 0^2)).trans (by linarith)
  have hlo : ∀ t ∈ Ι (0:ℝ) (1/200), ‖F (t:ℂ)^2 - F 0^2‖ ≤ 1/8 := by
    intro t ht
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/200)] at ht
    obtain ⟨ht₁,ht₂⟩ := ht
    have hb : (t:ℂ) ∈ ball (0:ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_real, Real.norm_of_nonneg ht₁.le]
      linarith
    have h := dist_le_div_mul_dist_of_mapsTo_ball (hf.pow 2).differentiableOn maps hb
    rw [dist_eq_norm, dist_zero_right, norm_real, Real.norm_of_nonneg ht₁.le] at h
    simp only [Pi.pow_apply] at h
    linarith
  have hj := intervalIntegral.norm_integral_le_of_norm_le_const hlo
  have hi : Continuous (fun t : ℝ => F (t:ℂ)^2) := by
    have h := hf.continuous
    fun_prop
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, abs_of_pos (by norm_num : (0:ℝ) < 1/200)] at hj
  have hs := (norm_le_norm_add_norm_sub _ _).trans (add_le_add_right hj _)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/200), norm_pow] at hs
  simp only [smooth, zero_add]
  nlinarith

private lemma smooth_weight {c L : ℝ} (hf : Differentiable ℂ F) (ha : 0 < a) (hc : a ≤ c)
    (hL : Real.sqrt B + 1 ≤ L)
    (h : (∫ t : ℝ in 0..L, Real.exp (c*t^2) * ‖F t‖^2) ≤ Real.exp D)
    (x : ℝ) (hx : 0 ≤ x) (hb : x^2 ≤ B) : ‖smooth F x‖ ≤ Real.exp (D - a*x^2) := by
  have hxl : x + 1/200 ≤ L := by linarith [Real.le_sqrt_of_sq_le hb]
  have hxx : x ≤ x + 1/200 := by linarith
  have hcF := hf.continuous
  have hg : Continuous (fun t : ℝ => Real.exp (c*t^2) * ‖F t‖^2) := by fun_prop
  have hg' : Continuous (fun t : ℝ => Real.exp (a*x^2) * ‖F t‖^2) := by fun_prop
  have hn : ‖smooth F x‖ ≤ ∫ t : ℝ in x..(x+1/200), ‖F t‖^2 := by
    refine (intervalIntegral.norm_integral_le_integral_norm
      (f := fun t : ℝ => F ((x:ℂ)+t)^2) (by norm_num : (0:ℝ) ≤ 1/200)).trans ?_
    simp only [norm_pow, ← Complex.ofReal_add]
    rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => ‖F t‖^2), add_zero]
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  refine (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  have ht := intervalIntegral.integral_mono_interval hx hxx hxl
    (μ := MeasureTheory.volume) (f := fun t : ℝ => Real.exp (c*t^2) * ‖F t‖^2)
    (Filter.Eventually.of_forall fun t => by dsimp; positivity) (hg.intervalIntegrable _ _)
  refine le_trans ?_ (ht.trans h)
  apply intervalIntegral.integral_mono_on hxx (hg'.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  intro t htx
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul hc (pow_le_pow_left₀ hx htx.1 2) (sq_nonneg x) (ha.le.trans hc))) (sq_nonneg _)

/-- A quantitative one-sided lower bound for all entire functions of this growth.
The constants allow a direct proof with an analytic barrier and no zero-counting. -/
theorem weighted_energy {c L : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hc : a ≤ c)
    (hD : 4 ≤ D) (hB : 2*D < B)
    (hlog : 4096 ≤ a * (Real.log B - Real.log (1+2*D))) (hL : Real.sqrt B + 1 ≤ L)
    (hf : Differentiable ℂ F) (hg : ∀ u, ‖F u‖ ≤ Real.exp (u.re^2)) (h0 : 1/2 ≤ ‖F 0‖) :
    Real.exp D < ∫ t : ℝ in 0..L, Real.exp (c*t^2) * ‖F t‖^2 := by
  by_contra! h
  exact impossible_decay ha ha' hD hB hlog (smooth_diff hf) (smooth_major hg)
    (smooth_zero hf hg h0) (smooth_weight hf ha hc hL h)

/-- Instantiation with an explicit length for the finite bridge. -/
theorem finite_radius {c M : ℝ} (hM : 1 ≤ M) (hc : 1 / M^2 ≤ c) (hD : 4 ≤ D)
    (hf : Differentiable ℂ F) (hg : ∀ u, ‖F u‖ ≤ Real.exp (u.re^2)) (h0 : 1/2 ≤ ‖F 0‖)
    {L : ℝ} (hL : (1+2*D) * Real.exp (2048 * M^2) + 1 ≤ L) :
    Real.exp D < ∫ t : ℝ in 0..L, Real.exp (c*t^2) * ‖F t‖^2 := by
  let B := (1+2*D) * Real.exp (4096 * M^2)
  have hm : 0 < M := by linarith
  have hdp : 0 < 1+2*D := by linarith
  have hp : 1 ≤ Real.exp (4096*M^2) := Real.one_le_exp (by positivity)
  have hB : 2*D < B := lt_of_lt_of_le (by linarith : 2*D < 1+2*D)
    (le_mul_of_one_le_right hdp.le hp)
  have hlog : 4096 ≤ (1/M^2) * (Real.log B - Real.log (1+2*D)) := by
    unfold B
    rw [Real.log_mul hdp.ne' (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_left]
    field_simp
    norm_num
  have hl : Real.sqrt B ≤ (1+2*D)*Real.exp (2048*M^2) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show 2048*M^2+2048*M^2 = 4096*M^2 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith : 1+2*D ≤ (1+2*D)^2) (Real.exp_pos _).le
  exact weighted_energy (by positivity) (by rw [div_le_iff₀ (by positivity)]; nlinarith)
    hc hD hB hlog (by linarith) hf hg h0

end Variance.Scalar
