module

public import Variance.Normal
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
namespace Variance.Sign

open Variance.Normal Real MeasureTheory Set
variable {M R y r a L U : ℝ} {w : ℝ → ℝ}

def score (w : ℝ → ℝ) (y x : ℝ) := ∫ q, w q * density y (x-q)

/-- A positive letter with compact position support and a growing envelope. -/
structure Letter (a U : ℝ) (w : ℝ → ℝ) : Prop where
  cont : Continuous w
  bounds : ∀ q, 0 ≤ w q ∧ w q ≤ exp (a*q^2/2)
  support : ∀ q, w q ≠ 0 → q ∈ Icc 0 U

lemma Letter.int (h : Letter a U w) : Integrable w :=
  h.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc (fun q hq => h.support q hq))

lemma cont_density (y : ℝ) : Continuous (density y) := by unfold density; fun_prop

lemma joint_int (h : Letter a U w) (hy : 0 < y) :
    Integrable (fun z : ℝ × ℝ => w z.1 * density y (z.2-z.1)) (volume.prod volume) := by
  have hc : Continuous (fun z : ℝ × ℝ => w z.1 * density y (z.2-z.1)) :=
    (h.cont.comp continuous_fst).mul ((cont_density y).comp (continuous_snd.sub continuous_fst))
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall fun q => ((int_density hy).comp_sub_right q).const_mul (w q)
  · have he (q x) : ‖w q * density y (x-q)‖ = w q * density y (x-q) :=
      Real.norm_of_nonneg (mul_nonneg (h.bounds q).1 (density_nonneg _ _))
    simp only [he, integral_const_mul, integral_sub_right_eq_self, density_mass hy, mul_one]
    exact h.int

lemma score_int (h : Letter a U w) (hy : 0 < y) : Integrable (score w y) :=
  (joint_int h hy).integral_prod_right

lemma score_reflect (w : ℝ → ℝ) (y x : ℝ) :
    score (fun q => w (-q)) y (-x) = score w y x := by
  unfold score
  rw [← integral_neg_eq_self (fun q => w q * density y (x-q)) volume]
  simp only [show ∀ q, -x-q = -(x- -q) by intro; ring, density_even]

lemma score_mass (h : Letter a U w) (hy : 0 < y) (hL : 0 ≤ L) :
    (∫ q, w q) - (∫ x : ℝ in 0..L, score w y x) =
    ∫ q in Icc 0 U, w q * (1 - ∫ x : ℝ in 0..L, density y (x-q)) := by
  have hf : Integrable (fun z : ℝ × ℝ => w z.1 * density y (z.2-z.1))
      (volume.prod (volume.restrict (Ioc 0 L))) :=
    (joint_int h hy).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hz (q : ℝ) (hq : q ∉ Icc 0 U) : w q = 0 := by
    by_contra hh
    exact hq (h.support q hh)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => by rw [hz q hq, zero_mul])]
  simp only [intervalIntegral.integral_of_le hL, score]
  rw [← integral_integral_swap (f := fun q x => w q * density y (x-q)) hf,
    ← integral_sub h.int hf.integral_prod_left]
  simp only [integral_const_mul, mul_sub, mul_one]

lemma point_loss (h : Letter a U w) (hy : 0 < y) (hy' : y ≤ 1)
    (hr : 0 < r) (he : r = 1-a*y) {q : ℝ} (hq : q ∈ Icc 0 U) :
    w q * (1 - ∫ x : ℝ in 0..4*U, density y (x-q)) ≤
      exp (-(r/(2*y))*q^2)/2 + exp (-4*U^2)/2 := by
  obtain ⟨hq,hq'⟩ := hq
  have hc := capture hy hq (by linarith : q ≤ 4*U)
  have h₁ : a*q^2/2 + -(1/(2*y))*q^2 = -(r/(2*y))*q^2 := by
    rw [he]
    field_simp
    ring
  have h₂ : a*q^2/2 + -(1/(2*y))*(4*U-q)^2 ≤ -4*U^2 := by
    have ha : a*y ≤ 1 := by linarith
    have hq₂ : q^2 ≤ U^2 := by nlinarith
    have ht : 9*U^2 ≤ (4*U-q)^2 := by nlinarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg q),
      mul_le_mul_of_nonneg_right hy' (sq_nonneg U)]
  calc
    _ ≤ exp (a*q^2/2) * (exp (-(1/(2*y))*q^2)/2 +
        exp (-(1/(2*y))*(4*U-q)^2)/2) :=
      (mul_le_mul_of_nonneg_left (by linarith) (h.bounds q).1).trans
        (mul_le_mul_of_nonneg_right (h.bounds q).2 (by positivity))
    _ ≤ _ := by
      rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, ← exp_add, ← exp_add, h₁]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (exp_le_exp.mpr h₂) (by norm_num))

lemma loss_integrable (h : Letter a U w) (hy : 0 < y) (hL : 0 ≤ L) :
    Integrable (fun q => w q * (1 - ∫ x : ℝ in 0..L, density y (x-q))) := by
  have hf : Integrable (fun z : ℝ × ℝ => w z.1 * density y (z.2-z.1))
      (volume.prod (volume.restrict (Ioc 0 L))) :=
    (joint_int h hy).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  simpa only [Pi.sub_def, integral_const_mul, intervalIntegral.integral_of_le hL,
    mul_sub, mul_one] using h.int.sub hf.integral_prod_left

lemma sign_bound (h : Letter a U w) (hy : 0 < y) (hy' : y ≤ 1) (hr : 0 < r)
    (he : r = 1-a*y) (hu : 1 ≤ U) :
    (∫ q, w q) - (∫ x : ℝ in 0..4*U, score w y x) ≤
    sqrt (π / (r/(2*y))) / 4 + 1/4 := by
  have hu₀ : 0 ≤ U := by linarith
  have hb : 0 < r/(2*y) := by positivity
  have hg := integrable_exp_neg_mul_sq hb
  have hc : U*(exp (-4*U^2)/2) ≤ 1/4 := by
    rw [neg_mul, exp_neg]
    field_simp
    nlinarith [add_one_le_exp (U^2*4)]
  have hs : (∫ q in Icc 0 U, exp (-(r/(2*y))*q^2)) ≤ sqrt (π/(r/(2*y))) / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← integral_gaussian_Ioi]
    exact setIntegral_mono_set hg.integrableOn (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
      (Filter.Eventually.of_forall fun _ hq => hq.1)
  rw [score_mass h hy (by positivity)]
  have hi := (hg.div_const 2).integrableOn (s := Icc 0 U)
  have hi' : IntegrableOn (fun _ : ℝ => exp (-4*U^2)/2) (Icc 0 U) :=
    integrableOn_const measure_Icc_lt_top.ne
  apply le_trans (setIntegral_mono_on (loss_integrable h hy (by positivity)).integrableOn
    (hi.add hi') measurableSet_Icc (fun q hq => point_loss h hy hy' hr he hq))
  simp only [Pi.add_apply]
  rw [integral_add hi hi', setIntegral_const, Real.volume_real_Icc_of_le hu₀,
    sub_zero, smul_eq_mul, integral_div]
  linarith

lemma approximate_mass {u : ℝ → ℝ} {δ : ℝ}
    (h : Letter a U w) (hy : 0 < y) (hL : 0 ≤ L) (hu : Continuous u)
    (hu' : ∀ x ∈ Icc 0 L, score w y x ≤ u x + δ) :
    (∫ x : ℝ in 0..L, score w y x) ≤ (∫ x : ℝ in 0..L, u x) + L*δ := by
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hL
    (score_int h hy).intervalIntegrable ((hu.add continuous_const).intervalIntegrable _ _) hu'
  simpa only [Pi.add_apply, intervalIntegral.integral_add (hu.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h1

theorem transfer {u v : ℝ → ℝ} {W δ : ℝ}
    (hM : 1 ≤ M) (h : Letter a U w) (hy : 0 < y) (hy' : y ≤ 1) (hr : 0 < r)
    (hr' : y/r ≤ M) (he : r = 1-a*y) (hU : 1 ≤ U) (hδ : (8*U+1)*δ ≤ 1/2)
    (hw : W ≤ 2*(∫ q, w q) + δ)
    (hu : Continuous u) (hv : Continuous v)
    (hu' : ∀ x ∈ Icc 0 (4*U), score w y x ≤ u x + δ)
    (hv' : ∀ x ∈ Icc 0 (4*U), score w y x ≤ v x + δ) :
    W - (∫ x : ℝ in 0..4*U, u x) - (∫ x : ℝ in 0..4*U, v x) ≤ 4*M := by
  have hs : sqrt (π / (r/(2*y))) ≤ 4*M := by
    rw [sqrt_le_iff]
    constructor
    · linarith
    rw [show π/(r/(2*y)) = 2*π*(y/r) by field_simp]
    have h₁ := mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ 2*π)
    nlinarith [Real.pi_lt_four]
  linarith [sign_bound h hy hy' hr he hU, approximate_mass h hy (by linarith) hu hu',
    approximate_mass h hy (by linarith) hv hv']

lemma upper (h : Letter a U w) (ha : 0 ≤ a) (hu : 0 ≤ U) :
    (∫ q, w q) ≤ U * exp (a*U^2/2) := by
  have hz (q : ℝ) (hq : q ∉ Icc 0 U) : w q = 0 := by
    by_contra hh
    exact hq (h.support q hh)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hi : IntegrableOn (fun _ : ℝ => exp (a*U^2/2)) (Icc 0 U) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hb := setIntegral_mono_on h.int.integrableOn hi measurableSet_Icc
    fun q hq => (h.bounds q).2.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.1 hq.2 2) ha) (by norm_num)))
  simpa only [setIntegral_const, Real.volume_real_Icc_of_le hu, sub_zero, smul_eq_mul] using hb

lemma lower (h : Letter a U w) (hg : ∀ q ∈ Icc 1 3, 1 ≤ w q) :
    2 ≤ ∫ q, w q := by
  apply le_trans _ (setIntegral_le_integral (s := Icc 1 3) h.int
    (Filter.Eventually.of_forall fun q => (h.bounds q).1))
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (1:ℝ) 3) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hb := setIntegral_mono_on hi h.int.integrableOn measurableSet_Icc hg
  norm_num [setIntegral_const, Real.volume_real_Icc_of_le] at hb
  exact hb

end Variance.Sign
end
