module

public import Variance.Frequency
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section
namespace Variance.Regularity

open Real Set MeasureTheory Frequency
variable {C D E : ℝ} {f g : ℝ → ℝ}

/-- A common upper bound for the supremum and Lipschitz constants. -/
structure Control (C : ℝ) (f : ℝ → ℝ) : Prop where
  sup : ∀ x, |f x| ≤ C
  lip : ∀ x y, |f x - f y| ≤ C*|x-y|

lemma Control.inc (hf : Control C f) (h : C ≤ D) : Control D f :=
  ⟨fun x => (hf.sup x).trans h, fun x y => (hf.lip x y).trans
    (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩

lemma Control.cont (hf : Control C f) : Continuous f := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hf.sup 0)
  have h : LipschitzWith ⟨C,hc⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq] using! hf.lip x y
  exact h.continuous

lemma Control.reflect (hf : Control C f) : Control C (fun x => f (-x)) := by
  refine ⟨fun x => hf.sup _, fun x y => ?_⟩
  simpa only [neg_sub_neg, abs_sub_comm y x] using hf.lip (-x) (-y)

lemma Control.add (hf : Control C f) (hg : Control D g) :
    Control (C+D) (fun x => f x + g x) := by
  constructor
  · exact fun x => (abs_add_le _ _).trans (add_le_add (hf.sup x) (hg.sup x))
  intro x y
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.lip x y) (hg.lip x y))

lemma Control.mul (hf : Control C f) (hg : Control D g) :
    Control (2*C*D) (fun x => f x * g x) := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hf.sup 0)
  have hd : 0 ≤ D := (abs_nonneg _).trans (hg.sup 0)
  constructor
  · intro x
    rw [abs_mul]
    exact mul_le_mul ((hf.sup x).trans (by linarith)) (hg.sup x) (abs_nonneg _) (by positivity)
  intro x y
  rw [show f x*g x - f y*g y = (f x-f y)*g x + f y*(g x-g y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, show 2*C*D*|x-y| = C*|x-y| * D + C*(D*|x-y|) by ring]
  exact add_le_add (mul_le_mul (hf.lip x y) (hg.sup x) (abs_nonneg _) (by positivity))
    (mul_le_mul (hf.sup y) (hg.lip x y) (abs_nonneg _) hc)

lemma Control.times {i j : ℕ} (he : 2 ≤ E) (hf : Control (E^i) f) (hg : Control (E^j) g) :
    Control (E^(i+j+1)) (fun x => f x * g x) := by
  have hp : 0 < E := by linarith
  apply (hf.mul hg).inc
  rw [pow_succ, pow_add, mul_comm (E^i*E^j), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)

lemma Control.compact {S R : ℝ} (hf : Control C f) (hr : 1 ≤ R)
    (hs : 2*R*C ≤ S) (hout : ∀ x, R ≤ |x| → f x = 0) :
    Regular S (fun x => (f x : ℂ)) := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hf.sup 0)
  have hu : C ≤ S := by nlinarith
  have hz (x) (h : x ∉ Icc (-R) R) : f x = 0 :=
    hout x (le_of_not_ge (fun h' => h (abs_le.mp h')))
  have hi : Integrable f := hf.cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun x hx => by by_contra h; exact hx (hz x h))
  refine ⟨Complex.continuous_ofReal.comp hf.cont, hi.ofReal, ?_, ?_, ?_⟩
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-R) R)
      (fun x hx => by rw [hz x hx, abs_zero])]
    have hm : IntegrableOn (fun _ => C) (Icc (-R) R) := integrableOn_const measure_Icc_lt_top.ne
    have hb := setIntegral_mono_on hi.abs.integrableOn hm measurableSet_Icc fun x _ => hf.sup x
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
      show R- -R = 2*R by ring] at hb
    exact hb.trans hs
  · intro x
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hf.sup x).trans hu
  · intro x y
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hf.inc hu).lip _ _

def clamp (a b x : ℝ) := min b (max a x)

lemma clamp_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : clamp a b x ∈ Icc a b :=
  ⟨le_min h (le_max_left _ _), min_le_left _ _⟩

lemma clamp_lip (a b x y : ℝ) : |clamp a b x - clamp a b y| ≤ |x-y| :=
  (abs_min_sub_min_le_max _ _ _ _).trans (max_le
    (by rw [sub_self,abs_zero]; exact abs_nonneg _) ((abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (by rw [sub_self,abs_zero]; exact abs_nonneg _) le_rfl)))

lemma clamp_derivative {a b : ℝ} {d : ℝ → ℝ} (ha : a ≤ b)
    (hf : ∀ x : ℝ, HasDerivAt f (d x) x) (hd : ∀ x ∈ Icc a b, |d x| ≤ C) :
    ∀ x y, |f (clamp a b x) - f (clamp a b y)| ≤ C * |x-y| := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hd a (left_mem_Icc.mpr ha))
  intro x y
  apply le_trans _ (mul_le_mul_of_nonneg_left (clamp_lip a b x y) hc)
  simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hf t).hasDerivWithinAt)
    (fun t h => by rw [Real.norm_eq_abs]; exact hd t h)
    (clamp_mem ha y) (clamp_mem ha x)

lemma cubic_lip (x y : ℝ) :
    |(3*(clamp 0 1 x)^2 - 2*(clamp 0 1 x)^3) -
     (3*(clamp 0 1 y)^2 - 2*(clamp 0 1 y)^3)| ≤ 6*|x-y| := by
  apply clamp_derivative (f := fun t => 3*t^2 - 2*t^3)
    (d := fun t => 3*(2*t) - 2*(3*t^2)) zero_le_one
  · intro t
    simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
      ((((hasDerivAt_id' t).pow 2).const_mul 3).sub (((hasDerivAt_id' t).pow 3).const_mul 2))
  · intro t ht
    obtain ⟨ht,ht'⟩ := ht
    rw [abs_le]
    constructor <;> nlinarith

def growth (R a t : ℝ) := exp (a*(clamp (-R) R t)^2)

lemma growth_control {R a : ℝ} (he : 2 ≤ E) (hR : 0 ≤ R) (hR' : R ≤ E)
    (ha : 0 ≤ a) (ha' : a ≤ E) (hb : exp (a*R^2) ≤ E^4) : Control (E^7) (growth R a) := by
  have hp : 0 < E := by linarith
  have ht : 1 ≤ E := by linarith
  have hs (t) (ht' : t ∈ Icc (-R) R) : exp (a*t^2) ≤ E^4 := by
    apply le_trans _ hb
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht') 2) ha
  refine ⟨fun x => ?_, ?_⟩
  · unfold growth
    rw [abs_of_pos (exp_pos _)]
    exact (hs _ (clamp_mem (by linarith) _)).trans (pow_le_pow_right₀ ht (by decide))
  apply clamp_derivative (f := fun t => exp (a*t^2))
    (d := fun t => exp (a*t^2)*(a*(2*t))) (by linarith)
  · intro x
    simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
      (((hasDerivAt_id' x).pow 2).const_mul a).exp
  · intro t h
    rw [abs_mul, abs_of_pos (exp_pos _), abs_mul, abs_of_nonneg ha, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h₁ := mul_le_mul he ((abs_le.mpr h).trans hR') (abs_nonneg _) hp.le
    apply le_trans (mul_le_mul (hs _ h) (mul_le_mul ha' h₁ (by positivity) hp.le)
      (by positivity) (by positivity))
    exact le_of_eq (by ring)

end Variance.Regularity
end
