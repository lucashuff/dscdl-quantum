module

public import Variance.Normal
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section
namespace Variance.Frequency

open Variance.Normal Real MeasureTheory Set
open scoped ComplexConjugate
variable {b S : ℝ} {f : ℝ → ℂ}

def wave (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
def tone (s x : ℝ) := wave (s*x)

@[simp] lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] lemma tone_norm (s x : ℝ) : ‖tone s x‖ = 1 := wave_norm _

lemma wave_add (x z : ℝ) : wave (x+z) = wave x * wave z := by
  rw [wave, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

@[simp] lemma wave_zero : wave 0 = 1 := by simp [wave]
@[simp] lemma tone_zero (x : ℝ) : tone 0 x = 1 := by simp [tone]

lemma tone_conj (s x : ℝ) : conj (tone s x) = tone s (-x) := by
  simp [tone, wave, ← Complex.exp_conj]

lemma tone_add (s x y : ℝ) : tone s (x+y) = tone s x * tone s y := by
  rw [tone, mul_add, wave_add]
  rfl

lemma tone_cont (s : ℝ) : Continuous (tone s) := by unfold tone wave; fun_prop

def invert (k : ℝ → ℂ) (x : ℝ) := ∫ s, k s * tone s x

def coeff (b : ℝ) (f : ℝ → ℂ) (s : ℝ) :=
  ((b / sqrt (2*π) * density (b^2) s : ℝ) : ℂ) * ∫ u, f u * tone s (-u)

def truncate (S : ℝ) (k : ℝ → ℂ) : ℝ → ℂ :=
  (Icc (-(S^50)) (S^50)).indicator k

/-- A compact frequency representation with quantitative uniform error. -/
structure Approx (S : ℝ) (f k : ℝ → ℂ) : Prop where
  int : Integrable k
  mass : (∫ t, ‖k t‖) ≤ S^21
  band : ∀ t, k t ≠ 0 → |t| ≤ S^50
  err : ∀ x, ‖f x - invert k x‖ ≤ 1/S^18

/-- Bounds needed for one factor. -/
structure Regular (S : ℝ) (f : ℝ → ℂ) : Prop where
  cont : Continuous f
  int : Integrable f
  mass : (∫ t, ‖f t‖) ≤ S
  bounded : ∀ t, ‖f t‖ ≤ S
  lip : ∀ x y, ‖f x - f y‖ ≤ S*|x-y|

lemma transform_int (hi : Integrable f) (s : ℝ) :
    Integrable (fun u => f u * tone s (-u)) := by
  have h := hi.aestronglyMeasurable.mul ((tone_cont s).comp continuous_neg).aestronglyMeasurable
  exact hi.norm.mono' h (Filter.Eventually.of_forall fun x => by simp)

lemma transform_bound (S : ℝ) (hm : (∫ u, ‖f u‖) ≤ S) (s : ℝ) :
    ‖∫ u, f u * tone s (-u)‖ ≤ S := by
  apply le_trans (norm_integral_le_integral_norm _)
  simpa using hm

lemma unit_scale {b : ℝ} (hb : 0 < b) :
    0 < b / sqrt (2*π) ∧ b / sqrt (2*π) ≤ b := by
  refine ⟨by positivity, div_le_self hb.le ?_⟩
  exact one_le_sqrt.mpr (by linarith [Real.pi_gt_three])

lemma coeff_bound (hb : 0 < b) (_hS : 0 ≤ S) (hm : (∫ u, ‖f u‖) ≤ S) (s : ℝ) :
    ‖coeff b f s‖ ≤ b*S*density (b^2) s := by
  have h₁ := unit_scale hb
  have h₂ := density_nonneg (b^2) s
  rw [coeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg h₁.1.le h₂),
    mul_right_comm b]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₁.2 h₂) (transform_bound _ hm _) (norm_nonneg _)
    (mul_nonneg hb.le h₂)

lemma coeff_int (hb : 0 < b) (hS : 0 ≤ S) (hr : Regular S f) :
    Integrable (coeff b f) := by
  have hc : Continuous (fun z : ℝ × ℝ => f z.2 * tone z.1 (-z.2)) := by
    unfold tone wave
    have h := hr.cont
    fun_prop
  have hn : Continuous (fun s => ((b / sqrt (2*π) * density (b^2) s : ℝ) : ℂ)) := by
    unfold density
    fun_prop
  exact ((int_density (by positivity : 0 < b^2)).const_mul (b*S)).mono'
    (hn.aestronglyMeasurable.mul (hc.aestronglyMeasurable (μ := volume.prod volume)).integral_prod_right')
    (Filter.Eventually.of_forall (coeff_bound hb hS hr.mass))

lemma wave_average {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (∫ s, (density y s : ℂ) * tone s t) = (exp (-y*t^2/2) : ℂ) := by
  simp only [tone, wave, mul_comm _ t]
  exact characteristic hy t

lemma inverse_density (hb : 0 < b) (x : ℝ) :
    (b / sqrt (2*π)) * exp (-(b^2)*x^2/2) = density (1/b^2) x := by
  unfold density
  rw [sqrt_mul (by positivity : (0:ℝ) ≤ 2*π), sqrt_div (by norm_num),
    sqrt_one, sqrt_sq hb.le, mul_inv, one_div b]
  congr 1 <;> field_simp

lemma joint (hb : 0 < b) (hc : Continuous f) (hi : Integrable f) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ => (density (b^2) p.1 : ℂ) * tone p.1 (x-p.2) * f p.2)
      (volume.prod volume) := by
  have hj := (int_density (by positivity : 0 < b^2)).mul_prod hi.norm
  apply hj.mono'
  · apply Continuous.aestronglyMeasurable
    unfold density tone wave
    fun_prop
  apply Filter.Eventually.of_forall
  intro z
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (density_nonneg _ _),
    tone_norm, mul_one, le_refl]

theorem convolution (hb : 0 < b) (hc : Continuous f) (hi : Integrable f) (x : ℝ) :
    invert (coeff b f) x = ∫ u, (density (1/b^2) (x-u) : ℂ) * f u := by
  let c : ℂ := ↑(b / sqrt (2*π))
  have he (s : ℝ) :
      coeff b f s * tone s x =
        c * ∫ u, (density (b^2) s : ℂ) * tone s (x-u) * f u := by
    rw [coeff, Complex.ofReal_mul, ← integral_const_mul, ← integral_mul_const,
      ← integral_const_mul]
    congr 1
    funext u
    rw [sub_eq_add_neg, tone_add]
    unfold c
    ring
  unfold invert
  simp only [he]
  rw [integral_const_mul, integral_integral_swap (f := fun s u =>
    (density (b^2) s : ℂ) * tone s (x-u) * f u) (joint hb hc hi x), ← integral_const_mul]
  congr 1
  funext u
  rw [integral_mul_const, wave_average (by positivity), ← mul_assoc, ← inverse_density hb]
  simp only [c, Complex.ofReal_mul]

lemma absolute_density (hb : 0 < b) (x : ℝ) :
    |x| * density (1/b^2) x ≤ (2/b) * density (2/b^2) x := by
  let t := (b*|x|)^2/4
  have hl : b*|x| ≤ exp t := by
    unfold t
    nlinarith [sq_nonneg (b*|x|-2), add_one_le_exp ((b*|x|)^2/4)]
  have hh : exp t * density (1/b^2) x = sqrt 2 * density (2/b^2) x := by
    have he : t + -(1/(2*(1/b^2)))*x^2 = -(1/(2*(2/b^2)))*x^2 := by
      unfold t
      rw [mul_pow, sq_abs]
      field_simp
      ring
    have hn : (sqrt (2*π*(1/b^2)))⁻¹ = sqrt 2 * (sqrt (2*π*(2/b^2)))⁻¹ := by
      rw [show 2*π*(2/b^2) = 2*(2*π*(1/b^2)) by ring,
        sqrt_mul (by norm_num : (0:ℝ) ≤ 2), mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
    rw [density, density, mul_left_comm (exp _), ← exp_add, he, hn, mul_assoc]
  have h₁ := (mul_le_mul_of_nonneg_right hl (density_nonneg (1/b^2) x)).trans_eq hh
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  linarith [h₁, mul_le_mul_of_nonneg_right (by norm_num [sqrt_le_iff] : sqrt 2 ≤ 2)
    (density_nonneg (2/b^2) x)]

lemma density_dist (hb : 0 < b) (hS : 0 ≤ S) (hr : Regular S f) (x u : ℝ) :
    ‖(density (1/b^2) (x-u) : ℂ) * (f x - f u)‖ ≤ (S*(2/b))*density (2/b^2) (x-u) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (density_nonneg _ _)]
  calc
    _ ≤ density (1/b^2) (x-u)*(S*|x-u|) :=
      mul_le_mul_of_nonneg_left (hr.lip x u) (density_nonneg _ _)
    _ = S*(|x-u| * density (1/b^2) (x-u)) := by ring
    _ ≤ _ := by
      rw [mul_assoc S (2/b)]
      exact mul_le_mul_of_nonneg_left (absolute_density hb _) hS

theorem smoothing (hb : 0 < b) (hS : 0 ≤ S) (hr : Regular S f) (x : ℝ) :
    ‖f x - invert (coeff b f) x‖ ≤ S*(2/b) := by
  let y := 1/b^2
  have hy : 0 < y := by unfold y; positivity
  have hit := (int_density hy).comp_sub_left x
  have hit' := ((int_density (by positivity : 0 < 2/b^2)).comp_sub_left x).const_mul (S*(2/b))
  have hi₀ : Integrable (fun u => (density y (x-u) : ℂ) * f x) :=
    (hit.ofReal (𝕜 := ℂ)).mul_const (f x)
  have h₀ : (∫ u, ((density y (x-u) : ℂ) * f x)) = f x := by
    rw [integral_mul_const, integral_complex_ofReal, integral_sub_left_eq_self, density_mass hy,
      Complex.ofReal_one, one_mul]
  have h₁ : Integrable (fun u => (density y (x-u) : ℂ) * f u) := by
    apply (hit.mul_const S).mono'
    · exact (hit.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul hr.int.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro u
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (density_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hr.bounded _) (density_nonneg _ _)
  rw [convolution hb hr.cont hr.int]
  calc
    _ = ‖∫ u, (density y (x-u) : ℂ) * (f x - f u)‖ := by
      simp only [mul_sub]
      rw [integral_sub hi₀ h₁, h₀]
    _ ≤ ∫ u, S*(2/b)*density (2/b^2) (x-u) :=
      norm_integral_le_of_norm_le hit' (Filter.Eventually.of_forall (density_dist hb hS hr x))
    _ = _ := by
      rw [integral_const_mul, integral_sub_left_eq_self, density_mass (by positivity), mul_one]

lemma tail_int {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) :
    (∫ x in (Icc (-t) t)ᶜ, density y x) ≤ exp (-(1/(2*y))*t^2) := by
  have h := int_density hy
  have hc : (Icc (-t) t)ᶜ ⊆ Iic (-t) ∪ Ioi t := by
    intro x hx
    by_cases h' : t < x
    · exact Or.inr h'
    exact Or.inl (le_of_not_gt fun hh => hx ⟨hh.le,le_of_not_gt h'⟩)
  apply le_trans (setIntegral_mono_set h.integrableOn
    (Filter.Eventually.of_forall fun _ => density_nonneg _ _) (Filter.Eventually.of_forall hc))
  have hd : Disjoint (Iic (-t)) (Ioi t) := Iic_disjoint_Ioi (by linarith)
  rw [setIntegral_union hd measurableSet_Ioi h.integrableOn h.integrableOn,
    ← integral_comp_neg_Ioi]
  simp only [density_even]
  linarith [density_tail hy ht]

lemma truncate_error (hb : 0 < b) (hS : 0 ≤ S) (hr : Regular S f) (x : ℝ) :
    ‖invert (coeff b f) x - invert (truncate S (coeff b f)) x‖ ≤
      b*S*exp (-(1/(2*b^2))*(S^50)^2) := by
  let C := Icc (-(S^50)) (S^50)
  let g := fun s => coeff b f s * tone s x
  have hi : Integrable g := by
    have hc : Continuous (fun s => tone s x) := by unfold tone wave; fun_prop
    have hk := coeff_int hb hS hr
    exact hk.norm.mono' (hk.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s => by simp [g])
  have he : invert (truncate S (coeff b f)) x = ∫ s in C, g s := by
    rw [← integral_indicator measurableSet_Icc]
    unfold invert truncate g
    congr 1
    funext s
    by_cases hs : s ∈ Icc (-(S^50)) (S^50) <;> simp [hs]
  rw [he]
  change ‖(∫ s, g s) - (∫ s in C, g s)‖ ≤ _
  rw [← integral_add_compl measurableSet_Icc hi, add_sub_cancel_left]
  have hd := int_density (by positivity : 0 < b^2)
  apply le_trans (norm_integral_le_of_norm_le ((hd.const_mul (b*S)).integrableOn (s := Cᶜ))
    (Filter.Eventually.of_forall fun s => by simpa [g] using coeff_bound hb hS hr.mass s))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (tail_int (by positivity) (by positivity)) (by positivity)

lemma regular_approx (h : 10000 ≤ S) (hr : Regular S f) :
    Approx S f (truncate S (coeff (S^20) f)) := by
  have hp : 0 < S := by linarith
  have hb : 0 < S^20 := by positivity
  have hi := coeff_int hb hp.le hr
  constructor
  · exact hi.indicator measurableSet_Icc
  · have hb₀ := int_density (by positivity : 0 < (S^20)^2)
    have hk := integral_mono hi.norm (hb₀.const_mul (S^20*S)) (coeff_bound hb hp.le hr.mass)
    rw [integral_const_mul, density_mass (by positivity), mul_one, ← pow_succ] at hk
    unfold truncate
    simp only [norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Icc]
    exact (setIntegral_le_integral hi.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans hk
  · intro t ht
    exact abs_le.mpr (by
      by_contra hh
      exact ht (Set.indicator_of_notMem (show t ∉ Icc (-(S^50)) (S^50) from hh) _))
  · intro x
    have hx := dist_triangle (f x) (invert (coeff (S^20) f) x)
      (invert (truncate S (coeff (S^20) f)) x)
    simp only [dist_eq_norm] at hx
    apply hx.trans
    apply le_trans (add_le_add (smoothing hb hp.le hr x) (truncate_error hb hp.le hr x))
    have h₁ : -(1/(2*(S^20)^2))*(S^50)^2 = -(S^60/2) := by field_simp
    have h₂ : exp (-(S^60/2)) ≤ 2/S^60 := by
      rw [exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [add_one_le_exp (S^60/2)]
    rw [h₁]
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ S^20*S)))
    field_simp
    nlinarith [one_le_pow₀ (by linarith : 1 ≤ S) (n := 20),
      mul_le_mul_of_nonneg_right h (show 0 ≤ S^20 by positivity)]

lemma modulated {k : ℝ → ℂ} (hk : Integrable k) (x : ℝ) :
    Integrable (fun t => k t * tone t x) := by
  have hc : Continuous (fun t => tone t x) := by unfold tone wave; fun_prop
  exact hk.norm.mono' (hk.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => by simp)

lemma invert_cont {k : ℝ → ℂ} (hk : Integrable k) : Continuous (invert k) := by
  exact continuous_of_dominated (F := fun x t => k t * tone t x)
    (fun x => (modulated hk x).aestronglyMeasurable) (fun x =>
      Filter.Eventually.of_forall fun t => by simp) hk.norm
    (Filter.Eventually.of_forall fun t => continuous_const.mul (tone_cont t))

lemma Approx.bound {k : ℝ → ℂ} (h : 1 ≤ S) (hf : ∀ t, ‖f t‖ ≤ S)
    (ha : Approx S f k) (x : ℝ) : ‖invert k x‖ ≤ 2*S := by
  have hp : 0 < S := by linarith
  have h₁ : 1/S^18 ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ h)
  have h₂ := norm_sub_norm_le (invert k x) (f x)
  rw [norm_sub_rev] at h₂
  linarith [ha.err x, hf x]

end Variance.Frequency
end
