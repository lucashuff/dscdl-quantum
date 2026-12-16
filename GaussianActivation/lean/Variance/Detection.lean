module

public import Variance.Scalar
public import Variance.Gram
public import Variance.Gaussian

@[expose] public section

noncomputable section
namespace Variance.Detection

open Set Gaussian
open scoped InnerProductSpace

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {q c k A M D δ : ℝ} {Z : ℝ → E}

def amplitude (q c k x : ℝ) : ℝ := q * Real.exp (c*(k*x)^2/2)

def ideal (q c k x y : ℝ) : ℂ :=
  (amplitude q c k x : ℂ) * amplitude q c k y * Real.exp ((k*x+k*y)^2/2)

def point (s : Bool) (x : ℝ) : ℝ := if s then x else -x

lemma point_mem (s : Bool) {x : ℝ} (hx : x ∈ Icc 0 A) : point s x ∈ Icc (-A) A := by
  obtain ⟨hp,hq⟩ := hx
  cases s <;> simp only [point, Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
    constructor <;> linarith

lemma nondecrease (hq : 1 ≤ q) (hc : 0 ≤ c) (k x : ℝ) : 1 ≤ amplitude q c k x :=
  one_le_mul_of_one_le_of_one_le hq (Real.one_le_exp (by positivity))

private lemma rescaled (hq : 1 ≤ q) (hc : 0 ≤ c)
    (hkern : ∀ x ∈ Icc (-A) A, ∀ y ∈ Icc (-A) A,
      ‖inner ℂ (Z x) (Z y) - ideal q c k x y‖ ≤ δ^2)
    (x y : Icc (-A) A) :
    ‖inner ℂ (((amplitude q c k x : ℂ)⁻¹) • Z x)
        (((amplitude q c k y : ℂ)⁻¹) • Z y) -
      inner ℂ (vector (k*x : ℝ)) (vector (k*y : ℝ))‖ ≤ δ^2 := by
  have hx := nondecrease hq hc k x
  have hy := nondecrease hq hc k y
  have hm := hkern x x.property y y.property
  let m : ℂ := (amplitude q c k x : ℂ) * amplitude q c k y
  have hn : 1 ≤ ‖m‖ := by
    unfold m
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ amplitude q c k x),
      Real.norm_of_nonneg (by linarith : 0 ≤ amplitude q c k y)]
    exact one_le_mul_of_one_le_of_one_le hx hy
  have hm0 : m ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, real_kernel, ← mul_assoc,
    ← mul_inv, ← div_eq_inv_mul]
  change ‖inner ℂ (Z x) (Z y) / m - _‖ ≤ _
  rw [div_sub' hm0, norm_div]
  exact div_le_of_le_mul₀ (by positivity) (by positivity)
    (hm.trans (le_mul_of_one_le_right (sq_nonneg _) hn))

private lemma weighted_point (hq : 1 ≤ q) (hc : 0 ≤ c)
    (s : Bool) (y : G) {x u : ℝ} (hu : 0 ≤ u) (hx : x ∈ Icc 0 A)
    (h : u ≤ ‖(amplitude q c k (point s x) : ℂ)⁻¹ • y‖ + δ) :
    Real.exp (c*(k*x)^2) * u^2 ≤ 2 * ‖y‖^2 + 2 * Real.exp (c*(k*A)^2) * δ^2 := by
  let v := Real.exp (c*(k*x)^2/2)
  have hv : 0 < v := Real.exp_pos _
  have hqv : v ≤ amplitude q c k (point s x) := by
    have he : (k*point s x)^2 = (k*x)^2 := by cases s <;> simp [point]
    rw [amplitude, he]
    exact le_mul_of_one_le_left hv.le hq
  have hp := hv.trans_le hqv
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le] at h
  have h' : v * u ≤ ‖y‖ + v * δ := by
    refine (mul_le_mul_of_nonneg_left h hv.le).trans ?_
    rw [mul_add, ← mul_assoc, ← div_eq_mul_inv]
    exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hp).mpr hqv)) _
  have hm : v^2 = Real.exp (c*(k*x)^2) := by
    rw [sq, ← Real.exp_add, add_halves]
  have hmax : v^2 ≤ Real.exp (c*(k*A)^2) := by
    rw [hm, Real.exp_le_exp, mul_pow, mul_pow k A]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.1 hx.2 2) (sq_nonneg k)) hc
  rw [← hm, ← mul_pow]
  nlinarith [sq_nonneg (‖y‖ - v*δ), pow_le_pow_left₀ (mul_nonneg hv.le hu) h' 2,
    mul_le_mul_of_nonneg_right hmax (sq_nonneg δ)]

private lemma scalar_side
    (hM : 1 ≤ M) (hD : 4 ≤ D) (hc : 1/M^2 ≤ c) (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hlen : (1+2*D) * Real.exp (2048*M^2) + 1 ≤ k*A)
    (hδ : 0 ≤ δ) (hs : δ ≤ 1/10)
    (hkern : ∀ x ∈ Icc (-A) A, ∀ y ∈ Icc (-A) A,
      ‖inner ℂ (Z x) (Z y) - ideal q c k x y‖ ≤ δ^2)
    (T : Bool → E →ₗ[ℂ] G) (ht : ∀ y, ‖T true y‖^2 + ‖T false y‖^2 = ‖y‖^2) :
    ∃ (s : Bool) (F : ℂ → ℂ), Differentiable ℂ F ∧
      (Real.exp D < ∫ t : ℝ in 0..k*A, Real.exp (c*t^2) * ‖F t‖^2) ∧
      ∀ x ∈ Icc 0 A, Real.exp (c*(k*x)^2) * ‖F (k*x : ℝ)‖^2 ≤
        2 * ‖T s (Z (point s x))‖^2 + 2 * Real.exp (c*(k*A)^2) * δ^2 := by
  let X := Icc (-A) A
  let v : X → Modes := fun x => vector (k*x : ℝ)
  let w : X → E := fun x => (amplitude q c k x : ℂ)⁻¹ • Z x
  let o : X := ⟨0, neg_nonpos.mpr hA, hA⟩
  have h0 : ‖v o‖ = 1 := by simp [v, o, vector_norm]
  have hc' : 0 ≤ c := (by positivity : 0 ≤ 1 / M^2).trans hc
  obtain ⟨s,L,hL,hL0,hcomp⟩ := Gram.pick_side v w δ hδ hs (rescaled hq hc' hkern) T ht o h0
  let F : ℂ → ℂ := fun z => L (vector (if s then z else -z))
  have hd : Differentiable ℂ F := by
    have h := scalar_diff L
    cases s
    · exact h.comp (differentiable_id.neg)
    · exact h
  have hg : ∀ u, ‖F u‖ ≤ Real.exp (u.re^2) := by
    intro u
    refine (hL _).trans ?_
    rw [vector_norm]
    cases s <;> simp
  have hf0 : 1/2 ≤ ‖F 0‖ := by
    simpa [v, o, F] using hL0
  refine ⟨s,F,hd,Scalar.finite_radius hM hc hD hd hg hf0 hlen,?_⟩
  intro x hx
  apply weighted_point hq hc' s _ (norm_nonneg _) hx
  have h := hcomp ⟨point s x, point_mem s hx⟩
  simp only [w, v, map_smul] at h
  cases s <;> simpa [F, point] using h

/-- An arbitrary binary measurement is represented by its two error amplitudes. -/
def sideError (A : ℝ) (Z : ℝ → E) (T : Bool → E →ₗ[ℂ] G) (s : Bool) :=
  ∫ x : ℝ in 0..A, ‖T s (Z (point s x))‖^2

def splitError (A : ℝ) (Z : ℝ → E) (T : Bool → E →ₗ[ℂ] G) :=
  sideError A Z T true + sideError A Z T false

lemma side_le_split (hA : 0 ≤ A) (Z : ℝ → E) (T : Bool → E →ₗ[ℂ] G) (s : Bool) :
    sideError A Z T s ≤ splitError A Z T := by
  have hh (b : Bool) : 0 ≤ sideError A Z T b :=
    intervalIntegral.integral_nonneg hA fun _ _ => sq_nonneg _
  unfold splitError
  cases s
  · exact le_add_of_nonneg_left (hh _)
  · exact le_add_of_nonneg_right (hh _)

lemma amplitude_continuous (T : Bool → E →ₗ[ℂ] G)
    (ht : ∀ y, ‖T true y‖^2 + ‖T false y‖^2 = ‖y‖^2) (s : Bool) :
    Continuous (T s) := by
  have h : ∀ y, ‖T s y‖ ≤ 1 * ‖y‖ := by
    intro y
    cases s <;> nlinarith [ht y, sq_nonneg ‖T false y‖, sq_nonneg ‖T true y‖, norm_nonneg y]
  exact ((T s).mkContinuous 1 h).continuous

/-- Quantitative stability for the whole interval. No interchange of an
infimum over effects with a limit of channels is required. -/
theorem all_effects
    (hM : 1 ≤ M) (hD : 4 ≤ D) (hc : 1/M^2 ≤ c) (hq : 1 ≤ q)
    (hk : 0 < k) (hA : 0 ≤ A) (hlen : (1+2*D) * Real.exp (2048*M^2) + 1 ≤ k*A)
    (hδ : 0 ≤ δ) (hs : δ ≤ 1/10) (hZ : Continuous Z)
    (hkern : ∀ x ∈ Icc (-A) A, ∀ y ∈ Icc (-A) A,
      ‖inner ℂ (Z x) (Z y) - ideal q c k x y‖ ≤ δ^2)
    (T : Bool → E →ₗ[ℂ] G) (ht : ∀ y, ‖T true y‖^2 + ‖T false y‖^2 = ‖y‖^2) :
    Real.exp D < 2*k*splitError A Z T + 2*k*A*Real.exp (c*(k*A)^2)*δ^2 := by
  obtain ⟨s,F,hd,hE,hpt⟩ := scalar_side hM hD hc hq hA hlen hδ hs hkern T ht
  let C := 2 * Real.exp (c*(k*A)^2) * δ^2
  let f := fun t : ℝ => Real.exp (c*t^2) * ‖F t‖^2
  let g := fun x : ℝ => ‖T s (Z (point s x))‖^2
  have hf : Continuous f := by
    have h := hd.continuous
    unfold f
    fun_prop
  have hg : Continuous g := by
    have h := amplitude_continuous T ht s
    have hp : Continuous (point s) := by
      cases s <;> unfold point <;> simp <;> fun_prop
    exact (h.comp (hZ.comp hp)).norm.pow 2
  have hfi : Continuous (fun x => f (k*x)) := by fun_prop
  have hgi : Continuous (fun x => 2 * g x) := by fun_prop
  have hsum := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hA (hfi.intervalIntegrable _ _)
    ((hgi.add (continuous_const (y := C))).intervalIntegrable _ _) hpt
  change (∫ x in (0:ℝ)..A, f (k*x)) ≤ ∫ x in (0:ℝ)..A, 2*g x + C at hsum
  rw [intervalIntegral.integral_add (hgi.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul] at hsum
  have hm := mul_le_mul_of_nonneg_left hsum hk.le
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left, mul_zero] at hm
  have hbound := hE.trans_le hm
  change Real.exp D < k*(2 * sideError A Z T s + A*C) at hbound
  unfold C at hbound
  linarith [mul_le_mul_of_nonneg_left (side_le_split hA Z T s) hk.le]

/-- A convenient consequence when the kernel error is small. -/
theorem split_lower
    (hM : 1 ≤ M) (hD : 4 ≤ D) (hc : 1/M^2 ≤ c) (hq : 1 ≤ q)
    (hk : 0 < k) (hk' : k ≤ M) (hA : 0 ≤ A)
    (hlen : (1+2*D) * Real.exp (2048*M^2) + 1 ≤ k*A)
    (hδ : 0 ≤ δ) (hs : δ ≤ 1/10) (hZ : Continuous Z)
    (hkern : ∀ x ∈ Icc (-A) A, ∀ y ∈ Icc (-A) A,
      ‖inner ℂ (Z x) (Z y) - ideal q c k x y‖ ≤ δ^2)
    (hsmall : 2*k*A*Real.exp (c*(k*A)^2)*δ^2 ≤ 1)
    (T : Bool → E →ₗ[ℂ] G) (ht : ∀ y, ‖T true y‖^2 + ‖T false y‖^2 = ‖y‖^2) :
    Real.exp D / (4*M) < splitError A Z T := by
  have h := all_effects hM hD hc hq hk hA hlen hδ hs hZ hkern T ht
  have hne : 0 ≤ splitError A Z T := by
    apply le_trans _ (side_le_split hA Z T true)
    exact intervalIntegral.integral_nonneg hA fun _ _ => sq_nonneg _
  rw [div_lt_iff₀ (by linarith : 0 < 4*M)]
  linarith [Real.add_one_le_exp D, mul_le_mul_of_nonneg_right hk' hne]

/-- Only the correct-sign part of the true error is needed for a lower bound. -/
def retainedLoss (A : ℝ) (Y : Bool → ℝ → E) (T : Bool → E →ₗ[ℂ] G) (s : Bool) :=
  ∫ x : ℝ in 0..A, ‖T s (Y s (point s x))‖^2

def wrongMass (A : ℝ) (Y : Bool → ℝ → E) (s : Bool) :=
  ∫ x : ℝ in 0..A, ‖Y (!s) (point s x)‖^2

lemma split_major (hA : 0 ≤ A) (Y : Bool → ℝ → E) (hY : ∀ s, Continuous (Y s))
    (T : Bool → E →ₗ[ℂ] G) (ht : ∀ y, ‖T true y‖^2 + ‖T false y‖^2 = ‖y‖^2) (s : Bool) :
    sideError A (Y true + Y false) T s ≤
      2*retainedLoss A Y T s + 2*wrongMass A Y s := by
  have hp : Continuous (point s) := by
    cases s <;> unfold point <;> simp <;> fun_prop
  have hh := amplitude_continuous T ht s
  have hf := (hh.comp (((hY true).add (hY false)).comp hp)).norm.pow 2
  have hg := (hh.comp ((hY s).comp hp)).norm.pow 2
  have hr := ((hY (!s)).comp hp).norm.pow 2
  have hg' : Continuous (fun x => 2 * ‖T s (Y s (point s x))‖^2) := continuous_const.mul hg
  have hr' : Continuous (fun x => 2 * ‖Y (!s) (point s x)‖^2) := continuous_const.mul hr
  unfold retainedLoss wrongMass sideError
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hg'.intervalIntegrable _ _)
      (hr'.intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on hA (hf.intervalIntegrable _ _)
    ((hg'.add hr').intervalIntegrable _ _) ?_
  intro x _
  have ha : ∀ u v : E, ‖T s (u+v)‖^2 ≤ 2*‖T s u‖^2 + 2*‖v‖^2 := by
    intro u v
    have hv : ‖T s v‖^2 ≤ ‖v‖^2 := by
      cases s <;> nlinarith [ht v, sq_nonneg ‖T true v‖, sq_nonneg ‖T false v‖]
    rw [map_add]
    nlinarith [sq_nonneg (‖T s u‖ - ‖T s v‖),
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (T s u) (T s v)) 2]
  simp only [Pi.add_apply]
  cases s
  · rw [add_comm (Y true _) (Y false _)]
    exact ha _ _
  · exact ha _ _

/-- Uniform bound on the true measurement loss. The two assumed mass bounds
can be supplied by integrating over the whole line, since the integrands
are nonnegative. -/
theorem true_loss {H e : ℝ}
    (hM : 1 ≤ M) (hD : 4 ≤ D) (hc : 1/M^2 ≤ c) (hq : 1 ≤ q)
    (hk : 0 < k) (hk' : k ≤ M) (hA : 0 ≤ A)
    (hlen : (1+2*D) * Real.exp (2048*M^2) + 1 ≤ k*A)
    (hδ : 0 ≤ δ) (hs : δ ≤ 1/10)
    (Y : Bool → ℝ → E) (hY : ∀ s, Continuous (Y s))
    (hkern : ∀ x ∈ Icc (-A) A, ∀ y ∈ Icc (-A) A,
      ‖inner ℂ ((Y true + Y false) x) ((Y true + Y false) y) - ideal q c k x y‖ ≤ δ^2)
    (hsmall : 2*k*A*Real.exp (c*(k*A)^2)*δ^2 ≤ 1)
    (T : Bool → E →ₗ[ℂ] G) (ht : ∀ y, ‖T true y‖^2 + ‖T false y‖^2 = ‖y‖^2)
    (hH : wrongMass A Y true + wrongMass A Y false ≤ H)
    (he : retainedLoss A Y T true + retainedLoss A Y T false ≤ e) :
    Real.exp D / (8*M) - H < e := by
  have h := split_lower hM hD hc hq hk hk' hA hlen hδ hs ((hY true).add (hY false))
    hkern hsmall T ht
  unfold splitError at h
  rw [show Real.exp D / (8*M) = Real.exp D / (4*M) / 2 by ring]
  linarith [split_major hA Y hY T ht true, split_major hA Y hY T ht false]

end Variance.Detection
end
