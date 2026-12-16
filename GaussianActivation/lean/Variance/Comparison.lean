module

public import Variance.Budget
public import Variance.Cutoff
public import Variance.Detection
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace Variance.Comparison

open Variance.Normal Real MeasureTheory Set Cutoff
variable {a y r j d v z M : ℝ}

def envelope (a : ℝ) (χ : ℝ → ℝ) (t : ℝ) :=
  sqrt (sqrt (2*π)) * χ t * exp ((1+a)*t^2/4)

def weight (a : ℝ) (χ : ℝ → ℝ) (q : ℝ) :=
  χ q ^ 2 * exp (a*q^2/2)

def kernel (B : ℝ → ℝ) (y z k b : ℝ) :=
  exp (-(1+z)*k^2/2) *
    ∫ q, density 1 q * B (q-k) * B (q+k) * density y (b-q)

def full (a z r k b : ℝ) :=
  (sqrt r)⁻¹ * exp ((a-z)*k^2/2 + a*b^2/(2*r))

lemma envelope_cancel (a : ℝ) (χ : ℝ → ℝ) (q k : ℝ) :
    density 1 q * envelope a χ (q-k) * envelope a χ (q+k) =
      χ (q-k) * χ (q+k) * exp (a*q^2/2 + (1+a)*k^2/2) := by
  let c := sqrt (sqrt (2*π))
  have hc : (sqrt (2*π))⁻¹ * c * c = 1 := by
    rw [mul_assoc, ← sq, sq_sqrt (sqrt_nonneg _), inv_mul_cancel₀ (by positivity)]
  let d : ℝ := -(1/(2*1))*q^2
  let u := (1+a)*(q-k)^2/4
  let w := (1+a)*(q+k)^2/4
  have he : a*q^2/2 + (1+a)*k^2/2 = d+u+w := by unfold d u w; ring
  rw [he, exp_add, exp_add, density, envelope, envelope, mul_one]
  change (sqrt (2*π))⁻¹ * exp d * (c * _ * exp u) * (c * _ * exp w) = _
  linear_combination (χ (q-k)*χ (q+k)*exp d*exp u*exp w) * hc

lemma envelope_mass (a : ℝ) (χ : ℝ → ℝ) (q : ℝ) :
    density 1 q * (envelope a χ q)^2 = weight a χ q := by
  simpa only [sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div,
    weight, sq (χ _), sq (envelope _ _ _), mul_assoc] using envelope_cancel a χ q 0

lemma diagonal (a y z : ℝ) (χ : ℝ → ℝ) (x : ℝ) :
    kernel (envelope a χ) y z 0 x = Sign.score (weight a χ) y x := by
  simp only [kernel, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, exp_zero, one_mul,
    sub_zero, add_zero, Sign.score]
  simp only [mul_assoc (density 1 _) (envelope _ _ _) (envelope _ _ _), ← sq, envelope_mass]

lemma complete_density (hy : 0 < y) (hr : 0 < r) (he : r = 1-a*y) (q b : ℝ) :
    exp (a*q^2/2) * density y (b-q) =
      (sqrt r)⁻¹ * exp (a*b^2/(2*r)) * density (y/r) (q-b/r) := by
  have hs : (sqrt r)⁻¹ * (sqrt (2*π*(y/r)))⁻¹ = (sqrt (2*π*y))⁻¹ := by
    rw [← mul_inv, ← sqrt_mul hr.le, show r*(2*π*(y/r)) = 2*π*y by field_simp]
  have ht : a*q^2/2 + -(1/(2*y))*(b-q)^2 =
      a*b^2/(2*r) + -(1/(2*(y/r)))*(q-b/r)^2 := by
    field_simp
    rw [he]
    ring
  rw [density, density, mul_left_comm (exp _), ← exp_add, ht, mul_mul_mul_comm, hs, ← exp_add]

lemma exact_kernel (hy : 0 < y) (hr : 0 < r) (he : r = 1-a*y)
    (χ : ℝ → ℝ) (z k b : ℝ) :
    kernel (envelope a χ) y z k b =
      full a z r k b * ∫ q, surviving χ k (y/r) (b/r) q := by
  rw [kernel, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext q
  rw [envelope_cancel, exp_add, full, exp_add, surviving]
  have h := complete_density hy hr he q b
  have he' : exp ((a-z)*k^2/2) = exp (-(1+z)*k^2/2) * exp ((1+a)*k^2/2) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he']
  linear_combination
    (χ (q-k) * χ (q+k) * exp (-(1+z)*k^2/2) * exp ((1+a)*k^2/2)) * h

def difference (j x u : ℝ) := (u-x)/(2*j)

def center (x u : ℝ) := (x+u)/2

lemma exponent (hd : d = (a-z)/(2*j^2)) (hv : v = (a/r-(a-z)/j^2)/4)
    (x u : ℝ) :
    (a-z)*(difference j x u)^2/2 + a*(center x u)^2/(2*r) =
    d*(x^2+u^2)/2 + v*(x+u)^2/2 := by
  rw [hd, hv, difference, center]
  ring

lemma match_ideal (hd : d = (a-z)/(2*j^2)) (hv : v = (a/r-(a-z)/j^2)/4)
    (hv' : 0 < v) (x u : ℝ) :
    (full a z r (difference j x u) (center x u) : ℂ) =
    Detection.ideal (1/sqrt (sqrt r)) (d/v) (sqrt v) x u := by
  rw [Detection.ideal, Detection.amplitude, Detection.amplitude,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [full, exponent hd hv, ← mul_add, mul_pow, sq_sqrt hv'.le, mul_pow, sq_sqrt hv'.le,
    mul_pow, sq_sqrt hv'.le, mul_mul_mul_comm (1/_), ← sq, div_pow, one_pow, sq_sqrt
      (sqrt_nonneg _), one_div, ← exp_add, mul_assoc, ← exp_add]
  congr 2
  field_simp

open Scales Budget

lemma full_bound (h : 10000 ≤ M) (hr : 1/M ≤ r)
    (hd : d = (a-z)/(2*j^2)) (hv : v = (a/r-(a-z)/j^2)/4) (hd' : d ≤ M) (hv' : v ≤ M)
    {x u : ℝ} (hx : |x| ≤ radius M) (hu : |u| ≤ radius M) :
    full a z r (difference j x u) (center x u) ≤ exp (slack M) := by
  rw [full, exponent hd hv]
  exact (mul_le_mul_of_nonneg_right (Budget.inv_sqrt h hr) (exp_pos _).le).trans
    (exponent_bound h hd' hv' hx hu)

/-- Uncut comparison on the square where the finite Gram transfer is used. -/
theorem approximate_ideal (h : 10000 ≤ M) (hr : 1/M ≤ r) (hj : 1/M ≤ j)
    (hy : 0 < y) (ht : 1/M ≤ y/r) (ht' : y/r ≤ M)
    (he : r = 1-a*y)
    (hd : d = (a-z)/(2*j^2)) (hv : v = (a/r-(a-z)/j^2)/4) (hd' : d ≤ M) (hv' : v ≤ M)
    (hp : 0 < v) {χ : ℝ → ℝ} (hc : Profile (slitWidth M) (cutoff M) χ)
    {x u : ℝ} (hx : |x| ≤ radius M) (hu : |u| ≤ radius M)
    {g : ℂ} (hg : ‖g - (kernel (envelope a χ) y z (difference j x u) (center x u) : ℂ)‖ ≤
      error M) :
    ‖g - Detection.ideal (1/sqrt (sqrt r)) (d/v) (sqrt v) x u‖ ≤ exp (-(cutoff M)^2/(32*M)) := by
  have hm : 0 < M := by linarith
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  let k := difference j x u
  let b := center x u
  let K := full a z r k b
  let J := ∫ q, surviving χ k (y/r) (b/r) q
  have hL : 0 ≤ cutoff M/2 := by linarith [cutoff_ge M]
  have hε : 0 ≤ slitWidth M := (exp_pos _).le
  have hk : |b/r| + |k| + cutoff M/2 ≤ cutoff M := geometry h hr hj hx hu
  obtain ⟨hj₀,hj₁⟩ := retained_weight hc (by positivity : 0 < y/r) hε hL hk
  have hj₂ : 1-J ≤ exp (-7*slack M) := hj₁.trans (max_error h ht ht')
  have hK : 0 ≤ K := by unfold K full; positivity
  rw [← match_ideal hd hv hp]
  rw [exact_kernel hy hrp he] at hg
  have hbound : ‖((K * J : ℝ) : ℂ) - (K:ℂ)‖ ≤ exp (slack M)*exp (-7*slack M) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show K*J - K = -(K*(1-J)) by ring, abs_neg, abs_of_nonneg (mul_nonneg hK hj₀)]
    exact mul_le_mul (full_bound h hr hd hv hd' hv' hx hu) hj₂ hj₀ (exp_pos _).le
  have ht' := dist_triangle g ((K*J : ℝ) : ℂ) (K:ℂ)
  simp only [dist_eq_norm] at ht'
  exact ht'.trans
    ((add_le_add hg hbound).trans (tolerance_finish h))

end Variance.Comparison
end
