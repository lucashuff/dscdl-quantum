module

public import GaussianActivation.Environment
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace GaussianActivation.Schmidt
open Real MeasureTheory Fixed
open scoped InnerProductSpace ComplexConjugate

/-- Positions in this section are half the vacuum-I quadrature.
In particular a two-dimensional unit displacement is one coherent unit. -/
def bell2 (t : ℝ) (u x : Point) := Real.exp (-t*sq (x-u))

def wave (v : ℝ) (u x : Point) := Real.sqrt (2/(π*v)) * bell2 v⁻¹ u x

lemma bell2_split (t : ℝ) (u x : Point) :
    bell2 t u x = Real.exp (-t*(x.1-u.1)^2) * Real.exp (-t*(x.2-u.2)^2) := by
  rw [bell2,← Real.exp_add]
  simp only [sq,Prod.fst_sub,Prod.snd_sub,mul_add]

lemma bell2_integrable {t : ℝ} (ht : 0 < t) (u : Point) : Integrable (bell2 t u) := by
  have hi (a : ℝ) : Integrable (fun x : ℝ => Real.exp (-t*(x-a)^2)) := by
    simpa only [sub_eq_add_neg] using (integrable_exp_neg_mul_sq ht).comp_add_right (-a)
  convert (hi u.1).mul_prod (hi u.2) using 1
  funext x
  exact bell2_split t u x

lemma bell2_integral {t : ℝ} (ht : 0 < t) (u : Point) :
    ∫ x, bell2 t u x = π/t := by
  have hi (a : ℝ) : ∫ x : ℝ, Real.exp (-t*(x-a)^2) = Real.sqrt (π/t) := by
    simp only [sub_eq_add_neg]
    rw [integral_add_right_eq_self (fun x : ℝ => Real.exp (-t*x^2)),integral_gaussian]
  simp_rw [bell2_split]
  rw [MeasureTheory.Measure.volume_eq_prod,integral_prod_mul
    (fun x : ℝ => Real.exp (-t*(x-u.1)^2)) (fun x : ℝ => Real.exp (-t*(x-u.2)^2)),
    hi,hi,← pow_two,Real.sq_sqrt (by positivity)]

lemma bell_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q x : Point) :
    bell2 a p x * bell2 b q x =
      Real.exp (-(a*b)/(a+b)*sq (p-q)) *
        bell2 (a+b) ((a+b)⁻¹ • (a • p + b • q)) x := by
  rw [bell2,bell2,bell2,← Real.exp_add,← Real.exp_add]
  congr 1
  simp only [sq,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
    Prod.snd_add,smul_eq_mul]
  field_simp
  ring

lemma wave_nonneg (v : ℝ) (u x : Point) : 0 ≤ wave v u x := by
  unfold wave bell2; positivity

lemma wave_continuous (v : ℝ) (u : Point) : Continuous (wave v u) := by
  unfold wave bell2 sq
  fun_prop

lemma wave_mul {v : ℝ} (hv : 0 < v) (u w x : Point) :
    wave v u x * wave v w x =
      (2/(π*v)*Real.exp (-sq (u-w)/(2*v))) *
        bell2 (v⁻¹+v⁻¹) ((v⁻¹+v⁻¹)⁻¹ • (v⁻¹ • u + v⁻¹ • w)) x := by
  rw [wave,wave,mul_mul_mul_comm,← pow_two,Real.sq_sqrt (by positivity),
    bell_product (inv_pos.mpr hv) (inv_pos.mpr hv),mul_assoc]
  rw [show -(v⁻¹*v⁻¹)/(v⁻¹+v⁻¹)*sq (u-w) = -sq (u-w)/(2*v) by field_simp; ring]

lemma overlap_integrable {v : ℝ} (hv : 0 < v) (u w : Point) :
    Integrable (fun x => wave v u x * wave v w x) := by
  simp_rw [wave_mul hv]
  exact (bell2_integrable (by positivity) _).const_mul _

lemma overlap {v : ℝ} (hv : 0 < v) (u w : Point) :
    (∫ x, wave v u x * wave v w x) = Real.exp (-sq (u-w)/(2*v)) := by
  simp_rw [wave_mul hv]
  rw [integral_const_mul,bell2_integral (by positivity)]
  field_simp
  ring

lemma overlap_coherent (x y : Point) :
    (∫ u, wave 1 x u * wave 1 y u) = coherent x y := by
  rw [overlap one_pos,mul_one,coherent]

lemma wave_unit {v : ℝ} (hv : 0 < v) (x : Point) :
    (∫ u, wave v x u * wave v x u) = 1 := by
  rw [overlap hv]
  simp [sq]

/-- Conditional environmental center given the position value x. -/
def h (z : ℝ) (D r x : Point) := env (gamma z / nu z) D r x
def kernel (z : ℝ) (D r s x y : Point) :=
  wave (nu z) r x * wave (nu z) s y *
    Real.exp (-nu z*sq (h z D r x - h z D s y)/2)

lemma same_position (z : ℝ) (D r s x : Point) :
    h z D r x - h z D s x = act D (r-s) - (gamma z / nu z) • (r-s) := by
  unfold h env
  rw [act_sub]
  simp only [smul_sub]
  abel

lemma length_diff (D u : Point) (c : ℝ) :
    sq (act D u - c • u) = (sq D - 2*c*D.1 + c^2)*sq u := by
  simp only [sq,act_fst,act_snd,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

lemma trace_formula {z : ℝ} (hz : 0 < z) (hu : z < 1) (D r s : Point) :
    (∫ x, kernel z D r s x x) =
      Real.exp (-(nu z*(1+sq D)-2*gamma z*D.1)*sq (r-s)/2) := by
  have hv := nu_pos hz hu
  simp only [kernel,same_position,length_diff,integral_mul_const,overlap hv,← Real.exp_add]
  congr 1
  field_simp
  linear_combination sq (r-s) * Fixed.pure hz hu

theorem trace_input {w : ℝ} (hw : 0 < w) (r s : Point) :
    (∫ x, kernel (ratio w) (shiftD w) r s x x) = inputOverlap w r s := by
  obtain ⟨hz,hu⟩ := ratio_range hw
  rw [trace_formula hz hu,overlap_scale hw,inputOverlap]

end GaussianActivation.Schmidt

namespace GaussianActivation.Schmidt
open Real MeasureTheory Fixed
open scoped InnerProductSpace ComplexConjugate

def dens (a : ℝ) (b x : Point) := (a/π)*bell2 a b x

lemma square_affine {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (c : ℝ) (b x u : Point) :
    -a * sq (x-b) + -t * sq (u + c • (x-b)) =
      -(a*t)/(a+t*c^2)*sq u +
       -(a+t*c^2)*sq (x - (b - (t*c/(a+t*c^2)) • u)) := by
  have hd : 0 < a+t*c^2 := by positivity
  simp only [sq,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp
  ring

lemma smooth {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (c : ℝ) (b u : Point) :
    (∫ x, dens a b x * Real.exp (-t * sq (u+c • (x-b)))) =
      a/(a+t*c^2) * Real.exp (-(a*t)/(a+t*c^2)*sq u) := by
  have hd : 0 < a+t*c^2 := by positivity
  have hh (x : Point) : dens a b x * Real.exp (-t * sq (u+c • (x-b))) =
      (a/π * Real.exp (-(a*t)/(a+t*c^2)*sq u)) *
        bell2 (a+t*c^2) (b - (t*c/(a+t*c^2)) • u) x := by
    rw [dens,bell2,bell2,mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add,square_affine ha ht]
  simp_rw [hh]
  rw [integral_const_mul,bell2_integral hd]
  field_simp

lemma smooth_twice {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (c : ℝ) (b d u : Point) :
    (∫ x, ∫ y, dens a b x * dens a d y *
        Real.exp (-t * sq (u+c • (x-b)-c • (y-d)))) =
      a/(a+2*t*c^2) * Real.exp (-(a*t)/(a+2*t*c^2)*sq u) := by
  have hd : 0 < a+t*c^2 := by positivity
  let t' := a*t/(a+t*c^2)
  have ht' : 0 < t' := by unfold t'; positivity
  have hinner (x : Point) :
      (∫ y, dens a b x * dens a d y * Real.exp (-t*sq (u+c • (x-b)-c • (y-d)))) =
        a/(a+t*c^2) * (dens a b x * Real.exp (-t'*sq (u+c • (x-b)))) := by
    simp_rw [mul_assoc,sub_eq_add_neg (u+c • (x-b)),← neg_smul c]
    rw [integral_const_mul,smooth ha ht,neg_sq]
    unfold t'
    rw [neg_div,mul_left_comm]
  simp_rw [hinner]
  rw [integral_const_mul,smooth ha ht',← mul_assoc]
  have hx : a/(a+t*c^2) * (a/(a+t'*c^2)) = a/(a+2*t*c^2) := by
    unfold t'
    field_simp
    ring
  have hv : -(a*t')/(a+t'*c^2) = -(a*t)/(a+2*t*c^2) := by
    unfold t'
    field_simp
    ring
  rw [hx,hv]

def prec (z : ℝ) := 1+(nu z)⁻¹
def middle (z : ℝ) (r p : Point) := r + (prec z)⁻¹ • (p-r)

lemma prec_pos {z : ℝ} (hz : 0 < z) (hu : z < 1) : 0 < prec z := by
  have := nu_pos hz hu
  unfold prec
  positivity

lemma weight {z : ℝ} (hz : 0 < z) (hu : z < 1) :
    q0 z * nu z * prec z = 2 := by
  have hν := nu_pos hz hu
  rw [prec,mul_add,mul_one,mul_inv_cancel_right₀ hν.ne',q0,nu]
  rw [mul_div_cancel₀ _ (sq_gap hz hu).ne']
  ring

lemma midpoint {z : ℝ} (hz : 0 < z) (hu : z < 1) (D r p x : Point) :
    h z D r x = env z D r p + (gamma z / nu z) • (x - middle z r p) := by
  have h1 : gamma z / nu z * (prec z)⁻¹ = z := by
    have ht : q0 z * nu z * prec z = 2 := weight hz hu
    have hn := nu_pos hz hu
    have hp := prec_pos hz hu
    rw [← div_eq_mul_inv,div_right_comm,div_eq_iff hn.ne',div_eq_iff hp.ne']
    have hg : gamma z = z*(q0 z)⁻¹*2 := by unfold gamma q0; ring
    rw [hg]
    have hq : 0 < q0 z := sq_gap hz hu
    field_simp
    linear_combination -ht
  rw [h,env,env,middle,sub_add_eq_sub_sub,smul_sub _ (x-r),smul_smul,h1]
  abel

lemma weight_identity {z : ℝ} (hz : 0 < z) (hu : z < 1) (r p x : Point) :
    wave 1 p x * wave (nu z) r x =
      Real.sqrt (nu z)*amp z r p * dens (prec z) (middle z r p) x := by
  have hν := nu_pos hz hu
  have hp := prec_pos hz hu
  have hw := weight hz hu
  have hs : (1+(nu z)⁻¹)⁻¹ • ((1:ℝ) • p + (nu z)⁻¹ • r) = middle z r p := by
    apply smul_right_injective Point hp.ne'
    change prec z • ((prec z)⁻¹ • ((1:ℝ) • p + (nu z)⁻¹ • r)) = prec z • middle z r p
    rw [smul_inv_smul₀ hp.ne',middle,smul_add,smul_inv_smul₀ hp.ne',prec,add_smul,one_smul,one_smul]
    abel
  have hh : -(1*(nu z)⁻¹)/(1+(nu z)⁻¹)*sq (p-r) = -q0 z*sq (p-r)/2 := by
    change -(1*(nu z)⁻¹)/prec z * _ = _
    field_simp
    linear_combination sq (p-r) * hw
  have hd : Real.sqrt (2/(π*1))*Real.sqrt (2/(π*nu z)) =
      Real.sqrt (nu z)*q0 z*(prec z/π) := by
    apply (sq_eq_sq₀ (by positivity) (by have : 0 < q0 z := sq_gap hz hu; positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_pow,mul_pow,
      Real.sq_sqrt hν.le]
    field_simp
    linear_combination -(2 + q0 z * nu z * prec z) * hw
  rw [wave,wave,inv_one,mul_mul_mul_comm,hd,bell_product one_pos (inv_pos.mpr hν),hs,hh]
  unfold amp dens prec
  ring

lemma variance_identity {z : ℝ} (hz : 0 < z) (hu : z < 1) :
    prec z + 2*(nu z/2)*(gamma z / nu z)^2 = prec z * nu z := by
  have hν := nu_pos hz hu
  rw [prec]
  field_simp
  linear_combination -Fixed.pure hz hu

theorem probe_gram {z : ℝ} (hz : 0 < z) (hu : z < 1) (D r s p q : Point) :
    (∫ x, ∫ y, wave 1 p x * wave 1 q y * kernel z D r s x y) =
      amp z r p * amp z s q * coherent (env z D r p) (env z D s q) := by
  let c := gamma z / nu z
  have hν := nu_pos hz hu
  have hp := prec_pos hz hu
  have ht : 0 < nu z/2 := by positivity
  have he (x y : Point) :
      wave 1 p x * wave 1 q y * kernel z D r s x y =
      (Real.sqrt (nu z)*amp z r p * (Real.sqrt (nu z)*amp z s q)) *
        (dens (prec z) (middle z r p) x * dens (prec z) (middle z s q) y *
          Real.exp (-(nu z/2) * sq
            (env z D r p-env z D s q+c • (x-middle z r p)-c • (y-middle z s q)))) := by
    have hh : h z D r x - h z D s y =
        env z D r p-env z D s q+c • (x-middle z r p)-c • (y-middle z s q) := by
      rw [midpoint hz hu D r p,midpoint hz hu D s q]
      unfold c
      abel
    rw [kernel,hh,← mul_assoc,mul_mul_mul_comm (wave 1 p x),weight_identity hz hu,
      weight_identity hz hu,show ∀ s, -nu z*s/2 = -(nu z/2)*s by intro; ring]
    ring
  have hh (m : ℝ) (f : Point → Point → ℝ) : (∫ x, ∫ y, m * f x y) = m * ∫ x, ∫ y, f x y := by
    simp_rw [integral_const_mul]
  simp_rw [he]
  rw [hh,smooth_twice hp ht]
  unfold c
  rw [variance_identity hz hu,show -(prec z * (nu z/2))/(prec z*nu z) = -1/2 by
    field_simp,coherent,show ∀ a : ℝ, -1/2*a = -a/2 by intro; ring,
    mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),← pow_two,Real.sq_sqrt hν.le]
  field_simp

end GaussianActivation.Schmidt
end
