module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace Variance.Frame

open Real Set
variable {a b c d m n e h x y r s t u : ℝ}

/-- Symmetric bilinear form with upper triangle (m,e,n). -/
def form (m e n x y r s : ℝ) := m*x*r + e*(x*s+y*r) + n*y*s

def sqForm (m e n x y : ℝ) := form m e n x y x y

lemma symmetric (m e n x y r s : ℝ) : form m e n x y r s = form m e n r s x y := by
  unfold form
  ring

/-- The real and imaginary transition components of a Hermitian pair
are the rows (a,b),(c,d). -/
def invertX (a b c d t u : ℝ) := (d*t-c*u)/(a*d-b*c)
def invertY (a b c d t u : ℝ) := (a*u-b*t)/(a*d-b*c)

lemma invert (hg : a*d-b*c ≠ 0) (t u : ℝ) :
    let x := invertX a b c d t u
    let y := invertY a b c d t u
    x*a+y*c = t ∧ x*b+y*d = u := by
  dsimp only [invertX,invertY]
  constructor <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hg] <;> ring

lemma zero_cross (A B C : ℝ) :
    ∃ t u : ℝ, t^2+u^2 = 1 ∧ C*(t^2-u^2)+(B-A)*t*u = 0 := by
  let f := fun q : ℝ => C*(1-q^2)+(B-A)*q
  have hf : Continuous f := by unfold f; fun_prop
  have hz : ∃ q : ℝ, f q = 0 := by
    have he : f (-1) = -f 1 := by unfold f; ring
    rcases le_total 0 (f 1) with h | h
    · obtain ⟨q,_,hq⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1)
        hf.continuousOn (show 0 ∈ Icc (f (-1)) (f 1) from ⟨by linarith,h⟩)
      exact ⟨q,hq⟩
    · obtain ⟨q,_,hq⟩ := intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1)
        hf.continuousOn (show 0 ∈ Icc (f 1) (f (-1)) from ⟨h,by linarith⟩)
      exact ⟨q,hq⟩
  obtain ⟨q,hq⟩ := hz
  have hp : 0 < 1+q^2 := by positivity
  let t := (sqrt (1+q^2))⁻¹
  have ht : t^2*(1+q^2) = 1 := by
    unfold t
    rw [inv_pow, sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  refine ⟨t,t*q,?_,?_⟩
  · linarith only [ht]
  · rw [show C*(t^2-(t*q)^2)+(B-A)*t*(t*q) = t^2*f q by unfold f; ring,hq,mul_zero]

lemma orthogonal_axes (m e n x y r s : ℝ) :
    ∃ t u : ℝ, t^2+u^2 = 1 ∧
      form m e n (t*x+u*r) (t*y+u*s) (-u*x+t*r) (-u*y+t*s) = 0 := by
  obtain ⟨t,u,ht,hc⟩ := zero_cross (sqForm m e n x y) (sqForm m e n r s) (form m e n x y r s)
  refine ⟨t,u,ht,?_⟩
  unfold sqForm form at hc
  unfold form
  linear_combination hc

/-- Two rows with unit gains, diagonal real second moments, smaller first. -/
structure Axes (a b c d m e n x y r s t u : ℝ) : Prop where
  unit : t^2+u^2 = 1
  fstRe : x*a+y*c = t
  fstIm : x*b+y*d = u
  sndRe : r*a+s*c = -u
  sndIm : r*b+s*d = t
  mixed : form m e n x y r s = 0
  sorted : sqForm m e n x y ≤ sqForm m e n r s

theorem axes (hg : a*d-b*c ≠ 0) (m e n : ℝ) :
    ∃ x y r s t u : ℝ, Axes a b c d m e n x y r s t u := by
  let X := invertX a b c d 1 0
  let Y := invertY a b c d 1 0
  let R := invertX a b c d 0 1
  let S := invertY a b c d 0 1
  have hx : X*a+Y*c = 1 ∧ X*b+Y*d = 0 := invert hg 1 0
  have hr : R*a+S*c = 0 ∧ R*b+S*d = 1 := invert hg 0 1
  obtain ⟨t,u,ht,hc⟩ := orthogonal_axes m e n X Y R S
  let x := t*X+u*R
  let y := t*Y+u*S
  let r := -u*X+t*R
  let s := -u*Y+t*S
  have hx₁ : x*a+y*c = t := by unfold x y; linear_combination t*hx.1+u*hr.1
  have hx₂ : x*b+y*d = u := by unfold x y; linear_combination t*hx.2+u*hr.2
  have hr₁ : r*a+s*c = -u := by unfold r s; linear_combination -u*hx.1+t*hr.1
  have hr₂ : r*b+s*d = t := by unfold r s; linear_combination -u*hx.2+t*hr.2
  rcases le_total (sqForm m e n x y) (sqForm m e n r s) with h | h
  · exact ⟨x,y,r,s,t,u,ht,hx₁,hx₂,hr₁,hr₂,hc,h⟩
  · refine ⟨r,s,-x,-y,-u,t,?_,hr₁,hr₂,?_,?_,?_,?_⟩
    · nlinarith
    · linarith
    · linarith
    · change form m e n x y r s = 0 at hc
      rw [symmetric]
      unfold form at hc ⊢
      linarith
    · unfold sqForm form at h ⊢
      linarith

variable (ax : Axes a b c d m e n x y r s t u)

include ax in
lemma Axes.det : (x*s-y*r)*(a*d-b*c) = 1 := by
  calc
    _ = (x*a+y*c)*(r*b+s*d) - (x*b+y*d)*(r*a+s*c) := by ring
    _ = _ := by rw [ax.fstRe,ax.fstIm,ax.sndRe,ax.sndIm]; nlinarith [ax.unit]

include ax in
lemma Axes.length :
    (x^2+y^2+r^2+s^2)*(a*d-b*c)^2 = a^2+b^2+c^2+d^2 := by
  have h₁ : x*(a*d-b*c) = t*d-u*c := by linear_combination d*ax.fstRe - c*ax.fstIm
  have h₂ : y*(a*d-b*c) = u*a-t*b := by linear_combination a*ax.fstIm - b*ax.fstRe
  have h₃ : r*(a*d-b*c) = -u*d-t*c := by linear_combination d*ax.sndRe - c*ax.sndIm
  have h₄ : s*(a*d-b*c) = t*a+u*b := by linear_combination a*ax.sndIm - b*ax.sndRe
  rw [show (x^2+y^2+r^2+s^2)*(a*d-b*c)^2 =
      (x*(a*d-b*c))^2+(y*(a*d-b*c))^2+(r*(a*d-b*c))^2+(s*(a*d-b*c))^2 by ring,
    h₁,h₂,h₃,h₄]
  linear_combination (a^2+b^2+c^2+d^2)*ax.unit

lemma subtract_gain (a b c d m e n x y r s : ℝ) :
    form (m-(a^2+b^2)) (e-(a*c+b*d)) (n-(c^2+d^2)) x y r s =
      form m e n x y r s - ((x*a+y*c)*(r*a+s*c)+(x*b+y*d)*(r*b+s*d)) := by
  unfold form
  ring

lemma covariance_det (A B C x y r s : ℝ) :
    form A C B x y x y * form A C B r s r s - (form A C B x y r s)^2 =
    (x*s-y*r)^2*(A*B-C^2) := by
  unfold form
  ring

include ax in
theorem Axes.residual :
    (sqForm m e n x y-1)*(sqForm m e n r s-1)*(a*d-b*c)^2 =
      (m-(a^2+b^2))*(n-(c^2+d^2))-(e-(a*c+b*d))^2 := by
  have h := covariance_det (m-(a^2+b^2)) (n-(c^2+d^2)) (e-(a*c+b*d)) x y r s
  rw [subtract_gain,subtract_gain,subtract_gain,ax.fstRe,ax.fstIm,ax.sndRe,ax.sndIm,
    ax.mixed,show t*t+u*u = 1 by nlinarith [ax.unit],
    show -u * -u + t*t = 1 by nlinarith [ax.unit],
    show t * -u + u*t = 0 by ring, sub_zero, zero_pow (by decide),sub_zero] at h
  unfold sqForm
  rw [h,mul_right_comm, ← mul_pow,ax.det,one_pow,one_mul]

/-- Squaring a strictly negative determinant gap only after checking
the sign of both sides. -/
lemma area_margin {g A B C D : ℝ} (hp : 0 < h) (hg : g ≤ 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hgap : h+A+B ≤ 2*g)
    (hd : D*g^2 = A*B-C^2) : D ≤ (1-h/2)^2 := by
  have h₁ : 0 < g := by linarith
  have h₂ : A+B ≤ 2*g*(1-h/2) := by nlinarith
  have h₃ := pow_le_pow_left₀ (add_nonneg ha hb) h₂ 2
  apply le_of_mul_le_mul_right _ (by positivity : 0 < g^2)
  linarith only [h₃,hd,sq_nonneg (A-B),sq_nonneg C]

include ax in
lemma Axes.area_bound (hp : 0 < h)
    (ha : a^2+b^2 ≤ m) (hb : c^2+d^2 ≤ n) (hs : m+n ≤ 1)
    (hgap : h+m+n ≤ (a-d)^2+(b+c)^2) :
    (sqForm m e n x y-1)*(sqForm m e n r s-1) ≤ (1-h/2)^2 := by
  have hg : -(a*d-b*c) ≤ 1 := by nlinarith [sq_nonneg (a+d),sq_nonneg (b-c)]
  apply area_margin hp hg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) _ (C := e-(a*c+b*d))
  · rw [neg_sq, ax.residual]
  · nlinarith

include ax in
lemma Axes.row_bound (hp : 0 < h)
    (ha : a^2+b^2 ≤ m) (hb : c^2+d^2 ≤ n) (hs : m+n ≤ 1)
    (hgap : h+m+n ≤ (a-d)^2+(b+c)^2) :
    x^2+y^2+r^2+s^2 ≤ 4/h^2 := by
  have hg : h ≤ 2 * -(a*d-b*c) := by nlinarith
  have h₂ := pow_le_pow_left₀ hp.le hg 2
  rw [le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ x^2+y^2+r^2+s^2 by positivity)
  linarith only [ax.length,he,ha,hb,hs]

end Variance.Frame
end
