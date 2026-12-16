module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Variance.Parameters

open Real
variable {h y₀ z η y j t a d v r M : ℝ}

/-- One common numerical budget. -/
def scale (h : ℝ) := 10000 / h^4

/-- Variance of the receiver window. No added momentum noise is needed. -/
def width (h : ℝ) := h^3/64

lemma regularize (hp : 0 < h) (hh : h ≤ 1)
    (hy₀ : 0 ≤ y₀) (hyz : y₀ ≤ z) (hz : z ≤ 4/h^2)
    (hΔ : y₀*z ≤ (1-h/2)^2)
    (he : η = width h) (hey : y = η+y₀) :
    0 < η ∧ η ≤ y ∧ y ≤ 1 ∧ y*z ≤ 1-h/2 := by
  have h₁ : y₀ ≤ 1-h/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hyz hy₀]
  have h₂ : h^3 ≤ h := by
    simpa using pow_le_pow_of_le_one hp.le hh (by decide : 1 ≤ 3)
  have h₃ := (le_div_iff₀ (by positivity : 0 < h^2)).mp hz
  have h₄ : η*z ≤ h/16 := by
    rw [he,width]
    linarith only [mul_le_mul_of_nonneg_right h₃ hp.le]
  have h₅ : 0 < η := by rw [he,width]; positivity
  refine ⟨h₅,by linarith,?_,?_⟩
  · rw [hey,he,width]
    linarith
  · rw [hey,add_mul]
    nlinarith

lemma root_bounds (hy₀ : 0 ≤ y₀) (hy : y₀ ≤ y)
    (hz : 0 ≤ z) (hyz : y*z ≤ 1-h/2) (hj : (1-j)^2 ≤ y₀*z)
    (ht : t = sqrt (y*z)) :
    t^2 = y*z ∧ t ≤ 1-h/4 ∧ 1-t ≤ j := by
  have h₁ : t^2 = y*z := by rw [ht, sq_sqrt (mul_nonneg (hy₀.trans hy) hz)]
  have h₂ : 0 ≤ t := by rw [ht]; positivity
  refine ⟨h₁, by nlinarith [sq_nonneg (1-t)], ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hy hz]

lemma positive_width (hp : 0 < h) (hy : 0 < y) (hy' : y ≤ 1)
    (hj : 0 < j) (ht : t^2 = y*z) (ht' : t ≤ 1-h/4) (hjt : 1-t ≤ j)
    (htp : 0 ≤ t) (ha : a = (z+1/y)/2) (hr : r = 1-a*y)
    (hv : v = (a/r-(a-z)/j^2)/4) :
    h^2/256 ≤ v := by
  have hay : a*y = (1+t^2)/2 := by
    rw [ha,ht]
    field_simp
    ring
  have hr' : r = (1-t)*(1+t)/2 := by nlinarith
  have hrp : 0 < r := by
    rw [hr']
    have : 0 < 1-t := by linarith
    positivity
  have hru : r ≤ 1 := by nlinarith
  have hrel : (a-z)*y = r := by nlinarith
  have hrj : r/j ≤ (1+t)/2 := by
    rw [div_le_iff₀ hj, hr']
    nlinarith
  have hq : 4*v*r*y = (1+t^2)/2 - (r/j)^2 := by
    rw [← hay, hv, div_pow]
    rw [show 4*((a/r-(a-z)/j^2)/4)*r*y = a/r*r*y - ((a-z)*y)*r/j^2 by ring,
      hrel, div_mul_cancel₀ _ hrp.ne', sq r]
  have hq' : h^2/64 ≤ 4*v*r*y := by
    have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ r/j) hrj 2
    have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ h/4)
      (show h/4 ≤ 1-t by linarith) 2
    linarith only [hq,h₁,h₂]
  have hvp : 0 ≤ v := by
    by_contra! hvn
    have : 4*v*r*y < 0 := mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by linarith) hrp) hy
    nlinarith
  linarith only [hq',mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left hy.le hru).trans hy') hvp]

lemma scale_lower (hp : 0 < h) (hh : h ≤ 1) :
    10000 ≤ scale h ∧ 1 / scale h = h^4/10000 := by
  rw [scale, le_div_iff₀ (by positivity : 0 < h^4), one_div_div]
  exact ⟨by linarith [pow_le_one₀ hp.le hh (n := 4)], rfl⟩

lemma small (hp : 0 < h) (hh : h ≤ 1) :
    1/scale h ≤ width h ∧ 1/scale h ≤ h^2/256 ∧ 1/scale h ≤ h/32 := by
  rw [(scale_lower hp hh).2, width]
  have h₁ := pow_le_pow_of_le_one hp.le hh (by decide : 3 ≤ 4)
  have h₂ := pow_le_pow_of_le_one hp.le hh (by decide : 2 ≤ 4)
  have h₃ := pow_le_pow_of_le_one hp.le hh (by decide : 1 ≤ 4)
  exact ⟨by linarith [pow_nonneg hp.le 4], by linarith [pow_nonneg hp.le 4],
    by linarith [pow_nonneg hp.le 4]⟩

lemma large (hp : 0 < h) (hh : h ≤ 1) :
    4/h^2 ≤ scale h ∧ 4/h ≤ scale h ∧ 64/h^3 ≤ scale h ∧
      (64/h^3)/(h/4) ≤ scale h := by
  unfold scale
  have hp₂ := pow_le_one₀ hp.le hh (n := 2)
  have hp₃ := pow_le_one₀ hp.le hh (n := 3)
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> linarith

lemma radial (hp : 0 < h) (hy : 0 < y) (hy' : y ≤ 1)
    (hz : 0 ≤ z) (hyz : y*z ≤ 1-h/2)
    (ha : a = (z+1/y)/2) (hr : r = 1-a*y) :
    0 ≤ a ∧ a ≤ 1/y ∧ h/4 ≤ r ∧ r ≤ 1 ∧ r ≤ a-z := by
  have hay : a*y = (1+y*z)/2 := by rw [ha]; field_simp; ring
  have h₁ : 0 ≤ a := by rw [ha]; positivity
  have h₂ : a ≤ 1/y := (le_div_iff₀ hy).mpr (by linarith)
  have h₃ : (a-z)*y = r := by nlinarith
  have h₄ : 0 ≤ a-z := by linarith
  exact ⟨h₁, h₂, by linarith, by nlinarith,
    by linarith [mul_le_of_le_one_right h₄ hy']⟩

lemma spectral (hp : 0 < h) (hh : h ≤ 1) (hη : width h ≤ y)
    (ha' : a ≤ 1/y) (hr : h/4 ≤ r) :
    a ≤ scale h ∧ a/r ≤ scale h ∧ 1/r ≤ scale h := by
  have hηp : 0 < width h := by unfold width; positivity
  have h₁ : a ≤ 64/h^3 := by
    apply ha'.trans
    have he := one_div_le_one_div_of_le hηp hη
    rwa [width,one_div_div] at he
  obtain ⟨-,h₂,h₃,h₄⟩ := large hp hh
  refine ⟨h₁.trans h₃, ?_, ?_⟩
  · apply le_trans _ h₄
    exact div_le_div₀ (by positivity) h₁ (by positivity) hr
  · have he := one_div_le_one_div_of_le (show 0 < h/4 by positivity) hr
    rw [one_div_div] at he
    exact he.trans h₂

lemma propagation (hp : 0 < h) (hj : 0 < j) (hj' : j ≤ 2) (hr : h/4 ≤ r)
    (haz : r ≤ a-z) (hs : a/r ≤ M)
    (hd : d = (a-z)/(2*j^2)) (hv : v = (a/r-(a-z)/j^2)/4) (hv' : 0 ≤ v) :
    h/32 ≤ d ∧ d ≤ M ∧ v ≤ M := by
  have h₁ : 0 ≤ d := by rw [hd]; exact div_nonneg (by linarith) (by positivity)
  have h₂ : 4*v + 2*d = a/r := by rw [hd,hv]; ring
  refine ⟨?_, by linarith, by linarith⟩
  rw [hd,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (show j^2 ≤ 4 by nlinarith) hp.le]

/-- Bounds consumed by the spectral and finite receiver comparisons. -/
structure Bounds (M η a y z j r d v : ℝ) : Prop where
  big : 10000 ≤ M
  window : 1/M ≤ η
  window' : η ≤ 1
  expo : 0 ≤ a
  expo' : a ≤ M
  noise : 0 < y
  noise' : y ≤ 1
  momentum : 0 ≤ z
  momentum' : z ≤ M
  cross : 1/M ≤ j
  cross' : j ≤ 2
  rad : 1/M ≤ r
  radial : r = 1-a*y
  ratio : 1/M ≤ y/r
  ratio' : y/r ≤ M
  de : d = (a-z)/(2*j^2)
  ve : v = (a/r-(a-z)/j^2)/4
  dlow : 1/M ≤ d
  dhigh : d ≤ M
  vlow : 1/M ≤ v
  vhigh : v ≤ M

theorem calibrate (hp : 0 < h) (hh : h ≤ 1) (hy₀ : 0 ≤ y₀) (hyz : y₀ ≤ z)
    (hz : z ≤ 4/h^2) (hΔ : y₀*z ≤ (1-h/2)^2) (hj : (1-j)^2 ≤ y₀*z)
    (he : η = width h) (hey : y = η+y₀)
    (ha : a = (z+1/y)/2) (hr : r = 1-a*y)
    (hd : d = (a-z)/(2*j^2)) (hv : v = (a/r-(a-z)/j^2)/4) :
    Bounds (scale h) η a y z j r d v := by
  obtain ⟨hη,hηy,hy',hprod⟩ := regularize hp hh hy₀ hyz hz hΔ he hey
  have hy := hη.trans_le hηy
  have hzp := hy₀.trans hyz
  have hjl : h/2 ≤ j := by nlinarith
  have hju : j ≤ 2 := by nlinarith
  have hjp : 0 < j := by linarith
  obtain ⟨ht,ht',hjt⟩ := root_bounds hy₀ (by linarith : y₀ ≤ y) hzp hprod hj rfl
  have hvp := positive_width hp hy hy' hjp ht ht' hjt (sqrt_nonneg _) ha hr hv
  obtain ⟨hap,hay,hrl,hru,haz⟩ := radial hp hy hy' hzp hprod ha hr
  have hrp : 0 < r := by linarith
  obtain ⟨ham,har,hir⟩ := spectral hp hh (he ▸ hηy) hay hrl
  obtain ⟨hdd,hdu,hvu⟩ := propagation hp hjp hju hrl haz har hd hv (by nlinarith)
  obtain ⟨hs₁,hs₂,hs₃⟩ := small hp hh
  have hηl : 1/scale h ≤ η := he.symm ▸ hs₁
  refine ⟨(scale_lower hp hh).1,hηl,hηy.trans hy',hap,ham,hy,hy',hzp,
    hz.trans (large hp hh).1,by linarith,hju,by linarith,hr,?_,?_,
    hd,hv,hs₃.trans hdd,hdu,hs₂.trans hvp,hvu⟩
  · exact (hηl.trans hηy).trans ((le_div_iff₀ hrp).mpr (mul_le_of_le_one_right hy.le hru))
  · exact (div_le_div_of_nonneg_right hy' hrp.le).trans hir

end Variance.Parameters
end
