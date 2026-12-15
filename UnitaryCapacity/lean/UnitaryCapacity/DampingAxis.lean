module

public import UnitaryCapacity.Amplitude
public import UnitaryCapacity.Ensemble
public import UnitaryCapacity.Transport

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The stationarity equation and the optimizer's displacement
towards the ground state. No derivatives at zero weights are required. -/
namespace UnitaryCapacity.DampingAxis
open Channel Spectral Stationary Amplitude Transport
open scoped ComplexOrder

def term (x : ℝ) := Real.log (1-x)-Real.log x

theorem large {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/100) : 2 < term x := by
  have h₁ : (2:ℝ)^5 ≤ (1-x)/x :=
    (le_div_iff₀ hx).mpr (by norm_num;linarith)
  have h₂ := Real.log_le_log (by norm_num : 0 < (2:ℝ)^5) h₁
  have h₃ := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h₃
  rw [Real.log_pow,Real.log_div (by linarith : 1-x ≠ 0) hx.ne'] at h₂
  unfold term
  norm_num at h₂ h₃
  linarith

theorem small {p r : ℝ} (hl : 0 < p) (hu : p < 1)
    (hr : 1/2 ≤ r) (hs : r < 1) : (1-p)*term ((1-p)*r) ≤ 2*p := by
  have hq := sub_pos.mpr hu
  have hr' : 0 < r := by linarith
  have hm := mul_pos hq hr'
  have hh : 0 < 1-(1-p)*r := by nlinarith
  have he : term ((1-p)*r)=Real.log ((1-(1-p)*r)/((1-p)*r)) :=
    (Real.log_div hh.ne' hm.ne').symm
  rw [he]
  refine (mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hh hm)) hq.le).trans ?_
  have h : (1-p)*((1-(1-p)*r)/((1-p)*r)-1)=1/r-2*(1-p) := by
    field_simp
    ring
  rw [h]
  linarith [(div_le_iff₀ hr').mpr (by linarith : 1 ≤ 2*r)]

theorem pairing (x y : ℝ) :
    (state x*cfc Real.log (state y)).trace.re=
      (1-x)*Real.log (1-y)+x*Real.log y := by
  rw [state,state,fc_diagonal,diagonal_trace,Fin.sum_univ_two]
  simp [diagR]

theorem slope {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (r : ℝ) :
    (tangent (K p) (state r) (state 1)).re-(tangent (K p) (state r) (state 0)).re=
      (1-p)*term ((1-p)*r)-p*term (p*r) := by
  simp only [tangent_apply,Complex.sub_re,acts hp hq,other hp hq,pairing,term]
  ring

theorem equation {p r : ℝ} (hp : 0 < p) (hq : p < 1) (hr : 0 < r) (hs : r < 1)
    (hm : coherent (K p) (state r)=Q₁ (K p)) :
    (1-p)*term ((1-p)*r)=p*term (p*r) := by
  have ht := tp hp.le hq.le
  have hu : (recv (K p) (state r)).PosDef := by
    rw [acts hp.le hq.le]
    exact faithful (mul_pos (by linarith) hr) (by nlinarith)
  have hv : (env (K p) (state r)).PosDef := by
    rw [other hp.le hq.le]
    exact faithful (mul_pos hp hr) (by nlinarith)
  have hmax : ∀ X : Sq,X.PosSemidef → X.trace=1 →
      coherent (K p) X ≤ coherent (K p) (state r) := by
    intro X hX htr
    rw [hm]
    exact (maximizing ht).2 ⟨X,⟨hX,htr⟩,rfl⟩
  obtain ⟨d,hd,hf⟩ := Ensemble.floor (faithful hr hs)
  have h := stationary ht (normalized r) hd hf hu hv hmax
  have hx := slope hp.le hq.le r
  rw [h,h,normalized,normalized,sub_self] at hx
  exact sub_eq_zero.mp hx.symm

theorem below {p r : ℝ} (hp : 0 < p) (hq : p ≤ 1/100) (hr : 0 < r) (hs : r < 1)
    (hm : coherent (K p) (state r)=Q₁ (K p)) : r < 1/2 := by
  have hq' : p < 1 := by linarith
  by_contra! h
  have h₁ := equation hp hq' hr hs hm
  have h₂ := small hp hq' h hs
  have h₃ := mul_lt_mul_of_pos_left (large (mul_pos hp hr)
    ((mul_le_of_le_one_right hp.le hs.le).trans hq)) hp
  linarith

end UnitaryCapacity.DampingAxis

