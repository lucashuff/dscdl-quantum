module

public import GaussianActivation.KeyObservables

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory
variable {X Y : System} {T : Type} [MeasurableSpace T] {d : ℕ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {U : Regular X H} {v : H}

variable {F G : Field d T H}

lemma Observable.along (h : Observable U F) (i : Fin d) (t : T) (w z : H)
    (hs : F i t (w-z) = 0) (r : ℝ) :
    F i t (w + r • z) = (r+1)*F i t w + (r^2+r)*F i t z := by
  obtain ⟨Q,_,he⟩ := h.form i t
  simp only [he,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re] at hs
  simp only [he,map_add,← Complex.coe_smul,map_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul]
  linear_combination -r * hs

lemma norm_along (w z : H) {r : ℝ} (hr : 0 ≤ r) :
    ‖w + r • z‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2*r^2*‖z‖ ^ 2 := by
  have h := norm_add_le w (r • z)
  rw [norm_smul,Real.norm_of_nonneg hr] at h
  refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h).trans ?_
  nlinarith only [sq_nonneg (‖w‖ - r * ‖z‖)]

namespace Register
variable (A : Register U v d T)

/-- A positive expectation cannot see a field vanishing on the support
of its marginal. Compare on w+r z with z the unused part of w. The
term in z has zero expectation, even for uncountably many transcripts. -/
theorem support_le_zero (C : Support U v) (hf : Observable U F)
    (hs : ∀ i t w, C.unused w = 0 → F i t w = 0) :
    A.expect F ≤ 0 := by
  obtain ⟨c,hc,hb⟩ := hf.bound
  let I := ContinuousLinearMap.id ℂ H
  have hi : Commutes U I := fun _ _ => rfl
  have he (r : ℝ) (hr : 0 ≤ r) :
      (r+1)*A.expect F ≤ 2*c*‖v‖^2 := by
    let b := c*(3*r^2+r)
    have hq := Observable.const d T C.local_op
    have hl := (hf.scale (r+1)).sub (hq.scale b)
    have hu := (Observable.const d T hi).scale (2*c)
    have hp (i : Fin d) (t : T) (w : H) :
        ((r+1) • F - b • fixed d T C.unused) i t w ≤
        ((2*c) • fixed d T I) i t w := by
      let z := C.unused w
      have hx := (le_abs_self _).trans (hb i t (w+r • z))
      rw [hf.along i t w z (hs i t _ (C.kept w))] at hx
      have hy := hx.trans (mul_le_mul_of_nonneg_left (norm_along w z hr) hc)
      have hz := mul_le_mul_of_nonneg_left (abs_le.mp (hb i t z)).1
        (show 0 ≤ r^2+r by positivity)
      change (r+1)*F i t w - b*(⟪w,C.unused w⟫_ℂ).re ≤ 2*c*(⟪w,w⟫_ℂ).re
      rw [C.square,ip_square,ip_square,Complex.ofReal_re,Complex.ofReal_re]
      change (r+1)*F i t w - c*(3*r^2+r)*‖z‖^2 ≤ 2*c*‖w‖^2
      linarith only [hy,hz]
    have hh := A.mono hl hu hp
    rw [A.sub (hf.scale (r+1)) (hq.scale b),A.scale hf,A.scale hq,
      A.scale (Observable.const d T hi),A.unchanged _ C.local_op,A.unchanged _ hi,C.zero,
      inner_zero_right,Complex.zero_re,mul_zero,sub_zero] at hh
    simpa only [I,ContinuousLinearMap.id_apply,ip_square,Complex.ofReal_re] using hh
  by_contra! hp
  have hh := he (2*c*‖v‖^2 / A.expect F) (by positivity)
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh
  linarith only [hh,hp]

theorem support_eq (C : Support U v) (hf : Observable U F) (hg : Observable U G)
    (h : ∀ i t w, C.unused w = 0 → F i t w = G i t w) : A.expect F = A.expect G := by
  have hl := A.support_le_zero C (hf.sub hg) (fun i t w hw => sub_eq_zero.mpr (h i t w hw))
  have hr := A.support_le_zero C (hg.sub hf) (fun i t w hw => sub_eq_zero.mpr (h i t w hw).symm)
  rw [A.sub hf hg] at hl
  rw [A.sub hg hf] at hr
  exact le_antisymm (sub_nonpos.mp hl) (sub_nonpos.mp hr)

end Register

end GaussianActivation.OneWay
end
