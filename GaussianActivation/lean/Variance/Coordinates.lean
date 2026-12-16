module

public import Variance.Rotation

@[expose] public section

noncomputable section
namespace Variance.Reduction

open Matrix Variance.Frame Channel Parameters Operator
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq A] [DecidableEq B]
    {K : I → Matrix B A ℂ} {u w : A → ℂ} {T : Op B}
    {h : ℝ}

/-- The quantitative one-slot coordinate reduction. -/
theorem coordinates (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    (hc : mean K u T = 0) (hn : ‖T‖ ≤ 1) (hp : 0 < h) (hh : h ≤ 1)
    (ht : (expect u (deficit (pull K) T)).re ≤ -h) :
    ∃ (w : A → ℂ) (L P : Op B) (y z j : ℝ),
      star w ⬝ᵥ w = 1 ∧ star u ⬝ᵥ w = 0 ∧
      L.IsHermitian ∧ P.IsHermitian ∧ ‖L‖ ≤ scale h ∧ ‖P‖ ≤ scale h ∧
      mean K u L = 0 ∧ mean K u P = 0 ∧
      element K u w L = 1 ∧ element K u w P = Complex.I ∧
      mean K u (L*L) = ((1+y:ℝ):ℂ) ∧ mean K u (P*P) = ((1+z:ℝ):ℂ) ∧
      mean K u (L*P) = (j:ℂ)*Complex.I ∧
      0 ≤ y ∧ y ≤ z ∧ z ≤ 4/h^2 ∧ y*z ≤ (1-h/2)^2 ∧ (1-j)^2 ≤ y*z := by
  obtain ⟨w, hw,huw,hg⟩ := select_vector (u := u) (K := K) (T := T) hc hp ht
  obtain ⟨L,P,hL,hP,hL₀,hP₀,nL,nP,ha,hb,hs,hgap⟩ := observables hK hu hw hc hn hp hg
  let f := element K u w L
  let g := element K u w P
  let m := (mean K u (L*L)).re
  let n := (mean K u (P*P)).re
  let e := (mean K u (L*P)).re
  have hdet : f.re*g.im - f.im*g.re ≠ 0 := by
    unfold f g
    intro hzero
    nlinarith only [ha,hb,hgap,hp,hzero]
  obtain ⟨x,y,r,s,t,v,hax⟩ := axes hdet m e n
  obtain ⟨w',hw',huw',hf,hg'⟩ := normalize_pair K u w L P hw huw hax
  have hrow := hax.row_bound hp ha hb hs hgap
  have harea := hax.area_bound hp ha hb hs hgap

  let U := mix x y L P
  let V := mix r s L P
  let Y := (mean K u (U*U)).re-1
  let Z := (mean K u (V*V)).re-1
  let j := (mean K u (U*V)).im
  have hU : U.IsHermitian := mix_star hL hP x y
  have hV : V.IsHermitian := mix_star hL hP r s
  have hu₂ : (U*U).IsHermitian := by rw [IsHermitian,conjTranspose_mul,hU.eq]
  have hv₂ : (V*V).IsHermitian := by rw [IsHermitian,conjTranspose_mul,hV.eq]
  have hUV : (mean K u (U*V)).re = 0 :=
    (mix_pair K u hL hP x y r s).trans hax.mixed
  have he₁ : Y = sqForm m e n x y-1 := congrArg (·-1) (mix_pair K u hL hP x y x y)
  have he₂ : Z = sqForm m e n r s-1 := congrArg (·-1) (mix_pair K u hL hP r s r s)
  have hy : 0 ≤ Y := by
    have h := schwarz_element hK hw' u U
    rw [hU.eq, hf, norm_one,one_pow] at h
    exact sub_nonneg.mpr h
  refine ⟨w',U,V,Y,Z,j,hw',huw',hU,hV,?_,?_,mix_center hL₀ hP₀ x y,
    mix_center hL₀ hP₀ r s,hf,hg',?_,?_,?_,hy,?_,?_,?_,residual hK hw' hU hV hf hg'⟩
  · exact mix_norm nL nP hp hh (by nlinarith only [hrow,sq_nonneg r,sq_nonneg s])
  · exact mix_norm nL nP hp hh (by nlinarith only [hrow,sq_nonneg x,sq_nonneg y])
  · rw [show 1+Y = (mean K u (U*U)).re by unfold Y; ring]
    exact (mean_real K u hu₂).symm
  · rw [show 1+Z = (mean K u (V*V)).re by unfold Z; ring]
    exact (mean_real K u hv₂).symm
  · apply Complex.ext <;> simp [j,hUV]
  · rw [he₁,he₂]
    exact sub_le_sub hax.sorted le_rfl
  · have h₁ : (mean K u (V*V)).re ≤ r^2+s^2 := mixed_pos K u hL hP hs r s
    unfold Z
    linarith only [h₁,hrow,sq_nonneg x,sq_nonneg y]
  · rwa [he₁,he₂]

end Variance.Reduction
end
