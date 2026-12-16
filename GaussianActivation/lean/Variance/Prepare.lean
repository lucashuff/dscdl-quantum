module

public import Variance.Plane

@[expose] public section

noncomputable section
namespace Variance.Plane

open Matrix Channel Operator Phase Reduction Parameters
open scoped Matrix.Norms.L2Operator
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq A] [DecidableEq B] {K : I → Matrix B A ℂ} {u : A → ℂ}
    {h : ℝ} {T : Op B}

/-- Quantities of the physical one-slot construction, with all
hypotheses now restricted to the original input and receiver. -/
theorem prepare (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    (hc : mean K u T = 0) (hn : ‖T‖ ≤ 1) (hp : 0 < h) (hh : h ≤ 1)
    (ht : (expect u (deficit (pull K) T)).re ≤ -h) :
    ∃ (w : A → ℂ) (L P : Op B) (a b z j r d v : ℝ),
      star w ⬝ᵥ w = 1 ∧ star u ⬝ᵥ w = 0 ∧
      L.IsHermitian ∧ P.IsHermitian ∧
      ‖flip u w‖ ≤ scale h ∧ ‖L‖ ≤ scale h ∧ ‖P‖ ≤ scale h ∧
      Moments K u (flip u w) L P b z j ∧
      Bounds (scale h) (width h) a (width h+b^2) z j r d v := by
  obtain ⟨w,L,P,y,z,j,hw,huw,hL,hP,nL,nP,hl,hp₀,hql,hqp,hll,hpp,hlp,
    hy,hyz,hz,hΔ,hj⟩ := coordinates hK hu hc hn hp hh ht
  let a := (z+1/(width h+y))/2
  let r := 1-a*(width h+y)
  let d := (a-z)/(2*j^2)
  let v := (a/r-(a-z)/j^2)/4
  refine ⟨w,L,P,a,Real.sqrt y,z,j,r,d,v,hw,huw,hL,hP,?_,nL,nP,?_,?_⟩
  · exact (flip_bound hu hw).trans (by linarith [(scale_lower hp hh).1])
  · exact moments hu hw huw hL hP hl hp₀ hql hqp
      (by rw [Real.sq_sqrt hy]; exact hll) hpp hlp
  · rw [Real.sq_sqrt hy]
    exact calibrate hp hh hy hyz hz hΔ hj rfl rfl rfl rfl rfl rfl

end Variance.Plane
end
