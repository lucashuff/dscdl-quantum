module

public import Variance.Block
public import Variance.Prepare

@[expose] public section

noncomputable section
namespace Variance.Bridge

open Channel Matrix Operator Coefficients Scales Tensor Parameters Block
open scoped Matrix.Norms.L2Operator
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq A] [DecidableEq B] [DecidableEq I]
    {K : I → Matrix B A ℂ} {u : A → ℂ} {T : Op B} {h : ℝ}

/-- If the centered, contractive matrix has strict margin h, the concrete
orthogonal words on m slots give a strict normalized information gap. -/
theorem from_margin (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    (hc : star u ⬝ᵥ (pull K T *ᵥ u) = 0) (hn : ‖T‖ ≤ 1)
    (hp : 0 < h) (hh : h ≤ 1) (ht : (star u ⬝ᵥ (deficit (pull K) T *ᵥ u)).re ≤ -h) :
    ∃ (w : A → ℂ) (a : ℝ), star w ⬝ᵥ w = 1 ∧ star u ⬝ᵥ w = 0 ∧
      let M := scale h
      let m := copies M
      let X := word m (Plane.flip_star u w) u (Words.plus M a)
      let Y := word m (Plane.flip_star u w) u (Words.minus M a)
      let V := output (family (Fin m) K)
      star X ⬝ᵥ Y = 0 ∧
      ∃ hw : 0 < Entropy.weight (V X) (V Y), 1/size M < Entropy.coherent (V X) (V Y) hw := by
  obtain ⟨w,L,P,a,b,z,j,r,d,v,hw,huw,hL,hP,nQ,nL,nP,hm,hb⟩ :=
    Plane.prepare hK hu (T := T) hc hn hp hh ht
  exact ⟨w,a,hw,huw,orthogonal _ _ _ _ _,
    finite_information hK hu (Plane.flip_star u w) hL hP nQ nL nP hm hb⟩

/-- Failure of the symmetric operator order implies positive coherent
information at a finite positive block length. No coding theorem is used. -/
theorem from_failure (hK : ∑ i, (K i)ᴴ * K i = 1) (h : ¬ Holds (pull K)) :
    ∃ m : ℕ, 0 < m ∧ ∃ X Y : (Fin m → A) → ℂ, star X ⬝ᵥ Y = 0 ∧
      let V := output (family (Fin m) K)
      ∃ hw : 0 < Entropy.weight (V X) (V Y), 0 < Entropy.coherent (V X) (V Y) hw := by
  obtain ⟨T,u,e,hu,hc,hn,hp,hh,ht⟩ := normalize_receiver K hK h
  have hn' : ‖T‖ ≤ 1 := by
    rw [norm_vectors _ zero_le_one]
    simpa only [one_pow, one_mul] using hn
  obtain ⟨w,a,_,_,hXY,hw,hg⟩ := from_margin hK hu (T := T) hc hn' hp hh ht
  have hs : 0 < size (scale e) := lt_of_lt_of_le zero_lt_one (size_ge _)
  have hm : 0 < copies (scale e) := Nat.ceil_pos.mpr (by positivity)
  exact ⟨copies (scale e),hm,_,_,hXY,hw,lt_trans (by positivity) hg⟩

end Variance.Bridge
end
