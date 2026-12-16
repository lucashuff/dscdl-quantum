module

public import Variance.Symmetry
public import Variance.States

@[expose] public section

noncomputable section
namespace Variance.Bridge

open Channel Matrix Operator Coefficients Scales Tensor Parameters Block States
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq A] [DecidableEq B] [DecidableEq I]
    {K : I → Matrix B A ℂ} {u : A → ℂ} {T : Op B} {h : ℝ}

/-- Explicit state version with the unmodified channel and its complement.
The single positive scalar normalizes both orthogonal words. -/
theorem finite_state (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    (hc : star u ⬝ᵥ (pull K T *ᵥ u) = 0) (hn : ‖T‖ ≤ 1)
    (hp : 0 < h) (hh : h ≤ 1) (ht : (star u ⬝ᵥ (deficit (pull K) T *ᵥ u)).re ≤ -h) :
    ∃ (w : A → ℂ) (a c : ℝ), star w ⬝ᵥ w = 1 ∧ star u ⬝ᵥ w = 0 ∧ 0 < c ∧
      let M := scale h
      let m := copies M
      let X := (c:ℂ) • word m (Plane.flip_star u w) u (Words.plus M a)
      let Y := (c:ℂ) • word m (Plane.flip_star u w) u (Words.minus M a)
      star X ⬝ᵥ X = 1 ∧ star Y ⬝ᵥ Y = 1 ∧ star X ⬝ᵥ Y = 0 ∧
      (mixture X Y).trace = 1 ∧
      1/size M < information (family (Fin m) K) (mixture X Y) (mixture_positive X Y) := by
  obtain ⟨w,a,hw,huw,ho,hwt,hg⟩ := from_margin hK hu (T := T) hc hn hp hh ht
  let M := scale h
  let m := copies M
  have he := Symmetry.equal_weight hu hw huw m _ _ (Words.reflected M a)
  obtain ⟨c,hc',hx,hy,hxy,hi⟩ := alphabet (Tensor.trace_preserving (κ := Fin m) hK) he ho hwt
  exact ⟨w,a,c,hw,huw,hc',hx,hy,hxy,mixture_trace hx hy,hi.symm ▸ hg⟩

/-- Strict failure of the operator order yields positive ordinary coherent
information on a density matrix of a finite power of the same channel. -/
theorem positive_information (hK : ∑ i, (K i)ᴴ * K i = 1) (h : ¬ Holds (pull K)) :
    ∃ m : ℕ, 0 < m ∧ ∃ (ρ : Op (Fin m → A)) (hp : ρ.PosSemidef), ρ.trace = 1 ∧
      0 < information (family (Fin m) K) ρ hp := by
  obtain ⟨T,u,e,hu,hc,hn,hp,hh,ht⟩ := normalize_receiver K hK h
  have hn' : ‖T‖ ≤ 1 := by
    rw [norm_vectors _ zero_le_one]
    simpa only [one_pow, one_mul] using hn
  obtain ⟨w,a,c,_,_,_,_,_,_,hρ,hg⟩ := finite_state hK hu (T := T) hc hn' hp hh ht
  have hs : 0 < size (scale e) := lt_of_lt_of_le zero_lt_one (size_ge _)
  have hm : 0 < copies (scale e) := Nat.ceil_pos.mpr (by positivity)
  exact ⟨copies (scale e),hm,_,_,hρ,lt_trans (by positivity) hg⟩

end Variance.Bridge
end
