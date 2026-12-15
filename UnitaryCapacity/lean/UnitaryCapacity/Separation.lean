module

public import UnitaryCapacity.Distance

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A simple exclusion test for examples in the literature.
Loss of injectivity puts a channel at half distance at least one half
from every unitary. Only the unamplified adjoint bound is used. -/
namespace UnitaryCapacity.Separation
open Channel Distance
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]

theorem injective {K : E → Matrix A A ℂ} {U : Matrix A A ℂ} {δ : ℝ}
    (hu : Uᴴ*U=1) (hv : U*Uᴴ=1)
    (h : ∀ X,‖dual K X-Uᴴ*X*U‖ ≤ 2*δ*‖X‖)
    (ht : δ < 1/2) : Function.Injective (recv K) := by
  let L := rotate U K
  have hn : near L δ := rotated_near hu hv h
  have hd : Function.Injective (dualL L) := by
    intro X Y he
    by_contra hne
    have he' : dual L (X-Y)=0 := by
      change dualL L _=_
      rw [map_sub,he,sub_self]
    have hc := hn (X-Y)
    rw [he',zero_sub,norm_neg] at hc
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      (by linarith : 2*δ < 1)).not_ge hc
  have hs := LinearMap.injective_iff_surjective.mp hd
  intro X Y he
  have hh : recv L X=recv L Y := by unfold L;rw [recv_rotate,recv_rotate,he]
  refine Matrix.ext_iff_trace_mul_left.mpr ?_
  intro Z
  obtain ⟨M,rfl⟩ := hs Z
  change (dual L M*X).trace=(dual L M*Y).trace
  rw [← trace_dual,← trace_dual,hh]

theorem lower {K : E → Matrix A A ℂ} {U : Matrix A A ℂ} {δ : ℝ}
    (hu : Uᴴ*U=1) (hv : U*Uᴴ=1) (h : diamondAtMost K U δ)
    {X Y : Matrix A A ℂ} (hne : X ≠ Y) (he : recv K X=recv K Y) :
    1/2 ≤ δ := by
  by_contra! ht
  exact hne (injective hu hv h.1 ht he)

end UnitaryCapacity.Separation

