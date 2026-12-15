module

public import UnitaryCapacity.Site

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Transport of the local tests through arbitrary unitary output
correction and any change of the Kraus representation. -/
namespace UnitaryCapacity.OutputUnitary
open Channel Site Distance
open scoped ComplexOrder

variable {A E F : Type} [Fintype A] [DecidableEq A] [Fintype E] [Fintype F]

omit [DecidableEq A] in
theorem compose {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ} {U : Matrix A A ℂ}
    (he : recv (rotate U K)=recv L) (V : Matrix A A ℂ) :
    recv (rotate (U*V) K)=recv (rotate V L) := by
  funext X
  rw [recv_rotate,recv_rotate,← he,recv_rotate,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem supply {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ} {U : Matrix A A ℂ}
    {h : ℝ} (hk : ∑ i,(K i)ᴴ*K i=1) (hu : Uᴴ*U=1) (hv : U*Uᴴ=1)
    (he : recv (rotate U K)=recv L) (w : Nonempty (Witness L h)) :
    Nonempty (Witness K h) := by
  obtain ⟨W⟩ := w
  have h₁ : (U*W.U)ᴴ*(U*W.U)=1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hu,
      Matrix.mul_one,W.left]
  have h₂ : (U*W.U)*(U*W.U)ᴴ=1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U,W.right,Matrix.mul_one,hv]
  exact ⟨{ W with
    U := U*W.U
    tpK := hk
    left := h₁
    right := h₂
    aligned := (compose he W.U).trans W.aligned }⟩

end UnitaryCapacity.OutputUnitary

