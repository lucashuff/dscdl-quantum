module

public import UnitaryCapacity.Hellinger
public import UnitaryCapacity.Diamond

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Lower expansion of an arbitrary complex tensor input under a
channel close to a unitary. All ancillary dimensions are permitted. -/
namespace UnitaryCapacity.Reversible
open Channel Operators Distance TraceNorm
open Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]

theorem triangle (X Y : Matrix A A ℂ) :
    traceNorm (X+Y) ≤ traceNorm X+traceNorm Y := by
  obtain ⟨D,hD,he⟩ := dual_test (X+Y)
  rw [he,Matrix.mul_add,trace_add,Complex.add_re]
  exact add_le_add ((trace_le D X).trans (mul_le_of_le_one_left (nonneg X) hD))
    ((trace_le D Y).trans (mul_le_of_le_one_left (nonneg Y) hD))

theorem conjugate {U : Matrix A A ℂ} (hu : Uᴴ*U=1) (hv : U*Uᴴ=1) (X : Matrix A A ℂ) :
    traceNorm (U*X*Uᴴ) ≤ traceNorm X := by
  obtain ⟨D,hD,he⟩ := dual_test (U*X*Uᴴ)
  have hl : ‖U‖ ≤ 1 := norm_contract hu.le
  have hr : ‖Uᴴ‖ ≤ 1 := norm_contract (by rw [conjTranspose_conjTranspose,hv])
  have h₁ : ‖Uᴴ*D‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg D) hr).trans hD)
  have h₂ : ‖Uᴴ*D*U‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg U) h₁).trans hl)
  rw [he,← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact (trace_le _ _).trans (mul_le_of_le_one_left (nonneg X) h₂)

theorem invariant {U : Matrix A A ℂ} (hu : Uᴴ*U=1) (hv : U*Uᴴ=1) (X : Matrix A A ℂ) :
    traceNorm (U*X*Uᴴ)=traceNorm X := by
  refine le_antisymm (conjugate hu hv X) ?_
  have h := conjugate (U := Uᴴ) (by rwa [conjTranspose_conjTranspose])
    (by rwa [conjTranspose_conjTranspose]) (U*X*Uᴴ)
  rwa [conjTranspose_conjTranspose,Matrix.mul_assoc,Matrix.mul_assoc (U*X),hu,Matrix.mul_one,
    ← Matrix.mul_assoc,hu,Matrix.one_mul] at h

theorem amplify {K : E → Matrix A A ℂ} {U : Matrix A A ℂ} {δ : ℝ}
    (hu : Uᴴ*U=1) (hv : U*Uᴴ=1) (hδ : 0 ≤ δ) (hn : diamondAtMost K U δ)
    {R : Type} [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ) :
    (1-2*δ)*traceNorm X ≤ traceNorm (recv (amp K R) X) := by
  let W := U ⊗ₖ (1 : Matrix R R ℂ)
  have hW : Wᴴ * W=1 := by
    unfold W
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      hu,Matrix.one_mul,one_kronecker_one]
  have hW' : W * Wᴴ=1 := by
    unfold W
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      hv,Matrix.one_mul,one_kronecker_one]
  let Y := recv (amp K R) X
  have hh : traceNorm (Y-W*X*Wᴴ) ≤ 2*δ*traceNorm X :=
    ((TraceNorm.diamond K U hδ).mp hn).2 R X
  have ht := Diamond.triangle Y (Y-W*X*Wᴴ)
  rw [sub_sub_cancel,invariant hW hW'] at ht
  change _ ≤ traceNorm Y
  linarith

end UnitaryCapacity.Reversible
