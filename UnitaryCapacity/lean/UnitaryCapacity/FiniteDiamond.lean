module

public import UnitaryCapacity.TraceReduction

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Stabilization (Watrous, Theorem 3.46) and the standard Choi
sandwich for the norm used in the channel theorem. No assumption
of positivity or Hermiticity preservation is needed here. -/
namespace UnitaryCapacity.FiniteDiamond
open Operators Spectral Channel Estimates TraceNorm Exchange Choi Diamond
open scoped ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

theorem top (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) :
    traceNorm (choi Φ) ∈ upperBounds (tests Φ) := by
  rintro y ⟨R,f,d,X,hx,rfl⟩
  exact (TraceReduction.from_choi _ _).trans (mul_le_of_le_one_right (TraceNorm.nonneg _) hx)

theorem nonnegative (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) : 0 ≤ diamondNorm Φ :=
  le_csSup ⟨_,top Φ⟩ (zero_mem Φ)

theorem controls (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)
    {R : Type} [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ) :
    traceNorm (amplify Φ R X) ≤ diamondNorm Φ*traceNorm X := by
  rcases (TraceNorm.nonneg X).eq_or_lt with h|h
  · exact (TraceReduction.from_choi Φ X).trans (by rw [← h,mul_zero,mul_zero])
  have hx : traceNorm ((((traceNorm X)⁻¹:ℝ):ℂ) • X) ≤ 1 := by
    rw [scale (inv_nonneg.mpr h.le),inv_mul_cancel₀ h.ne']
  have hp := le_csSup (show BddAbove (tests Φ) from ⟨_,top Φ⟩)
    (show traceNorm (amplify Φ R ((((traceNorm X)⁻¹:ℝ):ℂ) • X)) ∈ tests Φ from
      ⟨R,inferInstance,inferInstance,_,hx,rfl⟩)
  rw [scales,scale (inv_nonneg.mpr h.le),← div_eq_inv_mul] at hp
  exact (div_le_iff₀ h).mp hp

theorem fixed (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)
    {r : ℝ} (hr : 0 ≤ r) :
    diamondNorm Φ ≤ r ↔
      ∀ X : Matrix (A × A) (A × A) ℂ,traceNorm (amplify Φ A X) ≤ r*traceNorm X := by
  constructor
  · exact fun h X => (controls Φ X).trans (mul_le_mul_of_nonneg_right h (TraceNorm.nonneg X))
  intro h
  refine csSup_le ⟨_,zero_mem Φ⟩ ?_
  rintro y ⟨R,f,d,X,hx,rfl⟩
  exact (TraceReduction.stabilized Φ hr h X).trans (mul_le_of_le_one_right hr hx)

theorem sandwich (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) :
    traceNorm (choi Φ) ≤ (Fintype.card A:ℝ)*diamondNorm Φ ∧
      diamondNorm Φ ≤ traceNorm (choi Φ) := by
  refine ⟨?_,csSup_le ⟨_,zero_mem Φ⟩ (top Φ)⟩
  let X := column (1 : Matrix A A ℂ)
  have hh : hsSq X=(Fintype.card A:ℝ) := by
    rw [hsSq,Matrix.trace_mul_comm]
    simp [X,column_trace]
  have hb : traceNorm (X*Xᴴ) ≤ (Fintype.card A:ℝ) :=
    (Sandwich.pair X X).trans (by rw [hh];linarith)
  rw [← Choi.test,mul_comm]
  exact (controls Φ (X*Xᴴ)).trans (mul_le_mul_of_nonneg_left hb (nonnegative Φ))

end UnitaryCapacity.FiniteDiamond
