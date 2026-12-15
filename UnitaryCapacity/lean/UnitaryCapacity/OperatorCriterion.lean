module

public import UnitaryCapacity.DualRotation

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! An operator criterion with only the two trace costs.  This path
does not assume that the filter comes from a specified measurement.
For the measured strengthening see Strip.fixed_null. -/
namespace UnitaryCapacity.OperatorCriterion
open Operators Channel Strip Spectral SpectralTest
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]

theorem environment {K : E → Matrix B A ℂ} (htp : ∑ e,(K e)ᴴ*K e=1)
    {ρ : Matrix A A ℂ} (hp : ρ.PosSemidef) (hn : ρ.trace=1)
    {Z : Matrix B B ℂ} (hz : Z.PosDef) {r : E → ℝ} (hr : ∀ i,0 < r i)
    (hw : hsSq (weighted K r ρ Z) ≤ 1) :
    rel (env K ρ) (spec r) ≤ -2*(recv K ρ*cfc Real.log Z).trace.re := by
  let V := hz.1.eigenvectorUnitary
  let h := hz.1.eigenvalues
  have he : Z=V.val*diagR h*V.valᴴ := diagonalize hz.1
  have hh : ∀ j, 0 < h j := hz.eigenvalues_pos
  have hsum : (∑ j, joint K ρ (resolution V j)).trace.re=1 := by
    rw [conditional_sum _ _ (total V),env_trace htp,hn,Complex.one_re]
  have H := comparison (fun j => joint_pos K hp (SpectralTest.positive V j)) hsum hr hh
    (by rw [conditional_test,apply_real,← he]; exact hw)
  rw [conditional_sum _ _ (total V)] at H
  simp_rw [joint_trace,Matrix.trace_mul_comm (resolution V _)] at H
  rwa [test_log,← he] at H

/-- Fixed-reference comparison from a positive receiver operator.
S is the positive square root of the receiver reference.
The positive entries of r are fourth roots on environmental support. -/
theorem comparison {K : E → Matrix B A ℂ} (htp : ∑ e,(K e)ᴴ*K e=1)
    {ρ : Matrix A A ℂ} (hp : ρ.PosSemidef) (hn : ρ.trace=1)
    {S Z : Matrix B B ℂ} (hs : S.PosDef) (hz : Z.PosDef)
    {r : E → ℝ} (hr : ∀ i, 0 < r i)
    (hu : (S*Z⁻¹*S*Z⁻¹).trace.re ≤ 1) (hw : hsSq (weighted K r ρ Z) ≤ 1) :
    rel (env K ρ) (spec r) ≤ -2*(recv K ρ*cfc Real.log Z).trace.re ∧
    -2*(recv K ρ*cfc Real.log Z).trace.re ≤ rel (recv K ρ) (S*S) :=
  ⟨environment htp hp hn hz hr hw,DualRotation.receiver (recv_pos _ hp)
    (by rw [recv_trace htp,hn,Complex.one_re]) hz hs hu⟩

end UnitaryCapacity.OperatorCriterion
