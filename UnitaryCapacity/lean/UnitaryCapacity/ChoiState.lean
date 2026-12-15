module

public import UnitaryCapacity.Optimization
public import UnitaryCapacity.Choi

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The entropy exchanged at the uniform input is the entropy of
the Choi matrix divided by the input dimension before taking entropy. -/
namespace UnitaryCapacity.ChoiState
open Channel Spectral Exchange Choi Optimization Stationary Distance
open scoped ComplexOrder

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem column_scale (a : ℂ) (T : Matrix B A ℂ) :
    column (a • T)=a • column T := by ext; rfl

theorem purify :
    ∃ T : Matrix A A ℂ,T*Tᴴ=uniform A ∧
    column T * (column T)ᴴ = (Fintype.card A:ℂ)⁻¹ •
      (column (1 : Matrix A A ℂ)*(column 1)ᴴ) := by
  let c : ℂ := (Real.sqrt (Fintype.card A:ℝ):ℂ)⁻¹
  have he : c * star c = (Fintype.card A:ℂ)⁻¹ := by
    rw [show star c=c by simp [c],← sq]
    simp only [c,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg (Fintype.card A)),Complex.ofReal_natCast]
  refine ⟨c • 1,?_,?_⟩
  · rw [conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
      smul_smul,he,uniform,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [column_scale,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he]

theorem exchange_value (K : E → Matrix B A ℂ) :
    entropy (env K (uniform A))=entropy ((Fintype.card A:ℂ)⁻¹ • choi (recvL K)) := by
  obtain ⟨T,hT,hP⟩ := purify (A := A)
  rw [← hT,← exchange_entropy,hP,← Choi.test,amplified]
  have hv (X) : recv (amp K A) ((Fintype.card A:ℂ)⁻¹ • X)=
      (Fintype.card A:ℂ)⁻¹ • recv (amp K A) X :=
    map_smul (recvL (amp K A)) _ X
  rw [hv]

theorem rank_one [Nonempty A] :
    let P := (Fintype.card A:ℂ)⁻¹ • (column (1 : Matrix A A ℂ)*(column 1)ᴴ)
    P.PosSemidef ∧ P.trace=1 ∧ P*P=P := by
  obtain ⟨T,hT,hP⟩ := purify (A := A)
  dsimp only
  rw [← hP]
  have ht : (T*Tᴴ).trace=1 := by rw [hT]; exact (uniform_mem (A := A)).2
  exact ⟨Matrix.posSemidef_self_mul_conjTranspose _,(column_trace _).trans ht,
    column_proj T ht⟩

end UnitaryCapacity.ChoiState

