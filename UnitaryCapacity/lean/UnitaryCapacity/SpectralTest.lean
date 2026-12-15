module

public import UnitaryCapacity.Cut
public import UnitaryCapacity.Strip

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Rank-one effects in a spectral basis.  The comparison below will use
the very same positive receiver operator for both costs. -/
namespace UnitaryCapacity.SpectralTest
open Operators Channel Strip Spectral Polar
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {A : Type*} [Fintype A] [DecidableEq A]

def resolution (V : Matrix.unitaryGroup A ℂ) (j : A) :=
  Cut.project V.val {j}

theorem positive (V : Matrix.unitaryGroup A ℂ) (j : A) :
    (resolution V j).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (Cut.project V.val {j})
  rw [(Cut.self _ _).eq,Cut.idem (left_unitary _)] at h
  exact h

theorem apply_weights (V : Matrix.unitaryGroup A ℂ) (v : A → ℂ) :
    ∑ j, v j • resolution V j = V.val * diagonal v * V.valᴴ := by
  have hs : (∑ j, v j • diagR (fun i : A => if i ∈ ({j} : Finset A) then 1 else 0)) =
      diagonal v := by
    ext i k
    by_cases he : i=k
    · subst k
      simp [Matrix.sum_apply,diagR,apply_ite Complex.ofReal,mul_ite]
    simp [Matrix.sum_apply,diagR,he]
  rw [← hs]
  simp only [resolution,Cut.project,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul]

theorem total (V : Matrix.unitaryGroup A ℂ) : ∑ j,resolution V j=1 := by
  simpa [diagonal_one,right_unitary] using apply_weights V (fun _ => 1)

theorem apply_real (V : Matrix.unitaryGroup A ℂ) (h : A → ℝ) :
    avg (resolution V) h = V.val * diagR h * V.valᴴ :=
  apply_weights V _

theorem average_inv (V : Matrix.unitaryGroup A ℂ) {h : A → ℝ}
    (hh : ∀ j, 0 < h j) :
    avg (resolution V) (fun j => (h j)⁻¹) = (V.val * diagR h * V.valᴴ)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [apply_real,diag_factors (left_unitary _)]
  have he : (fun i => h i*(h i)⁻¹) = fun _ => (1:ℝ) :=
    funext fun i => mul_inv_cancel₀ (hh i).ne'
  rw [he]
  simp [diagR,diagonal_one,right_unitary]

theorem average_log (V : Matrix.unitaryGroup A ℂ) (h : A → ℝ) :
    avg (resolution V) (fun j => Real.log (h j)) =
      cfc Real.log (V.val * diagR h * V.valᴴ) := by
  rw [apply_real,spectral_fc (left_unitary V) (right_unitary V) (x := h) rfl]
  rfl

theorem test_log (V : Matrix.unitaryGroup A ℂ) (h : A → ℝ) (X : Matrix A A ℂ) :
    ∑ j, (X*resolution V j).trace.re*Real.log (h j) =
      (X*cfc Real.log (V.val * diagR h * V.valᴴ)).trace.re := by
  rw [← average_log]
  simp only [avg,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem receiver_square (r : A → ℝ) {Z : Matrix A A ℂ} (hz : Z.IsHermitian) :
    hsSq (filterD (fun i => (r i)⁻¹)*Z*filterD (fun i => (r i)⁻¹)) =
      (root r*Z*root r*Z).trace.re := by
  have he : filterD (fun i => (r i)⁻¹) = diagR r := by simp [filterD,diagR]
  have hs : diagR r * diagR r = root r := by simp [diagR,root,diagonal_mul_diagonal,sq]
  rw [he,hsSq,conjTranspose_mul,conjTranspose_mul,(diagR_self _).eq,hz.eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagR r) (diagR r),hs,Matrix.trace_mul_comm (diagR r)]
  simp only [Matrix.mul_assoc]
  rw [hs,Matrix.trace_mul_comm Z]
  simp only [Matrix.mul_assoc]

end UnitaryCapacity.SpectralTest
