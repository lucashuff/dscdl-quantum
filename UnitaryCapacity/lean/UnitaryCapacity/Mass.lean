module

public import UnitaryCapacity.Arrays
public import UnitaryCapacity.Blocks

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Trace and Gram energy of the selected branches. -/
namespace UnitaryCapacity.Mass
open Operators Spectral Channel Arrays Blocks
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]

def output (X : J → Matrix B A ℂ) := ∑ e,X e*(X e)ᴴ

theorem output_pos (X : J → Matrix B A ℂ) : (output X).PosSemidef := by
  exact Matrix.posSemidef_sum univ fun _ _ => Matrix.posSemidef_self_mul_conjTranspose _

theorem output_trace (X : J → Matrix B A ℂ) :
    (output X).trace.re=(gram X).trace.re := by
  rw [output,trace_sum,Complex.re_sum,gram_trace]
  exact Finset.sum_congr rfl fun e _ => by rw [hsSq,Matrix.trace_mul_comm]

theorem trace_hs {X : Matrix A A ℂ} {T : Matrix A B ℂ} (hx : X=T*Tᴴ) :
    X.trace.re=hsSq T := by rw [hx,hsSq,Matrix.trace_mul_comm]

theorem mass_le [DecidableEq A] {W : J → Matrix B A ℂ} (hw : ∑ e,(W e)ᴴ*W e ≤ 1)
    {F : Matrix A A ℂ} (hf : hsSq F=1) :
    (gram (fun e => W e*F)).trace.re ≤ 1 := by
  rw [gram_trace]
  have hh := contract hw F
  have ht := (Complex.nonneg_iff.mp (Matrix.le_iff.mp hh).trace_nonneg).1
  rw [trace_sub,Complex.sub_re,sub_nonneg] at ht
  refine le_trans ?_ (ht.trans_eq hf)
  rw [Matrix.mul_sum,Matrix.sum_mul,trace_sum,Complex.re_sum]
  exact Finset.sum_le_sum fun e _ => by simp only [hsSq,conjTranspose_mul,Matrix.mul_assoc,le_refl]

theorem pairs (X : J → Matrix B A ℂ) :
    (∑ e,∑ f,hsSq ((X e)ᴴ*X f))=(output X*output X).trace.re := by
  simp only [output,Matrix.sum_mul,Matrix.mul_sum,trace_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [hsSq,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    Matrix.trace_mul_comm (X e)ᴴ]
  simp only [Matrix.mul_assoc]

theorem energy_le [DecidableEq B] {X : J → Matrix B A ℂ}
    {b : ℝ} (hb : 0 ≤ b) (hx : output X ≤ (b:ℂ) • (1 : Matrix B B ℂ))
    (hm : (gram X).trace.re ≤ 1) :
    (∑ e,∑ f,hsSq ((X e)ᴴ*X f)) ≤ b := by
  rw [pairs]
  refine (trace_order hx (output_pos X)).trans ?_
  rw [Matrix.mul_smul, Matrix.mul_one,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,output_trace]
  exact mul_le_of_le_one_right hb hm

end UnitaryCapacity.Mass

