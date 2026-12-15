module

public import UnitaryCapacity.Arrays
public import UnitaryCapacity.Blocks

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Encoding and decoding from the polar contraction. -/
namespace UnitaryCapacity.Coupling
open Operators Spectral Channel Arrays Blocks Polar Estimates
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B M J : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq J] [DecidableEq M]

def encoder (W : J → Matrix B A ℂ) (Y : Matrix J J ℂ)
    (D : Matrix (M × J) B ℂ) : Matrix A M ℂ :=
  ∑ e,(W e)ᴴ*(Dᴴ*((1 : Matrix M M ℂ) ⊗ₖ Y)*ins M e)

theorem encoder_le {W : J → Matrix B A ℂ} (hw : ∑ e,(W e)ᴴ*W e ≤ 1)
    {Y : Matrix J J ℂ} (hy : hsSq Y ≤ 1)
    {D : Matrix (M × J) B ℂ} (hd : Dᴴ*D ≤ 1) :
    (encoder W Y D)ᴴ*encoder W Y D ≤ 1 := by
  let Z := (1 : Matrix M M ℂ) ⊗ₖ Y
  have hd' : D*Dᴴ ≤ 1 := by
    simpa only [conjTranspose_conjTranspose] using
      flip (X := Dᴴ) (by simpa only [conjTranspose_conjTranspose] using hd)
  have hc (e : J) :
      (Dᴴ*Z*ins M e)ᴴ*(Dᴴ*Z*ins M e) ≤
        (ins M e)ᴴ*((1 : Matrix M M ℂ) ⊗ₖ (Yᴴ*Y))*ins M e := by
    have h := contract hd' (Z*ins M e)
    have he : Zᴴ*Z=(1 : Matrix M M ℂ) ⊗ₖ (Yᴴ*Y) := by
      rw [show Z=(1 : Matrix M M ℂ) ⊗ₖ Y from rfl,conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul,conjTranspose_one,Matrix.one_mul]
    rw [← he]
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using h
  exact row_bound hw ((Finset.sum_le_sum fun e _ => hc e).trans
    (block_budget M (Matrix.posSemidef_conjTranspose_mul_self Y) hy))

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem bundle_eq (W : J → Matrix B A ℂ) (F : Matrix A A ℂ) (s : A × M → Bool) :
    bundle (fun e => W e*F) s = ∑ e,W e*(F*signs s)*(ins M e)ᴴ := by
  rw [← recover (bundle _ s)]
  refine Finset.sum_congr rfl fun e _ => ?_
  suffices h : bundle (fun e => W e*F) s * ins M e=W e*(F*signs s) by rw [h]
  ext b i
  rw [Blocks.attach,← Matrix.mul_assoc]
  rfl

omit [DecidableEq A] [DecidableEq B] in
theorem expansion (W : J → Matrix B A ℂ) (Y : Matrix J J ℂ)
    (D : Matrix (M × J) B ℂ) (C : Matrix A M ℂ) :
    (encoder W Y D)ᴴ*C=
      ∑ e,(ins M e)ᴴ*((1 : Matrix M M ℂ) ⊗ₖ Yᴴ)*D*W e*C := by
  simp only [encoder,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_kronecker,conjTranspose_one,Matrix.sum_mul,Matrix.mul_assoc]

omit [DecidableEq A] [DecidableEq B] in
theorem match_trace (W : J → Matrix B A ℂ) {Y : Matrix J J ℂ} (hy : Y.IsHermitian)
    (D : Matrix (M × J) B ℂ) (F : Matrix A A ℂ) (s : A × M → Bool) :
    ((encoder W Y D)ᴴ*(F*signs s)).trace=
      (((1 : Matrix M M ℂ) ⊗ₖ Y)*D*bundle (fun e => W e*F) s).trace := by
  rw [expansion,hy.eq,bundle_eq,Matrix.mul_sum,trace_sum,trace_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (ins M e)ᴴ]
  simp only [Matrix.mul_assoc]

omit [DecidableEq A] [DecidableEq B] in
theorem amplitude (W : J → Matrix B A ℂ) (Y : Matrix J J ℂ)
    (D : Matrix (M × J) B ℂ) (C : Matrix A M ℂ) :
    ((encoder W Y D)ᴴ*C).trace=
      ∑ e,∑ j,star (Y j e)*((ins M j)ᴴ*D*W e*C).trace := by
  rw [expansion,trace_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← recover ((ins M e)ᴴ*((1 : Matrix M M ℂ) ⊗ₖ Yᴴ)),
    Matrix.sum_mul,Matrix.sum_mul,Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Blocks.block,conjTranspose_apply,Matrix.smul_mul,Matrix.one_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,trace_smul,smul_eq_mul]

omit [DecidableEq A] [DecidableEq B] in
theorem fidelity_lower (W : J → Matrix B A ℂ) {Y : Matrix J J ℂ} (hy : hsSq Y ≤ 1)
    (D : Matrix (M × J) B ℂ) :
    let C := encoder W Y D
    (hsSq C)^2 ≤ ∑ e,∑ j,Complex.normSq ((ins M j)ᴴ*D*W e*C).trace := by
  intro C
  let z (u : J × J) := ((ins M u.2)ᴴ*D*W u.1*C).trace
  have h := Estimates.cauchy (fun u : J × J => star (Y u.2 u.1)) z
  have ha : (∑ u : J × J,star (Y u.2 u.1)*z u)=(Cᴴ*C).trace := by
    rw [Fintype.sum_prod_type]
    exact (amplitude W Y D C).symm
  have hb : (∑ u : J × J,Complex.normSq (star (Y u.2 u.1)))=hsSq Y := by
    rw [Fintype.sum_prod_type_right,hsSq_entries]
    simp only [Complex.star_def,Complex.normSq_conj]
  rw [ha,hb] at h
  have h' := h.trans (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ =>
    Complex.normSq_nonneg _) hy)
  rw [Fintype.sum_prod_type] at h'
  refine le_trans ?_ h'
  rw [hsSq,Complex.normSq_apply]
  nlinarith [sq_nonneg ((Cᴴ*C).trace.im)]

end UnitaryCapacity.Coupling

