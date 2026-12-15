module

public import UnitaryCapacity.Quadratic

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Rectangular polar contractions and a square-root perturbation bound.
The singular part of the inverse square root is set to zero explicitly. -/
namespace UnitaryCapacity.Polar
open Operators Spectral Quadratic
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem flip {X : Matrix A B ℂ} (h : X*Xᴴ ≤ 1) : Xᴴ*X ≤ 1 := by
  have hp := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same X
  have hs := Matrix.posSemidef_conjTranspose_mul_self (1-Xᴴ*X)
  rw [Matrix.le_iff]
  convert hs.add hp using 1
  simp only [conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_assoc]
  abel

theorem diag_factors {U : Matrix A A ℂ} (hu : Uᴴ*U=1) (x y : A → ℝ) :
    (U*diagR x*Uᴴ)*(U*diagR y*Uᴴ) = U*diagR (fun i => x i*y i)*Uᴴ := by
  have h : diagR x*diagR y = diagR (fun i => x i*y i) := by
    simp [diagR,Matrix.diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,← Matrix.mul_assoc (diagR x),h]

theorem spectral_sqrt {X U : Matrix A A ℂ} {p : A → ℝ} (hu : Uᴴ*U=1)
    (he : X=U*diagR p*Uᴴ) (hp : ∀ i,0 ≤ p i) :
    (U*diagR (fun i => Real.sqrt (p i))*Uᴴ).PosSemidef ∧
      (U*diagR (fun i => Real.sqrt (p i))*Uᴴ)*(U*diagR (fun i => Real.sqrt (p i))*Uᴴ)=X := by
  constructor
  · exact (Matrix.PosSemidef.diagonal fun i =>
      Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg (p i),rfl⟩).mul_mul_conjTranspose_same U
  · rw [diag_factors hu,he]
    simp only [← sq,Real.sq_sqrt (hp _)]

theorem inverse_root (p : ℝ) (hp : 0 ≤ p) : (Real.sqrt p)⁻¹*p=Real.sqrt p := by
  rcases hp.eq_or_lt with h|h
  · simp [← h]
  have h' := Real.sqrt_pos.mpr h
  field_simp
  rw [Real.sq_sqrt hp]

theorem polar (X : Matrix A B ℂ) :
    ∃ D : Matrix B A ℂ, Dᴴ*D ≤ 1 ∧ D*X=cfc Real.sqrt (Xᴴ*X) := by
  have h := Matrix.posSemidef_conjTranspose_mul_self X
  let U := h.1.eigenvectorUnitary.val
  let p := h.1.eigenvalues
  let q := fun i => (Real.sqrt (p i))⁻¹
  let F := U*diagR q*Uᴴ
  have hu : Uᴴ*U=1 := left_unitary _
  have hd : F*(Xᴴ*X) = U*diagR (fun i => Real.sqrt (p i))*Uᴴ := by
    have he : Xᴴ*X=U*diagR p*Uᴴ := diagonalize h.1
    refine (congrArg (fun Z => F*Z) he).trans ?_
    rw [show F=U*diagR q*Uᴴ from rfl,diag_factors hu]
    simp only [q,p,inverse_root _ (h.eigenvalues_nonneg _)]
  refine ⟨F*Xᴴ,flip ?_,?_⟩
  · have hF : F.IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose _ (diagR_self _)
    rw [conjTranspose_mul,conjTranspose_conjTranspose,hF.eq,← Matrix.mul_assoc,Matrix.mul_assoc F,
      hd]
    change U*diagR _*Uᴴ*(U*diagR q*Uᴴ) ≤ _
    rw [diag_factors hu,Matrix.le_iff,← show U*diagR (fun _ => 1)*Uᴴ=1 by
      simp [diagR,show U*Uᴴ=1 from right_unitary _],← Matrix.sub_mul,← Matrix.mul_sub,
      ← diagR_sub]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply Matrix.PosSemidef.diagonal
    intro i
    apply Complex.nonneg_iff.mpr
    refine ⟨sub_nonneg.mpr ?_,rfl⟩
    unfold q
    by_cases hh : Real.sqrt (p i)=0
    · simp [hh]
    rw [mul_inv_cancel₀ hh]
  · rw [Matrix.mul_assoc,hd,fc_diag h.1]
    rfl

theorem root_props {X : Matrix A A ℂ} (hx : X.PosSemidef) :
    (cfc Real.sqrt X).PosSemidef ∧ cfc Real.sqrt X*cfc Real.sqrt X=X := by
  rw [fc_diag hx.1]
  exact spectral_sqrt (left_unitary _) (diagonalize hx.1) hx.eigenvalues_nonneg

theorem sqrt_diff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x-Real.sqrt y)^2 ≤ |x-y| := by
  rcases le_total x y with h|h
  · nlinarith [neg_le_abs (x-y),Real.sq_sqrt hx,Real.sq_sqrt hy,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg x)]
  · nlinarith [le_abs_self (x-y),Real.sq_sqrt hx,Real.sq_sqrt hy,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg y)]

theorem stability {X Y : Matrix A A ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    hsSq (cfc Real.sqrt X-cfc Real.sqrt Y)^2 ≤ (Fintype.card A:ℝ)*hsSq (X-Y) := by
  let U := hx.1.eigenvectorUnitary
  let V := hy.1.eigenvectorUnitary
  let w := fun i : A × A => Complex.normSq ((U.valᴴ*V.val) i.1 i.2)
  let f := fun i : A × A => hx.1.eigenvalues i.1 - hy.1.eigenvalues i.2
  have hw (i) : 0 ≤ w i := Complex.normSq_nonneg _
  have hh : ∑ i, w i=(Fintype.card A:ℝ) := by
    rw [Fintype.sum_prod_type]
    change (∑ i,∑ j,Complex.normSq ((U.valᴴ*V.val) i j))=_
    rw [← hsSq_entries,hsSq,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc U.val,right_unitary,Matrix.one_mul,left_unitary]
    simp
  rw [square_sum (diagonalize hx.1) (diagonalize hy.1) (left_unitary U)
      (right_unitary U) (left_unitary V) (right_unitary V),
    square_sum (fc_diag hx.1 _) (fc_diag hy.1 _) (left_unitary U)
      (right_unitary U) (left_unitary V) (right_unitary V)]
  have h : (∑ i,w i*|f i|)^2 ≤ (Fintype.card A:ℝ) * ∑ i,w i*(f i)^2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)*|f i|)
    simpa only [mul_pow,sq_abs,← mul_assoc,← sq,Real.sq_sqrt (hw _),hh] using hc
  refine le_trans (pow_le_pow_left₀ ?_ ?_ 2) h
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sqrt_diff (hx.eigenvalues_nonneg _) (hy.eigenvalues_nonneg _)) (hw i)

end UnitaryCapacity.Polar

