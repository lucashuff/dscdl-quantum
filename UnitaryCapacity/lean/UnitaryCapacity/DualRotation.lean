module

public import UnitaryCapacity.DualSlope
public import UnitaryCapacity.Exchange

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Move the receiver inequality out of the basis diagonalizing the
reference.  The alternative is only assumed positive semidefinite. -/
namespace UnitaryCapacity.DualRotation
open Operators Channel Spectral Exchange
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {A : Type*} [Fintype A] [DecidableEq A]
variable {P : Matrix A A ℂ}

theorem product (hp : Pᴴ*P=1) (X Y : Matrix A A ℂ) :
    (P*X*Pᴴ)*(P*Y*Pᴴ) = P*(X*Y)*Pᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Pᴴ P,hp,Matrix.one_mul]

theorem inv (hp : Pᴴ*P=1) (hu : P*Pᴴ=1) {X : Matrix A A ℂ} (hx : X.PosDef) :
    (P*X*Pᴴ)⁻¹=P*X⁻¹*Pᴴ := by
  apply Matrix.inv_eq_right_inv
  rw [product hp,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hx.isUnit),
    Matrix.mul_one,hu]

theorem positive (hp : Pᴴ*P=1) (hu : P*Pᴴ=1) {X : Matrix A A ℂ} (hx : X.PosDef) :
    (P*X*Pᴴ).PosDef := by
  have h₁ : IsUnit P := ⟨⟨P,Pᴴ,hu,hp⟩,rfl⟩
  have h₂ : IsUnit Pᴴ := ⟨⟨Pᴴ,P,hp,hu⟩,rfl⟩
  exact (hx.posSemidef.mul_mul_conjTranspose_same _).posDef_iff_isUnit.mpr
    ((h₁.mul hx.isUnit).mul h₂)

theorem logarithm (hp : Pᴴ*P=1) (hu : P*Pᴴ=1) {X : Matrix A A ℂ}
    (hx : X.IsHermitian) :
    cfc Real.log (P*X*Pᴴ) = P*cfc Real.log X*Pᴴ := by
  let U := hx.eigenvectorUnitary
  have h₁ : (P*U.val)ᴴ*(P*U.val)=1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Pᴴ,hp,
      Matrix.mul_one,left_unitary]
  have h₂ : (P*U.val)*(P*U.val)ᴴ=1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ U.val,right_unitary,
      Matrix.mul_one,hu]
  have he : P*X*Pᴴ=(P*U.val)*diagR hx.eigenvalues*(P*U.val)ᴴ := by
    have h := diagonalize hx
    change X=U.val*diagR _*U.valᴴ at h
    refine (congrArg (fun Z => P*Z*Pᴴ) h).trans ?_
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [spectral_fc h₁ h₂ he,spectral_fc (left_unitary _) (right_unitary _) (diagonalize hx)]
  simp only [U,conjTranspose_mul,Matrix.mul_assoc]

theorem expectation (hp : Pᴴ*P=1) (hu : P*Pᴴ=1) {Z : Matrix A A ℂ}
    (hz : Z.IsHermitian) (X : Matrix A A ℂ) :
    ((P*X*Pᴴ)*cfc Real.log (P*Z*Pᴴ)).trace.re = (X*cfc Real.log Z).trace.re := by
  rw [logarithm hp hu hz,product hp,unit_trace hp]

theorem relative (hp : Pᴴ*P=1) (hu : P*Pᴴ=1) {X T : Matrix A A ℂ}
    (hx : X.IsHermitian) (ht : T.IsHermitian) :
    rel (P*X*Pᴴ) (P*T*Pᴴ) = rel X T := by
  rw [rel,rel,unitary_entropy hp hu hx,expectation hp hu ht]

theorem receiver {X Z S : Matrix A A ℂ} (hx : X.PosSemidef) (ht : X.trace.re=1)
    (hz : Z.PosDef) (hs : S.PosDef)
    (hw : (S*Z⁻¹*S*Z⁻¹).trace.re ≤ 1) :
    -2*(X*cfc Real.log Z).trace.re ≤ rel X (S*S) := by
  let U := hs.1.eigenvectorUnitary
  let P := U.valᴴ
  let r (i) := Real.sqrt (hs.1.eigenvalues i)
  have hp : Pᴴ*P=1 := by rw [show P=U.valᴴ from rfl,conjTranspose_conjTranspose,right_unitary]
  have hu : P*Pᴴ=1 := by rw [show P=U.valᴴ from rfl,conjTranspose_conjTranspose,left_unitary]
  have hr : ∀ i, 0 < r i := fun i => Real.sqrt_pos.mpr (hs.eigenvalues_pos _)
  have hroot : P*S*Pᴴ=root r := by
    have he : S=U.val*diagR hs.1.eigenvalues*U.valᴴ := diagonalize hs.1
    have he' : P*S*Pᴴ=diagR hs.1.eigenvalues := by
      unfold P
      conv_lhs => rw [he]
      rw [conjTranspose_conjTranspose,← Matrix.mul_assoc U.valᴴ,
        ← Matrix.mul_assoc U.valᴴ,left_unitary,Matrix.one_mul,Matrix.mul_assoc,
        left_unitary,Matrix.mul_one]
    rw [he']
    have he'' (i) : (r i:ℂ)^2=(hs.1.eigenvalues i:ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (hs.eigenvalues_pos i).le]
    simp [root,diagR,he'']
  have hs' : P*(S*S)*Pᴴ=spec r := by rw [← product hp,hroot,root_sq]
  have hS : (S*S).IsHermitian := by rw [IsHermitian,conjTranspose_mul,hs.1.eq]
  have hw' : (root r*(P*Z*Pᴴ)⁻¹*root r*(P*Z*Pᴴ)⁻¹).trace.re ≤ 1 := by
    rw [← hroot,inv hp hu hz,product hp,product hp,product hp,unit_trace hp]
    exact hw
  have h := DualSlope.lower (hx.mul_mul_conjTranspose_same P) (by rw [unit_trace hp,ht])
    (positive hp hu hz) hr hw'
  rwa [← hs',relative hp hu hx.1 hS,expectation hp hu hz.1] at h

end UnitaryCapacity.DualRotation
