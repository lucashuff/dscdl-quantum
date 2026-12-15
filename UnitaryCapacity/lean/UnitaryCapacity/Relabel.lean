module

public import UnitaryCapacity.Stationary
public import UnitaryCapacity.Regroup

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Invariance of the coherent-information optimization under simultaneous
bijections of the system and environment indices. -/
namespace UnitaryCapacity.Relabel
open Operators Channel Spectral Stationary
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E F : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem ent (a : A ≃ B) {X : Matrix B B ℂ} (hx : X.IsHermitian) :
    entropy (X.submatrix a a)=entropy X := by
  let V := hx.eigenvectorUnitary.val.submatrix a a
  have hv : Vᴴ*V=1 := by
    unfold V
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      left_unitary,Matrix.submatrix_one_equiv]
  have hu : V*Vᴴ=1 := by
    unfold V
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      right_unitary,Matrix.submatrix_one_equiv]
  have he : X.submatrix a a=V*diagR (hx.eigenvalues ∘ a)*Vᴴ := by
    have hd : diagR (hx.eigenvalues ∘ a)=(diagR hx.eigenvalues).submatrix a a :=
      (Matrix.submatrix_diagonal_equiv (fun i => (hx.eigenvalues i:ℂ)) a).symm
    unfold V
    rw [hd,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv,← diagonalize hx]
  rw [entropy_formula hv hu he,entropy_eigen hx]
  exact congrArg Neg.neg (a.sum_comp (fun i => hx.eigenvalues i * Real.log (hx.eigenvalues i)))

theorem value {K : E → Matrix A A ℂ} {L : F → Matrix B B ℂ}
    (a : A ≃ B) (e : E ≃ F) (hK : ∀ i,K i=(L (e i)).submatrix a a)
    {X : Matrix B B ℂ} (hx : X.PosSemidef) :
    coherent K (X.submatrix a a)=coherent L X := by
  have hb : recv K (X.submatrix a a)=(recv L X).submatrix a a := by
    ext i j
    simp only [recv,Matrix.sum_apply,hK,Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv,Matrix.submatrix_apply]
    exact e.sum_comp (fun k => (L k*X*(L k)ᴴ) (a i) (a j))
  have he : env K (X.submatrix a a)=(env L X).submatrix e e := by
    ext i j
    simp only [env,joint,hK,Matrix.of_apply,Matrix.one_mul,Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv,Regroup.tr,Matrix.submatrix_apply]
  rw [coherent,hb,he,ent _ (recv_pos L hx).isHermitian,ent _ (env_pos L hx).isHermitian]
  rfl

theorem optimum {K : E → Matrix A A ℂ} {L : F → Matrix B B ℂ}
    (a : A ≃ B) (e : E ≃ F) (hK : ∀ i,K i=(L (e i)).submatrix a a)
    {θ : Matrix B B ℂ} {q : ℝ} (hθ : θ.PosDef) (ht : θ.trace=1)
    (hc : coherent L θ=q) (hm : ∀ X : Matrix B B ℂ,X.PosSemidef → X.trace=1 →
      X ≠ θ → coherent L X < q) :
    (θ.submatrix a a).PosDef ∧ (θ.submatrix a a).trace=1 ∧
    coherent K (θ.submatrix a a)=q ∧
    ∀ X : Matrix A A ℂ,X.PosSemidef → X.trace=1 → X ≠ θ.submatrix a a →
      coherent K X < q := by
  refine ⟨hθ.submatrix a.injective,(Regroup.tr _ _).trans ht,
    (value a e hK hθ.posSemidef).trans hc,?_⟩
  intro X hx ht' hne
  have hx' := hx.submatrix a.symm
  have hv := value a e hK hx'
  have hr : (X.submatrix a.symm a.symm).submatrix a a=X := by simp
  rw [hr] at hv
  rw [hv]
  refine hm _ hx' ((Regroup.tr _ _).trans ht') ?_
  intro h
  exact hne (hr.symm.trans (congrArg (fun M : Matrix B B ℂ => M.submatrix a a) h))

end UnitaryCapacity.Relabel

