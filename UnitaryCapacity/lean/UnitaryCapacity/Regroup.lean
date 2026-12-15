module

public import UnitaryCapacity.Spectral
public import UnitaryCapacity.Channel

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Reindexing of the two filter costs and regrouping repetitions
of heterogeneous tensor products. -/
namespace UnitaryCapacity.Regroup
open Operators Channel Spectral
open scoped ComplexOrder Matrix.Norms.L2Operator

section Reindex
variable {A B E F : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]

theorem tr (a : A ≃ B) (X : Matrix B B ℂ) :
    (X.submatrix a a).trace=X.trace := a.sum_comp (fun i => X i i)

theorem hs (a : A ≃ B) (X : Matrix B B ℂ) :
    hsSq (X.submatrix a a)=hsSq X := by
  rw [hsSq,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,tr,hsSq]

omit [Fintype A] [Fintype B] in
theorem self (a : A ≃ B) {X : Matrix B B ℂ} (hx : X.IsHermitian) :
    (X.submatrix a a).IsHermitian := by
  rw [Matrix.IsHermitian,Matrix.conjTranspose_submatrix,hx.eq]

variable [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq F]

theorem inv (a : A ≃ B) {X : Matrix B B ℂ} (hx : X.PosDef) :
    (X.submatrix a a)⁻¹=(X⁻¹).submatrix a a := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.submatrix_mul_equiv,Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hx.isUnit),Matrix.submatrix_one_equiv]

omit [DecidableEq A] [DecidableEq B] in
theorem weight {K : E → Matrix A A ℂ} {L : F → Matrix B B ℂ}
    (a : A ≃ B) (e : E ≃ F) (hK : ∀ i,K i=(L (e i)).submatrix a a)
    {r : E → ℝ} {s : F → ℝ} (hr : ∀ i,r i=s (e i))
    (X W : Matrix B B ℂ) :
    weighted K r (X.submatrix a a) (W.submatrix a a)=
      (weighted L s X W).submatrix e e := by
  ext i j
  simp only [weighted_entry,hK,hr,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    tr,Matrix.submatrix_apply]

theorem transfer {K : E → Matrix A A ℂ} {L : F → Matrix B B ℂ}
    (a : A ≃ B) (e : E ≃ F) (hK : ∀ i,K i=(L (e i)).submatrix a a)
    {r : E → ℝ} {s : F → ℝ} (hr : ∀ i,r i=s (e i))
    {τ : Matrix A A ℂ} {σ : Matrix B B ℂ} (ht : τ=σ.submatrix a a)
    (hf : ∀ Y : Matrix B B ℂ,Y.PosSemidef → Y.trace=1 →
      ∃ W : Matrix B B ℂ,W.PosDef ∧ hsSq (weighted L s Y W) ≤ 1 ∧
        ∀ T : Matrix B B ℂ,T.IsHermitian → T*T=σ → (T*W⁻¹*T*W⁻¹).trace.re ≤ 1)
    (X : Matrix A A ℂ) (hx : X.PosSemidef) (hn : X.trace=1) :
    ∃ W : Matrix A A ℂ,W.PosDef ∧ hsSq (weighted K r X W) ≤ 1 ∧
      ∀ T : Matrix A A ℂ,T.IsHermitian → T*T=τ → (T*W⁻¹*T*W⁻¹).trace.re ≤ 1 := by
  obtain ⟨W,hw,hw',h⟩ := hf _ (hx.submatrix a.symm) ((tr _ _).trans hn)
  refine ⟨W.submatrix a a,hw.submatrix a.injective,?_,?_⟩
  · have h1 := weight a e hK hr (X.submatrix a.symm a.symm) W
    rw [show (X.submatrix a.symm a.symm).submatrix a a=X by simp] at h1
    rwa [h1,hs]
  · intro T hT he
    have he' : T.submatrix a.symm a.symm*T.submatrix a.symm a.symm=σ := by
      rw [Matrix.submatrix_mul_equiv,he,ht]
      simp
    have h2 := h _ (self _ hT) he'
    have h3 := congrArg Complex.re (tr a
      (T.submatrix a.symm a.symm*W⁻¹*T.submatrix a.symm a.symm*W⁻¹))
    rw [inv a hw]
    rw [← Matrix.submatrix_mul_equiv _ _ _ a,← Matrix.submatrix_mul_equiv _ _ _ a,
      ← Matrix.submatrix_mul_equiv _ _ _ a,
      show (T.submatrix a.symm a.symm).submatrix a a=T by simp] at h3
    exact h3.le.trans h2

end Reindex

section Grouping
variable {S I : Type} [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
    {A E : S → Type} [∀ t,Fintype (A t)] [∀ t,Fintype (E t)]

def flatten (I : Type) (A : S → Type) :
    (I → ∀ t,A t) ≃ ((p : I × S) → A p.2) where
  toFun x p := x p.1 p.2
  invFun y i t := y (i,t)
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq S] [(t : S) → Fintype (A t)] in
theorem repeat_tensor (I : Type) [Fintype I] [DecidableEq I] (X : ∀ t,Matrix (A t) (A t) ℂ) :
    tensor (S := I) (A := fun _ => ∀ t,A t) (B := fun _ => ∀ t,A t) (fun _ => tensor X) =
      (tensor (S := I × S) (A := fun p => A p.2) (B := fun p => A p.2)
        (fun p => X p.2)).submatrix (flatten I A) (flatten I A) := by
  ext i j
  simp only [tensor,of_apply,Matrix.submatrix_apply,Fintype.prod_prod_type]
  rfl

omit [DecidableEq S] [DecidableEq I] [(t : S) → Fintype (A t)] [(t : S) → Fintype (E t)] in
theorem repeat_K (K : ∀ t,E t → Matrix (A t) (A t) ℂ) (e : I → ∀ t,E t) :
    prodK (S := I) (A := fun _ => ∀ t,A t) (B := fun _ => ∀ t,A t)
      (E := fun _ => ∀ t,E t) (fun _ => prodK K) e =
    (prodK (S := I × S) (A := fun p => A p.2) (B := fun p => A p.2)
      (E := fun p => E p.2) (fun p => K p.2) (flatten I E e)).submatrix
        (flatten I A) (flatten I A) := by
  ext i j
  simp only [prodK,tensor,of_apply,Matrix.submatrix_apply,Fintype.prod_prod_type]
  rfl

omit [DecidableEq S] [DecidableEq I] [(t : S) → Fintype (E t)] in
theorem repeat_r (r : ∀ t,E t → ℝ) (e : I → ∀ t,E t) :
    (∏ i,prodR r (e i))=prodR (S := I × S) (E := fun p => E p.2)
      (fun p => r p.2) (flatten I E e) := by
  simp only [prodR,Fintype.prod_prod_type]
  rfl

theorem positive [∀ t,DecidableEq (A t)] [DecidableEq (∀ t,A t)]
    {X : ∀ t,Matrix (A t) (A t) ℂ} (hx : ∀ t,(X t).PosDef) :
    (tensor X).PosDef := by
  apply (tensor_psd (fun t => (hx t).posSemidef)).posDef_iff_isUnit.mpr
  have h (t) : X t*(X t)⁻¹=1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hx t).isUnit)
  have h' : tensor X*tensor (fun t => (X t)⁻¹)=1 := by
    rw [tensor_mul]
    simp_rw [h,tensor_one]
  exact isUnit_of_mul_isUnit_left (show IsUnit (tensor X*tensor (fun t => (X t)⁻¹)) by rw [h'];exact isUnit_one)

end Grouping

end UnitaryCapacity.Regroup

