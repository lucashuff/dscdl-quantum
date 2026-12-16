module

public import Variance.States
public import Variance.Tensor

@[expose] public section

noncomputable section
namespace Variance.Regroup
open Matrix Entropy Tensor States
open scoped ComplexOrder

variable {A A' B B' I I' : Type*}
    [Fintype A] [Fintype A'] [Fintype B] [Fintype B'] [Fintype I] [Fintype I']
    {K : I → Matrix B A ℂ} {H : I' → Matrix B' A' ℂ}

lemma trace_change (e : A' ≃ A) (X : Op A) :
    (X.submatrix e e).trace = X.trace :=
  e.sum_comp (fun i => X i i)

lemma entropy_change [DecidableEq A] [DecidableEq A']
    (e : A' ≃ A) {X : Op A} {Y : Op A'} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (he : Y = X.submatrix e e) : entropy hy = entropy hx := by
  have h1 : ((U hx).submatrix e e)ᴴ * (U hx).submatrix e e = 1 := by
    rw [conjTranspose_submatrix,submatrix_mul_equiv,unit_left,submatrix_one_equiv]
  have h2 : (U hx).submatrix e e * Entropy.diag (hx.eigenvalues ∘ e) *
      ((U hx).submatrix e e)ᴴ = Y := by
    have hd : Entropy.diag (hx.eigenvalues ∘ e) = (Entropy.diag hx.eigenvalues).submatrix e e :=
      (submatrix_diagonal (fun i => (hx.eigenvalues i : ℂ)) _ e.injective).symm
    rw [hd,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,he]
    exact congrArg (fun Z : Op A => Z.submatrix e e) (spectral_id hx)
  rw [entropy_diagonalize hy _ _ h1 h2,Entropy.entropy]
  exact congrArg Neg.neg (e.sum_comp (fun i => hx.eigenvalues i * Real.log (hx.eigenvalues i)))

omit [Fintype B] [Fintype B'] in
lemma push_change (ea : A' ≃ A) (eb : B' ≃ B) (ei : I' ≃ I)
    (h : ∀ i y x, H i y x = K (ei i) (eb y) (ea x)) (ρ : Op A) :
    Local.push H (ρ.submatrix ea ea) = (Local.push K ρ).submatrix eb eb := by
  have hh (i : I') : H i = (K (ei i)).submatrix eb ea := Matrix.ext (h i)
  have h1 (i : I') : H i * ρ.submatrix ea ea * (H i)ᴴ =
      (K (ei i) * ρ * (K (ei i))ᴴ).submatrix eb eb := by
    rw [hh,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
  ext y z
  simp only [Local.push,Matrix.sum_apply,h1,Matrix.submatrix_apply]
  exact ei.sum_comp (fun i => (K i * ρ * (K i)ᴴ) (eb y) (eb z))

lemma info_change [DecidableEq B] [DecidableEq B'] [DecidableEq I] [DecidableEq I']
    (ea : A' ≃ A) (eb : B' ≃ B) (ei : I' ≃ I)
    (h : ∀ i y x, H i y x = K (ei i) (eb y) (ea x)) {ρ : Op A} (hp : ρ.PosSemidef) :
    information H (ρ.submatrix ea ea) (hp.submatrix ea) = information K ρ hp := by
  unfold information
  apply congrArg₂ (fun x y : ℝ => x-y)
  · exact entropy_change eb _ _ (push_change ea eb ei h ρ)
  · exact entropy_change ei _ _ (push_change ea ei eb (fun y i x => h i y x) ρ)

variable {m b : ℕ}

/-- Uncurry and relabel the slot set. -/
def unroll (e : Fin m × Fin b ≃ Fin (m*b)) (X : Type*) :
    (Fin (m*b) → X) ≃ (Fin m → Fin b → X) :=
  (Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

omit [Fintype A] [Fintype B] [Fintype I] in
lemma entries (e : Fin m × Fin b ≃ Fin (m*b)) (K : I → Matrix B A ℂ)
    (i : Fin (m*b) → I) (y : Fin (m*b) → B) (x : Fin (m*b) → A) :
    family (Fin (m*b)) K i y x =
      family (Fin m) (family (Fin b) K) (unroll e I i) (unroll e B y) (unroll e A x) := by
  simp only [family,pack,of_apply]
  rw [← e.prod_comp,Fintype.prod_prod_type]
  rfl

lemma flatten [DecidableEq B] [DecidableEq I]
    {ρ : Op (Fin m → Fin b → A)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ (σ : Op (Fin (m*b) → A)) (hq : σ.PosSemidef), σ.trace = 1 ∧
      information (family (Fin (m*b)) K) σ hq =
        information (family (Fin m) (family (Fin b) K)) ρ hp := by
  let e : Fin m × Fin b ≃ Fin (m*b) := Fintype.equivOfCardEq (by simp)
  exact ⟨_,hp.submatrix (unroll e A),(trace_change _ ρ).trans ht,
    info_change _ _ _ (entries e K) hp⟩

end Variance.Regroup
end
