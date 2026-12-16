module

public import Variance.RandomCode

@[expose] public section

noncomputable section
namespace Variance.Blocks
open Matrix Entropy RandomCode
open scoped MatrixOrder ComplexOrder
variable {D J : Type*} [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J]

omit [DecidableEq J] in
lemma repeat_tr (D : Type*) [Fintype D] [DecidableEq D] (A : Op J) :
    tr (repeated D A) = Fintype.card D * tr A := by
  simp [tr_sum,Fintype.sum_prod_type,repeated]

omit [Fintype D] [Fintype J] [DecidableEq J] in
lemma repeat_sub (D : Type*) [DecidableEq D] (A B : Op J) :
    repeated D (A-B) = repeated D A - repeated D B := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [repeated,h]

omit [Fintype D] [Fintype J] [DecidableEq J] in
lemma repeat_star (D : Type*) [DecidableEq D] (A : Op J) :
    repeated D Aᴴ = (repeated D A)ᴴ := by
  ext i j
  by_cases h : i.1 = j.1
  · simp [repeated,h]
  · simp [repeated,h,Ne.symm h]

omit [DecidableEq J] in
lemma repeat_mul (D : Type*) [Fintype D] [DecidableEq D] (A B : Op J) :
    repeated D (A*B) = repeated D A * repeated D B := by
  ext ⟨i,e⟩ ⟨j,f⟩
  simp [repeated, Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite,Finset.sum_ite_irrel]

lemma repeat_psd (D : Type*) [Fintype D] [DecidableEq D] {A : Op J} (h : A.PosSemidef) :
    (repeated D A).PosSemidef := by
  obtain ⟨X,hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [hX,Matrix.star_eq_conjTranspose,repeat_mul,repeat_star]
  exact posSemidef_conjTranspose_mul_self _

omit [Fintype J] in
lemma repeat_diag (D : Type*) [DecidableEq D] (c : J → ℝ) :
    repeated D (Entropy.diag c) = Entropy.diag (fun ie : D × J => c ie.2) := by
  ext ⟨i,e⟩ ⟨j,f⟩
  simp [repeated,Entropy.diag,diagonal_apply,ite_and]

lemma repeat_sqrt (D : Type*) [Fintype D] [DecidableEq D] (c : J → ℝ) (hc : ∀ j, 0 ≤ c j) :
    let A := Entropy.diag (fun ie : D × J => Real.sqrt (c ie.2))
    A.PosSemidef ∧ A*A = repeated D (Entropy.diag c) := by
  dsimp only
  constructor
  · rw [Entropy.diag,Matrix.posSemidef_diagonal_iff]
    exact fun _ => Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
  · rw [repeat_diag]
    simp only [Entropy.diag,diagonal_mul_diagonal,← Complex.ofReal_mul,
      Real.mul_self_sqrt (hc _)]

end Variance.Blocks
end
