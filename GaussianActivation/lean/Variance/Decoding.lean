module

public import Variance.RandomCode
public import Variance.Overlap

@[expose] public section

noncomputable section
namespace Variance.Decoding
open Matrix Entropy Overlap RandomCode
open scoped ComplexOrder

variable {A B I D J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype D] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq J]
  {P : Op B} {F : Op A} {V : Matrix B (D × J) ℂ} {a : A → ℝ}

def row (V : Matrix B (D × J) ℂ) (P : Op B) (j : J) : Matrix D B ℂ :=
  of fun i b => (Vᴴ * P) (i,j) b

omit [DecidableEq D] [DecidableEq J] in
lemma admissible (hp : Pᴴ = P) (h2 : P*P = P) (hv : (1-V*Vᴴ).PosSemidef) :
    (1 - ∑ j, (row V P j)ᴴ * row V P j).PosSemidef := by
  have he : ∑ j, (row V P j)ᴴ * row V P j = (Vᴴ * P)ᴴ * (Vᴴ * P) := by
    ext i k
    simp only [row,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,of_apply,
      Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [he,conjTranspose_mul,hp,conjTranspose_conjTranspose]
  have hh := (Polar.projection_complement hp h2).add (hv.conjTranspose_mul_mul_same P)
  rw [hp,Matrix.mul_sub P,Matrix.mul_one,Matrix.sub_mul,h2,sub_add_sub_cancel] at hh
  simpa only [Matrix.mul_assoc] using hh

omit [DecidableEq D] in
lemma unit_columns (hF : Fᴴ * F = Entropy.diag a) (ha : ∑ i, a i = 1)
    (s : D × A → Bool) : tr ((F * signs s)ᴴ * (F * signs s)) = Fintype.card D := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (signs s)ᴴ,hF]
  have hi (i : D) :
      ((signs s)ᴴ * Entropy.diag a * signs s) i i = 1 := by
    have h := diag_entry a (signs s)ᴴ i
    simpa [signs,ha] using h
  simp [tr_sum,hi]

omit [DecidableEq B] [DecidableEq D] [DecidableEq J] [DecidableEq A] [Fintype I]
    [Fintype D] [Fintype J] in
lemma entry (V : Matrix B (D × J) ℂ) (P : Op B) (F : Op A)
    (K : I → Matrix B A ℂ) (g : J → I) (s : D × A → Bool) (i : D) (j : J) :
    (Vᴴ * mix (fun j => P * (K (g j) * F)) s) (i,j) (i,j) =
      (row V P j * K (g j) * (F * signs s)) i i := by
  have he : (Vᴴ * mix (fun j => P * (K (g j) * F)) s) (i,j) (i,j) =
      (Vᴴ * (P * (K (g j) * F) * signs s)) (i,j) i := by rfl
  rw [he,Matrix.mul_assoc P,← Matrix.mul_assoc, Matrix.mul_assoc (K (g j)),
    Matrix.mul_assoc (row V P j)]
  rfl

omit [DecidableEq B] [DecidableEq A] [Fintype I] in
lemma total (V : Matrix B (D × J) ℂ) (P : Op B) (F : Op A)
    (K : I → Matrix B A ℂ) (g : J → I) (s : D × A → Bool) (r : J → ℝ) :
    tr (combine r (row V P) K g (F * signs s)) =
      tr (Entropy.diag (fun ie : D × J => r ie.2) *
        (Vᴴ * mix (fun j => P * (K (g j) * F)) s)) := by
  rw [diag_tr,tr_sum,Fintype.sum_prod_type]
  simp only [entry,combine,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.re_sum,
    Complex.re_ofReal_mul]

end Variance.Decoding
end
