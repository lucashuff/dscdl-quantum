module

public import Variance.Compression
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Variance.Windows

open Matrix Compression MeasureTheory
open scoped ComplexOrder ComplexConjugate InnerProductSpace
variable {p l a : Type*} [Fintype a] [Fintype p] [Fintype l]
    [DecidableEq a] [DecidableEq p] [DecidableEq l]

/-- A finite orthogonal resolution of the identity, allowing zero parts. -/
structure Resolution (E : l → Matrix a a ℂ) : Prop where
  orth : ∀ i j, (E i)ᴴ * E j = if i = j then E i else 0
  total : ∑ i, E i = 1

/-- First measure in the E decomposition coherently, then in the F decomposition. -/
def pieces (F : p → Matrix a a ℂ) (E : l → Matrix a a ℂ)
    (i : p × l) := F i.1 * E i.2

variable {F : p → Matrix a a ℂ} {E : l → Matrix a a ℂ}

theorem two_resolutions (hF : Resolution F) (hE : Resolution E)
    (G : Matrix (p × l) (p × l) ℂ) (H : Matrix l l ℂ)
    (hh : ∀ u i j, G (u,i) (u,j) = H i j) (hd : ∀ i, H i i = 1) :
    (∑ i, ∑ j, G i j • ((pieces F E i)ᴴ * pieces F E j)) = 1 := by
  have pair (u i v j) :
      G (u,i) (v,j) • ((pieces F E (u,i))ᴴ * pieces F E (v,j)) =
      if u = v then H i j • ((E i)ᴴ * F u * E j) else 0 := by
    simp only [pieces, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F u)ᴴ, hF.orth]
    by_cases h : u = v
    · subst v
      simp [hh]
    · simp [h]
  have reduce (u i) :
      (∑ v, ∑ j, if u = v then H i j • ((E i)ᴴ * F u * E j) else 0) =
      ∑ j, H i j • ((E i)ᴴ * F u * E j) := by
    rw [Finset.sum_comm]
    simp
  simp only [Fintype.sum_prod_type, pair, reduce]
  rw [Finset.sum_comm]
  have collapse (i) : (∑ u, ∑ j, H i j • ((E i)ᴴ * F u * E j)) = E i := by
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hF.total,
      Matrix.mul_one, hE.orth]
    simp [smul_ite, hd]
  simp only [collapse, hE.total]

section
omit [DecidableEq p] [DecidableEq l] [Fintype p] [Fintype l]

def modulate (w : p → ℝ) (g : l → ℝ → ℂ) (i : p × l) (x : ℝ) :=
  Complex.exp ((w i.1 * x : ℝ) * Complex.I) * g i.2 x

lemma mod_norm (w : p → ℝ) (g : l → ℝ → ℂ) (i : p × l) (x : ℝ) :
    ‖modulate w g i x‖ = ‖g i.2 x‖ := by
  rw [modulate, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma mod_continuous (w : p → ℝ) {g : l → ℝ → ℂ} (hg : ∀ i, Continuous (g i))
    (i : p × l) : Continuous (modulate w g i) := by
  unfold modulate
  fun_prop

lemma mod_sq (w : p → ℝ) {g : l → ℝ → ℂ} (hg : ∀ i, Continuous (g i))
    (hi : ∀ i, Integrable (fun x => ‖g i x‖^2)) :
    squareIntegrable volume (modulate w g) := by
  intro i j
  apply ((hi i.2).add (hi j.2)).mono'
  · exact ((mod_continuous w hg i).star.mul (mod_continuous w hg j)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  simp only [norm_mul, Complex.norm_conj, mod_norm, Pi.add_apply]
  nlinarith [sq_nonneg (‖g i.2 x‖ - ‖g j.2 x‖)]

lemma equal_frequency (w : p → ℝ) (g : l → ℝ → ℂ) (u : p) (i j : l) :
    overlap volume (modulate w g) (u,i) (u,j) = overlap volume g i j := by
  simp only [overlap, of_apply, modulate, map_mul]
  congr 1
  funext x
  rw [mul_mul_mul_comm, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  simp

end

/-- Overlap completeness is independent of both the spectrum and phases. -/
theorem modulated_complete (hF : Resolution F) (hE : Resolution E)
    (w : p → ℝ) {g : l → ℝ → ℂ} (hn : ∀ i, (∫ x, ‖g i x‖^2) = 1) :
    (∑ i, ∑ j, overlap volume (modulate w g) i j •
      ((pieces F E i)ᴴ * pieces F E j)) = 1 := by
  apply two_resolutions hF hE _ (overlap volume g) (equal_frequency w g)
  intro i
  simp only [overlap, of_apply, Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal,
    hn, Complex.ofReal_one]

variable {A : Matrix a a ℂ}

/-- Resolve along an orthonormal eigenbasis. Equal eigenvalues may be
kept separate throughout the construction. -/
def proj (hA : A.IsHermitian) (i : a) : Matrix a a ℂ :=
  Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.single i i 1)

theorem resolution (hA : A.IsHermitian) : Resolution (proj hA) := by
  let e := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  constructor
  · intro i j
    change star (e (single i i 1)) * e (single j j 1) = if i = j then e (single i i 1) else 0
    rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, conjTranspose_single, star_one]
    by_cases h : i = j
    · subst j
      rw [single_mul_single_same, one_mul, ite_eq_left rfl]
    · rw [single_mul_single_of_ne _ _ _ _ h, map_zero, ite_eq_right h]
  · simp only [proj, ← map_sum, Matrix.sum_single_one, map_one]

def multiplier (P : l → Matrix a a ℂ) (z : l → ℂ) := ∑ i, z i • P i

lemma expansion (hA : A.IsHermitian) :
    multiplier (proj hA) (fun i => (hA.eigenvalues i : ℂ)) = A := by
  let e := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  have hd : (∑ i, (hA.eigenvalues i : ℂ) • (single i i 1 : Matrix a a ℂ)) =
      diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    ext i j
    simp [Matrix.sum_apply, single_apply, diagonal_apply, ite_and, eq_comm]
  calc
    _ = e (∑ i, (hA.eigenvalues i : ℂ) • single i i 1) := by
      simp only [map_sum, map_smul, e, multiplier, proj]
    _ = A := by rw [hd]; exact hA.spectral_theorem.symm

lemma Resolution.adjoint (hE : Resolution E) (i) : (E i)ᴴ = E i := by
  calc
    _ = (E i)ᴴ * ∑ j, E j := by rw [hE.total, Matrix.mul_one]
    _ = E i := by simp [Matrix.mul_sum, hE.orth]

lemma Resolution.product (hE : Resolution E) (i j) :
    E i * E j = if i = j then E i else 0 := by
  simpa only [hE.adjoint] using hE.orth i j

lemma Resolution.star (hE : Resolution E) (c : l → ℂ) :
    (multiplier E c)ᴴ = multiplier E (fun i => conj (c i)) := by
  simp only [multiplier, conjTranspose_sum, conjTranspose_smul, Complex.star_def, hE.adjoint]

lemma Resolution.mul (hE : Resolution E) (c d : l → ℂ) :
    multiplier E c * multiplier E d = multiplier E (fun i => c i * d i) := by
  unfold multiplier
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mul_sum, hE.product, smul_ite, smul_smul]

lemma Resolution.one (hE : Resolution E) : multiplier E (fun _ => 1) = 1 := by
  simpa [multiplier] using hE.total

lemma Resolution.unity (hE : Resolution E) {c : l → ℂ} (hc : ∀ i, ‖c i‖ = 1) :
    (multiplier E c)ᴴ * multiplier E c = 1 := by
  rw [hE.star, hE.mul]
  simpa only [Complex.conj_mul', hc, Complex.ofReal_one, one_pow] using hE.one

omit [DecidableEq p] [DecidableEq l] [DecidableEq a] in
lemma pieces_sum (F : p → Matrix a a ℂ) (E : l → Matrix a a ℂ)
    (w : p → ℝ) (g : l → ℝ → ℂ) (x : ℝ) :
    (∑ i, modulate w g i x • pieces F E i) =
    multiplier F (fun i => Complex.exp ((w i * x : ℝ) * Complex.I)) *
    multiplier E (fun j => g j x) := by
  simp only [multiplier, Fintype.sum_prod_type, modulate, pieces]
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]

end Variance.Windows
end
