module

public import Variance.Windows
public import Variance.Channel
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

noncomputable section
namespace Variance.Operator

open Matrix Channel Windows
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {A B I l : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype l]
    [DecidableEq A] [DecidableEq B] [DecidableEq l]

omit [DecidableEq A] in
lemma dot_norm (x : A → ℂ) :
    star x ⬝ᵥ x = ((‖WithLp.toLp 2 x‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow,dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct
    (WithLp.toLp 2 x) (WithLp.toLp 2 x)]
  exact inner_self_eq_norm_sq_to_K _

lemma norm_vectors (T : Op A) {C : ℝ} (hc : 0 ≤ C) :
    ‖T‖ ≤ C ↔ ∀ x : A → ℂ, (star (T *ᵥ x) ⬝ᵥ (T *ᵥ x)).re ≤ C^2 * (star x ⬝ᵥ x).re := by
  simp only [dot_norm, Complex.ofReal_re, ← mul_pow,
    sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))]
  constructor
  · intro h
    exact fun x => (l2_opNorm_mulVec T (WithLp.toLp 2 x)).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · intro h
    rw [l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ hc (fun x => h x.ofLp)

lemma norm_iff (T : Op A) {C : ℝ} (hc : 0 ≤ C) :
    ‖T‖ ≤ C ↔ (((C^2:ℝ) : ℂ) • (1 : Op A) - Tᴴ*T).PosSemidef := by
  rw [norm_vectors T hc, posSemidef_iff_dotProduct_mulVec]
  have hh : (((C^2:ℝ) : ℂ) • (1 : Op A) - Tᴴ*T).IsHermitian :=
    (isHermitian_one.smul (by simp [IsSelfAdjoint])).sub (isHermitian_conjTranspose_mul_self _)
  rw [and_iff_right hh]
  apply forall_congr'
  intro x
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    ← mulVec_mulVec, dotProduct_mulVec _ Tᴴ, ← star_mulVec, smul_eq_mul, dot_norm, dot_norm,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg]
  simp only [Complex.ofReal_re]

lemma pull_norm {K : I → Matrix B A ℂ} (hK : ∑ i, (K i)ᴴ * K i = 1)
    (T : Op B) : ‖pull K T‖ ≤ ‖T‖ := by
  have ht := (norm_iff T (norm_nonneg _)).mp le_rfl
  have hp := pull_positive K ht
  rw [map_sub,map_smul,pull_one _ hK] at hp
  exact (norm_iff _ (norm_nonneg _)).mpr
    (by simpa only [sub_add_sub_cancel] using hp.add (schwarz K hK T))

lemma expect_norm {u : A → ℂ} (hu : star u ⬝ᵥ u = 1) (T : Op A) :
    ‖star u ⬝ᵥ (T *ᵥ u)‖ ≤ ‖T‖ := by
  let x := WithLp.toLp 2 u
  have hx : ‖x‖ = 1 := by
    rw [dot_norm, Complex.ofReal_eq_one] at hu
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hu.trans (one_pow 2).symm)
  have h := norm_inner_le_norm x (WithLp.toLp 2 (T *ᵥ u)) (𝕜 := ℂ)
  rw [hx,one_mul] at h
  have he := l2_opNorm_mulVec T x
  rw [hx,mul_one] at he
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h.trans he

variable {E : l → Op A} {C : ℝ}

omit [DecidableEq A] [Fintype A] [DecidableEq l] in
lemma multiplier_sub (E : l → Op A) (c d : l → ℂ) :
    multiplier E c - multiplier E d = multiplier E (fun i => c i-d i) := by
  simp only [multiplier, sub_smul, Finset.sum_sub_distrib]

omit [DecidableEq A] [Fintype A] [DecidableEq l] in
lemma multiplier_add (E : l → Op A) (c d : l → ℂ) :
    multiplier E c + multiplier E d = multiplier E (fun i => c i+d i) := by
  simp only [multiplier, add_smul, Finset.sum_add_distrib]

omit [DecidableEq A] [Fintype A] [DecidableEq l] in
lemma multiplier_smul (E : l → Op A) (c : l → ℂ) (z : ℂ) :
    z • multiplier E c = multiplier E (fun i => z*c i) := by
  simp only [multiplier, Finset.smul_sum, smul_smul]

lemma multiplier_bound (hE : Resolution E) (hc : 0 ≤ C)
    {c : l → ℂ} (h : ∀ i, ‖c i‖ ≤ C) : ‖multiplier E c‖ ≤ C := by
  rw [norm_iff _ hc, hE.star, hE.mul, ← hE.one, multiplier_smul, multiplier_sub]
  apply posSemidef_sum
  intro i _
  have hp : (E i).PosSemidef := by
    simpa only [hE.orth, ite_true] using posSemidef_conjTranspose_mul_self (E i)
  apply hp.smul
  simp only [mul_one]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    Complex.zero_le_real, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

lemma multiplier_stable (hE : Resolution E) (hc : 0 ≤ C)
    {c d : l → ℂ} (h : ∀ i, ‖c i-d i‖ ≤ C) :
    ‖multiplier E c - multiplier E d‖ ≤ C := by
  rw [multiplier_sub]
  exact multiplier_bound hE hc h

lemma identity_bound : ‖(1 : Op A)‖ ≤ 1 := by
  rw [norm_iff _ zero_le_one]
  simp [PosSemidef.zero]

/-- Matrix element as a linear functional. -/
def expect (u : A → ℂ) : Op A →ₗ[ℂ] ℂ where
  toFun T := star u ⬝ᵥ T *ᵥ u
  map_add' T U := by rw [add_mulVec,dotProduct_add]
  map_smul' z T := by rw [smul_mulVec,dotProduct_smul]; rfl

lemma expect_one {u : A → ℂ} (hu : star u ⬝ᵥ u = 1) : expect u 1 = 1 := by
  change star u ⬝ᵥ (1 : Op A) *ᵥ u = 1
  rwa [one_mulVec]

omit [DecidableEq A] in
lemma expect_star (u : A → ℂ) (T : Op A) : expect u Tᴴ = conj (expect u T) := by
  change star u ⬝ᵥ Tᴴ *ᵥ u = star (star u ⬝ᵥ T *ᵥ u)
  rw [← Matrix.star_dotProduct, star_mulVec, dotProduct_mulVec]

omit [DecidableEq A] in
lemma expect_mul (u : A → ℂ) (T S : Op A) :
    expect u (T*S) = star (Tᴴ *ᵥ u) ⬝ᵥ S *ᵥ u := by
  change star u ⬝ᵥ (T*S) *ᵥ u = _
  rw [← mulVec_mulVec,dotProduct_mulVec,star_mulVec,conjTranspose_conjTranspose]

lemma eigenvalue_le {T : Op A} (hT : T.IsHermitian) (i : A) : |hT.eigenvalues i| ≤ ‖T‖ := by
  let : Nonempty A := ⟨i⟩
  simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem
    (hT.eigenvalues_mem_spectrum_real i)

end Variance.Operator
end
