module

public import Variance.Entropy
public import Variance.Channel

@[expose] public section

noncomputable section
namespace Variance.Overlap
open Matrix Entropy
open scoped ComplexOrder ComplexConjugate

variable {D A B I J : Type*} [Fintype D] [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  {X : Matrix A D ℂ} {V : J → Matrix D B ℂ} {K : I → Matrix B A ℂ}
  {c : J → ℝ} {g : J → I} {L : Op D}

def mass (u : A → ℂ) : ℝ := (star u ⬝ᵥ u).re

def mean (L : Op D) (u : D → ℂ) : ℝ := (star u ⬝ᵥ L *ᵥ u).re

def combine (c : J → ℝ) (V : J → Matrix D B ℂ) (K : I → Matrix B A ℂ)
    (g : J → I) (X : Matrix A D ℂ) : Op D :=
  ∑ j, (c j : ℂ) • (V j * K (g j) * X)

lemma positive (u : A → ℂ) : 0 ≤ mass u :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg u)).1

lemma gain (T : Matrix A D ℂ) (u : D → ℂ) :
    star u ⬝ᵥ ((Tᴴ * T) *ᵥ u) = star (T *ᵥ u) ⬝ᵥ (T *ᵥ u) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec,star_mulVec]

lemma dot_bound (x y : A → ℂ) :
    ‖star x ⬝ᵥ y‖^2 ≤ mass x * mass y := by
  rw [mass,mass,Channel.norm_expand,Channel.norm_expand]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => ‖x j‖) (fun j => ‖y j‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [dotProduct, Pi.star_apply, norm_mul, norm_star] using
    norm_sum_le Finset.univ (fun j => star x j * y j)

lemma dot_real (z : ℂ) : z.re^2 ≤ ‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith [sq_nonneg z.im]

omit [Fintype I] in
lemma weighted (hc : ∑ j, c j ^ 2 ≤ 1) (M : J → Op D) (u : D → ℂ) :
    mean (∑ j, (c j : ℂ) • M j) u ^ 2 ≤ ∑ j, ‖star u ⬝ᵥ (M j *ᵥ u)‖^2 := by
  simp only [mean,Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul,Complex.re_sum,Complex.re_ofReal_mul]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c
    (fun j => (star u ⬝ᵥ (M j *ᵥ u)).re)).trans ?_
  exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hc).trans
    (Finset.sum_le_sum fun _ _ => dot_real _)

lemma subset_sum (hg : Function.Injective g) (f : I → ℝ) (hp : ∀ i, 0 ≤ f i) :
    ∑ j, f (g j) ≤ ∑ i, f i := by
  classical
  rw [← Finset.sum_image hg.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hp i

variable [DecidableEq A] [DecidableEq B] [DecidableEq D]

omit [DecidableEq D] [DecidableEq B] in
lemma preserved (hK : ∑ i, (K i)ᴴ * K i = 1) (u : A → ℂ) :
    ∑ i, mass (K i *ᵥ u) = mass u := by
  have h := congrArg (fun Z : Op A => (star u ⬝ᵥ (Z *ᵥ u)).re) hK
  simpa only [Matrix.sum_mulVec,dotProduct_sum,Complex.re_sum,gain,
    Matrix.one_mulVec,mass] using h

omit [DecidableEq D] in
lemma attenuated (hV : (1 - ∑ j, (V j)ᴴ * V j).PosSemidef) (j : J) (u : B → ℂ) :
    mass (V j *ᵥ u) ≤ mass u := by
  have h := (Complex.nonneg_iff.mp (hV.dotProduct_mulVec_nonneg u)).1
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,Complex.sub_re,sub_nonneg,
    Matrix.sum_mulVec,dotProduct_sum,Complex.re_sum] at h
  simp only [gain] at h
  exact (Finset.single_le_sum (f := fun k => mass (V k *ᵥ u))
    (fun k _ => positive _) (Finset.mem_univ j)).trans h

omit [DecidableEq D] in
lemma overlap (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hV : (1 - ∑ j, (V j)ᴴ * V j).PosSemidef)
    (hg : Function.Injective g) (hc : ∑ j, c j ^ 2 ≤ 1) (X : Matrix A D ℂ) (u : D → ℂ) :
    mean (combine c V K g X) u ^ 2 ≤ mass u * mass (X *ᵥ u) := by
  refine (weighted hc (fun j => V j * K (g j) * X) u).trans ?_
  calc
    _ ≤ ∑ j, mass u * mass (K (g j) *ᵥ (X *ᵥ u)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      exact (dot_bound _ _).trans (mul_le_mul_of_nonneg_left (attenuated hV j _) (positive u))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((subset_sum hg (fun i => mass (K i *ᵥ (X *ᵥ u)))
        (fun i => positive _)).trans (preserved hK _).le) (positive u)

def defect (X : Matrix A D ℂ) (L : Op D) := Xᴴ * X + 1 - (L + Lᴴ)

omit [DecidableEq A] in
lemma expectation (X : Matrix A D ℂ) (L : Op D) (u : D → ℂ) :
    mean (defect X L) u = mass (X *ᵥ u) + mass u - 2*mean L u := by
  have h : star u ⬝ᵥ (Lᴴ *ᵥ u) = star (star u ⬝ᵥ (L *ᵥ u)) := by
    rw [dotProduct_mulVec,← star_mulVec,← Matrix.star_dotProduct]
  simp only [mean,mass,defect,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_add,Complex.sub_re,Complex.add_re,gain,h,
    Complex.star_def,Complex.conj_re,two_mul]

omit [DecidableEq A] in
lemma defect_positive (ho : ∀ u, mean L u ^ 2 ≤ mass u * mass (X *ᵥ u)) :
    (defect X L).PosSemidef := by
  have hh : (defect X L).IsHermitian :=
    ((isHermitian_conjTranspose_mul_self _).add isHermitian_one).sub
      (by rw [IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm])
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh,fun u => ?_⟩
  rw [← Channel.real_expectation _ hh u,Complex.zero_le_real]
  change 0 ≤ mean (defect X L) u
  rw [expectation]
  have hsq : (2*mean L u)^2 ≤ (mass (X *ᵥ u)+mass u)^2 := by
    linarith only [ho u,sq_nonneg (mass (X *ᵥ u)-mass u)]
  exact sub_nonneg.mpr (le_of_sq_le_sq hsq (add_nonneg (positive _) (positive _)))

omit [DecidableEq A] in
lemma defect_trace (hX : tr (Xᴴ * X) = Fintype.card D)
    {η : ℝ} (hL : (Fintype.card D:ℝ)*(1-η) ≤ tr L) :
    tr (defect X L) ≤ 2*Fintype.card D*η := by
  rw [defect,tr_sub,tr_add,tr_add,tr_adj,hX,show tr (1 : Op D) = (Fintype.card D:ℝ)
    by simp [tr]]
  linarith only [hL]

lemma from_error {z m k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hz : z^2 ≤ k*m) (he : m+k-2*z ≤ t^2*k) :
    (1-t)*k ≤ z ∧ m ≤ (1+t)^2*k := by
  have hs : (z-k)^2 ≤ (t*k)^2 := by
    linarith only [hz,mul_le_mul_of_nonneg_left he hk]
  have h1 := le_of_sq_le_sq hs (mul_nonneg ht hk)
  rw [← neg_sq (z-k)] at hs
  have h2 := le_of_sq_le_sq hs (mul_nonneg ht hk)
  constructor <;> linarith

variable {C : Type*} [Fintype C] [DecidableEq C] {P : Matrix D C ℂ} {t : ℝ}

omit [DecidableEq A] in
theorem subspace (ho : ∀ u, mean L u ^ 2 ≤ mass u * mass (X *ᵥ u))
    (hP : Pᴴ * P = 1) (ht : 0 ≤ t)
    (he : (t^2 • (1 : Op C) - Pᴴ * defect X L * P).PosSemidef) (v : C → ℂ) :
    (1-t)*mass v ≤ mean L (P *ᵥ v) ∧
      mass ((X * P) *ᵥ v) ≤ (1+t)^2*mass v := by
  have hm : mass (P *ᵥ v) = mass v := by rw [mass,← gain,hP,Matrix.one_mulVec,mass]
  have hv := (Complex.nonneg_iff.mp (he.dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
    dotProduct_smul,Complex.sub_re,sub_nonneg,Complex.real_smul,Complex.re_ofReal_mul,
    Matrix.mul_assoc,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    dotProduct_mulVec _ Pᴴ,← star_mulVec] at hv
  change mean (defect X L) (P *ᵥ v) ≤ t^2*mass v at hv
  rw [expectation,hm] at hv
  have hh := ho (P *ᵥ v)
  rw [hm] at hh
  rw [← Matrix.mulVec_mulVec]
  exact from_error (positive v) ht hh hv

end Variance.Overlap
end
