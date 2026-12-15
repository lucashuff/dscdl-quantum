module

public import UnitaryCapacity.Polar

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Spectral cuts. Operator bounds and matrix entry estimates remain
valid for empty cuts and repeated eigenvalues. -/
namespace UnitaryCapacity.Cut
open Operators Spectral Quadratic Polar
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def project (U : Matrix B B ℂ) (J : Finset B) :=
  U*diagR (fun b => if b ∈ J then 1 else 0)*Uᴴ

theorem self (U : Matrix B B ℂ) (J : Finset B) : (project U J).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose _ (diagR_self _)

theorem idem {U : Matrix B B ℂ} (hu : Uᴴ*U=1) (J : Finset B) :
    project U J * project U J = project U J := by
  rw [project,diag_factors hu]
  congr 3
  funext i
  by_cases h : i ∈ J <;> simp [h]

theorem le_one {P : Matrix B B ℂ} (h : P.IsHermitian) (hh : P*P=P) :
    P ≤ 1 := by
  have h' := Matrix.posSemidef_conjTranspose_mul_self (1-P)
  rw [conjTranspose_sub,conjTranspose_one,h.eq,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,hh,sub_self,sub_zero] at h'
  exact Matrix.le_iff.mpr h'

theorem diagonal_cut {U : Matrix B B ℂ} (hu : Uᴴ*U=1) (J : Finset B) (W : Matrix B B ℂ) :
    Uᴴ*(project U J*W*project U J)*U =
      diagR (fun b => if b ∈ J then 1 else 0)*(Uᴴ*W*U)*
      diagR (fun b => if b ∈ J then 1 else 0) := by
  simp only [project,Matrix.mul_assoc]
  rw [hu,Matrix.mul_one,← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul]

theorem cut_entries {U : Matrix B B ℂ} (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (J : Finset B) (W : Matrix B B ℂ) :
    hsSq (project U J*W*project U J) =
      ∑ i,∑ j, if i ∈ J ∧ j ∈ J then Complex.normSq ((Uᴴ*W*U) i j) else 0 := by
  rw [← invariant U U _ hu' hu',diagonal_cut hu,hsSq_entries]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;> simp [hi,hj,diagR]

theorem diag_cost (p : B → ℝ) {W : Matrix B B ℂ} (hw : W.IsHermitian) :
    (diagR p*W*diagR p*W).trace.re =
      ∑ i,∑ j,p i*p j*Complex.normSq (W i j) := by
  rw [Matrix.trace,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : W j i=star (W i j) := (congrArg (fun Z => Z j i) hw.eq).symm
  simp only [diagR,Matrix.diagonal_mul,Matrix.mul_diagonal,he]
  rw [show (p i:ℂ)*W i j*p j*star (W i j) = ((p i*p j:ℝ):ℂ)*(W i j*star (W i j)) by
        push_cast;ring,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Measurement.real_square,zero_mul,sub_zero]

theorem cost (U : Matrix B B ℂ)
    (p : B → ℝ) {W : Matrix B B ℂ} (hw : W.IsHermitian) :
    let L := U*diagR p*Uᴴ
    (L*W*L*W).trace.re =
      ∑ i,∑ j,p i*p j*Complex.normSq ((Uᴴ*W*U) i j) := by
  have hs : (Uᴴ*W*U).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul _ hw
  rw [← diag_cost p hs]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]

theorem select_cost {U : Matrix B B ℂ} (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {p : B → ℝ} {W : Matrix B B ℂ} (hw : W.IsHermitian)
    {J : Finset B} {c : ℝ} (hc : 0 < c) (hh : ∀ b ∈ J,c ≤ p b)
    (hf : let L := U*diagR (fun i => Real.sqrt (p i))*Uᴴ
          (L*W*L*W).trace.re ≤ 1) :
    hsSq (project U J*W*project U J) ≤ c⁻¹ := by
  dsimp only at hf
  rw [cost U _ hw] at hf
  rw [cut_entries hu hu',← one_div,le_div_iff₀ hc,mul_comm,Finset.mul_sum]
  refine le_trans ?_ hf
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  next h =>
    apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
    exact le_trans (Real.mul_self_sqrt hc.le).symm.le
      (mul_le_mul (Real.sqrt_le_sqrt (hh i h.1)) (Real.sqrt_le_sqrt (hh j h.2))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  next =>
    rw [mul_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Complex.normSq_nonneg _)

theorem cut_diagonal {U : Matrix B B ℂ} (hu : Uᴴ*U=1)
    (J : Finset B) (p : B → ℝ) :
    project U J*(U*diagR p*Uᴴ)*project U J =
      U*diagR (fun i => if i ∈ J then p i else 0)*Uᴴ := by
  rw [project,diag_factors hu,diag_factors hu]
  congr 3
  funext i
  by_cases h : i ∈ J <;> simp [h]

theorem cut_dominated {U : Matrix B B ℂ} (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {J : Finset B} {p : B → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ J,p i ≤ b) :
    project U J*(U*diagR p*Uᴴ)*project U J ≤ (b:ℂ) • (1 : Matrix B B ℂ) := by
  rw [cut_diagonal hu,scalar_form _ U hu',Matrix.le_iff,← Matrix.sub_mul,← Matrix.mul_sub,
    ← diagR_sub]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (by split <;> first | exact hb | exact h i ‹_›),rfl⟩

omit [DecidableEq A] [DecidableEq B] in
theorem coordinate (U : Matrix B B ℂ) (X : Matrix B A ℂ) (b : B) :
    (Uᴴ*(X*Xᴴ)*U) b b = ((∑ a,Complex.normSq ((Uᴴ*X) b a):ℝ):ℂ) := by
  have he : Uᴴ*(X*Xᴴ)*U = (Uᴴ*X)*(Uᴴ*X)ᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [he,Matrix.mul_apply,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj]

omit [DecidableEq A] in
theorem omit_energy {U : Matrix B B ℂ} (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (J : Finset B) (X : Matrix B A ℂ) :
    hsSq (X-project U J*X)=
      ∑ b, if b ∈ J then 0 else ((Uᴴ*(X*Xᴴ)*U) b b).re := by
  have hh (Z : Matrix B A ℂ) : hsSq (Uᴴ*Z)=hsSq Z := by
    rw [hsSq,hsSq,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U,hu',Matrix.one_mul]
  rw [← hh,hsSq_entries,Matrix.mul_sub,project,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coordinate]
  by_cases hb : b ∈ J <;> simp [diagR,hb]

theorem kept_trace {U : Matrix B B ℂ} (hu : Uᴴ*U=1)
    {J : Finset B} {p : B → ℝ} :
    (project U J*(U*diagR p*Uᴴ)*project U J).trace.re =
      ∑ i, if i ∈ J then p i else 0 := by
  rw [cut_diagonal hu,unit_trace hu]
  simp [diagR,Matrix.trace,Matrix.diag,Complex.re_sum]

end UnitaryCapacity.Cut

