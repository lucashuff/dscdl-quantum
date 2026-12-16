module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section
namespace Variance.Compression
open Matrix Set MeasureTheory
open scoped ComplexOrder ComplexConjugate InnerProductSpace MeasureTheory

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {μ : Measure ℝ} {f : α → ℝ → ℂ}

/-- A field with a fixed finite scalar expansion. -/
def mix (f : α → ℝ → ℂ) (u : α → E) (x : ℝ) : E := ∑ i, f i x • u i

def overlap (μ : Measure ℝ) (f : α → ℝ → ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => ∫ x, conj (f i x) * f j x ∂μ

def squareIntegrable (μ : Measure ℝ) (f : α → ℝ → ℂ) : Prop :=
  ∀ i j, Integrable (fun x => conj (f i x) * f j x) μ

lemma mix_inner (u v : α → E) (x : ℝ) :
    inner ℂ (mix f u x) (mix f v x) =
    ∑ i, ∑ j, (conj (f i x) * f j x) * inner ℂ (u i) (v j) := by
  rw [mix, mix, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, mul_assoc, mul_left_comm]

lemma int_inner (hf : squareIntegrable μ f) (u v : α → E) :
    Integrable (fun x => inner ℂ (mix f u x) (mix f v x)) μ := by
  simp only [mix_inner]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hf i j).mul_const _

lemma int_sq (hf : squareIntegrable μ f) (u : α → E) :
    Integrable (fun x => ‖mix f u x‖^2) μ := by
  have h := (int_inner hf u u).re
  simp only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow] at h
  exact h

lemma integral_inner (hf : squareIntegrable μ f) (u v : α → E) :
    (∫ x, inner ℂ (mix f u x) (mix f v x) ∂μ) =
    ∑ i, ∑ j, overlap μ f i j * inner ℂ (u i) (v j) := by
  simp only [mix_inner]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hf i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hf i j).mul_const _]
  simp only [integral_mul_const, overlap, of_apply]

lemma inner_cast (v : E) : inner ℂ v v = ((‖v‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K v

lemma positive (hf : squareIntegrable μ f) : (overlap μ f).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · refine IsHermitian.ext fun i j => ?_
    simp only [overlap, of_apply, Complex.star_def, ← integral_conj, map_mul,
      Complex.conj_conj, mul_comm]
  intro u
  have h := integral_inner hf u u
  have h' : (∫ x, inner ℂ (mix f u x) (mix f u x) ∂μ) = star u ⬝ᵥ (overlap μ f) *ᵥ u := by
    rw [h]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, RCLike.inner_apply,
      Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]
  rw [← h']
  simp only [inner_cast, integral_complex_ofReal]
  exact Complex.nonneg_iff.mpr ⟨integral_nonneg fun _ => sq_nonneg _, rfl⟩

open scoped MatrixOrder in
theorem factor (hf : squareIntegrable μ f) :
    ∃ B : Matrix α α ℂ, Bᴴ * B = overlap μ f := by
  classical
  refine ⟨CFC.sqrt (overlap μ f), ?_⟩
  rw [(CFC.sqrt_nonneg (overlap μ f)).posSemidef.isHermitian.eq, ← sq,
    CFC.sq_sqrt _ (positive hf).nonneg]

/-- Coefficients after taking a finite Gram factor. -/
def block (B : Matrix α α ℂ) (u : α → E) (k : α) := ∑ i, B k i • u i

lemma block_inner (B : Matrix α α ℂ) (u v : α → E) :
    (∑ k, inner ℂ (block B u k) (block B v k)) =
    ∑ i, ∑ j, (Bᴴ * B) i j * inner ℂ (u i) (v j) := by
  have h (k) : inner ℂ (block B u k) (block B v k) =
      ∑ i, ∑ j, (conj (B k i) * B k j) * inner ℂ (u i) (v j) := by
    rw [block, block, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, mul_assoc, mul_left_comm]
  simp only [h, Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem block_integral (hf : squareIntegrable μ f) {B : Matrix α α ℂ}
    (hB : Bᴴ*B = overlap μ f) (u : α → E) :
    (∑ k, ‖block B u k‖^2) = ∫ x, ‖mix f u x‖^2 ∂μ := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← integral_complex_ofReal, ← inner_cast, block_inner,
    integral_inner hf, hB]

def half (b : Bool) : Set ℝ := if b then Ioi 0 else Iic 0

def realizes (f : α → ℝ → ℂ) (B : Bool → Matrix α α ℂ) : Prop :=
  ∀ b, (B b)ᴴ * B b = overlap (volume.restrict (half b)) f

variable {B : Bool → Matrix α α ℂ}

omit [Fintype α] in
lemma on_set (hf : squareIntegrable μ f) (s : Set ℝ) :
    squareIntegrable (μ.restrict s) f := fun i j => (hf i j).integrableOn

theorem exists_split (hf : squareIntegrable volume f) :
    ∃ B : Bool → Matrix α α ℂ, realizes f B :=
  Classical.axiomOfChoice fun b => factor (on_set hf (half b))

theorem full (hf : squareIntegrable volume f) (hb : realizes f B) (u : α → E) :
    (∑ k : Bool × α, ‖block (B k.1) u k.2‖^2) = ∫ x, ‖mix f u x‖^2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm,
    block_integral (on_set hf _) (hb false), block_integral (on_set hf _) (hb true)]
  exact intervalIntegral.integral_Iic_add_Ioi (int_sq hf u).integrableOn (int_sq hf u).integrableOn

/-- The bound pertains to every test on the vector coefficients,
including joint tests on several discarded factors. -/
lemma restricted {L : ℝ} (hL : 0 ≤ L)
    (hf : squareIntegrable volume f) (hb : realizes f B) (u : α → E) (b : Bool) :
    (∫ t : ℝ in 0..L, ‖mix f u (if b then t else -t)‖^2) ≤
    ∑ k : Bool × α, if k.1 = b then ‖block (B k.1) u k.2‖^2 else 0 := by
  have he : (∑ k : Bool × α, if k.1 = b then ‖block (B k.1) u k.2‖^2 else 0)
      = ∫ x in half b, ‖mix f u x‖^2 := by
    rw [← block_integral (on_set hf _) (hb b), Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> simp
  rw [he]
  have hm {a c : ℝ} (h : a ≤ c) (hs : Ioc a c ⊆ half b) :
      (∫ t in a..c, ‖mix f u t‖^2) ≤ ∫ x in half b, ‖mix f u x‖^2 := by
    rw [intervalIntegral.integral_of_le h]
    exact setIntegral_mono_set (int_sq hf u).integrableOn
      (Filter.Eventually.of_forall fun x => sq_nonneg _) (Filter.Eventually.of_forall hs)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [intervalIntegral.integral_comp_neg (fun t => ‖mix f u t‖^2), neg_zero]
    exact hm (neg_nonpos.mpr hL) fun _ hx => hx.2
  · exact hm hL fun _ hx => hx.1

theorem restricted_map {L : ℝ} (hL : 0 ≤ L)
    (hf : squareIntegrable volume f) (hb : realizes f B) (u : α → E)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (T : E →ₗ[ℂ] G) (b : Bool) :
    (∫ t : ℝ in 0..L, ‖T (mix f u (if b then t else -t))‖^2) ≤
    ∑ k : Bool × α, if k.1 = b then ‖T (block (B k.1) u k.2)‖^2 else 0 := by
  simpa only [block, mix, map_sum, map_smul] using restricted hL hf hb (fun i => T (u i)) b

end Variance.Compression
end
