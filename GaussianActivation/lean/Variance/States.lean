module

public import Variance.Coefficients
public import Variance.Converse

@[expose] public section

noncomputable section
namespace Variance.States

open Matrix Channel Coefficients
open scoped ComplexOrder ComplexConjugate
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    {K : I → Matrix B A ℂ} {x y : A → ℂ} {ρ : Op A}

/-- Kraus family of the complementary channel, with the same bases
as the coefficient matrix of the isometric image. -/
def environment (K : I → Matrix B A ℂ) (b : B) : Matrix I A ℂ :=
  of fun i a => K i b a

omit [Fintype A] in
lemma env_preserves [DecidableEq A] (hK : ∑ i, (K i)ᴴ*K i = 1) :
    ∑ b, (environment K b)ᴴ * environment K b = 1 := by
  rw [← hK]
  ext i j
  simp only [Matrix.sum_apply,mul_apply,conjTranspose_apply,environment,of_apply]
  exact Finset.sum_comm

omit [Fintype B] in
lemma push_pure (K : I → Matrix B A ℂ) (x : A → ℂ) :
    Local.push K (Converse.pure x) = Entropy.retained (output K x) := by
  simp only [Local.push,Converse.pure,mul_vecMulVec,vecMulVec_mul, ← star_mulVec]
  ext i j
  simp only [Entropy.retained,Matrix.sum_apply,vecMulVec_apply, Pi.star_apply,
    Matrix.mul_apply,conjTranspose_apply,output,of_apply]

omit [Fintype I] in
lemma push_env (K : I → Matrix B A ℂ) (x : A → ℂ) :
    Local.push (environment K) (Converse.pure x) = Entropy.discarded (output K x) := by
  rw [push_pure]
  ext i j
  simp only [Entropy.discarded,Entropy.retained, transpose_apply,Matrix.mul_apply,
    conjTranspose_apply,output,of_apply, mulVec, dotProduct, environment, mul_comm]

lemma push_psd (K : I → Matrix B A ℂ) (h : ρ.PosSemidef) :
    (Local.push K ρ).PosSemidef :=
  posSemidef_sum _ fun i _ => h.mul_mul_conjTranspose_same (K i)

omit [Fintype B] in
lemma push_add (K : I → Matrix B A ℂ) (ρ σ : Op A) :
    Local.push K (ρ+σ) = Local.push K ρ + Local.push K σ := by
  simp only [Local.push,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]

omit [Fintype B] in
lemma push_smul (K : I → Matrix B A ℂ) (ρ : Op A) (c : ℝ) :
    Local.push K (c • ρ) = c • Local.push K ρ := by
  simp only [Local.push,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

variable [DecidableEq B] [DecidableEq I]

/-- Ordinary coherent information on a positive input. Unit trace is a
separate requirement for a state, retained in the theorems below. -/
def information (K : I → Matrix B A ℂ) (ρ : Op A) (hp : ρ.PosSemidef) :=
  Entropy.entropy (push_psd K hp).1 - Entropy.entropy (push_psd (environment K) hp).1

omit [DecidableEq I] in
lemma entropy_eq {R S : Op B} (hr : R.IsHermitian) (hs : S.IsHermitian) (he : R = S) :
    Entropy.entropy hr = Entropy.entropy hs := by subst S; rfl

lemma information_eq (K : I → Matrix B A ℂ) (x y : A → ℂ) (hp : ρ.PosSemidef)
    (hw : 0 < Entropy.weight (output K x) (output K y))
    (he : ρ = (Entropy.weight (output K x) (output K y))⁻¹ •
      (Converse.pure x + Converse.pure y)) :
    information K ρ hp = Entropy.coherent (output K x) (output K y) hw := by
  unfold information Entropy.coherent
  apply congrArg₂ (fun a b : ℝ => a-b)
  · apply entropy_eq
    rw [he,push_smul,push_add,push_pure,push_pure]
  · apply entropy_eq
    rw [he,push_smul,push_add,push_env,push_env]

def mixture (x y : A → ℂ) : Op A := (2:ℝ)⁻¹ • (Converse.pure x + Converse.pure y)

lemma mixture_positive (x y : A → ℂ) : (mixture x y).PosSemidef :=
  ((posSemidef_vecMulVec_self_star x).add (posSemidef_vecMulVec_self_star y)).smul
    (by norm_num : 0 ≤ (2:ℝ)⁻¹)

lemma mixture_trace (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    (mixture x y).trace = 1 := by
  rw [mixture,trace_smul,trace_add,Converse.pure,Converse.pure,trace_vecMulVec,
    trace_vecMulVec,dotProduct_comm x,dotProduct_comm y,hx,hy,Complex.real_smul]
  norm_num

omit [Fintype A] in
lemma pure_smul (t : ℝ) (x : A → ℂ) :
    Converse.pure ((t:ℂ) • x) = t^2 • Converse.pure x := by
  ext i j
  simp only [Converse.pure,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
    Pi.star_apply,Complex.star_def,map_mul,Complex.conj_ofReal, Matrix.smul_apply,Complex.real_smul]
  push_cast
  ring

variable [DecidableEq A]

omit [DecidableEq I] in
lemma same_mass (hK : ∑ i, (K i)ᴴ * K i = 1) (h : star x ⬝ᵥ x = star y ⬝ᵥ y) :
    (Entropy.weight (output K x) (output K y) : ℂ) = 2 * (star x ⬝ᵥ x) := by
  have he (X Y : Matrix B I ℂ) : Entropy.weight X Y =
      Entropy.tr (Entropy.retained X) + Entropy.tr (Entropy.retained Y) := by
    rw [Entropy.weight,Entropy.tr,trace_add,Complex.add_re]; rfl
  rw [he,Complex.ofReal_add,output_mass hK,output_mass hK,h,two_mul]

/-- An orthogonal, equal-mass pair with positive total mass defines
an isometric two-letter alphabet, with unchanged coherent information. -/
theorem alphabet (hK : ∑ i, (K i)ᴴ*K i = 1) (h : star x ⬝ᵥ x = star y ⬝ᵥ y)
    (ho : star x ⬝ᵥ y = 0) (hw : 0 < Entropy.weight (output K x) (output K y)) :
    ∃ c : ℝ, 0 < c ∧
      let X := (c:ℂ) • x
      let Y := (c:ℂ) • y
      star X ⬝ᵥ X = 1 ∧ star Y ⬝ᵥ Y = 1 ∧ star X ⬝ᵥ Y = 0 ∧
      information K (mixture X Y) (mixture_positive X Y) =
        Entropy.coherent (output K x) (output K y) hw := by
  let W := Entropy.weight (output K x) (output K y)
  have hW : 0 < W := hw
  let c := Real.sqrt (2/W)
  have hc : 0 < c := by unfold c; positivity
  have he : c^2 = 2/W := Real.sq_sqrt (by positivity)
  have h₁ : ((c^2 : ℝ) : ℂ) * (star x ⬝ᵥ x) = 1 := by
    have hh : (W:ℂ) = 2 * (star x ⬝ᵥ x) := same_mass hK h
    rw [he,Complex.ofReal_div,Complex.ofReal_ofNat,div_mul_eq_mul_div,← hh,
      div_self (by exact_mod_cast hW.ne')]
  refine ⟨c,hc,?_,?_,?_,?_⟩
  · simp only [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,Complex.star_def,
      Complex.conj_ofReal,← mul_assoc,← sq,← Complex.ofReal_pow,h₁]
  · simp only [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,Complex.star_def,
      Complex.conj_ofReal,← h,← mul_assoc,← sq,← Complex.ofReal_pow,h₁]
  · rw [star_smul,smul_dotProduct,dotProduct_smul,ho,smul_zero,smul_zero]
  · apply information_eq
    rw [mixture,pure_smul,pure_smul,← smul_add,smul_smul,
      show (2:ℝ)⁻¹*c^2 = W⁻¹ by rw [he]; ring]

end Variance.States
end
