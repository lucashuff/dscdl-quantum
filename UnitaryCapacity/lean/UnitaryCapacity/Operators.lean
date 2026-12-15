module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Products, positivity and Hilbert--Schmidt pairings for matrix channels. -/
namespace UnitaryCapacity.Operators
open scoped ComplexOrder

section
variable {A B I : Type*} [Fintype A] [Fintype B]

theorem trace_real {X Y : Matrix A A ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ((X*Y).trace.re : ℂ) = (X*Y).trace := by
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,hX.eq,hY.eq,
      Matrix.trace_mul_comm]

theorem trace_mul_nonneg {X Y : Matrix A A ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X*Y).trace.re := by
  classical
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [hA, star_eq_conjTranspose, Matrix.trace_mul_cycle,Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hY.mul_mul_conjTranspose_same A).trace_nonneg).1

theorem square_trace_mono {X Y : Matrix A A ℂ} (hX : X.PosSemidef) (h : X ≤ Y) :
    (X*X).trace.re ≤ (Y*Y).trace.re := by
  have hY := (hX.nonneg.trans h).posSemidef
  have hq := trace_mul_nonneg (Matrix.le_iff.mp h) (hY.add hX)
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, trace_sub, trace_add, trace_add,
    Matrix.trace_mul_comm X Y] at hq
  simp only [Complex.sub_re, Complex.add_re] at hq
  linarith

def hsSq (X : Matrix A B ℂ) : ℝ := (Xᴴ * X).trace.re

theorem hsSq_nonneg (X : Matrix A B ℂ) : 0 ≤ hsSq X :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).1

theorem hsSq_entries (X : Matrix A B ℂ) :
    hsSq X = ∑ i, ∑ j, Complex.normSq (X i j) := by
  unfold hsSq
  rw [Matrix.trace, Finset.sum_comm]
  simp [Matrix.diag, Matrix.mul_apply, Complex.re_sum, Complex.normSq_apply]

def hsGram (X : I → Matrix A B ℂ) :=
  Matrix.of fun i j => ((X i)ᴴ * X j).trace.re

theorem hsGram_hermitian (X : I → Matrix A B ℂ) : (hsGram X).IsHermitian := by
  ext i j
  have h := congrArg Complex.re (trace_conjTranspose ((X i)ᴴ * X j))
  simpa [hsGram,Complex.star_def] using h

theorem hsGram_form [Fintype I] (X : I → Matrix A B ℂ) (w : I → ℝ) :
    star w ⬝ᵥ (hsGram X *ᵥ w) = hsSq (∑ i, (w i : ℂ) • X i) := by
  simp only [hsSq,conjTranspose_sum,conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul, Complex.re_sum,
    hsGram, Matrix.mulVec,dotProduct, Matrix.of_apply, Pi.star_apply,
    star_trivial, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem hsGram_psd [Fintype I] (X : I → Matrix A B ℂ) : (hsGram X).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hsGram_hermitian X)
  intro w
  rw [hsGram_form]
  exact hsSq_nonneg _

end

section Product
variable {S : Type*} [Fintype S] [DecidableEq S] {A B C : S → Type*}

/-- Tensor product in the coordinate bases with a dependent product index. -/
def tensor (X : ∀ t, Matrix (A t) (B t) ℂ) :
    Matrix (∀ t, A t) (∀ t, B t) ℂ := Matrix.of fun i j => ∏ t, X t (i t) (j t)

omit [DecidableEq S] in
theorem tensor_conj (X : ∀ t, Matrix (A t) (B t) ℂ) :
    (tensor X)ᴴ = tensor (fun t => (X t)ᴴ) := by
  ext i j
  simp [tensor]

theorem tensor_mul [∀ t, Fintype (B t)]
    (X : ∀ t, Matrix (A t) (B t) ℂ) (Y : ∀ t, Matrix (B t) (C t) ℂ) :
    tensor X * tensor Y = tensor (fun t => X t*Y t) := by
  ext i j
  simp only [tensor,Matrix.mul_apply,Matrix.of_apply]
  rw [Fintype.prod_sum (κ := B) (fun t k => X t (i t) k*Y t k (j t))]
  simp only [Finset.prod_mul_distrib]

theorem tensor_trace [∀ t, Fintype (A t)] (X : ∀ t, Matrix (A t) (A t) ℂ) :
    (tensor X).trace = ∏ t, (X t).trace := by
  exact (Fintype.prod_sum (κ := A) (fun t i => X t i i)).symm

theorem tensor_psd [∀ t, Fintype (A t)] {X : ∀ t, Matrix (A t) (A t) ℂ}
    (h : ∀ t, (X t).PosSemidef) : (tensor X).PosSemidef := by
  classical
  choose Y hy using fun t => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h t).nonneg
  have he : X = fun t => (Y t)ᴴ * Y t :=
    funext fun t => (hy t).trans (by rw [star_eq_conjTranspose])
  rw [he, ← tensor_mul, ← tensor_conj]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq S] in
theorem tensor_self {X : ∀ t, Matrix (A t) (A t) ℂ}
    (h : ∀ t, (X t).IsHermitian) : (tensor X).IsHermitian :=
  (tensor_conj X).trans (congrArg tensor (funext fun t => (h t).eq))

theorem tensor_hs [∀ t, Fintype (A t)]
    {X Y : ∀ t, Matrix (A t) (A t) ℂ} (hx : ∀ t, (X t).IsHermitian)
    (hy : ∀ t, (Y t).IsHermitian) :
    ((tensor X)ᴴ * tensor Y).trace.re = ∏ t, ((X t)ᴴ * Y t).trace.re := by
  rw [tensor_conj, tensor_mul, tensor_trace]
  have h (t) : ((((X t)ᴴ * Y t).trace.re) : ℂ) = ((X t)ᴴ * Y t).trace := by
    rw [(hx t).eq]
    exact trace_real (hx t) (hy t)
  rw [← show (∏ t, (((X t)ᴴ * Y t).trace.re : ℂ)) =
      ∏ t, ((X t)ᴴ * Y t).trace by simp_rw [h]]
  rw [← Complex.ofReal_prod,Complex.ofReal_re]

end Product

section Receiver
variable {A I : Type*} [Fintype A] [Fintype I]

theorem trace_order {X Y Z : Matrix A A ℂ} (h : X ≤ Y) (hz : Z.PosSemidef) :
    (Z*X).trace.re ≤ (Z*Y).trace.re := by
  have H := trace_mul_nonneg hz (Matrix.le_iff.mp h)
  rwa [Matrix.mul_sub,trace_sub,Complex.sub_re,sub_nonneg] at H

theorem polarized_order {X Y S : Matrix A A ℂ} (h : X ≤ Y) (hx : X.PosSemidef)
    (hs : S.IsHermitian) : (S*X*S*X).trace.re ≤ (S*Y*S*Y).trace.re := by
  have hy := (hx.nonneg.trans h).posSemidef
  have h₁ := trace_order h (hx.mul_mul_conjTranspose_same S)
  have h₂ := trace_order h (hy.mul_mul_conjTranspose_same S)
  rw [hs.eq] at h₁ h₂
  have he : (S*X*S*Y).trace = (S*Y*S*X).trace := by
    rw [Matrix.mul_assoc (S*X) S Y,Matrix.trace_mul_comm,← Matrix.mul_assoc]
  rw [he] at h₁
  exact h₁.trans h₂

theorem trace_polarized_le {X S : Matrix A A ℂ} (hX : X.IsHermitian)
    (hS : S.IsHermitian) : (S*X*S*X).trace.re ≤ (S*S*(X*X)).trace.re := by
  have h := hsSq_nonneg (S*X-X*S)
  have h₁ : (X*S*(S*X)).trace = (S*S*(X*X)).trace := by
    rw [Matrix.mul_assoc X S,Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h₂ : (X*S*(X*S)).trace = (S*X*S*X).trace := by
    rw [Matrix.mul_assoc X S,Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h₃ : (S*X*(X*S)).trace = (S*S*(X*X)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  unfold hsSq at h
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hX.eq,hS.eq,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,trace_sub,trace_sub,trace_sub,h₁,h₂,h₃,
    ← Matrix.mul_assoc (S*X) S X] at h
  simp only [Complex.sub_re] at h
  linarith

def avg (F : I → Matrix A A ℂ) (w : I → ℝ) := ∑ i, (w i : ℂ) • F i

omit [Fintype A] in
theorem avg_pos {F : I → Matrix A A ℂ} (hf : ∀ i, (F i).PosSemidef)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) : (avg F w).PosSemidef :=
  Matrix.posSemidef_sum univ fun i _ => (hf i).smul
    (Complex.nonneg_iff.mpr ⟨hw i, rfl⟩ : 0 ≤ (w i : ℂ))

omit [Fintype A] in
theorem avg_strict [DecidableEq A] [Nonempty I]
    {F : I → Matrix A A ℂ} (hf : ∀ i, (F i).PosSemidef) (hu : ∑ i, F i = 1)
    {w : I → ℝ} (hw : ∀ i, 0 < w i) : (avg F w).PosDef := by
  obtain ⟨j,_,hj⟩ := univ.exists_min_image w univ_nonempty
  have h := avg_pos hf (w := fun i => w i - w j) (fun i => sub_nonneg.mpr (hj i (mem_univ _)))
  have hp : (0:ℂ) < w j := lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨(hw j).le,rfl⟩)
    (Ne.symm (Complex.ofReal_ne_zero.mpr (hw j).ne'))
  have H := Matrix.PosDef.posSemidef_add h ((Matrix.PosDef.one (n := A)).smul hp)
  unfold avg at *
  simp only [Complex.ofReal_sub,sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    hu,sub_add_cancel] at H
  exact H

theorem variance [DecidableEq A] {F : I → Matrix A A ℂ} (hf : ∀ i, (F i).PosSemidef)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (r : I → ℝ) {T : Matrix A A ℂ} (ht : T.IsHermitian) :
    (avg F (fun i => w i*(r i)^2) - avg F (fun i => w i*r i)*T -
      T*avg F (fun i => w i*r i) + T*avg F w*T).PosSemidef := by
  have h (i) : (((r i : ℂ) • (1 : Matrix A A ℂ)-T) *
      ((w i : ℂ) • F i) * ((r i : ℂ) • (1 : Matrix A A ℂ)-T)).PosSemidef := by
    have hwc : (0:ℂ) ≤ w i := Complex.nonneg_iff.mpr ⟨hw i,rfl⟩
    have ha := ((hf i).smul hwc).mul_mul_conjTranspose_same ((r i : ℂ) • (1 : Matrix A A ℂ)-T)
    simpa [conjTranspose_sub,conjTranspose_smul,Complex.star_def,ht.eq] using ha
  have hs := Matrix.posSemidef_sum univ (fun i _ => h i)
  unfold avg
  simp only [Matrix.sum_mul,Matrix.mul_sum, ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  convert hs using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.sub_mul,Matrix.mul_sub, Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  ext m n
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem kadison [DecidableEq A] {F : I → Matrix A A ℂ} (hf : ∀ i, (F i).PosSemidef)
    (hu : ∑ i, F i = 1) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    avg F w*avg F w ≤ avg F (fun i => (w i)^2) := by
  have h := variance hf (w := fun _ => 1) (fun _ => zero_le_one) w (avg_pos hf hw).1
  have he : avg F (fun _ => 1) = 1 := by simpa [avg] using hu
  simp only [one_mul,he,Matrix.mul_one,sub_add_cancel] at h
  exact Matrix.le_iff.mpr h

theorem inverse_jensen [DecidableEq A] [Nonempty I]
    {F : I → Matrix A A ℂ} (hf : ∀ i, (F i).PosSemidef)
    (hu : ∑ i, F i = 1) {w : I → ℝ} (hw : ∀ i, 0 < w i) :
    (avg F w)⁻¹ ≤ avg F (fun i => (w i)⁻¹) := by
  have hp := avg_strict hf hu hw
  have H := variance hf (fun i => (hw i).le) (fun i => (w i)⁻¹) hp.1.inv
  have he : avg F (fun _ => 1) = 1 := by simpa [avg] using hu
  have h₁ (i) : w i*(w i)⁻¹ = 1 := mul_inv_cancel₀ (hw i).ne'
  have h₂ (i) : w i*((w i)⁻¹)^2 = (w i)⁻¹ := by rw [sq,← mul_assoc,h₁,one_mul]
  have hu' := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)
  simp only [h₁,h₂,he,hu', Matrix.one_mul, Matrix.mul_one,sub_add_cancel] at H
  exact Matrix.le_iff.mpr H

theorem receiver_cost [DecidableEq A] [Nonempty I]
    {F : I → Matrix A A ℂ} (hf : ∀ i, (F i).PosSemidef)
    (hu : ∑ i, F i = 1) {w : I → ℝ} (hw : ∀ i, 0 < w i)
    {S : Matrix A A ℂ} (hs : S.IsHermitian) :
    (S*(avg F w)⁻¹*S*(avg F w)⁻¹).trace.re ≤
      ∑ i, (S*S*F i).trace.re * ((w i)⁻¹)^2 := by
  let r (i : I) := (w i)⁻¹
  have hr (i) : 0 ≤ r i := (inv_pos.mpr (hw i)).le
  have H₁ := polarized_order (inverse_jensen hf hu hw)
    (avg_strict hf hu hw).posSemidef.inv hs
  have H₂ := trace_polarized_le (avg_pos hf hr).1 hs
  have hS : (S*S).PosSemidef := by simpa [hs.eq] using posSemidef_conjTranspose_mul_self S
  have H₃ := trace_order (kadison hf hu hr) hS
  refine ((H₁.trans H₂).trans H₃).trans_eq ?_
  simp only [avg, Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,
    smul_eq_mul,Complex.re_sum,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Receiver

section HS
variable {A B : Type*} [Fintype A] [Fintype B]

theorem hs_symm (X Y : Matrix A B ℂ) : (Xᴴ*Y).trace.re = (Yᴴ*X).trace.re := by
  simpa [Complex.star_def] using congrArg Complex.re (trace_conjTranspose (Yᴴ * X))

theorem quadratic_bound {a b c : ℝ} (h : ∀ r : ℝ, 0 ≤ r^2*a + 2*r*b + c)
    (ha : 0 ≤ a) : b^2 ≤ a*c := by
  by_cases h₀ : a=0
  · by_cases h₁ : b=0
    · simp [h₀,h₁]
    have hu := h (-(c+1)/(2*b))
    have he : 2*(-(c+1)/(2*b))*b = -(c+1) := by field_simp
    rw [h₀,mul_zero,zero_add,he] at hu
    linarith
  have hu := h (-b/a)
  have hp := ha.lt_of_ne (Ne.symm h₀)
  field_simp at hu
  nlinarith

theorem hs_cauchy (X Y : Matrix A B ℂ) :
    (Xᴴ*Y).trace.re ^ 2 ≤ hsSq X * hsSq Y := by
  apply quadratic_bound _ (hsSq_nonneg X)
  intro r
  have h := hsSq_nonneg ((r:ℂ) • X + Y)
  unfold hsSq at h ⊢
  simp only [conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.add_mul,Matrix.mul_add, Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,
    smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at h
  rw [hs_symm Y X] at h
  convert h using 1
  ring

theorem hs_gram_sum {J : Type*} [Fintype J] (X : J → Matrix A B ℂ) :
    hsSq (∑ j, X j) = ∑ i, ∑ j, (hsGram X) i j := by
  simpa [dotProduct, Matrix.mulVec] using (hsGram_form X (fun _ => 1)).symm

end HS

section MoreTensor
variable {S : Type*} [Fintype S] [DecidableEq S] {A B J : S → Type*}

omit [DecidableEq S] in
theorem tensor_smul (r : S → ℂ) (X : ∀ t, Matrix (A t) (B t) ℂ) :
    tensor (fun t => r t • X t) = (∏ t, r t) • tensor X := by
  ext
  simp [tensor, Finset.prod_mul_distrib]

theorem tensor_sum [∀ t, Fintype (J t)] (X : ∀ t, J t → Matrix (A t) (B t) ℂ) :
    tensor (fun t => ∑ i, X t i) = ∑ j : (∀ t, J t), tensor (fun t => X t (j t)) := by
  ext i k
  simp only [Matrix.sum_apply, tensor, Matrix.of_apply]
  exact Fintype.prod_sum (κ := J) (fun t j => X t j (i t) (k t))

omit [DecidableEq S] in
theorem tensor_one [∀ t, DecidableEq (A t)] [DecidableEq (∀ t,A t)] :
    tensor (fun t => (1 : Matrix (A t) (A t) ℂ)) = 1 := by
  ext i j
  simp only [tensor,Matrix.of_apply, Matrix.one_apply,Fintype.prod_boole,funext_iff]

omit [DecidableEq S] in
theorem tensor_diag [∀ t, DecidableEq (A t)] [DecidableEq (∀ t,A t)] (f : ∀ t, A t → ℂ) :
    tensor (fun t => diagonal (f t)) = diagonal (fun i => ∏ t, f t (i t)) := by
  ext i j
  simp only [tensor,Matrix.of_apply, Matrix.diagonal_apply,Fintype.prod_ite_zero,funext_iff]

end MoreTensor

end UnitaryCapacity.Operators

