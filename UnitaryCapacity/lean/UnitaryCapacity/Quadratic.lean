module

public import UnitaryCapacity.Measurement

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Quadratic control of relative entropy at a definite reference, with
the lower bound valid also at singular alternative states. -/
namespace UnitaryCapacity.Quadratic
open Operators Measurement Spectral
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem lower_scalar {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1) :
    (p-q) + (p-q)^2 / 4 ≤ p * (Real.log p - Real.log q) := by
  have es : p-q = (Real.sqrt p-Real.sqrt q)*(Real.sqrt p+Real.sqrt q) := by
    nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hq.le]
  have hs : Real.sqrt p + Real.sqrt q ≤ 2 := by
    have h₁ : Real.sqrt p ≤ 1 := by simpa using Real.sqrt_le_sqrt hp'
    have h₂ : Real.sqrt q ≤ 1 := by simpa using Real.sqrt_le_sqrt hq'
    linarith
  have he : (p-q)^2/4 ≤ (Real.sqrt p-Real.sqrt q)^2 := by
    rw [es,mul_pow,div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg p,Real.sqrt_nonneg q])
      (sq_nonneg _)
  refine le_trans (add_le_add le_rfl he) ?_
  rcases hp.eq_or_lt with h|h
  · subst p
    simp [Real.sq_sqrt hq.le]
  have ht := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hq) (Real.sqrt_pos.mpr h))
  rw [Real.log_div (Real.sqrt_pos.mpr hq).ne' (Real.sqrt_pos.mpr h).ne',
      Real.log_sqrt hq.le,Real.log_sqrt h.le] at ht
  have hc : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
    have hh := Real.sqrt_pos.mpr h
    field_simp
    rw [Real.sq_sqrt hp]
  nlinarith [mul_le_mul_of_nonneg_left ht hp,Real.sq_sqrt hp,Real.sq_sqrt hq.le]

theorem upper_scalar {p q L : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hl : q⁻¹ ≤ L) :
    p * (Real.log p - Real.log q) ≤ (p-q) + L*(p-q)^2 := by
  have h1 : p * (Real.log p - Real.log q) ≤ (p-q) + q⁻¹*(p-q)^2 := by
    rcases hp.eq_or_lt with h|h
    · subst p
      field_simp
      linarith
    have ht := Real.log_le_sub_one_of_pos (div_pos h hq)
    rw [Real.log_div h.ne' hq.ne'] at ht
    refine le_trans (mul_le_mul_of_nonneg_left ht hp) ?_
    field_simp
    exact le_of_eq (by ring)
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl (sq_nonneg _)))

variable {A : Type*} [Fintype A] [DecidableEq A]
    {X Y U V : Matrix A A ℂ} {p q : A → ℝ}

theorem invariant (U V M : Matrix A A ℂ) (hu : U*Uᴴ=1) (hv : V*Vᴴ=1) :
    hsSq (Uᴴ*M*V) = hsSq M := by
  rw [hsSq,hsSq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U,hu,Matrix.one_mul,Matrix.trace_mul_comm Vᴴ]
  simp only [Matrix.mul_assoc,hv,Matrix.mul_one]

theorem square_sum (hx : X = U*diagR p*Uᴴ) (hy : Y = V*diagR q*Vᴴ)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hv : Vᴴ*V=1) (hv' : V*Vᴴ=1) :
    hsSq (X-Y) = ∑ i : A × A, Complex.normSq ((Uᴴ*V) i.1 i.2) *
      (p i.1-q i.2)^2 := by
  rw [← invariant U V _ hu' hv',hsSq_entries,Fintype.sum_prod_type]
  have he : Uᴴ*(X-Y)*V = diagR p*(Uᴴ*V)-(Uᴴ*V)*diagR q := by
    rw [hx,hy,Matrix.mul_sub,Matrix.sub_mul]
    simp only [Matrix.mul_assoc,hv,Matrix.mul_one]
    rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul]
  rw [he]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (diagR p*(Uᴴ*V)-(Uᴴ*V)*diagR q) i j =
      (Uᴴ*V) i j * ((p i-q j:ℝ):ℂ) := by
    simp [diagR]
    ring
  rw [h,Complex.normSq_mul,Complex.normSq_ofReal]
  simp [sq]

theorem linear_sum (hx : X = U*diagR p*Uᴴ) (hy : Y = V*diagR q*Vᴴ)
    (hu : U*Uᴴ=1) (hv : V*Vᴴ=1) (htr : X.trace=Y.trace) :
    (∑ i : A × A, Complex.normSq ((Uᴴ*V) i.1 i.2) * (p i.1-q i.2))=0 := by
  have a := cross_square hx hv (Matrix.isHermitian_one (n := A) (α := ℂ))
  have b := cross_square' hy hu (Matrix.isHermitian_one (n := A) (α := ℂ))
  simp only [Matrix.mul_one] at a b
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [show (fun i : A × A => Complex.normSq ((Uᴴ*V) i.1 i.2)*p i.1) =
      (fun i => p i.1*Complex.normSq ((Uᴴ*V) i.1 i.2)) from funext fun i => mul_comm _ _,
    show (fun i : A × A => Complex.normSq ((Uᴴ*V) i.1 i.2)*q i.2) =
      (fun i => q i.2*Complex.normSq ((Uᴴ*V) i.1 i.2)) from funext fun i => mul_comm _ _,
    ← a,← b,htr,sub_self]

theorem eigen_small (h : X.PosSemidef) (ht : X.trace=1) (i : A) :
    h.1.eigenvalues i ≤ 1 := by
  have hi := eigen_bound h.1 i
  exact le_trans (le_abs_self _) (hi.trans ((norm_le_trace h).trans_eq (by simp [ht])))

def bound (h : Y.PosDef) := ∑ i, (h.1.eigenvalues i)⁻¹

theorem bound_pos (h : Y.PosDef) : 0 ≤ bound h :=
  Finset.sum_nonneg fun i _ => (inv_pos.mpr (h.eigenvalues_pos i)).le

theorem sandwich (hx : X.PosSemidef) (hy : Y.PosDef) (tx : X.trace=1) (ty : Y.trace=1) :
    hsSq (X-Y)/4 ≤ rel X Y ∧ rel X Y ≤ bound hy * hsSq (X-Y) := by
  let U := hx.1.eigenvectorUnitary
  let V := hy.1.eigenvectorUnitary
  have l := linear_sum (diagonalize hx.1) (diagonalize hy.1)
    (right_unitary _) (right_unitary _) (tx.trans ty.symm)
  rw [square_sum (diagonalize hx.1) (diagonalize hy.1) (left_unitary U)
      (right_unitary U) (left_unitary V) (right_unitary V),
    spectral_rel (diagonalize hx.1) (diagonalize hy.1) (left_unitary U)
      (right_unitary U) (left_unitary V) (right_unitary V)]
  constructor
  · rw [← zero_add (_/4),← l,Finset.sum_div,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_div_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (lower_scalar (hx.eigenvalues_nonneg _)
      (eigen_small hx tx _) (hy.eigenvalues_pos _) (eigen_small hy.posSemidef ty _))
      (Complex.normSq_nonneg _)
  · rw [← zero_add (bound hy * _),← l,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm (bound hy),← mul_add]
    exact mul_le_mul_of_nonneg_left (upper_scalar (hx.eigenvalues_nonneg _)
      (hy.eigenvalues_pos _) (Finset.single_le_sum (f := fun j => (hy.1.eigenvalues j)⁻¹)
        (fun j _ => (inv_pos.mpr (hy.eigenvalues_pos j)).le) (mem_univ _)))
      (Complex.normSq_nonneg _)

theorem rel_nonneg (hx : X.PosSemidef) (hy : Y.PosDef) (tx : X.trace=1) (ty : Y.trace=1) :
    0 ≤ rel X Y := (div_nonneg (hsSq_nonneg _) (by norm_num)).trans (sandwich hx hy tx ty).1

theorem rel_zero (hx : X.PosSemidef) (hy : Y.PosDef) (tx : X.trace=1) (ty : Y.trace=1) :
    rel X Y = 0 ↔ X=Y := by
  refine ⟨fun h => ?_,fun h => h ▸ rel_self Y⟩
  have hs := (sandwich hx hy tx ty).1
  have hi := op_le_hs (X-Y)
  rw [h] at hs
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (X-Y)]))

end UnitaryCapacity.Quadratic

