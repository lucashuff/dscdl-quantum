module

public import UnitaryCapacity.Expect

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Two-copy tests of the contracted matrix. One transpose acts
on a whole copy of the input in the trace pairing. -/
namespace UnitaryCapacity.Pairing
open Operators Local Context Expect
open scoped ComplexOrder

variable {S : Type} [Fintype S] [DecidableEq S] {I A Y : S → Type}
  [∀ s,Fintype (I s)] [∀ s,Fintype (A s)]

def regroup (p : Tuple A × Tuple A) (s : S) := (p.1 s,p.2 s)

omit [(s : S) → Fintype (A s)] in
theorem expand (D : Family I A) (Z : ∀ s,I s → I s → ℝ) :
    (tensor (fun s => pair (D s) (Z s))).submatrix regroup regroup =
    ∑ r : Tuple I,∑ l : Tuple I,((∏ s,Z s (r s) (l s):ℝ):ℂ) •
      ((expansion D r)ᵀ ⊗ₖ expansion D l) := by
  ext u v
  simp only [Matrix.submatrix_apply,regroup,tensor,Matrix.of_apply,pair,Matrix.sum_apply,
    Matrix.smul_apply,Matrix.kroneckerMap_apply,Matrix.transpose_apply,smul_eq_mul,expansion]
  rw [Fintype.prod_sum (κ := I)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.prod_sum (κ := I)]
  simp only [Finset.prod_mul_distrib,Complex.ofReal_prod]

theorem trace_eval {B : Type} [Fintype B] (X Y ρ : Matrix B B ℂ) :
    ((Xᵀ ⊗ₖ Y) * (ρᵀ ⊗ₖ ρ)).trace=(X*ρ).trace*(Y*ρ).trace := by
  rw [← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,← Matrix.transpose_mul,
    Matrix.trace_transpose,Matrix.trace_mul_comm ρ]

theorem positive {D : Family I A} (hd : ∀ s i,(D s i).IsHermitian)
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef)
    {Z : ∀ s,I s → I s → ℝ} (hz : ∀ s,(pair (D s) (Z s)).PosSemidef) :
    0 ≤ ∑ r,∑ l,coefficient D ρ r*coefficient D ρ l * ∏ s,Z s (r s) (l s) := by
  have hh (r) : (expansion D r*ρ).trace = (coefficient D ρ r:ℂ) :=
    (trace_real (tensor_self (fun s => hd s (r s))) hp.isHermitian).symm
  have h := trace_mul_nonneg ((tensor_psd hz).submatrix
    (regroup : Tuple A × Tuple A → _)) (hp.transpose.kronecker hp)
  rw [expand] at h
  simp only [Matrix.sum_mul,trace_sum,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_eval,
    hh,← Complex.ofReal_mul,Complex.re_sum,Complex.ofReal_re] at h
  simpa only [mul_comm,mul_assoc,mul_left_comm] using h

theorem at_site [∀ s,DecidableEq (I s)]
    {D : Family I A} (hd : ∀ s i,(D s i).IsHermitian)
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef)
    {G : Kernel I Y} (hg : ∀ s y z,(pair (D s) (slice (G s) y z)).PosSemidef)
    (t : S) (y z : Tuple Y) (Z : I t → I t → ℝ)
    (hz : (pair (D t) Z).PosSemidef) :
    0 ≤ integrate (reduce (coefficient D ρ) G t) y z Z := by
  rw [reduce_form]
  apply positive hd hp
  intro s
  by_cases h : s=t
  · subst s; rw [Function.update_self]; exact hz
  rw [Function.update_of_ne h]
  exact hg s _ _

end UnitaryCapacity.Pairing

