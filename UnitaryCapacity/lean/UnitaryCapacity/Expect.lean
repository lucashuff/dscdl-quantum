module

public import UnitaryCapacity.Insertion
public import UnitaryCapacity.Regroup

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! One-copy tests of the contracted state. Coefficients are the
real expectations of tensor products of Hermitian operators. -/
namespace UnitaryCapacity.Expect
open Context Local Operators Spectral
open scoped ComplexOrder

theorem strict {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {X ρ : Matrix B B ℂ} (hx : X.PosDef) (hp : ρ.PosSemidef) (ht : ρ.trace=1) :
    0 < (X*ρ).trace.re := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ hx.1.eigenvalues univ_nonempty
  let a := hx.1.eigenvalues i
  let U := hx.1.eigenvectorUnitary
  have hm : (a:ℂ) • (1 : Matrix B B ℂ) ≤ X := by
    apply le_trans _ (diagonalize hx.1).symm.le
    rw [scalar_form _ U.val (right_unitary U),Matrix.le_iff,← Matrix.sub_mul,
      ← Matrix.mul_sub,← diagR_sub]
    exact (Matrix.PosSemidef.diagonal (fun b =>
      Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hi b (mem_univ _)),rfl⟩)).mul_mul_conjTranspose_same _
  rw [Matrix.trace_mul_comm]
  apply lt_of_lt_of_le _ (trace_order hm hp)
  rw [Matrix.mul_smul,Matrix.mul_one,trace_smul,smul_eq_mul,ht,mul_one,Complex.ofReal_re]
  exact hx.eigenvalues_pos _

variable {S : Type} [Fintype S] [DecidableEq S] {I Y A : S → Type}
  [∀ s,Fintype (I s)] [∀ s,Fintype (A s)]

abbrev Family (I A : S → Type) := ∀ s,I s → Matrix (A s) (A s) ℂ

def expansion (D : Family I A) (r : Tuple I) := tensor (fun s => D s (r s))

def coefficient (D : Family I A) (ρ : Matrix (Tuple A) (Tuple A) ℂ) (r : Tuple I) :=
  (expansion D r * ρ).trace.re

theorem form (D : Family I A) (ρ : Matrix (Tuple A) (Tuple A) ℂ)
    (f : ∀ s,I s → ℝ) :
    (∑ r,coefficient D ρ r * ∏ s,f s (r s)) =
      (tensor (fun s => avg (D s) (f s))*ρ).trace.re := by
  rw [show tensor (fun s => avg (D s) (f s)) =
    ∑ r : Tuple I,(∏ s,(f s (r s):ℂ)) • expansion D r by
    unfold avg expansion
    rw [tensor_sum (J := I) (fun s i => (f s i:ℂ) • D s i)]
    simp only [tensor_smul]]
  rw [Matrix.sum_mul,trace_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,← Complex.ofReal_prod,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,mul_comm,coefficient]

variable [∀ s,DecidableEq (A s)] [∀ s,Nonempty (A s)]

theorem positive {D : Family I A} {ρ : Matrix (Tuple A) (Tuple A) ℂ}
    (hp : ρ.PosSemidef) (ht : ρ.trace=1) {a : Test I Y}
    (ha : ∀ s y,(avg (D s) (a s y)).PosDef) (y : Tuple Y) :
    0 < mass (coefficient D ρ) a y := by
  unfold mass
  rw [form D ρ (fun s => a s (y s))]
  exact strict (Regroup.positive (fun s => ha s (y s))) hp ht

theorem at_site [∀ s,DecidableEq (I s)] {D : Family I A}
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace=1)
    {a : Test I Y} (ha : ∀ s y,(avg (D s) (a s y)).PosDef)
    (t : S) (y : Tuple Y) (w : I t → ℝ) (hw : (avg (D t) w).PosDef) :
    0 < ∑ i,marginal (coefficient D ρ) a t y i*w i := by
  rw [marginal_form,form]
  refine strict (Regroup.positive (fun s => ?_)) hp ht
  by_cases h : s=t
  · subst s; rw [Function.update_self]; exact hw
  rw [Function.update_of_ne h]
  exact ha s _

omit [(s : S) → Fintype (A s)] [∀ (s : S), Nonempty (A s)] in
theorem total [∀ s,Fintype (Y s)] {F : Family Y A}
    (hf : ∀ s,∑ y,F s y=(Fintype.card (Y s):ℂ) • (1 : Matrix (A s) (A s) ℂ)) :
    ∑ y : Tuple Y,expansion F y=(Fintype.card (Tuple Y):ℂ) • (1 : Matrix (Tuple A) (Tuple A) ℂ) := by
  unfold expansion
  rw [← tensor_sum F]
  simp_rw [hf,tensor_smul,tensor_one]
  simp [Tuple,Fintype.card_pi]

omit [∀ (s : S), Nonempty (A s)] in
theorem normalized [∀ s,Fintype (Y s)] {D : Family I A}
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (ht : ρ.trace=1) {a : Test I Y}
    (ha : ∀ s,∑ y,avg (D s) (a s y)=(Fintype.card (Y s):ℂ) • (1 : Matrix (A s) (A s) ℂ)) :
    ∑ y,mass (coefficient D ρ) a y=(Fintype.card (Tuple Y):ℝ) := by
  let F := fun s y => avg (D s) (a s y)
  have he (y : Tuple Y) : mass (coefficient D ρ) a y=(expansion F y*ρ).trace.re :=
    form D ρ (fun s => a s (y s))
  simp_rw [he]
  rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul,total (F := F) ha,Matrix.smul_mul,
    Matrix.one_mul,trace_smul,smul_eq_mul,ht,mul_one,Complex.natCast_re]

end UnitaryCapacity.Expect

