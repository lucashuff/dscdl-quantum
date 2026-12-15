module

public import UnitaryCapacity.UniformLaw

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Opposite surprisal cuts for heterogeneous independent marginals. -/
namespace UnitaryCapacity.Independent
open UniformTail UniformLaw

variable {S : Type} [Fintype S] [DecidableEq S] {A : S → Type} [∀ i,Fintype (A i)]

omit [Fintype S] [DecidableEq S] in
theorem log_abs {p : ∀ i,A i → ℝ} (hp : ∀ i a,0 < p i a) (hm : ∀ i,∑ a,p i a=1)
    (i) (a) : |Real.log (p i a)| ≤ -Real.log (p i a) := by
  have h : p i a ≤ 1 := (Finset.single_le_sum (f := p i) (fun b _ => (hp i b).le)
    (mem_univ a)).trans_eq (hm i)
  exact (abs_of_nonpos (Real.log_nonpos (hp i a).le h)).le

theorem receiver {p : ∀ i,A i → ℝ} (hp : ∀ i a,0 < p i a)
    (hm : ∀ i,∑ a,p i a=1) {H : S → ℝ} (hH : ∀ i,H i= -∑ a,p i a*Real.log (p i a))
    {d ε : ℝ} (hd : 1 ≤ d) (ha : ∀ i,(Fintype.card (A i):ℝ) ≤ d^2) (hε : 0 < ε) :
    1-Real.exp (-((Fintype.card S:ℝ)*(step d ε*ε/2))) ≤
    ∑ y : ∀ i,A i,if (∏ i,p i (y i)) ≤ Real.exp (-((∑ i,H i)-(Fintype.card S:ℝ)*ε))
      then ∏ i,p i (y i) else 0 := by
  let b := Real.exp (-((∑ i,H i)-(Fintype.card S:ℝ)*ε))
  let w (y : ∀ i,A i) := ∏ i,p i (y i)
  have hbad (y) (hy : b < w y) : (∑ i,-H i)+(Fintype.card S:ℝ)*ε ≤
      ∑ i,Real.log (p i (y i)) := by
    have h := Real.log_lt_log (Real.exp_pos _) hy
    rw [Real.log_exp,Real.log_prod (fun i _ => (hp i _).ne')] at h
    rw [Finset.sum_neg_distrib]
    linarith
  have h := tail hp hm (x := fun i a => Real.log (p i a)) (m := fun i => -H i)
    (log_abs hp hm) (fun i => by rw [hH,neg_neg]) hd ha hε (fun y => b < w y) hbad
  refine sub_le_iff_le_add.mpr (le_trans ?_ (add_le_add le_rfl h))
  rw [← Finset.sum_add_distrib]
  refine (total hm).symm.le.trans (Finset.sum_le_sum fun y _ => ?_)
  change w y ≤ (if w y ≤ b then w y else 0) + if b < w y then w y else 0
  by_cases hy : w y ≤ b
  · rw [ite_eq_left hy,ite_eq_right (not_lt.mpr hy),add_zero]
  · rw [ite_eq_right hy,ite_eq_left (lt_of_not_ge hy),zero_add]

theorem environment {p : ∀ i,A i → ℝ} (hp : ∀ i a,0 < p i a)
    (hm : ∀ i,∑ a,p i a=1) {H : S → ℝ} (hH : ∀ i,H i= -∑ a,p i a*Real.log (p i a))
    {d ε : ℝ} (hd : 1 ≤ d) (ha : ∀ i,(Fintype.card (A i):ℝ) ≤ d^2) (hε : 0 < ε) :
    (∑ y : ∀ i,A i,if Real.exp (-((∑ i,H i)+(Fintype.card S:ℝ)*ε)) ≤ (∏ i,p i (y i))
      then 0 else ∏ i,p i (y i)) ≤ Real.exp (-((Fintype.card S:ℝ)*(step d ε*ε/2))) := by
  let b := Real.exp (-((∑ i,H i)+(Fintype.card S:ℝ)*ε))
  let w (y : ∀ i,A i) := ∏ i,p i (y i)
  have hbad (y) (hy : w y < b) : (∑ i,H i)+(Fintype.card S:ℝ)*ε ≤
      ∑ i,-Real.log (p i (y i)) := by
    have h := Real.log_lt_log (Finset.prod_pos fun i _ => hp i _) hy
    unfold b at h
    rw [Real.log_exp,Real.log_prod (fun i _ => (hp i _).ne')] at h
    rw [Finset.sum_neg_distrib]
    linarith
  have h := tail hp hm (x := fun i a => -Real.log (p i a)) (m := H)
    (fun i a => by rw [abs_neg]; exact log_abs hp hm i a)
    (fun i => by simp only [mul_neg,Finset.sum_neg_distrib,hH]) hd ha hε
    (fun y => w y < b) hbad
  simpa only [← not_le,ite_not,w,b] using h

theorem selected {p : ∀ i,A i → ℝ} (hp : ∀ i a,0 < p i a)
    (hm : ∀ i,∑ a,p i a=1) (u : ℝ) :
    let J := univ.filter fun y : ∀ i,A i => Real.exp (-u) ≤ ∏ i,p i (y i)
    (J.card:ℝ) ≤ Real.exp u := by
  classical
  intro J
  have h : (J.card:ℝ)*Real.exp (-u) ≤ 1 := calc
    _ = ∑ _ ∈ J,Real.exp (-u) := by simp
    _ ≤ ∑ y ∈ J,∏ i,p i (y i) := Finset.sum_le_sum fun y hy => (mem_filter.mp hy).2
    _ ≤ ∑ y : ∀ i,A i,∏ i,p i (y i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        Finset.prod_nonneg fun i _ => (hp i _).le
    _ = 1 := total hm
  rwa [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)] at h

end UnitaryCapacity.Independent
