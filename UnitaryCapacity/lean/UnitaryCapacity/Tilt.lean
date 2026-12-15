module

public import UnitaryCapacity.Operators

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! An exponential tail estimate for a finite alphabet. The only input
needed about a joint law is a bound on one factored moment. -/
namespace UnitaryCapacity.Tilt
open scoped BigOperators

theorem scalar {s a ε t : ℝ} (ha : |t| ≤ a) (hs : 0 < s) (h1 : s*a ≤ 1/2)
    (h2 : 4*s*a^2 ≤ ε) :
    Real.exp (s*(t-ε/2)) ≤ 1+s*t := by
  have h : 1/2 ≤ 1+s*t := by
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hs.le]
  have hp : 0 < 1+s*t := by linarith
  have hsq := sq_le_sq.mpr (ha.trans (le_abs_self a))
  have he : 2*s*t^2 ≤ ε/2 := by nlinarith [mul_le_mul_of_nonneg_left hsq hs.le]
  have hε : 0 ≤ ε := le_trans (by positivity) h2
  have hl : s*(t-ε/2) ≤ 1-(1+s*t)⁻¹ := by
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ hp]
    have h' : s*t^2 ≤ ε/2*(1+s*t) := by
      linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ ε/2 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h' hs.le]
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hu
  rw [← Real.le_log_iff_exp_le hp]
  linarith

theorem choose_step {I : Type*} [Fintype I] (t : I → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ i, Real.exp (s*(t i-ε/2)) ≤ 1+s*t i := by
  let a := 1+∑ i, |t i|
  have ha : 0 < a := by unfold a; positivity
  let s := min ((1/2)/a) (ε/(4*a^2))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  refine ⟨s,hs,fun i => scalar ?_ hs ((le_div_iff₀ ha).mp (min_le_left _ _)) ?_⟩
  · exact (Finset.single_le_sum (f := fun i => |t i|) (fun i _ => abs_nonneg _) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  · have h := (le_div_iff₀ (by positivity : 0 < 4*a^2)).mp (show s ≤ ε/(4*a^2) from
      min_le_right _ _)
    linarith

theorem pointwise {I : Type*} [Fintype I] {s ε : ℝ} {t : I → ℝ}
    (hs : 0 < s) (hm : ∀ i, Real.exp (s*(t i-ε/2)) ≤ 1+s*t i)
    (h : (Fintype.card I:ℝ)*ε ≤ ∑ i, t i) :
    Real.exp ((Fintype.card I:ℝ)*(s*ε/2)) ≤ ∏ i, (1+s*t i) := by
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) (fun i _ => hm i))
  rw [← Real.exp_sum,Real.exp_le_exp,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h hs.le]

theorem tail {S I : Type*} [Fintype S] [Fintype I] {t : S → I → ℝ}
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (bad : I → Prop) [DecidablePred bad]
    {s ε : ℝ} (hs : 0 < s) (hm : ∀ j i, Real.exp (s*(t j i-ε/2)) ≤ 1+s*t j i)
    (hbad : ∀ i, bad i → (Fintype.card S:ℝ)*ε ≤ ∑ j, t j i)
    (hmass : (∑ i,p i*∏ j, (1+s*t j i)) ≤ 1) :
    (∑ i, if bad i then p i else 0) ≤ Real.exp (-((Fintype.card S:ℝ)*(s*ε/2))) := by
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),Finset.sum_mul]
  apply le_trans _ hmass
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : bad i
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (pointwise hs (fun j => hm j i) (hbad i h)) (hp _)
  · rw [ite_eq_right h,zero_mul]
    exact mul_nonneg (hp _) (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le.trans (hm j i))

theorem independent {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    {p t : I → ℝ} (hs : ∑ i,p i=1) (ht : ∑ i,p i*t i=0) (s : ℝ) :
    (∑ x : S → I,(∏ j, p (x j))*∏ j,(1+s*t (x j)))=1 := by
  have h : (∑ i,p i*(1+s*t i))=1 := by
    simp only [mul_add,mul_one,mul_left_comm _ s,Finset.sum_add_distrib,← Finset.mul_sum,ht,hs]
    ring
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : S => I) (fun _ i => p i*(1+s*t i))]
  simp [h]

theorem iid {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    {p t : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i,p i=1) (ht : ∑ i,p i*t i=0)
    {ε s : ℝ} (hs' : 0 < s) (hm : ∀ i, Real.exp (s*(t i-ε/2)) ≤ 1+s*t i)
    (bad : (S → I) → Prop) [DecidablePred bad]
    (hbad : ∀ i, bad i → (Fintype.card S:ℝ)*ε ≤ ∑ j, t (i j)) :
    (∑ i, if bad i then ∏ j,p (i j) else 0) ≤
      Real.exp (-((Fintype.card S:ℝ)*(s*ε/2))) :=
  tail (t := fun j i => t (i j)) _ (fun _ => Finset.prod_nonneg fun _ _ => hp _)
    bad hs' (fun _ _ => hm _) hbad (independent hs ht s).le

end UnitaryCapacity.Tilt

