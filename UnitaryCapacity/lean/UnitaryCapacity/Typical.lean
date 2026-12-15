module

public import UnitaryCapacity.Tilt

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Typical spectral cuts. Zero probability letters are allowed. The
receiver and environment tails require opposite signs of the logarithm. -/
namespace UnitaryCapacity.Typical

variable {I S : Type} [Fintype I] [Fintype S] [DecidableEq S]

theorem iid_sum {p : I → ℝ} (hs : ∑ i,p i=1) :
    (∑ x : S → I,∏ i,p (x i))=1 := by
  rw [← Fintype.prod_sum (κ := fun _ : S => I) (fun _ i => p i)]
  simp [hs]

theorem centered {p : I → ℝ} (hs : ∑ i,p i=1) {H : ℝ}
    (hh : H = -∑ i,p i*Real.log (p i)) :
    ∑ i,p i*(Real.log (p i)+H)=0 := by
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul,hh,add_neg_cancel]

omit [Fintype I] [DecidableEq S] in
theorem unroll {p : I → ℝ} {x : S → I} (hp : 0 < ∏ i,p (x i)) :
    Real.log (∏ i,p (x i))=∑ i,Real.log (p (x i)) := by
  refine Real.log_prod fun i _ hi => hp.ne' ?_
  exact Finset.prod_eq_zero (mem_univ i) hi

theorem receiver {p : I → ℝ} (hp : ∀ i,0 ≤ p i) (hs : ∑ i,p i=1) {H : ℝ}
    (hh : H= -∑ i,p i*Real.log (p i)) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ,0 < c ∧ ∀ n : ℕ,
      1-Real.exp (-((n:ℝ)*c)) ≤ ∑ x : Fin n → I,
        if (∏ i,p (x i)) ≤ Real.exp (-((n:ℝ)*(H-η))) then (∏ i,p (x i)) else 0 := by
  let t := fun i => Real.log (p i)+H
  obtain ⟨s,hpos,hm⟩ := Tilt.choose_step t hη
  refine ⟨s*η/2,by positivity,fun n => ?_⟩
  let b := Real.exp (-((n:ℝ)*(H-η)))
  let w (x : Fin n → I) := ∏ i,p (x i)
  have hbad (x : Fin n → I) (hx : b < w x) :
      (Fintype.card (Fin n):ℝ)*η ≤ ∑ j,t (x j) := by
    have h := Real.log_lt_log (Real.exp_pos _) hx
    unfold b w at h
    rw [Real.log_exp,unroll ((Real.exp_pos _).trans hx)] at h
    simp only [t,Finset.sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  have h := Tilt.iid (S := Fin n) hp hs (centered hs hh) hpos hm (fun x => b < w x) hbad
  rw [Fintype.card_fin] at h
  refine sub_le_iff_le_add.mpr (le_trans ?_ (add_le_add le_rfl h))
  rw [← Finset.sum_add_distrib]
  refine le_trans (iid_sum (S := Fin n) hs).symm.le ?_
  exact Finset.sum_le_sum fun x _ => by
    change w x ≤ (if w x ≤ b then w x else 0) + if b < w x then w x else 0
    by_cases hx : w x ≤ b
    · rw [ite_eq_left hx,ite_eq_right (not_lt.mpr hx),add_zero]
    · rw [ite_eq_right hx,ite_eq_left (lt_of_not_ge hx),zero_add]

theorem environment {p : I → ℝ} (hp : ∀ i,0 ≤ p i) (hs : ∑ i,p i=1) {H : ℝ}
    (hh : H= -∑ i,p i*Real.log (p i)) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ,0 < c ∧ ∀ n : ℕ,
      (∑ x : Fin n → I, if Real.exp (-((n:ℝ)*(H+η))) ≤ ∏ i,p (x i)
        then 0 else ∏ i,p (x i)) ≤ Real.exp (-((n:ℝ)*c)) := by
  let t := fun i => -(Real.log (p i)+H)
  have h0 : ∑ i,p i*t i=0 := by
    simp only [t,mul_neg,Finset.sum_neg_distrib,centered hs hh,neg_zero]
  obtain ⟨s,hpos,hm⟩ := Tilt.choose_step t hη
  refine ⟨s*η/2,by positivity,fun n => ?_⟩
  let b := Real.exp (-((n:ℝ)*(H+η)))
  let w (x : Fin n → I) := ∏ i,p (x i)
  have hbad (x : Fin n → I) (hx : 0 < w x ∧ w x < b) :
      (Fintype.card (Fin n):ℝ)*η ≤ ∑ j,t (x j) := by
    have h := Real.log_lt_log hx.1 hx.2
    unfold b w at h
    rw [Real.log_exp,unroll hx.1] at h
    simp only [t,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    linarith
  have h := Tilt.iid (S := Fin n) hp hs h0 hpos hm (fun x => 0 < w x ∧ w x < b) hbad
  rw [Fintype.card_fin] at h
  refine (Finset.sum_le_sum fun x _ => ?_).trans h
  change (if b ≤ w x then 0 else w x) ≤ if 0 < w x ∧ w x < b then w x else 0
  by_cases hx : b ≤ w x
  · simp [hx,not_lt.mpr hx]
  rw [ite_eq_right hx]
  by_cases hpos' : 0 < w x
  · rw [ite_eq_left (And.intro hpos' (lt_of_not_ge hx))]
  · rw [ite_eq_right (fun hh => hpos' hh.1)]
    exact le_of_not_gt hpos'

theorem cardinality {p : I → ℝ} (hp : ∀ i,0 ≤ p i) (hs : ∑ i,p i=1) (a : ℝ) :
    let J := univ.filter fun x : S → I => Real.exp (-a) ≤ ∏ i,p (x i)
    (J.card:ℝ) ≤ Real.exp a := by
  intro J
  rw [← div_le_one (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg,
    ← nsmul_eq_mul,← Finset.sum_const]
  refine (Finset.sum_le_sum fun x hx => (mem_filter.mp hx).2).trans ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ J)
    (fun x _ _ => Finset.prod_nonneg fun _ _ => hp _)).trans_eq (iid_sum hs)

end UnitaryCapacity.Typical

