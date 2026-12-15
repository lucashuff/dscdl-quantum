module

public import UnitaryCapacity.Packing

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exact image of the classical feature transform with only
constant and singleton input characters. The diagonal blocks
are the full Walsh transform on the receiver coordinates. -/
namespace UnitaryCapacity.WalshRows
open Binary Packing

variable {I : Type*} [Fintype I] [DecidableEq I]

def walsh (s y : I → Bool) := ∏ i,if s i then sign (y i) else 1

theorem orthogonal (s r : I → Bool) :
    ∑ y,walsh s y*walsh r y=if s=r then (2:ℝ)^Fintype.card I else 0 := by
  let f (i : I) (u : Bool) : ℝ :=
    (if s i then sign u else 1)*(if r i then sign u else 1)
  have hf (i : I) : ∑ u,f i u=if s i=r i then 2 else 0 := by
    unfold f
    cases s i <;> cases r i <;> norm_num [Fintype.sum_bool,sign]
  have h := Fintype.prod_sum (κ := fun _ : I => Bool) f
  have he : ∑ y,walsh s y*walsh r y=∏ i,if s i=r i then (2:ℝ) else 0 := by
    simp_rw [← hf]
    rw [h]
    simp only [f,walsh,Finset.prod_mul_distrib]
  rw [he]
  by_cases h : s=r
  · subst r
    simp
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem inverse (a : (I → Bool) → ℝ) :
    ∃ b : (I → Bool) → ℝ,∀ s,∑ y,walsh s y*b y=a s := by
  let N := (2:ℝ)^Fintype.card I
  have hn : 0 < N := by unfold N;positivity
  refine ⟨fun y => (∑ r,walsh r y*a r)/N,fun s => ?_⟩
  simp only [← mul_div_assoc,← Finset.sum_div,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,orthogonal]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true]
  exact mul_div_cancel_left₀ _ hn.ne'

def tile (i : Option I) (s : I → Bool) (t : I) : Bool × Bool :=
  (decide (i=some t),s t)

theorem diagonal (i : Option I) (s y : I → Bool) :
    moment i y (tile i s)=walsh s y := by
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases he : i=some t
  · simp only [tile,he,decide_true,(local_table _ _).2.2.2]
  simp only [tile,decide_eq_false he,(local_table _ _).1]

theorem drop (i : I) {j : Option I} (hj : j ≠ some i) (s y : I → Bool) :
    moment j y (tile (some i) s)=0 := by
  unfold moment
  apply Finset.prod_eq_zero (mem_univ i)
  simp [tile,hj,(local_table _ _).2.2.1]

theorem outside (l : I → Bool × Bool) (h : ¬ ∃ i s,tile i s=l)
    (j : Option I) (y : I → Bool) : moment j y l=0 := by
  have hx : ∃ t,(l t).1=true ∧ j ≠ some t := by
    by_contra! hh
    apply h
    by_cases ha : ∃ t,(l t).1=true
    · obtain ⟨t,ht⟩ := ha
      refine ⟨some t,fun k => (l k).2,?_⟩
      funext k
      refine Prod.ext ?_ rfl
      by_cases hk : k=t
      · subst k
        simp [tile,ht]
      have hn : (l k).1 ≠ true := fun e => hk (Option.some.inj ((hh k e).symm.trans (hh t ht)))
      simp [tile,Ne.symm hk,hn]
    push Not at ha
    exact ⟨none,fun k => (l k).2,funext fun k => Prod.ext
      (by simp [tile,ha k]) rfl⟩
  obtain ⟨t,ht,hj⟩ := hx
  unfold moment
  apply Finset.prod_eq_zero (mem_univ t)
  rw [show l t=(true,(l t).2) from Prod.ext ht rfl]
  simp [hj,(local_table _ _).2.2.1]

theorem onto (g : (I → Bool × Bool) → ℝ)
    (hg : ∀ l,(¬ ∃ i s,tile i s=l) → g l=0) :
    ∃ w : Option I × (I → Bool) → ℝ,moments *ᵥ w=g := by
  choose u hu using fun i : I => inverse (fun s => g (tile (some i) s))
  let mix (s : I → Bool) := ∑ i,∑ y,moment (some i) y (tile none s)*u i y
  obtain ⟨v,hv⟩ := inverse (fun s => g (tile none s)-mix s)
  let w : Option I × (I → Bool) → ℝ := fun r => r.1.elim v u r.2
  refine ⟨w,?_⟩
  funext l
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  by_cases hh : ∃ i s,tile i s=l
  · obtain ⟨(_|i),s,rfl⟩ := hh
    · rw [Fintype.sum_option]
      simp only [moments,Matrix.of_apply,w,Option.elim,diagonal]
      rw [hv]
      exact sub_add_cancel _ _
    rw [Finset.sum_eq_single (some i)]
    · simpa only [moments,Matrix.of_apply,w,Option.elim,diagonal] using hu i s
    · intro j _ hj
      simp only [moments,Matrix.of_apply,drop i hj,zero_mul,Finset.sum_const_zero]
    simp
  simp only [hg l hh,moments,Matrix.of_apply,outside l hh,zero_mul,Finset.sum_const_zero]

end UnitaryCapacity.WalshRows
