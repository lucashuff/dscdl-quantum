module

public import UnitaryCapacity.Minimizer

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The classical budget is attained on every retained coefficient
array and hence is the exact criterion for this Gram domination. -/
namespace UnitaryCapacity.SharpPacking
open Binary Packing Minimizer

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem cost (C : Option I → Option I → ℝ) :
    ∑ s,wt s*point C s^2=first C^2+budget C := by
  rw [support_cost]
  have hh (i : I) :
      d*(entry C i-z*((Fintype.card {j : I // j ≠ i}:ℝ)*correction C i))^2+
      (∑ _j : {j : I // j ≠ i},d*e*(-correction C i)^2)=
      d*e/(e+(Fintype.card {j : I // j ≠ i}:ℝ)*z^2)*(entry C i)^2 :=
    eliminate_eq (I := {j : I // j ≠ i}) (entry C i)
  unfold budget
  change _ = first C^2+∑ i : I, (e*(C (some i) (some i))^2 +
    (d*e/(e+(Fintype.card {j : I // j ≠ i}:ℝ)*z^2)*(entry C i)^2+
      (a-b^2/d)*(C (some i) none)^2) +
    ∑ j : {j : I // j ≠ i},(a*d-b^2)*(C (some i) (some j.val))^2)
  simp_rw [← hh]
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,
    Fintype.sum_bool,Fintype.sum_option,pick,wt₀,wt₁,price,Option.elim,one_mul,mul_one,
    target,Finset.sum_add_distrib]
  have hz := sum_other (fun i j => d*e*(-correction C j.val)^2)
  rw [← hz]
  have hd : 0 < d := by norm_num [d]
  have hc : (a-b^2/d)*d = a*d-b^2 := by field_simp
  rw [hc]
  ac_rfl

theorem lift (C : Option I → Option I → ℝ) :
    ∃ w : Option I × (I → Bool) → ℝ, push *ᵥ w=(fun p => C p.1 p.2) ∧
      form classicalGram w=first C^2+budget C := by
  obtain ⟨w,hw⟩ := WalshRows.onto (point C) (vanishes C)
  refine ⟨w,?_,?_⟩
  · have he := recover_push w
    rw [hw,inverse] at he
    funext p
    exact (congrFun (congrFun he p.1) p.2).symm
  rw [classicalGram,gram_cost,hw,cost]

theorem minimum (C : Option I → Option I → ℝ) :
    IsLeast {x : ℝ | ∃ w : Option I × (I → Bool) → ℝ, push *ᵥ w=(fun p => C p.1 p.2) ∧
      form classicalGram w=x} (first C^2+budget C) := by
  refine ⟨lift C,?_⟩
  rintro x ⟨w,hw,rfl⟩
  have h := pack (moments *ᵥ w)
  rw [recover_push,hw] at h
  rw [classicalGram,gram_cost]
  exact h

theorem iff_domination {G : Matrix (Option I × Option I) (Option I × Option I) ℝ}
    (hg : G.PosSemidef) :
    gram push G ≤ classicalGram ↔
    ∀ w,form G w ≤ first (fun i j => w (i,j))^2 + budget (fun i j => w (i,j)) := by
  refine ⟨fun h w => ?_,Packing.compare hg⟩
  obtain ⟨x,hx,he⟩ := lift (fun i j => w (i,j))
  have hh := form_le h x
  rw [gram_form,hx,he] at hh
  exact hh

end UnitaryCapacity.SharpPacking
