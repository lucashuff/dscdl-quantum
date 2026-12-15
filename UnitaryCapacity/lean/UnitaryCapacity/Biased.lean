module

public import UnitaryCapacity.PauliNearest

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A separation test for highly dephased Pauli families. The
short-block regime is from the 12 December 2026 announcement by
G. Mergen. We use no proposed nonadditivity bound. -/
namespace UnitaryCapacity.Biased
open Stationary Channel PauliData Pauli PauliChannel PauliReference DiamondResult
open scoped ComplexOrder Matrix.Norms.L2Operator

def weights (x b : ℝ) : Weights :=
  ![(1/2+x)*(1-b),(1/2+x)*b,(1/2-x)*b,(1/2-x)*(1-b)]

theorem separate {k : ℕ} (hk : 0 < k) {x b : ℝ}
    (hz : 4*(k:ℝ)*x^2 ≤ 1/2) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let p := weights x b
    (∀ i,0 ≤ p i) ∧ (∑ i,p i=1) ∧
    (∀ U : One,Uᴴ*U=1 → U*Uᴴ=1 → 1/8 < halfDistance (recvL (K p)) U) ∧
    ∀ c : Label,∃ i,i ≠ c ∧ 1/600 < p i := by
  intro p
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hx : x^2 ≤ 1/8 := by nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg x)]
  have h₁ : x < 3/8 := by nlinarith [sq_nonneg (x-3/8)]
  have h₂ : -3/8 < x := by nlinarith [sq_nonneg (x+3/8)]
  have hpp : 0 ≤ 1/2+x := by linarith
  have hpm : 0 ≤ 1/2-x := by linarith
  have hpb : 0 ≤ 1-b := by linarith
  have hp (i) : 0 ≤ p i := by
    fin_cases i <;> norm_num [p,weights] <;> positivity
  have hm : ∑ i,p i=1 := by
    norm_num [p,weights,Label,Fin.sum_univ_succ]
    ring
  let a := 1/2+|x|
  have ha : a < 7/8 := by
    have := abs_lt.mpr (show -(3/8) < x ∧ x < 3/8 by constructor <;> linarith)
    unfold a
    linarith
  have hmax (i) : p i ≤ a := by
    have ha₀ : 1/2+x ≤ a := by unfold a; linarith [le_abs_self x]
    have ha₁ : 1/2-x ≤ a := by unfold a; linarith [neg_le_abs x]
    have hh : 1-b ≤ 1 := by linarith
    fin_cases i
    · exact (mul_le_of_le_one_right hpp hh).trans ha₀
    · exact (mul_le_of_le_one_right hpp hb').trans ha₀
    · exact (mul_le_of_le_one_right hpm hb').trans ha₁
    · exact (mul_le_of_le_one_right hpm hh).trans ha₁
  refine ⟨hp,hm,fun U hu hv =>
    lt_of_lt_of_le (by linarith : 1/8 < 1-a) (PauliNearest.lower hp hm hmax U hu hv),?_⟩
  intro c
  by_contra! h
  have hh : ∑ i,p i ≤ ∑ i : Label,((if i=c then a else 0)+1/600) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases he : i=c
    · rw [ite_eq_left he]
      linarith [hmax i]
    rw [ite_eq_right he,zero_add]
    exact h i he
  rw [hm,Finset.sum_add_distrib] at hh
  norm_num [Label] at hh
  linarith

end UnitaryCapacity.Biased
