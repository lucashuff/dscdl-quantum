module
public import FTQCParallel.Entropy.Bridges
public import FTQCParallel.Entropy.Rates

/-! G. The two log covering numbers, with arbitrary mixed centers. -/
@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open FTQC
open scoped Classical

def stateScale (L d : ℕ) := scale L d (2^L)
def reversibleScale (L d : ℕ) := scale L d (L*2^L)
def upperC (ε : ℝ) := max 20 (Real.logb 2 (2 + (1+2/ε)^2))

theorem finite_laws {L d p : ℕ} {ε : ℝ} (he : 0 < ε) (ht : Capacity.tol p ≤ 1-ε)
    (hl : threshold p ≤ L) (pos : 1 ≤ d) :
    stateScale L d ≤ (baseC p : ℝ) * entropy (States L (d+1)) ε ∧
    entropy (States L (d+1)) ε ≤ upperC ε * stateScale L d ∧
    reversibleScale L d ≤ (permC p : ℝ) * entropy (Permutations L d) ε ∧
    entropy (Permutations L d) ε ≤ upperC ε * reversibleScale L d := by
  have h := room hl
  have hL : 2 ≤ L := by
    have e : 6 ≤ L := le_trans (Nat.le_add_left _ _) h.fit
    omega
  obtain ⟨a,b⟩ := realized hl pos
  obtain ⟨s,sd,sc⟩ := state_uppers (by omega : 1 ≤ L) (d+1) he
  obtain ⟨r,rd,rc⟩ := perm_uppers (by omega : 1 ≤ L) d he
  obtain ⟨ps,ls⟩ := growth_lower (N:=2^L) (d:=d) hL a ht s
  obtain ⟨pr,lr⟩ := growth_lower (N:=L*2^L) (d:=d) hL b ht r
  refine ⟨ls,?_,lr,?_⟩
  · refine growth_upper hL (by omega : d+1 ≤ 2*d) ps sd ?_
    rw [pow_mul] at sc
    exact sc.trans (pow_le_pow_left₀ (sq_nonneg _) (by linarith) _)
  · refine growth_upper hL (by omega : d ≤ 2*d) pr rd ?_
    have small : number (Permutations L d) ε ≤ 2^(L*2^L) := by
      rw [pow_mul]
      exact rc.trans (Nat.factorial_le_pow _)
    have le : (number (Permutations L d) ε:ℝ) ≤ (2:ℝ)^(L*2^L) := by exact_mod_cast small
    exact le.trans (pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_right (sq_nonneg _)) _)

/-- The constants and the width threshold are fixed before both L and d. -/
theorem saturation_laws {ε : ℝ} (he : 0 < ε) (hlt : ε < 1) :
    ∃ (c C : ℝ) (L₀ : ℕ), 0 < c ∧ 0 < C ∧ ∀ L ≥ L₀, ∀ d ≥ 1,
      c * stateScale L d ≤ entropy (States L (d+1)) ε ∧
      entropy (States L (d+1)) ε ≤ C * stateScale L d ∧
      c * reversibleScale L d ≤ entropy (Permutations L d) ε ∧
      entropy (Permutations L d) ε ≤ C * reversibleScale L d := by
  obtain ⟨p,ht⟩ := dyadic hlt
  let M : ℝ := baseC p + (permC p:ℝ) + 1
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M⁻¹,upperC ε,threshold p,inv_pos.mpr hm,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro L hl d hd
  obtain ⟨a,b,r,s⟩ := finite_laws he ht hl hd
  have lower (K H : ℝ) (B : ℕ) (le : K ≤ B*H) (small : (B:ℝ) ≤ M)
      (z : 0 ≤ H) : M⁻¹*K ≤ H := by
    rw [inv_mul_le_iff₀ hm]
    exact le.trans (mul_le_mul_of_nonneg_right small z)
  have posLog (n : ℕ) : 0 ≤ Real.logb 2 n := by
    by_cases hz : n = 0
    · simp [hz]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  refine ⟨?_,b,?_,s⟩
  · apply lower _ _ _ a
    · unfold M; linarith [Nat.cast_nonneg (α:=ℝ) (permC p)]
    · exact posLog _
  · apply lower _ _ _ r
    · unfold M; linarith [Nat.cast_nonneg (α:=ℝ) (baseC p)]
    · exact posLog _

end FTQCParallel.Entropy
end
