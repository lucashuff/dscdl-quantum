module
public import FTQCParallel.Entropy.Cover
public import FTQCParallel.Entropy.Scale

/-! Converting the finite integer estimates to real base-two covering entropy. -/
@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open FTQC 
open scoped Classical
variable {L d D p C N : ℕ} {ε R : ℝ} {W : Type} [Fintype W] [DecidableEq W]
  {P : Set (W → ℂ)}

def scale (L d N : ℕ) : ℝ := min ((d:ℝ)*L*Real.logb 2 L) (N:ℝ)

theorem dyadic (he : ε < 1) : ∃ p, Capacity.tol p ≤ 1-ε := by
  obtain ⟨p,t⟩ := exists_nat_gt (1/(1-ε))
  have hp : (p:ℝ) ≤ 2^p := by exact_mod_cast (Nat.lt_two_pow_self (n:=p)).le
  rw [div_lt_iff₀ (by linarith : 0 < 1-ε)] at t
  refine ⟨p,?_⟩
  rw [Capacity.tol,div_le_iff₀ (by positivity),mul_comm]
  exact t.le.trans (mul_le_mul_of_nonneg_right hp (by linarith))

theorem log_two_pow (n : ℕ) : Real.logb 2 ((2:ℝ)^n) = n := by
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]

theorem compare_log (hl : 2 ≤ L) :
    (Nat.log 2 L : ℝ) ≤ Real.logb 2 L ∧ Real.logb 2 L ≤ 2*(Nat.log 2 L : ℝ) := by
  have l : (2:ℝ)^Nat.log 2 L ≤ L := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : L ≠ 0)
  have h : (L:ℝ) ≤ 2^(Nat.log 2 L + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have a := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) l
  have b := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
  rw [log_two_pow] at a b
  refine ⟨a,b.trans ?_⟩
  exact_mod_cast (show Nat.log 2 L+1 ≤ 2*Nat.log 2 L by have := log_pos hl; omega)

theorem compare_scale (hl : 2 ≤ L) (d N : ℕ) :
    scale L d N ≤ 2*(min (d*L*Nat.log 2 L) N : ℕ) := by
  rw [Nat.cast_min,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply min_le_min
  · push_cast
    calc
      _ ≤ (d:ℝ)*L*(2*Nat.log 2 L) := mul_le_mul_of_nonneg_left (compare_log hl).2 (by positivity)
      _ = _ := by ring
  · linarith [Nat.cast_nonneg (α:=ℝ) N]

theorem growth_lower (hl : 2 ≤ L) (b : Achieves P p (min (d*L*Nat.log 2 L) N) C)
    (ht : Capacity.tol p ≤ 1-ε) (hs : (sizes P ε).Nonempty) :
    0 < number P ε ∧ scale L d N ≤ (C:ℝ) * entropy P ε := by
  obtain ⟨A,inside,bgt,r⟩ := b
  have low := cover_lower A bgt inside ht hs
  have lo : (2:ℝ)^(2*A.k) ≤ number P ε := by exact_mod_cast low
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) lo
  rw [log_two_pow] at h
  refine ⟨(by positivity : 0 < 2^(2*A.k)).trans_le low,(compare_scale hl d N).trans ?_⟩
  have a : (min (d*L*Nat.log 2 L) N : ℕ) ≤ (C:ℝ) * A.k := by exact_mod_cast r
  calc
    _ ≤ 2*((C:ℝ)*A.k) := mul_le_mul_of_nonneg_left a (by norm_num)
    _ = (C:ℝ)*((2*A.k:ℕ):ℝ) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem growth_upper (hl : 2 ≤ L) (hd : D ≤ 2*d)
    (pos : 0 < number P ε) (layers : number P ε ≤ 2^(D*L*(7+3*Nat.log 2 L)))
    (cap : (number P ε : ℝ) ≤ R^N) :
    entropy P ε ≤ max 20 (Real.logb 2 R) * scale L d N := by
  let a := max 20 (Real.logb 2 R)
  have ha : 20 ≤ a := le_max_left _ _
  have ll : (number P ε:ℝ) ≤ 2^(D*L*(7+3*Nat.log 2 L)) := by exact_mod_cast layers
  have t := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) ll
  have u := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) cap
  rw [log_two_pow] at t
  rw [Real.logb_pow,mul_comm] at u
  change entropy P ε ≤ a * min _ _
  rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ a)]
  refine le_min (t.trans ?_) (u.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have h : 7+3*Nat.log 2 L ≤ 10*Nat.log 2 L := by have := log_pos hl; omega
  calc
    _ ≤ (((2*d)*L*(10*Nat.log 2 L):ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_right _ hd) h
    _ = 20*((d:ℝ)*L*Nat.log 2 L) := by push_cast; ring
    _ ≤ a*((d:ℝ)*L*Nat.log 2 L) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (compare_log hl).1 (by positivity)) (by linarith)

end FTQCParallel.Entropy
end
