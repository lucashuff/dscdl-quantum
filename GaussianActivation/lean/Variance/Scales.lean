module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Variance.Scales

open Real
variable {M k d v : ℝ}

/-- Parameters for the scalar lemma, with extra room for cutoffs. -/
def target (M : ℝ) := 1000 * M^3
def radius (M : ℝ) := exp (2054*M^2)
def cutoff (M : ℝ) := exp (2060*M^2)
def size (M : ℝ) := exp (100*M^2*(cutoff M)^2)
def tolerance (M : ℝ) := exp (-(cutoff M)^2/(64*M))
def copies (M : ℝ) : ℕ := ⌈(size M)^1000⌉₊

lemma power (h : 1 ≤ M) (n : ℕ) : M^n ≤ exp (n*M^2) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by nlinarith [add_one_le_exp (M^2)] : M ≤ exp (M^2)) n

lemma target_ge (h : 10000 ≤ M) : 4 ≤ target M := by
  unfold target
  linarith [one_le_pow₀ (by linarith : 1 ≤ M) (n := 3)]

lemma radius_ge (M : ℝ) : 1 ≤ radius M := one_le_exp (by positivity)
lemma cutoff_ge (M : ℝ) : 1 ≤ cutoff M := one_le_exp (by positivity)
lemma size_ge (M : ℝ) : 1 ≤ size M := one_le_exp (by positivity)

lemma radius_length (h : 10000 ≤ M) (hk : 1/M ≤ k) :
    (1+2*target M) * exp (2048*M^2) + 1 ≤ k*radius M := by
  have hp : 0 < M := by linarith
  have he : 1 ≤ exp (2048*M^2) := one_le_exp (by positivity)
  have hm : 1 ≤ M := by linarith
  have hg : M * (2+2*target M) ≤ exp (6*M^2) := by
    have hh : 2+2*target M ≤ 2002*M^3 := by
      unfold target
      linarith [one_le_pow₀ hm (n := 3)]
    have hh' : 2002*M^3 ≤ M^5 := by
      calc
        _ ≤ M^2 * M^3 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ M*M^5 := mul_le_mul_of_nonneg_left (hh.trans hh') hp.le
      _ = M^6 := by ring
      _ ≤ _ := by simpa using power hm 6
  have hl : M*((1+2*target M) * exp (2048*M^2)+1) ≤ radius M := by
    unfold radius
    rw [show 2054*M^2 = 6*M^2 + 2048*M^2 by ring, exp_add]
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left he hp.le])
      (mul_le_mul_of_nonneg_right hg (exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_right hk (exp_pos _).le)
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
  exact hl

lemma cutoff_length (h : 10000 ≤ M) : 100*M^3*(radius M+1) ≤ cutoff M := by
  have hp : 0 < M := by linarith
  have hr := radius_ge M
  have h₁ : 200*M^3 ≤ exp (6*M^2) := by
    calc
      _ ≤ M^3*M^3 := mul_le_mul_of_nonneg_right (by
        have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000) h 3
        norm_num at t
        linarith) (by positivity)
      _ = M^6 := by ring
      _ ≤ _ := by simpa using power (by linarith : 1 ≤ M) 6
  have he : cutoff M = exp (6*M^2) * radius M := by
    unfold cutoff radius
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ M^3)])
    (mul_le_mul_of_nonneg_right h₁ (by linarith))

lemma copies_ge (M : ℝ) : (size M)^1000 ≤ (copies M : ℝ) := Nat.le_ceil _
lemma copies_pos (M : ℝ) : 0 < copies M :=
  Nat.ceil_pos.mpr (pow_pos (exp_pos _) _)

lemma size_log (M : ℝ) : log (size M) = 100*M^2*(cutoff M)^2 := log_exp _

lemma tolerance_sq (M : ℝ) : (tolerance M)^2 = exp (-(cutoff M)^2/(32*M)) := by
  unfold tolerance
  rw [sq, ← exp_add]
  congr 1
  ring

lemma room (h : 10000 ≤ M) :
    100*M^2*(radius M)^2 ≤ (cutoff M)^2/(64*M) := by
  have hp : 0 < M := by linarith
  have hr : 1 ≤ radius M := radius_ge _
  have hc : 100*M^3*radius M ≤ cutoff M := by
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (cutoff_length h)
  have hr' : 0 ≤ radius M := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) hc 2
  rw [le_div_iff₀ (by positivity : 0 < 64*M)]
  refine le_trans ?_ hsq
  have hm3 : 1 ≤ M^3 := one_le_pow₀ (by linarith : 1 ≤ M)
  nlinarith only [mul_le_mul_of_nonneg_right hm3 (by positivity : 0 ≤ M^3*(radius M)^2),
    show 0 ≤ M^3*(radius M)^2 by positivity]

lemma tolerance_bounds (h : 10000 ≤ M) : 0 < tolerance M ∧ tolerance M ≤ 1/10 := by
  have hh : 100 ≤ (cutoff M)^2/(64*M) := by
    have ha : 1 ≤ (radius M)^2 := one_le_pow₀ (radius_ge M)
    linarith [room h, mul_le_mul_of_nonneg_left ha (sq_nonneg M),
      show 1 ≤ M^2 by nlinarith]
  refine ⟨exp_pos _,?_⟩
  unfold tolerance
  rw [neg_div, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp ((cutoff M)^2/(64*M))])

lemma weighted_tolerance {c : ℝ} (h : 10000 ≤ M) (hk' : k ≤ M)
    (hc : c*k^2 ≤ M) :
    2*k*radius M*exp (c*(k*radius M)^2)*(tolerance M)^2 ≤ 1 := by
  let t := (cutoff M)^2/(64*M)
  have hr := radius_ge M
  have hp : 0 < radius M := by linarith
  have ht : 100*(M * radius M)^2 ≤ t := by
    rw [mul_pow]
    rw [← mul_assoc]
    exact room h
  have h₀ : 1 ≤ M * radius M := one_le_mul_of_one_le_of_one_le (by linarith) hr
  have h₁ : 2*k*radius M ≤ exp t := by
    nlinarith [add_one_le_exp t, mul_le_mul_of_nonneg_right hk' hp.le,
      sq_nonneg (M*radius M - 1)]
  have h₂ : c*(k*radius M)^2 ≤ t := by
    rw [mul_pow, ← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg (radius M)))
    apply le_trans _ ht
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_right (by nlinarith : M ≤ 100*M^2) (sq_nonneg (radius M))]
  have he : tolerance M = exp (-t) := by unfold tolerance t; rw [neg_div]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ (exp_le_exp.mpr h₂) (exp_pos _).le (exp_pos _).le) (sq_nonneg _))
  rw [he, sq, ← exp_add, ← exp_add, ← exp_add, show t+t+(-t + -t) = 0 by ring, exp_zero]

/-- The enlarged radius still allows the entropy comparison to be strict. -/
theorem entropy_room (h : 10000 ≤ M) :
    1 + 4*M*(2 + log (size M)) < exp (target M)/(8*M) := by
  have hm : 1 ≤ M := by linarith
  have hp : 0 < M := by linarith
  have hr : 1 ≤ (cutoff M)^2 := one_le_pow₀ (cutoff_ge M)
  have h₁ : M ≤ M^4 * (cutoff M)^2 := by
    refine le_trans ?_ (le_mul_of_one_le_right (pow_nonneg hp.le 4) hr)
    simpa using (pow_le_pow_right₀ hm (by norm_num : 1 ≤ (4:ℕ)))
  have h₂ : M^2 ≤ M^4 * (cutoff M)^2 :=
    le_trans (pow_le_pow_right₀ hm (by norm_num)) (le_mul_of_one_le_right (by positivity) hr)
  rw [lt_div_iff₀ (by positivity : 0 < 8*M), size_log]
  calc
    _ ≤ 4000*M^4*(cutoff M)^2 := by linarith
    _ ≤ M^5*(cutoff M)^2 := by
      rw [show M^5 = M*M^4 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (pow_nonneg hp.le _)) (sq_nonneg _)
    _ ≤ exp (5*M^2) * (cutoff M)^2 :=
      mul_le_mul_of_nonneg_right (by simpa using power hm 5) (sq_nonneg _)
    _ < _ := by
      unfold cutoff target
      rw [sq (exp _), ← exp_add, ← exp_add, exp_lt_exp]
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg M), show 0 < M^2 by positivity]

theorem strict_normalized {W e HB HE : ℝ} (h : 10000 ≤ M) (hw : 0 < W) (hw' : W ≤ size M)
    (hE : e ≤ W * HE) (hB : W * HB ≤ 4*M*(1 + log (size M)))
    (he : exp (target M)/(8*M) - 4*M < e) :
    1 / size M < HE - HB := by
  have hh : 1 < W * (HE - HB) := by linarith [entropy_room h]
  exact lt_of_le_of_lt (one_div_le_one_div_of_le hw hw') ((div_lt_iff₀ hw).mpr (by linarith))

end Variance.Scales
end

noncomputable section
namespace Variance.Accounting

open Real

/-- The binary entropy in nats with the continuous endpoint convention. -/
def binary (p : ℝ) := -p*log p - (1-p)*log (1-p)

lemma single_entropy {p : ℝ} (h : 0 ≤ p) : -p * log p ≤ 1-p := by
  rcases h.eq_or_lt with hh | hh
  · rw [← hh]
    norm_num
  have t := log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [log_inv] at t
  have h' := mul_le_mul_of_nonneg_left t h
  rw [mul_sub, mul_inv_cancel₀ hh.ne'] at h'
  linarith

lemma fano_scale {W S e H : ℝ} (hw : 0 < W) (hw' : W ≤ S) (hS : 1 ≤ S)
    (he : 0 ≤ e) (he' : e ≤ W) (hb : e ≤ H) (hH : 1 ≤ H) :
    W * binary (e / W) ≤ H*(1+log S) := by
  rcases he.eq_or_lt with he₀ | hep
  · rw [← he₀]
    norm_num [binary]
    exact mul_nonneg (by linarith) (by linarith [log_nonneg hS])
  have hq : 0 ≤ 1-e/W := sub_nonneg.mpr ((div_le_one hw).mpr he')
  have h₁ := mul_le_mul_of_nonneg_left (single_entropy hq) hw.le
  rw [sub_sub_cancel, mul_div_cancel₀ _ hw.ne'] at h₁
  have h₂ : -e*log e + e ≤ H := by
    rcases le_total e 1 with h | h
    · linarith [single_entropy he]
    · linarith [mul_nonneg he (log_nonneg h)]
  have h₃ : e * log W ≤ H * log S :=
    (mul_le_mul_of_nonneg_left (log_le_log hw hw') he).trans
      (mul_le_mul_of_nonneg_right hb (log_nonneg hS))
  unfold binary
  rw [log_div hep.ne' hw.ne', mul_sub, ← mul_assoc, mul_neg, mul_div_cancel₀ _ hw.ne']
  linarith

lemma guessing_scale {W e HE : ℝ} (hw : 0 < W) (hp : e < W)
    (h : -log (1-e/W) ≤ HE) : e ≤ W * HE := by
  have hq : 0 < 1-e/W := sub_pos.mpr ((div_lt_one hw).mpr hp)
  have h' : e/W ≤ HE := by linarith [log_le_sub_one_of_pos hq]
  rw [mul_comm]
  exact (div_le_iff₀ hw).mp h'

end Variance.Accounting
end
