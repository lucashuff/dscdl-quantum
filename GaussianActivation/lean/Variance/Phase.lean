module

public import Variance.OneStep
public import Variance.Tensor
public import Variance.SpectralBound

@[expose] public section

noncomputable section
namespace Variance.Phase

open Real Scales
variable {S t : ℝ} {m : ℕ}

def step (m : ℕ) : ℝ := (sqrt (m:ℝ))⁻¹

lemma copies_lower (M : ℝ) : (size M)^1000 ≤ (copies M : ℝ) := Nat.le_ceil _

lemma step_id (hs : 10000 ≤ S) (hm : S^1000 ≤ (m:ℝ)) :
    0 < step m ∧ (m : ℝ)*(step m)^2 = 1 ∧ step m * S^500 ≤ 1 := by
  have hp : 0 < S := by linarith
  have hn : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  have he : S^500 ≤ sqrt (m:ℝ) := by
    rw [Real.le_sqrt (by positivity) hn.le, ← pow_mul]
    exact hm
  unfold step
  refine ⟨by positivity,?_,?_⟩
  · rw [inv_pow,sq_sqrt hn.le,mul_inv_cancel₀ hn.ne']
  · rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact he

lemma step_small (hs : 10000 ≤ S) (ht : 0 ≤ t) (hb : t*S^500 ≤ 1) :
    t*S^51 ≤ 1 ∧ 1562*(t*S^51) ≤ 1 := by
  have hp : 1 ≤ S := by linarith
  have h₁ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by decide : 52 ≤ 500)) ht).trans hb
  have h₂ : S*(t*S^51) ≤ 1 := by linarith only [h₁]
  have hsp : 0 < S := by linarith
  exact ⟨(le_mul_of_one_le_left (by positivity : 0 ≤ t*S^51) hp).trans h₂,
    (mul_le_mul_of_nonneg_right (by linarith : 1562 ≤ S) (by positivity)).trans h₂⟩

lemma power_budget (hs : 10000 ≤ S) (ht : 0 ≤ t) (hb : t*S^500 ≤ 1)
    (hm : (m:ℝ)*t^2 = 1) :
    (m:ℝ)*(2*1562*(t*S^51)^3) ≤ 1/S^300 := by
  have hsp : 0 < S := by linarith
  have hh : 2*1562 ≤ S^47 := by
    have h := pow_le_pow_right₀ (by linarith : 1 ≤ S) (by decide : 1 ≤ 47)
    linarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 2*1562*(t*S^453)*(m*t^2) := by ring
    _ ≤ S^47*(t*S^453)*(m*t^2) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)
    _ = t*S^500 := by rw [hm]; ring
    _ ≤ 1 := hb

open Limit Frequency Expansion

lemma exp_identity (a z j k b' s' s b : ℝ) :
    Complex.exp (coefficient a z j k b' s' s b) = phase a z j k b' s' s b := by
  rw [coefficient, Complex.exp_add, ← Complex.ofReal_exp]
  rfl

theorem compare_power {X : ℂ} {a z j k b' s' s b : ℝ} (hz : 0 ≤ z)
    (hs : 10000 ≤ S) (hm : S^1000 ≤ (m : ℝ))
    (hx : Second (step m*S^51) 1562 X 0
      ((((step m)^2:ℝ):ℂ)*coefficient a z j k b' s' s b)) :
    ‖X^m - phase a z j k b' s' s b‖ ≤ 1/S^300 := by
  have hsp : 0 < S := by linarith
  obtain ⟨ht,he,hb⟩ := step_id hs hm
  obtain ⟨h₁,h₂⟩ := step_small hs ht.le hb
  have hr : ((((step m)^2:ℝ):ℂ)*coefficient a z j k b' s' s b).re ≤ 0 := by
    rw [Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (real_part _ _ _ _ _ _ _ hz)
  have hn := power_error hx (by positivity) h₁ (by norm_num) h₂ hr m
  have he' : (m:ℂ)*(((step m)^2:ℝ):ℂ) = 1 := by exact_mod_cast he
  rw [← mul_assoc,he',one_mul,exp_identity] at hn
  exact hn.trans (power_budget hs ht.le hb he)

end Variance.Phase
end

noncomputable section
namespace Variance.Phase

open Matrix Channel Windows Operator Frequency Response SpectralBound Tensor
variable {A B I q l p : Type*} [Fintype A] [Fintype B] [Fintype I]
    [Fintype q] [Fintype l] [Fintype p]
    [DecidableEq A] [DecidableEq B] [DecidableEq q] [DecidableEq l] [DecidableEq p]
    {K : I → Matrix B A ℂ} {u : A → ℂ}
    {Q : q → Op A} {L : l → Op B} {P : p → Op B}
    {x : q → ℝ} {y : l → ℝ} {w : p → ℝ}
    {m : ℕ} {S a z j k : ℝ}

/-- Uniform on the complete frequency box, with explicit dependence on
both the tensor exponent and normal comparison scale. -/
theorem tensor_estimate (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    (hQ : Resolution Q) (hL : Resolution L) (hP : Resolution P)
    (hm : Moments K u (multiplier Q (fun i => (x i : ℂ)))
      (multiplier L (fun i => (y i : ℂ))) (multiplier P (fun i => (w i : ℂ))) a z j)
    (hx : ∀ i, |x i| ≤ S) (hy : ∀ i, |y i| ≤ S) (hw : ∀ i, |w i| ≤ S)
    (hz : 0 ≤ z) (hS : 10000 ≤ S) (hn : S^1000 ≤ (m:ℝ))
    (hk : |k| ≤ S^2) :
    tracks S a z j k
      (physical (family (Fin m) K) (seed (Fin m) u)
        (family (Fin m) Q) (family (Fin m) L) (family (Fin m) P)
        (spectrumSum (step m) x) (spectrumSum (step m) y) (spectrumSum (step m) w) k) := by
  intro b' hb' s' hs' s hs b hb
  rw [physical_power, Fintype.card_fin]
  obtain ⟨ht, -, hts⟩ := step_id hS hn
  have hd := (step_small hS ht.le hts).1
  apply compare_power hz hS hn
  exact one_step hK hu hQ hL hP hm hx hy hw ht.le (by linarith) hd hk hb' hs' hs hb

end Variance.Phase
end
