module

public import GaussianActivationFull.Modulation

@[expose] public section
noncomputable section

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open MeasureTheory Real Filter
open scoped Topology

variable {z a b : ℝ}

def penalty (a b : ℝ) := 2*(1-a^2)/(a^2-b^2)

lemma weighted_log (hz : 0 < z) (hu : z < 1/2) :
    -z < (1-z)*log (1-z) := by
  have hp : 0 < 1-z := by linarith
  have hn : (1-z)⁻¹ ≠ 1 := by rw [Ne,inv_eq_one]; linarith
  have hh := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (inv_pos.mpr hp) hn) hp
  rw [log_inv,mul_sub,mul_inv_cancel₀ hp.ne',mul_one] at hh
  linarith

lemma Eligible.cost (h : Eligible a b z) : log (factorZ a b z) ≤ 2*z*penalty a b := by
  apply (log_le_sub_one_of_pos h.fp).trans
  rw [factorZ,add_sub_cancel_left,penalty,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ h.gap.le
  rw [weightZ]
  linarith only [mul_nonneg h.deficit (sq_nonneg z)]

lemma margin (h : Eligible a b z) (he : log z = -(2+penalty a b)) :
    z < -log (factorZ a b z)/2 + quotient z := by
  have hs : 0 ≤ penalty a b :=
    div_nonneg (mul_nonneg (by norm_num) h.deficit) h.gap.le
  have hh : z*(1+penalty a b) < (1-z)*log (1-z) - z*log z := by
    rw [he]
    linarith only [weighted_log h.zp h.zu]
  have hr : z*(1+penalty a b) < quotient z := by
    have hp : 0 < z := h.zp
    exact hh.trans_le (le_div_self (le_trans (by positivity) hh.le)
      (by linarith [h.zu]) (by linarith))
  linarith only [hr,h.cost]

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open MeasureTheory Real Filter
open scoped Topology

variable {z a b : ℝ}

def exponent (κ η : ℝ) := 1+1/η+κ^2*(1-η^2)/(2*η)
def target (κ η : ℝ) := exp (-(exponent κ η))

lemma exponent_val (hk : 0 < κ) (h : 0 < η) :
    exponent κ η = 2 + penalty (ratioA κ η) (ratioB κ η) := by
  rw [penalty,ratios_diff,ratioA,exponent]
  field_simp
  ring

lemma exp_estimate {u : ℝ} (h : 2 ≤ u) : 1+4*u < exp (1+u) := by
  have hx : (3:ℝ)/2 < exp (1/2) := by
    linarith [add_one_lt_exp (by norm_num : (1:ℝ)/2 ≠ 0)]
  have hy := add_one_lt_exp (show u/2 ≠ 0 by linarith)
  have he (x : ℝ) : exp x = exp (x/2)^2 := by
    rw [pow_two,← exp_add,add_halves]
  rw [exp_add,he 1,he u]
  calc
    _ ≤ ((3:ℝ)/2)^2*(u/2+1)^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 9*u-10 by linarith)]
    _ < _ := mul_lt_mul_of_pos_of_nonneg' (by nlinarith) (by nlinarith)
      (by positivity) (by positivity)

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open MeasureTheory Real Filter
open scoped Topology

variable {z a b : ℝ}

lemma threshold {κ η : ℝ} (hk : 1/2 ≤ κ) (h : 0 < η) (hu : η ≤ 1/2) :
    target κ η < η*κ^2/(1+η*κ^2) := by
  have hp : 0 < κ := by linarith
  have hh : 2 ≤ 1/η := (le_div_iff₀ h).mpr (by linarith)
  have hs : 1+1/(η*κ^2) ≤ 1+4*(1/η) := by
    gcongr
    field_simp
    nlinarith
  have ht : 1+1/η ≤ exponent κ η := by
    have he : 0 ≤ 1-η^2 := by nlinarith
    unfold exponent
    exact le_add_of_nonneg_right (by positivity)
  have hw := hs.trans_lt ((exp_estimate hh).trans_le (exp_le_exp.mpr ht))
  rw [target,exp_neg,inv_eq_one_div]
  have he : η*κ^2/(1+η*κ^2) = 1/(1+1/(η*κ^2)) := by field_simp; ring
  rw [he]
  exact one_div_lt_one_div_of_lt (by positivity) hw

lemma ratio_formula (κ : ℝ) (h : 0 < η) :
    ratioA κ η ^2 * weightZ (η*κ^2/(1+η*κ^2)) =
      ratioA κ η ^2 - ratioB κ η ^2 := by
  rw [ratios_diff,ratioA,weightZ]
  field_simp
  ring

lemma eligible_target (hk : 1/2 ≤ κ) (hk' : κ ≤ 1) (h : 0 < η) (hu : η ≤ 1/2) :
    Eligible (ratioA κ η) (ratioB κ η) (target κ η) := by
  have h₀ : 0 < κ := by linarith
  have hh := threshold hk h hu
  have ht : η*κ^2/(1+η*κ^2) < 1/2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hb : κ^2 ≤ 1 := by nlinarith
    linarith only [hu,mul_le_mul_of_nonneg_left hb h.le]
  refine ⟨ratioA_pos _ h,?_,exp_pos _,hh.trans ht,?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith) (sq_nonneg κ)]
  rw [← ratio_formula κ h]
  apply mul_lt_mul_of_pos_left _ (pow_pos (ratioA_pos _ h) 2)
  unfold weightZ
  nlinarith only [mul_pos (sub_pos.mpr hh)
    (show 0 < 1-η*κ^2/(1+η*κ^2)-target κ η by linarith)]

lemma strict_limit (hk : 0 < κ) (h : 0 < η)
    (hz : Eligible (ratioA κ η) (ratioB κ η) (target κ η)) :
    let δ := modulation (ratioA κ η) (ratioB κ η) (target κ η)
    target κ η < logRate (limitB κ η δ) (limitC κ η δ) := by
  dsimp only
  rw [exact_rate hk hz]
  apply margin hz
  rw [target,log_exp,exponent_val hk h]

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open MeasureTheory Real Filter
open scoped Topology

variable {z a b : ℝ}

open Oscillator

theorem finite_parameters (hk : 1/2 ≤ κ) (hk' : κ ≤ 1) (h : 0 < η) (hu : η ≤ 1/2) :
    ∃ (hp : 0 < κ) (δ : ℝ), 0 < δ ∧ ∀ᶠ r : ℝ in atTop,
      target κ η < rate κ η (rateTriad hp) δ r := by
  have hp : 0 < κ := by linarith
  have he := eligible_target hk hk' h hu
  exact ⟨hp,_,he.mp,(rate_limit hp h (by linarith) he.mp.le).eventually
    (lt_mem_nhds (strict_limit hp h he))⟩

theorem quantitative_input (hk : 1/2 ≤ κ) (hk' : κ ≤ 1) (h : 0 < η) (hu : η ≤ 1/2)
    {L : Channel chart.Space chart.Space} (hl : Acts chart chart (device κ η) L) :
    ∃ (hp : 0 < κ) (δ r : ℝ) (ρ : Trace chart.Space) (s : ℝ),
      0 < δ ∧ 1 < r ∧ HasGaussian chart (input (rateTriad hp) r δ) 0 ρ ∧
      chart.Mean ρ ((3*r+3*r⁻¹+δ-6)/4) ∧ Information L ρ s ∧ target κ η < s := by
  obtain ⟨hp,δ,hd,he⟩ := finite_parameters hk hk' h hu
  obtain ⟨r,hr,hq⟩ := ((eventually_gt_atTop (1:ℝ)).and he).exists
  have hr₀ := zero_lt_one.trans hr
  obtain ⟨ρ,⟨hρ,hm⟩,_⟩ := input_state (rateTriad hp) hr₀ hd.le
  have ht : η < 1 := by linarith
  rw [rate_eq _ hp h ht hr₀ hd.le] at hq
  exact ⟨hp,δ,r,ρ,_,hd,hr,hρ,hm,
    computed hp h ht (input_physical _ hr₀ hd.le) hρ hl,hq⟩

end GaussianActivation.Loss

end
