module

public import GaussianActivationFull.LogConvergence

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

def logRate (F G : ℝ → ℝ) := (∫ t in interval, logdiff F G t) / 2

def rate (κ η : ℝ) (T : Triad) (δ r : ℝ) :=
  logRate (divided T (Bob κ η) r δ) (divided T (Other κ η) r δ)

lemma cancel_scale {R S : Cross Three} (hR : Covers R (omega Three))
    (hS : Covers S (omega Three)) {a : ℝ} (ha : 0 < a) :
    logRate (fun t => a * discriminant hR t) (fun t => a * discriminant hS t) =
      spectralEntropy hR - spectralEntropy hS := by
  have he : (∫ t in interval, logdiff (fun t => a * discriminant hR t)
      (fun t => a * discriminant hS t) t) =
      ∫ t in interval, log (discriminant hR t) - log (discriminant hS t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [logdiff]
    rw [log_mul ha.ne' (discriminant_pos _ ht).ne',
      log_mul ha.ne' (discriminant_pos _ ht).ne']
    ring
  rw [logRate,he,integral_sub (integrable_discriminant _) (integrable_discriminant _),
    spectral_integral,spectral_integral,three_count hR,three_count hS]
  ring

lemma rate_eq (T : Triad) (hk : 0 < κ) (h : 0 < η) (h' : η < 1)
    (hr : 0 < r) (hd : 0 ≤ δ) :
    rate κ η T δ r = difference (pair_cov hk h h' (input_physical T hr hd)) := by
  have hp := pair_cov hk h h' (input_physical T hr hd)
  have hb := funext (divided_eq T _ (receiver_gain hk h h') (nonzero_B hk h h') hr hd hp.recov)
  have hc := funext (divided_eq T _ (other_gain hk h h') (nonzero_C hk h h') hr hd hp.encov)
  rw [rate,hb,hc]
  exact cancel_scale _ _ (by positivity)

lemma envelopes (T : Triad) (hk : 0 < κ) (h : 0 < η) (h' : η < 1)
    (hr : 0 < r) (hd : 0 ≤ δ) :
    Envelope (divided T (Bob κ η) r δ) ∧ Envelope (divided T (Other κ η) r δ) := by
  have hp := pair_cov hk h h' (input_physical T hr hd)
  have hb := funext (divided_eq T _ (receiver_gain hk h h') (nonzero_B hk h h') hr hd hp.recov)
  have hc := funext (divided_eq T _ (other_gain hk h h') (nonzero_C hk h h') hr hd hp.encov)
  rw [hb,hc]
  exact ⟨spectral_envelope _ (by positivity),spectral_envelope _ (by positivity)⟩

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

lemma ratioA_pos (κ : ℝ) (h : 0 < η) : 0 < ratioA κ η := by unfold ratioA; positivity

lemma ratios_diff (κ η : ℝ) :
    ratioA κ η ^2 - ratioB κ η ^2 = 4*η*κ^2/(1+κ^2)^2 := by
  unfold ratioA ratioB
  field_simp
  ring

lemma limits_pos (hk : 0 < κ) (h : 0 < η) (hd : 0 ≤ δ) (ht : t^2 < 1) :
    0 < limitB κ η δ t ∧ 0 < limitC κ η δ t := by
  have ha := ratioA_pos κ h
  have hg := gauge_pos hk
  have h₁ : 0 < 1-t^2 := sub_pos.mpr ht
  have hb : 0 ≤ ratioA κ η ^2 - t^2*ratioB κ η ^2 := by
    have h₂ : 0 ≤ ratioA κ η ^2 - ratioB κ η ^2 := by rw [ratios_diff]; positivity
    linarith only [h₂,mul_nonneg h₁.le (sq_nonneg (ratioB κ η))]
  unfold limitB limitC
  constructor <;> positivity

theorem rate_limit (hk : 0 < κ) (h : 0 < η) (h' : η < 1) (hd : 0 ≤ δ) :
    Tendsto (rate κ η (rateTriad hk) δ) atTop
      (𝓝 (logRate (limitB κ η δ) (limitC κ η δ))) := by
  have he := (eventually_gt_atTop (0:ℝ)).mono fun _ hr =>
    envelopes (rateTriad hk) hk h h' hr hd
  have hz := limits_pos hk h hd (by norm_num : (0:ℝ)^2 < 1)
  have hh (t : ℝ) (ht : t ∈ interval) := limits_pos hk h hd
    (show t^2 < 1 by nlinarith [ht.1,ht.2])
  exact (dominated_log (he.mono (fun _ hp => hp.1)) (he.mono (fun _ hp => hp.2))
    (limitB_tendsto hk h h' δ) (limitC_tendsto hk h h' δ) hz.1 hz.2
    (fun t ht => (hh t ht).1) (fun t ht => (hh t ht).2)).div_const 2

end GaussianActivation.Loss

end
