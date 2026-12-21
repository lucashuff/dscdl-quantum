module

public import GaussianActivationFull.EveryPurification

@[expose] public section
noncomputable section

namespace GaussianActivation.Loss
open Boson Oscillator Oscillator.Parallel Oscillator.Quadrature GaussianInputs Williamson
open scoped InnerProductSpace ComplexOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {κ η l r p a b : ℝ}

theorem tensor_device (hk : 0 < κ) (h : 0 < η) (hu : η < 1) :
    Acts chart chart (device κ η)
      (tensor pairModes pairModes Parallel.single Parallel.single (helper κ hk)
        (attenuator η h hu)) := by
  have ha := realize_acts Parallel.single Parallel.single (valid (loss η) one one (loss_valid h hu))
  have ht := tensor_acts pairModes pairModes Parallel.single Parallel.single
    (Strength.wire_valid hk) (valid (loss η) one one (loss_valid h hu)) (helper_action hk) ha
    (tensor_product _ _ _ _ _ _)
  exact (box_action (N := Strength.H κ) (M := loss η) axes axes one one).mpr ht

def HalfLoss (κ l r p a b : ℝ) (hk : 0 < κ) : Prop :=
  ∃ (hl : 0 < l) (hu : l < 1),
    ∃! ρ : Trace chart.Space, GaussianLaw chart ρ ∧
      Moments chart ρ (exampleInput (basisAt hl hu) r) 0 ∧ chart.Mean ρ p ∧
      ∃! s, Information (tensor pairModes pairModes Parallel.single Parallel.single (helper κ hk)
        (attenuator (1/2) (by norm_num) (by norm_num))) ρ s ∧
        a < s / Real.log 2 ∧ s / Real.log 2 < b

theorem VerifiedExample.physical (h : VerifiedExample κ l r p a b) (hk : 0 < κ) (hr : 1 ≤ r) :
    HalfLoss κ l r p a b hk := by
  obtain ⟨hl,hu,L,ρ,s,hL,hρ,hm,hi,ha,hb⟩ := h
  have hw := input_physical (basisAt hl hu) (zero_lt_one.trans_le hr) (thermal_parameter hr)
  have hg := (gaussian_iff chart).mpr ⟨hw.1,hρ⟩
  have hp : 0 < (1:ℝ)/2 := by norm_num
  have hu' : (1:ℝ)/2 < 1 := by norm_num
  have he := (physical_device hk hp hu').unique hL (tensor_device hk hp hu')
  rw [he] at hi
  exact ⟨hl,hu,ρ,⟨hg.1,hg.2,hm,s,⟨hi,ha,hb⟩,fun _ h => h.1.unique hi⟩,fun _ h =>
    (gaussian_exists chart hw 0).unique ((gaussian_iff chart).mp ⟨h.1,h.2.1⟩).2 hρ⟩

theorem half_loss_operators :
    HalfLoss (1/2) (3/5) 4 2.625 0.05154 0.05156 (by norm_num) ∧
    HalfLoss (1/2) (20/29) 8 6.5625 0.09068 0.09069 (by norm_num) ∧
    HalfLoss 1 (7/25) 8 6.5625 0.02231 0.02233 one_pos :=
  ⟨half_loss_first.physical _ (by norm_num), half_loss_second.physical _ (by norm_num),
    half_loss_original.physical _ (by norm_num)⟩

end GaussianActivation.Loss

end
