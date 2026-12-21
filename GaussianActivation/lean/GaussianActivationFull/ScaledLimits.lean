module

public import GaussianActivationFull.Compression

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

def ratioA (κ η : ℝ) := (1+η*κ^2)/(1+κ^2)
def ratioB (κ η : ℝ) := (1-η*κ^2)/(1+κ^2)
def gauge (κ : ℝ) := Strength.mass κ ^ 2 / ((Strength.mass κ+1)*κ^2)

lemma gauge_pos (hk : 0 < κ) : 0 < gauge κ := by
  have := Strength.mass_pos κ
  unfold gauge
  positivity

lemma nonzero_B (hk : 0 < κ) (h : 0 < η) (h' : η < 1) : gainDet (Bob κ η) ≠ 0 := by
  rw [det_B]
  have := odds_pos h h'
  positivity

lemma nonzero_C (hk : 0 < κ) (h : 0 < η) (h' : η < 1) : gainDet (Other κ η) ≠ 0 := by
  rw [det_C]
  have := odds_pos h h'
  have := Strength.mass_pos κ
  positivity

lemma bob_corner (hk : 0 < κ) (h : 0 < η) (h' : η < 1) :
    corner (Bob κ η) (chosen κ) / gainDet (Bob κ η) = gauge κ * ratioA κ η := by
  have hm := Strength.mass_pos κ
  have hf := odds_pos h h'
  rw [det_B,corner,gauge,ratioA,← Strength.mass_sq]
  simp only [Bob,chosen]
  field_simp
  rw [Strength.mass_sq,odds]
  field_simp
  ring

lemma bob_mixed (hk : 0 < κ) (h : 0 < η) (h' : η < 1) :
    mixedPair (Bob κ η) (chosen κ) (sine κ) / gainDet (Bob κ η) = gauge κ * ratioB κ η := by
  have hm := Strength.mass_pos κ
  have hf := odds_pos h h'
  rw [det_B,mixedPair,gauge,ratioB,← Strength.mass_sq]
  simp only [Bob,chosen,sine]
  field_simp
  rw [odds]
  field_simp
  ring

lemma bob_transverse (hk : 0 < κ) (h : 0 < η) (h' : η < 1) :
    transverse (Bob κ η) (chosen κ) * (Bob κ η).m / gainDet (Bob κ η) = gauge κ := by
  have hm := Strength.mass_pos κ
  have hf := odds_pos h h'
  rw [det_B,transverse,gauge]
  simp only [Bob,chosen]
  field_simp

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

lemma other_corner (hk : 0 < κ) (h : 0 < η) (h' : η < 1) :
    corner (Other κ η) (chosen κ) / gainDet (Other κ η) = gauge κ := by
  have hm := Strength.mass_pos κ
  have hf := odds_pos h h'
  rw [det_C,corner,gauge]
  simp only [Other,chosen]
  field_simp

lemma other_mixed (hk : 0 < κ) (h : 0 < η) (h' : η < 1) :
    mixedPair (Other κ η) (chosen κ) (sine κ) / gainDet (Other κ η) = gauge κ := by
  rw [← other_corner hk h h']
  congr 1
  simp only [mixedPair,corner,Other,chosen,sine]
  have hm := Strength.mass_pos κ
  field_simp
  ring_nf
  rw [Strength.mass_sq]
  ring

lemma other_transverse (hk : 0 < κ) (h : 0 < η) (h' : η < 1) :
    transverse (Other κ η) (chosen κ) * (Other κ η).m / gainDet (Other κ η) =
      gauge κ * ratioA κ η := by
  rw [← bob_corner hk h h',det_C,det_B,transverse,corner]
  have hm := Strength.mass_pos κ
  have hf := odds_pos h h'
  simp only [Other,Bob,chosen]
  field_simp
  ring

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

lemma expandLimit (D : Data) (l s δ t : ℝ) :
    determinantLimit D l s δ t =
      (transverse D l * D.m/gainDet D)*(corner D l/gainDet D)*(1-t^2) +
      δ*((corner D l/gainDet D)^2 - t^2*(mixedPair D l s/gainDet D)^2) := by
  unfold determinantLimit
  ring

def limitB (κ η δ t : ℝ) :=
  gauge κ ^ 2 * (ratioA κ η * (1-t^2) + δ*(ratioA κ η ^2-t^2*ratioB κ η ^2))

def limitC (κ η δ t : ℝ) :=
  gauge κ ^ 2 * ((ratioA κ η + δ)*(1-t^2))

lemma limitB_eq (hk : 0 < κ) (h : 0 < η) (h' : η < 1) (δ t : ℝ) :
    determinantLimit (Bob κ η) (chosen κ) (sine κ) δ t = limitB κ η δ t := by
  rw [expandLimit,bob_transverse hk h h',bob_corner hk h h',bob_mixed hk h h',limitB]
  ring

lemma limitC_eq (hk : 0 < κ) (h : 0 < η) (h' : η < 1) (δ t : ℝ) :
    determinantLimit (Other κ η) (chosen κ) (sine κ) δ t = limitC κ η δ t := by
  rw [expandLimit,other_transverse hk h h',other_corner hk h h',other_mixed hk h h',limitC]
  ring

def rateTriad (_hk : 0 < κ) :=
  triad (sine_sq κ) (Real.sq_sqrt (chosen_pos κ).le)
    (d := (Real.sqrt (1+chosen κ))⁻¹) (by
      have := chosen_pos κ
      rw [inv_pow,Real.sq_sqrt (by linarith),inv_mul_cancel₀ (by linarith)])

open Filter
open scoped Topology

lemma limitB_tendsto (hk : 0 < κ) (h : 0 < η) (h' : η < 1) (δ t : ℝ) :
    Tendsto (fun r => divided (rateTriad hk) (Bob κ η) r δ t)
      atTop (𝓝 (limitB κ η δ t)) := by
  rw [← limitB_eq hk h h']
  exact divided_limit _ (align_b κ η) _ _ _ _ _

lemma limitC_tendsto (hk : 0 < κ) (h : 0 < η) (h' : η < 1) (δ t : ℝ) :
    Tendsto (fun r => divided (rateTriad hk) (Other κ η) r δ t)
      atTop (𝓝 (limitC κ η δ t)) := by
  rw [← limitC_eq hk h h']
  exact divided_limit _ (align_c κ η) _ _ _ _ _

end GaussianActivation.Loss

end
