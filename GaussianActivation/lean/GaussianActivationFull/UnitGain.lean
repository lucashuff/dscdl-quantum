module

public import GaussianActivationFull.ThreeModes
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Matrix.Normed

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

structure Data where
  m : ℝ
  f : ℝ
  a : ℝ
  b : ℝ
  k : ℝ

def Data.Y (D : Data) (x y : Vec) := D.m*dotR x.1 y.1 + D.f*x.2*y.2

def Data.L (D : Data) (x y : Vec) :=
  D.a*dotR x.1 y.1 + D.b*dotR x.1 (rot y.1) + D.k*x.2*y.2

def Data.noise (D : Data) (x y : Three) := D.Y (Q x) (Q y) + D.Y (P x) (P y)

def Data.skew (D : Data) (x y : Three) := D.L (Q x) (P y) - D.L (Q y) (P x)

def odds (η : ℝ) := (1-η)/η

def Bob (κ η : ℝ) : Data := ⟨Strength.mass κ,odds η,0,κ,1+odds η⟩

def Other (κ η : ℝ) : Data :=
  ⟨(Strength.mass κ)⁻¹,(odds η)⁻¹,κ^2/(Strength.mass κ)^2,-κ/(Strength.mass κ)^2,1+(odds η)⁻¹⟩

def block (a b : ℝ) (x y : Point) := a*dotR x y + b*dotR x (rot y)

def bracket (a b : ℝ) (x y : Fixed.Modes) :=
  block a b (Fixed.q x) (Fixed.p y) - block a b (Fixed.q y) (Fixed.p x)

lemma noise_parts (D : Data) (x y : Three) :
    D.noise x y = D.m*metric _ x.ofLp.1 y.ofLp.1 + D.f*metric ℂ x.ofLp.2 y.ofLp.2 := by
  rw [metric_eq,Fixed.mode_re,metric_eq]
  simp only [Data.noise,Data.Y,Q,P,RCLike.inner_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

lemma skew_parts (D : Data) (x y : Three) :
    D.skew x y = bracket D.a D.b x.ofLp.1 y.ofLp.1 + D.k*omega ℂ x.ofLp.2 y.ofLp.2 := by
  rw [omega_eq]
  simp only [bracket,block,Data.skew,Data.L,Q,P,RCLike.inner_apply,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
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

lemma gain_metric (hk : 0 < κ) (x y : Fixed.Modes) :
    metric _ (gain κ x) (gain κ y) = κ⁻¹ * metric _ x y := by
  rw [metric_eq,metric_eq,Fixed.mode_re,Fixed.mode_re]
  simp only [gain,Fixed.q_axes,Fixed.p_axes,dotR_act,sq,neg_sq,gainScale_sq hk]
  ring

lemma env_metric (hk : 0 < κ) (x y : Fixed.Modes) :
    metric _ (environment κ x) (environment κ y) = κ⁻¹ * metric _ x y := by
  have he : (gainScale κ/Strength.mass κ)^2 + (gainScale κ*κ/Strength.mass κ)^2 = κ⁻¹ := by
    rw [div_pow,div_pow,mul_pow,gainScale_sq hk,← add_div,← mul_one_add,← Strength.mass_sq]
    field_simp [(Strength.mass_pos κ).ne']
  rw [metric_eq,metric_eq,Fixed.mode_re,Fixed.mode_re]
  simp only [environment,Fixed.q_axes,Fixed.p_axes,dotR_act,sq,neg_div,neg_mul,neg_sq]
  rw [he,add_comm ((gainScale κ * κ / Strength.mass κ)^2),he,mul_add]

lemma gain_noise (hk : 0 < κ) (x y : Fixed.Modes) :
    Strength.mass κ * metric _ (gain κ x) (gain κ y) = metric _ (reservoir κ κ x) (reservoir κ κ y) := by
  rw [gain_metric hk,metric_eq (reservoir κ κ x),reservoir_re hk κ rfl,metric_eq]
  ring

lemma env_noise (hk : 0 < κ) (x y : Fixed.Modes) :
    (Strength.mass κ)⁻¹ * metric _ (reservoir κ κ x) (reservoir κ κ y) =
      metric _ (environment κ x) (environment κ y) := by
  rw [env_metric hk,metric_eq (reservoir κ κ x),reservoir_re hk κ rfl,metric_eq]
  field_simp [(Strength.mass_pos κ).ne']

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

lemma gain_skew (hk : 0 < κ) (x y : Fixed.Modes) :
    bracket 0 κ (gain κ x) (gain κ y) = omega _ x y := by
  have he : bracket 0 κ (gain κ x) (gain κ y) =
      (gainScale κ)^2 * κ * omega _ x y := by
    simp only [omega_eq,Fixed.mode_im,bracket,block,gain,Fixed.q_axes,Fixed.p_axes,
      dotR,rot,act_fst,act_snd]
    ring
  rw [he,gainScale_sq hk,inv_mul_cancel₀ hk.ne',one_mul]

lemma other_skew (hk : 0 < κ) (x y : Fixed.Modes) :
    bracket (κ^2/(Strength.mass κ)^2) (-κ/(Strength.mass κ)^2) (reservoir κ κ x) (reservoir κ κ y) =
      omega _ x y := by
  have he : bracket (κ^2/(Strength.mass κ)^2) (-κ/(Strength.mass κ)^2) (reservoir κ κ x) (reservoir κ κ y) =
      (gainScale κ)^2 * κ * (1+κ^2)/(Strength.mass κ)^2 * omega _ x y := by
    simp only [omega_eq,Fixed.mode_im,bracket,block,reservoir,Fixed.q_axes,Fixed.p_axes,
      dotR,rot,act_fst,act_snd]
    field_simp [(Strength.mass_pos κ).ne',(env_pos κ).ne']
    ring
  rw [he,gainScale_sq hk,inv_mul_cancel₀ hk.ne',one_mul,← Strength.mass_sq,div_self
    (pow_ne_zero _ (Strength.mass_pos κ).ne'),one_mul]

lemma attenuation_metric {p : ℝ} (hp : 0 < p) (x y : ℂ) :
    metric _ (attenuation p x) (attenuation p y) = p * metric _ x y := by
  simp only [attenuation_val,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,
    ← pow_two,Real.sq_sqrt hp.le]

lemma odds_pos (h : 0 < η) (h' : η < 1) : 0 < odds η :=
  div_pos (by linarith) h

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

structure UnitGain (D : Data) (M Z : Three →ₗ[ℝ] Three) : Prop where
  symmetric : ∀ x y, D.skew (M x) (M y) = omega Three x y
  covariance : ∀ x y, D.noise (M x) (M y) = metric Three (Z x) (Z y)

lemma receiver_gain (hk : 0 < κ) (h : 0 < η) (h' : η < 1) :
    UnitGain (Bob κ η) (received κ η) (middle κ η) := by
  have hp := sub_pos.mpr h'
  constructor
  · intro x y
    rw [skew_parts,omega_pair]
    change bracket 0 κ (gain κ x.ofLp.1) (gain κ y.ofLp.1) +
      (1+odds η)*omega ℂ (attenuation η x.ofLp.2) (attenuation η y.ofLp.2) = _
    rw [gain_skew hk,scaled _ h.le,odds]
    field_simp
    ring
  intro x y
  rw [noise_parts,middle,join_val,join_val,metric_parts]
  change Strength.mass κ * metric _ (gain κ x.ofLp.1) (gain κ y.ofLp.1) +
    odds η * metric ℂ (attenuation η x.ofLp.2) (attenuation η y.ofLp.2) = _
  rw [gain_noise hk,attenuation_metric h,attenuation_metric hp,odds]
  field_simp

lemma other_gain (hk : 0 < κ) (h : 0 < η) (h' : η < 1) :
    UnitGain (Other κ η) (middle κ η) (reflected κ η) := by
  have hp := sub_pos.mpr h'
  constructor
  · intro x y
    rw [skew_parts,omega_pair]
    change bracket (κ^2/(Strength.mass κ)^2) (-κ/(Strength.mass κ)^2)
      (reservoir κ κ x.ofLp.1) (reservoir κ κ y.ofLp.1) + (1+(odds η)⁻¹)*
        omega ℂ (attenuation (1-η) x.ofLp.2) (attenuation (1-η) y.ofLp.2) = _
    rw [other_skew hk,scaled _ hp.le,odds]
    field_simp
    ring
  intro x y
  rw [noise_parts,reflected,join_val,join_val,metric_parts]
  change (Strength.mass κ)⁻¹ * metric _ (reservoir κ κ x.ofLp.1) (reservoir κ κ y.ofLp.1) +
    (odds η)⁻¹ * metric ℂ (attenuation (1-η) x.ofLp.2) (attenuation (1-η) y.ofLp.2) = _
  simp only [env_noise hk,attenuation_metric hp,LinearMap.neg_apply,map_neg,neg_neg,
    attenuation_metric h,odds]
  field_simp

end GaussianActivation.Loss

end
