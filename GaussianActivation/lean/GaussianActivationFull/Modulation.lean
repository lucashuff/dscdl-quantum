module

public import GaussianActivationFull.RateLimit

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

lemma constant_volume : volume.real interval = 1 := by
  rw [interval,Measure.real,Real.volume_Ioo]
  norm_num

lemma pair_log {v : ℝ} (hu : 1 ≤ v) (ht : t ∈ interval) :
    logPair v t = log (v^2-t^2) := by
  rw [logPair,sq_sub_sq,log_mul (by linarith [ht.1]) (by linarith [ht.2]),add_comm]

def quotient (z : ℝ) := ((1-z)*log (1-z)-z*log z)/(1-2*z)

lemma pair_difference (hz : 0 < z) (hu : z < 1/2) :
    let a := 1-2*z
    log a + ((∫ t in interval, logPair a⁻¹ t) - (∫ t in interval, logPair 1 t))/2 =
      quotient z := by
  intro a
  have ha : 0 < a := by unfold a; linarith
  have hpos : 0 < 1-z := by linarith
  have hb : a⁻¹ + 1 = 2*(1-z)/a := by field_simp; unfold a; ring
  have hc : a⁻¹ - 1 = 2*z/a := by field_simp; unfold a; ring
  rw [integral_pair,integral_pair,hb,hc,show (1:ℝ)+1=2 by norm_num,
    sub_self,zero_mul,sub_zero,log_div (by positivity) ha.ne',
    log_div (by positivity) ha.ne',log_mul (by norm_num) (by linarith),
    log_mul (by norm_num) hz.ne']
  change _ = ((1-z)*log (1-z)-z*log z)/a
  field_simp
  unfold a
  ring

lemma evaluate_rate {F G : ℝ → ℝ} (hz : 0 < z) (hu : z < 1/2)
    (h : ∀ t ∈ interval, logdiff F G t =
      -log b + 2*log (1-2*z) + (logPair (1-2*z)⁻¹ t - logPair 1 t)) :
    logRate F G = -log b / 2 + quotient z := by
  let _ := finite_interval
  have hc : IntegrableOn (fun _ => -log b + 2*log (1-2*z)) interval :=
    integrable_const _
  have hd := pair_difference hz hu
  dsimp only at hd
  have he : (∫ t in interval, logdiff F G t) = ∫ t in interval, -log b + 2*log (1-2*z) +
      (logPair (1-2*z)⁻¹ t - logPair 1 t) := setIntegral_congr_fun measurableSet_Ioo h
  have hi : IntegrableOn (fun t => logPair (1-2*z)⁻¹ t - logPair 1 t) interval :=
    (pair_integrable _).sub (pair_integrable _)
  rw [logRate,he,integral_add hc hi,
    integral_sub (pair_integrable _) (pair_integrable _),setIntegral_const,constant_volume,one_smul]
  linarith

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

def weightZ (z : ℝ) := 4*z*(1-z)
def factorZ (a b z : ℝ) := 1 + (1-a^2)*weightZ z/(a^2-b^2)
def modulation (a b z : ℝ) := a*weightZ z/((a^2-b^2)-a^2*weightZ z)

structure Eligible (a b z : ℝ) : Prop where
  first : 0 < a
  upper : a ≤ 1
  zp : 0 < z
  zu : z < 1/2
  lt : a^2*weightZ z < a^2-b^2

lemma Eligible.zw (h : Eligible a b z) : 0 < weightZ z :=
  mul_pos (by linarith [h.zp]) (by linarith [h.zu])

lemma Eligible.gap (h : Eligible a b z) : 0 < a^2-b^2 :=
  (mul_nonneg (sq_nonneg a) h.zw.le).trans_lt h.lt

lemma Eligible.mp (h : Eligible a b z) : 0 < modulation a b z :=
  div_pos (mul_pos h.first h.zw) (sub_pos.mpr h.lt)

lemma Eligible.deficit (h : Eligible a b z) : 0 ≤ 1-a^2 := by nlinarith [h.first,h.upper]

lemma Eligible.fp (h : Eligible a b z) : 0 < factorZ a b z :=
  add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_nonneg h.deficit h.zw.le) h.gap.le)

lemma modulated_left (h : Eligible a b z) :
    (a+modulation a b z*a^2)*factorZ a b z = a+modulation a b z := by
  have hg := h.gap
  have hp := sub_pos.mpr h.lt
  unfold factorZ modulation
  field_simp
  ring

lemma modulated_right (h : Eligible a b z) :
    a+modulation a b z*b^2 = (a+modulation a b z*a^2)*(1-2*z)^2 := by
  have hp := sub_pos.mpr h.lt
  unfold modulation
  field_simp
  unfold weightZ
  ring

lemma modulated (h : Eligible a b z) (t : ℝ) :
    let m := modulation a b z
    (a*(1-t^2)+m*(a^2-t^2*b^2))*factorZ a b z = (a+m)*(1-(1-2*z)^2*t^2) := by
  dsimp
  rw [show a*(1-t^2)+modulation a b z*(a^2-t^2*b^2) =
      a+modulation a b z*a^2-(a+modulation a b z*b^2)*t^2 by ring,
    modulated_right h,mul_assoc (a+modulation a b z*a^2),← mul_one_sub (a+modulation a b z*a^2) _]
  rw [mul_right_comm,modulated_left h]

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

lemma log_scale {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (ht : t ∈ interval) :
    log (1-r^2*t^2) = 2*log r + logPair r⁻¹ t := by
  have hh : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hu
  rw [pair_log hh ht]
  have he : 1-r^2*t^2 = r^2*((r⁻¹)^2-t^2) := by field_simp
  rw [he,log_mul (pow_ne_zero _ hr.ne') (piece_positive hh ht).ne',log_pow]
  simp

lemma log_identity (h : Eligible a b z) {c : ℝ} (hc : 0 < c) (ht : t ∈ interval) :
    let m := modulation a b z
    log (c*(a*(1-t^2)+m*(a^2-t^2*b^2))) - log (c*((a+m)*(1-t^2))) =
      -log (factorZ a b z) + 2*log (1-2*z) +
        (logPair (1-2*z)⁻¹ t - logPair 1 t) := by
  intro m
  have hp := h.mp
  have hu : 0 < 1-2*z := by linarith [h.zu]
  have hv : 1-2*z ≤ 1 := by linarith [h.zp]
  have hs : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have hd : 0 < 1-(1-2*z)^2*t^2 := by
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-(1-2*z)^2 by nlinarith)]

  have hm := add_pos h.first hp
  have he : a*(1-t^2)+m*(a^2-t^2*b^2) =
      (a+m)*(1-(1-2*z)^2*t^2)/factorZ a b z :=
    (eq_div_iff h.fp.ne').mpr (modulated h t)
  rw [he,log_mul hc.ne' (div_pos (mul_pos hm hd) h.fp).ne',
    log_mul hc.ne' (mul_pos hm hs).ne',log_div (mul_pos hm hd).ne' h.fp.ne',
    log_mul hm.ne' hd.ne',log_mul hm.ne' hs.ne',log_scale hu hv ht,
    pair_log le_rfl ht,one_pow]
  ring

lemma exact_rate (hk : 0 < κ) (hz : Eligible (ratioA κ η) (ratioB κ η) z) :
    let δ := modulation (ratioA κ η) (ratioB κ η) z
    logRate (limitB κ η δ) (limitC κ η δ) =
      -log (factorZ (ratioA κ η) (ratioB κ η) z)/2 + quotient z :=
  evaluate_rate hz.zp hz.zu
    (fun _ ht => log_identity hz (pow_pos (gauge_pos hk) 2) ht)

end GaussianActivation.Loss

end
