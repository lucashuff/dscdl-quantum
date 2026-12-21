module

public import GaussianActivationFull.ScaledLimits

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

lemma poly_sandwich {n : ℕ} {ν : Fin n → ℝ} (h : ∀ i, 1 ≤ ν i) (ht : t ∈ interval) :
    (1-t)^n * poly ν 0 ≤ poly ν t ∧ poly ν t ≤ poly ν 0 := by
  have hp := ht.1
  have hu := ht.2
  simp only [poly,zero_pow (by decide : 2 ≠ 0),sub_zero]
  have hh : (1-t)^n = ∏ _i : Fin n, (1-t) := by simp
  rw [hh,← Finset.prod_mul_distrib]
  constructor
  · refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (by linarith) (sq_nonneg _)) fun i _ => ?_
    have hs : t ≤ ν i^2 := by nlinarith only [hu,h i]
    nlinarith only [mul_le_mul_of_nonneg_left hs hp.le]
  exact Finset.prod_le_prod₀ (fun i _ => (piece_positive (h i) ht).le)
    fun _ _ => sub_le_self _ (sq_nonneg _)

structure Envelope (F : ℝ → ℝ) : Prop where
  pos : 0 < F 0
  logs : IntegrableOn (fun t => log (F t)) interval
  bounds : ∀ t ∈ interval, (1-t)^3 * F 0 ≤ F t ∧ F t ≤ F 0


lemma variable_log_const {F : ℝ → ℝ} (hp : ∀ t ∈ interval, 0 < F t)
    {a : ℝ} (ha : 0 < a) :
    Set.EqOn (fun t => log a + log (F t)) (fun t => log (a*F t)) interval :=
  fun _ ht => (log_mul ha.ne' (hp _ ht).ne').symm

lemma finite_interval : IsFiniteMeasure (volume.restrict interval) := by
  unfold interval
  exact isFiniteMeasure_restrict.mpr (measure_Ioo_lt_top.ne)

lemma spectral_envelope {W : Cross Three} (hw : Covers W (omega Three)) {a : ℝ}
    (ha : 0 < a) : Envelope (fun t => a * discriminant hw t) := by
  let _ := finite_interval
  have hp : 0 < discriminant hw 0 := by
    unfold discriminant poly
    exact Finset.prod_pos fun i _ => by nlinarith [spec_ge hw i]
  refine ⟨mul_pos ha hp,?_,fun t ht => ?_⟩
  · exact ((integrable_const (log a)).add (integrable_discriminant hw)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo
        (variable_log_const (fun _ ht => discriminant_pos hw ht) ha))
  have hh := poly_sandwich (spec_ge hw) ht
  change (1-t)^(count hw)*discriminant hw 0 ≤ discriminant hw t ∧ discriminant hw t ≤ discriminant hw 0 at hh
  rw [three_count] at hh
  rw [mul_left_comm]
  exact ⟨mul_le_mul_of_nonneg_left hh.1 ha.le,mul_le_mul_of_nonneg_left hh.2 ha.le⟩

lemma Envelope.point {F : ℝ → ℝ} (h : Envelope F) (ht : t ∈ interval) : 0 < F t :=
  (mul_pos (pow_pos (sub_pos.mpr ht.2) _) h.pos).trans_le (h.bounds t ht).1

lemma Envelope.majorant {F : ℝ → ℝ} (h : Envelope F) (ht : t ∈ interval) :
    ‖log (F t)‖ ≤ ‖log (F 0)‖ + 3*‖log (1-t)‖ := by
  have hx : 0 < 1-t := sub_pos.mpr ht.2
  have hl := log_le_log (mul_pos (pow_pos hx _) h.pos) (h.bounds t ht).1
  rw [log_mul (pow_pos hx _).ne' h.pos.ne',log_pow] at hl
  norm_num at hl
  simp only [Real.norm_eq_abs]
  rw [abs_le]
  constructor
  · linarith only [hl,neg_le_abs (log (F 0)),neg_le_abs (log (1-t))]
  linarith only [log_le_log (h.point ht) (h.bounds t ht).2,
    le_abs_self (log (F 0)),abs_nonneg (log (1-t))]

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

def logdiff (F G : ℝ → ℝ) (t : ℝ) := log (F t) - log (G t)

lemma bound_at_zero {F : ℝ → ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (h : Tendsto (fun r => F r 0) atTop (𝓝 a)) :
    ∀ᶠ r in atTop, ‖log (F r 0)‖ < ‖log a‖ + 1 :=
  (h.log ha.ne').norm.eventually (gt_mem_nhds (lt_add_one _))

lemma int_log_gap : IntegrableOn (fun t => log (1-t)) interval := by
  rw [interval,← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact sub_integrable 1

theorem dominated_log {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : ∀ᶠ r in atTop, Envelope (F r)) (hg : ∀ᶠ r in atTop, Envelope (G r))
    (hl : ∀ t, Tendsto (fun r => F r t) atTop (𝓝 (f t)))
    (hm : ∀ t, Tendsto (fun r => G r t) atTop (𝓝 (g t)))
    (hp : 0 < f 0) (hq : 0 < g 0)
    (hx : ∀ t ∈ interval, 0 < f t) (hy : ∀ t ∈ interval, 0 < g t) :
    Tendsto (fun r => ∫ t in interval, logdiff (F r) (G r) t) atTop
      (𝓝 (∫ t in interval, logdiff f g t)) := by
  let _ := finite_interval
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => (‖log (f 0)‖+1 + (‖log (g 0)‖+1)) + 6*‖log (1-t)‖)
  · filter_upwards [hf,hg] with r hr hs
    exact (hr.logs.sub hs.logs).aestronglyMeasurable
  · filter_upwards [hf,hg,bound_at_zero hp (hl 0),bound_at_zero hq (hm 0)] with r hr hs hr₀ hs₀
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
    apply (norm_sub_le _ _).trans
    linarith only [hr.majorant ht,hs.majorant ht,hr₀,hs₀]
  · exact (integrable_const _).add (int_log_gap.norm.const_mul _)
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
  exact ((hl t).log (hx t ht).ne').sub ((hm t).log (hy t ht).ne')

end GaussianActivation.Loss

end
