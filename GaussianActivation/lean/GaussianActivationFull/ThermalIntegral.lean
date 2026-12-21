module

public import GaussianActivationFull.GaussianSpectrum

@[expose] public section
noncomputable section

namespace GaussianActivation.Williamson
open Short Module Oscillator intervalIntegral MeasureTheory Real Filter
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W J : Cross V} {n : ℕ}

def interval : Set ℝ := Set.Ioo 0 1

def logPair (ν t : ℝ) := log (ν-t) + log (ν+t)

lemma sub_integrable (ν : ℝ) :
    IntervalIntegrable (fun t => log (ν-t)) volume 0 1 := by
  simpa only [sub_self,sub_sub_cancel] using
    (intervalIntegrable_log' (a := ν) (b := ν-1)).comp_sub_left ν

lemma add_integrable (ν : ℝ) :
    IntervalIntegrable (fun t => log (ν+t)) volume 0 1 := by
  simpa only [sub_self,add_sub_cancel_left] using
    (intervalIntegrable_log' (a := ν) (b := ν+1)).comp_add_left ν

lemma pair_integrable (ν : ℝ) : IntegrableOn (logPair ν) interval := by
  rw [interval,← integrableOn_Ioc_iff_integrableOn_Ioo,← intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0:ℝ) ≤ 1)]
  exact (sub_integrable ν).add (add_integrable ν)

lemma integral_pair (ν : ℝ) :
    (∫ t in interval, logPair ν t) = (ν+1)*log (ν+1) - (ν-1)*log (ν-1) - 2 := by
  rw [interval,← integral_Ioc_eq_integral_Ioo,← integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  unfold logPair
  rw [integral_add (sub_integrable ν) (add_integrable ν),integral_comp_sub_left,
    integral_comp_add_left,integral_log,integral_log,sub_zero,add_zero]
  ring

lemma split_log (x : ℝ) : (x/2)*log (x/2) = (x*log x - x*log 2)/2 := by
  by_cases h : x = 0
  · simp [h]
  rw [log_div h (by norm_num)]
  ring

lemma entropy_pair (ν : ℝ) :
    Thermal.entropy ν = 1-log 2 + (∫ t in interval, logPair ν t)/2 := by
  rw [Thermal.entropy,Thermal.scale,integral_pair,show (ν+1)/2-1 = (ν-1)/2 by ring,
    split_log,split_log]
  ring

end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module Oscillator intervalIntegral MeasureTheory Real Filter
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W J : Cross V} {n : ℕ}

def poly (ν : Fin n → ℝ) (t : ℝ) := ∏ i, ((ν i)^2 - t^2)

lemma piece_positive {ν t : ℝ} (h : 1 ≤ ν) (ht : t ∈ interval) : 0 < ν^2-t^2 := by
  rw [sq_sub_sq]
  exact mul_pos (by linarith [ht.1]) (by linarith [ht.2])

lemma poly_positive {ν : Fin n → ℝ} (h : ∀ i, 1 ≤ ν i) {t : ℝ} (ht : t ∈ interval) :
    0 < poly ν t := Finset.prod_pos (fun i _ => piece_positive (h i) ht)

lemma log_poly {ν : Fin n → ℝ} (h : ∀ i, 1 ≤ ν i) {t : ℝ} (ht : t ∈ interval) :
    log (poly ν t) = ∑ i, logPair (ν i) t := by
  rw [poly,log_prod (fun i _ => (piece_positive (h i) ht).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq_sub_sq,mul_comm,log_mul (by linarith [ht.2,h i]) (by linarith [ht.1,h i])]
  rfl

lemma integrable_poly {ν : Fin n → ℝ} (h : ∀ i, 1 ≤ ν i) :
    IntegrableOn (fun t => log (poly ν t)) interval := by
  have hm : MeasurableSet interval := measurableSet_Ioo
  exact (integrable_finsetSum _ (fun i _ => pair_integrable (ν i))).congr
    ((ae_restrict_of_forall_mem hm fun _ ht => (log_poly h ht).symm))

lemma entropy_integral {ν : Fin n → ℝ} (h : ∀ i, 1 ≤ ν i) :
    (∑ i, Thermal.entropy (ν i)) =
      (n:ℝ)*(1-log 2) + (∫ t in interval, log (poly ν t))/2 := by
  have he : (∫ t in interval, log (poly ν t)) =
      ∫ t in interval, ∑ i, logPair (ν i) t :=
    setIntegral_congr_fun measurableSet_Ioo (fun _ ht => log_poly h ht)
  rw [he,MeasureTheory.integral_finsetSum _ (fun i _ => pair_integrable _)]
  simp_rw [entropy_pair]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.sum_div]

end GaussianActivation.Williamson

end
