module

public import GaussianActivationFull.ReflectedDeterminant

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

open Matrix

variable {W : Cross Three} (hw : Covers W (omega Three))

lemma discr_continuous : Continuous (discriminant hw) := by
  unfold discriminant poly
  fun_prop

lemma freq_of_root (ht : 0 < t) (he : discriminant hw t = 0) :
    ∃ i, (spec hw).ν i = t := by
  unfold discriminant poly at he
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp he
  have hi' : ((spec hw).ν i)^2-t^2 = 0 := hi
  rw [sq_sub_sq] at hi'
  exact ⟨i, sub_eq_zero.mp ((mul_eq_zero.mp hi').resolve_left
    (by linarith [spec_ge hw i]))⟩

lemma bracket_root {p : ℝ → ℝ} {c x y : ℝ} (e : ∀ t, p t = c * discriminant hw t)
    (hx : 0 < x) (hy : x < y) (hs : p x * p y < 0) :
    ∃ i, (spec hw).ν i ∈ Set.Ioo x y := by
  rw [e,e,mul_mul_mul_comm] at hs
  have hn := neg_of_mul_neg_right hs (mul_self_nonneg c)
  have hz : 0 ∈ discriminant hw '' Set.Ioo x y := by
    rcases (mul_neg_iff.mp hn) with ⟨hi,hj⟩|⟨hi,hj⟩
    · exact intermediate_value_Ioo' hy.le (discr_continuous hw).continuousOn ⟨hj,hi⟩
    exact intermediate_value_Ioo hy.le (discr_continuous hw).continuousOn ⟨hi,hj⟩
  obtain ⟨t,ht,he⟩ := hz
  obtain ⟨i,rfl⟩ := freq_of_root hw (hx.trans ht.1) he
  exact ⟨i,ht⟩

def step : ℝ := 1/1000000

lemma step_pos : 0 < step := by norm_num [step]

def Ordered (a : Fin 3 → ℝ) : Prop :=
  (∀ i, 1 ≤ a i) ∧ ∀ i j, i < j → a i + step ≤ a j

def Crossings (p : ℝ → ℝ) (a : Fin 3 → ℝ) := ∀ i, p (a i)*p (a i + step) < 0

def Isolated (hw : Covers W (omega Three)) (a : Fin 3 → ℝ) :=
  ∃ f : Fin 3 ≃ Fin (count hw), ∀ i,
    (spec hw).ν (f i) ∈ Set.Ioo (a i) (a i + step)

theorem isolate {p : ℝ → ℝ} {c : ℝ} {a : Fin 3 → ℝ}
    (e : ∀ t, p t = c * discriminant hw t) (ha : Ordered a) (hs : Crossings p a) :
    Isolated hw a := by
  choose f hf using fun i => bracket_root hw e (zero_lt_one.trans_le (ha.1 i))
    (lt_add_of_pos_right _ step_pos) (hs i)
  have hd (i j) (h : i < j) : (spec hw).ν (f i) < (spec hw).ν (f j) :=
    ((hf i).2.trans_le (ha.2 i j h)).trans (hf j).1
  have hi : Function.Injective f := by
    intro i j hij
    exact (lt_trichotomy i j).elim (fun h => ((hd i j h).ne (by rw [hij])).elim)
      fun hs => hs.elim id fun h => ((hd j i h).ne (by rw [hij])).elim
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by simp [three_count]⟩),hf⟩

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

open Matrix

open MeasureTheory Real Oscillator

lemma thermal_mono {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    Thermal.entropy x ≤ Thermal.entropy y := by
  rw [entropy_pair,entropy_pair]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply setIntegral_mono_on (pair_integrable _) (pair_integrable _) measurableSet_Ioo
  intro t ht
  exact add_le_add (log_le_log (by linarith [ht.2]) (by linarith))
    (log_le_log (by linarith [ht.1]) (by linarith))

def sumEntropy (a : Fin 3 → ℝ) := ∑ i, Thermal.entropy (a i)

theorem entropy_bounds {W : Cross Three} {hw : Covers W (omega Three)}
    {a : Fin 3 → ℝ} (ha : Ordered a) (hi : Isolated hw a) :
    sumEntropy a ≤ spectralEntropy hw ∧ spectralEntropy hw ≤ sumEntropy (fun i => a i + step) := by
  obtain ⟨f,h⟩ := hi
  rw [spectralEntropy,← f.sum_comp (fun j => Thermal.entropy ((spec hw).ν j))]
  exact ⟨Finset.sum_le_sum fun i _ => thermal_mono (ha.1 i) (h i).1.le,
    Finset.sum_le_sum fun i _ => thermal_mono (spec_ge hw _) (h i).2.le⟩

end GaussianActivation.Loss

end
