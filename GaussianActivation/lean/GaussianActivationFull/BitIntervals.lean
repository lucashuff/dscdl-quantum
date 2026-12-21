module

public import GaussianActivationFull.LogBounds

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

open Real Oscillator

def Row.ready (a : Row) :=
  (args a.low && args a.mid && args a.high) &&
    (args (a.low+tick) && args (a.mid+tick) && args (a.high+tick))

def Row.lower (a : Row) := lowerS a.low + lowerS a.mid + lowerS a.high
def Row.upper (a : Row) := upperS (a.low+tick) + upperS (a.mid+tick) + upperS (a.high+tick)

lemma Row.bounds {a : Row} (ha : a.ready) :
    (a.lower:ℝ) ≤ sumEntropy a.left ∧ sumEntropy (fun i => a.left i + step) ≤ a.upper := by
  simp only [ready,Bool.and_eq_true_iff] at ha
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,⟨⟨h₄,h₅⟩,h₆⟩⟩ := ha
  have he (x : ℚ) (hx : args (x+tick)) :
      Thermal.entropy (x+step) ≤ (upperS (x+tick):ℝ) := by
    rw [← cast_tick,← Rat.cast_add]
    exact (thermal_bracket hx).2
  simp only [lower,upper,Rat.cast_add,sumEntropy,Fin.sum_univ_succ,left]
  constructor
  · simpa [add_assoc] using add_le_add
      (add_le_add (thermal_bracket h₁).1 (thermal_bracket h₂).1) (thermal_bracket h₃).1
  simpa [add_assoc] using add_le_add (add_le_add (he _ h₄) (he _ h₅)) (he _ h₆)

structure WithinBits (a b : Row) (u v : ℚ) : Prop where
  first : a.ready
  second : b.ready
  lowPos : 0 < u
  highPos : 0 < v
  lo : u * high2 < a.lower - b.upper
  hi : a.upper - b.lower < v * low2

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16000 in
lemma ex1_bits : WithinBits rec1 env1 (5154/100000) (5156/100000) := by
  constructor <;> decide +kernel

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

open Real Oscillator

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16000 in
lemma ex2_bits : WithinBits rec2 env2 (9068/100000) (9069/100000) := by
  constructor <;> decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16000 in
lemma ex3_bits : WithinBits rec3 env3 (2231/100000) (2233/100000) := by
  constructor <;> decide +kernel

lemma WithinBits.evaluate {u v : ℚ} {a b : Row} (h : WithinBits a b u v)
    {R S : Cross Three} {hR : Covers R (omega Three)} {hS : Covers S (omega Three)}
    (ha : Ordered a.left) (hb : Ordered b.left)
    (ia : Isolated hR a.left) (ib : Isolated hS b.left) :
    (spectralEntropy hR - spectralEntropy hS)/log 2 ∈ Set.Ioo (u:ℝ) (v:ℝ) := by
  have hr := entropy_bounds ha ia
  have hs := entropy_bounds hb ib
  have hlo : (u:ℝ)*high2 < (a.lower:ℝ) - b.upper := by exact_mod_cast h.lo
  have hhi : (a.upper:ℝ) - b.lower < (v:ℝ)*low2 := by exact_mod_cast h.hi
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  have fa := Row.bounds h.first
  have fb := Row.bounds h.second
  exact ⟨(lt_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left log2_bounds.2
    (by exact_mod_cast h.lowPos.le)).trans_lt
      (hlo.trans_le (sub_le_sub (fa.1.trans hr.1) (hs.2.trans fb.2)))),
    (div_lt_iff₀ hp).mpr ((sub_le_sub (hr.2.trans fa.2) (fb.1.trans hs.1)).trans_lt
      (hhi.trans_le (mul_le_mul_of_nonneg_left log2_bounds.1
        (by exact_mod_cast h.highPos.le))))⟩

end GaussianActivation.Loss

end
