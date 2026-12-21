module

public import GaussianActivationFull.IsolatingIntervals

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

def partialLog (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => partialLog x n + x^(2*n+1) / (2*n+1)

def remLog (x : ℚ) (n : ℕ) := x^(2*n+1)/(1-x^2)

lemma eval_series (x : ℚ) (n : ℕ) :
    (partialLog x n:ℝ) =
      ∑ i ∈ Finset.range n, (x:ℝ) ^ (2*i+1) / (2*(i:ℝ)+1) := by
  induction n with
  | zero => simp [partialLog]
  | succ n ih =>
    rw [partialLog,Finset.sum_range_succ,Rat.cast_add,ih]
    push_cast
    rfl

def approx (x : ℚ) := 2 * partialLog x 12

def spread (x : ℚ) := 2 * remLog x 12

lemma reduced_log (x : ℚ) (hx : 0 ≤ x) (hu : x < 1) :
    ((approx x):ℝ) ≤ log ((1+(x:ℝ))/(1-x)) ∧
    log ((1+(x:ℝ))/(1-x)) ≤ ((approx x+spread x:ℚ):ℝ) := by
  have hl : 0 ≤ (x:ℝ) := by exact_mod_cast hx
  have hh : (x:ℝ) < 1 := by exact_mod_cast hu
  unfold approx spread remLog
  push_cast
  rw [eval_series]
  constructor
  · linarith only [sum_range_le_log_div hl hh 12]
  linarith only [log_div_le_sum_range_add hl hh 12]

def low2 : ℚ := 6931471803/10000000000
def high2 : ℚ := 6931471808/10000000000

lemma log2_bounds : (low2:ℝ) ≤ log 2 ∧ log 2 ≤ (high2:ℝ) := by
  unfold low2 high2
  push_cast
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]

def lowerPower (n : ℤ) : ℚ := (n:ℚ) * (if 0 ≤ n then low2 else high2)
def upperPower (n : ℤ) : ℚ := (n:ℚ) * (if 0 ≤ n then high2 else low2)

lemma power_bounds (n : ℤ) :
    (lowerPower n:ℝ) ≤ (n:ℝ)*log 2 ∧ (n:ℝ)*log 2 ≤ (upperPower n:ℝ) := by
  unfold lowerPower upperPower
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left hn,ite_eq_left hn]
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left log2_bounds.1 (by exact_mod_cast hn),
      mul_le_mul_of_nonneg_left log2_bounds.2 (by exact_mod_cast hn)⟩
  rw [ite_eq_right hn,ite_eq_right hn]
  push_cast
  have ht : (n:ℝ) ≤ 0 := by exact_mod_cast (lt_of_not_ge hn).le
  exact ⟨mul_le_mul_of_nonpos_left log2_bounds.2 ht,mul_le_mul_of_nonpos_left log2_bounds.1 ht⟩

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

def shift (x : ℚ) : ℤ :=
  if x < 1/32 then -6 else if x < 1/16 then -5 else if x < 1/8 then -4 else
  if x < 1/4 then -3 else if x < 1/2 then -2 else if x < 1 then -1 else
  if x < 2 then 0 else if x < 4 then 1 else if x < 8 then 2 else 3

def zed (x : ℚ) := (x-2^shift x)/(x+2^shift x)

def lowerLog (x : ℚ) := approx (zed x) + lowerPower (shift x)

def upperLog (x : ℚ) := approx (zed x) + spread (zed x) + upperPower (shift x)

lemma reduced_ratio (x : ℚ) (hx : 0 < x) :
    ((1+(zed x:ℝ))/(1-zed x)) = (x:ℝ)/2^shift x := by
  have hh : 0 < (x:ℝ) := by exact_mod_cast hx
  have hm : 0 < (2:ℝ)^shift x := by positivity
  unfold zed
  push_cast
  have ht : 1 - ((x:ℝ)-2^shift x)/(x+2^shift x) ≠ 0 := by
    rw [sub_ne_zero]
    exact ne_of_gt ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  field_simp
  ring

def GoodArg (x : ℚ) : Bool := decide (0 < x ∧ 0 ≤ zed x ∧ zed x < 1)

lemma log_bounds (x : ℚ) (hx : GoodArg x) :
    (lowerLog x:ℝ) ≤ log (x:ℝ) ∧ log (x:ℝ) ≤ (upperLog x:ℝ) := by
  obtain ⟨hp,hs,hu⟩ := of_decide_eq_true hx
  have h := reduced_log _ hs hu
  rw [reduced_ratio x hp,log_div (by exact_mod_cast hp.ne') (by positivity),log_zpow] at h
  unfold lowerLog upperLog
  rw [Rat.cast_add,Rat.cast_add]
  constructor <;> linarith only [h.1,h.2,(power_bounds (shift x)).1,(power_bounds (shift x)).2]

def args (x : ℚ) := GoodArg ((x+1)/2) && GoodArg ((x+1)/2-1)

def lowerS (x : ℚ) :=
  let y := (x+1)/2
  y*lowerLog y - (y-1)*upperLog (y-1)

def upperS (x : ℚ) :=
  let y := (x+1)/2
  y*upperLog y - (y-1)*lowerLog (y-1)

lemma arg_pos (x : ℚ) (hx : GoodArg x) : 0 < (x:ℝ) :=
  by exact_mod_cast (of_decide_eq_true hx).1

lemma thermal_bracket {x : ℚ} (hx : args x) :
    (lowerS x:ℝ) ≤ Thermal.entropy x ∧ Thermal.entropy x ≤ (upperS x:ℝ) := by
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp hx
  let y := (x+1)/2
  have h : Thermal.scale x = (y:ℝ) := by
    simp [Thermal.scale,y]
  rw [Thermal.entropy,h,← Rat.cast_one (α := ℝ),← Rat.cast_sub]
  simp only [lowerS,upperS,Rat.cast_sub,Rat.cast_mul,Rat.cast_one]
  have ht := log_bounds y hp
  have hu := log_bounds (y-1) hq
  have hh := (arg_pos (y-1) hq).le
  rw [Rat.cast_sub,Rat.cast_one] at hu hh
  exact ⟨sub_le_sub (mul_le_mul_of_nonneg_left ht.1 (arg_pos _ hp).le)
      (mul_le_mul_of_nonneg_left hu.2 hh),
    sub_le_sub (mul_le_mul_of_nonneg_left ht.2 (arg_pos _ hp).le)
      (mul_le_mul_of_nonneg_left hu.1 hh)⟩

end GaussianActivation.Loss

end
