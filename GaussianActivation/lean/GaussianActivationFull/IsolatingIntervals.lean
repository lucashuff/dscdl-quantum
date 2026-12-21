module

public import GaussianActivationFull.QuadraticSigns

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

structure Row where
  low : ℚ
  mid : ℚ
  high : ℚ

def Row.left (a : Row) : Fin 3 → ℝ := ![a.low,a.mid,a.high]

structure Checked (e : Example) (f : Bool) (a : Row) : Prop where
  start : 1 ≤ a.low
  sep₁ : a.low + tick ≤ a.mid
  sep₂ : a.mid + tick ≤ a.high
  s₁ : signFlip e f true a.low
  s₂ : signFlip e f false a.mid
  s₃ : signFlip e f true a.high

lemma cast_tick : (tick:ℝ) = step := by norm_num [step,tick]

lemma Checked.ord {e : Example} {f : Bool} {a : Row} (h : Checked e f a) : Ordered a.left := by
  have hx : (1:ℝ) ≤ a.low := by exact_mod_cast h.start
  have hy : (a.low:ℝ) + step ≤ a.mid := by rw [← cast_tick]; exact_mod_cast h.sep₁
  have hz : (a.mid:ℝ) + step ≤ a.high := by rw [← cast_tick]; exact_mod_cast h.sep₂
  constructor
  · intro i
    fin_cases i <;> simp [Row.left] <;> linarith [step_pos]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (simp [Row.left]; linarith [step_pos])

lemma Checked.roots {e : Example} {f : Bool} {a : Row} (h : Checked e f a) :
    Crossings (even (e.data f) e.l e.s e.r) a.left := by
  intro i
  fin_cases i
  · exact signFlip_ok h.s₁
  · exact signFlip_ok h.s₂
  exact signFlip_ok h.s₃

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

def rec1 : Row := ⟨1291076/1000000,5451219/1000000,9707017/1000000⟩

lemma rec1_ok : Checked ex1 false rec1 := by
  constructor <;> decide +kernel

def env1 : Row := ⟨1079816/1000000,7383293/1000000,9009985/1000000⟩

lemma env1_ok : Checked ex1 true env1 := by
  constructor <;> decide +kernel

def rec2 : Row := ⟨1373020/1000000,8539669/1000000,16809506/1000000⟩

lemma rec2_ok : Checked ex2 false rec2 := by
  constructor <;> decide +kernel

def env2 : Row := ⟨1045098/1000000,13408783/1000000,15096738/1000000⟩

lemma env2_ok : Checked ex2 true env2 := by
  constructor <;> decide +kernel

def rec3 : Row := ⟨2449455/1000000,2723598/1000000,9270779/1000000⟩

lemma rec3_ok : Checked ex3 false rec3 := by
  constructor <;> decide +kernel

def env3 : Row := ⟨1133309/1000000,7042351/1000000,8720582/1000000⟩

lemma env3_ok : Checked ex3 true env3 := by
  constructor <;> decide +kernel

end GaussianActivation.Loss

end
