module

public import GaussianActivation.ReadTests

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Fixed Matrix
open scoped InnerProductSpace ComplexConjugate

/-- Four observable actions with the inverse λ already in M. -/
inductive Face
  | left | right | leftAdj | rightAdj
  deriving DecidableEq

open Face

def select {H : Device} (L M : H.Obs) : Face → H.Obs
  | left => L
  | right => M
  | leftAdj => Lᴴ
  | rightAdj => Mᴴ

def positionAt (g : Point) (i : ℕ) := (i:ℝ) • g
def rateAt (Λ : ℝ) (g j : Point) (i : ℕ) : ℝ :=
  i*Λ + i*((i:ℝ)-1)*dotR g j

def factor (i : ℕ) : ℝ := (Real.sqrt (i.factorial:ℝ))⁻¹
def weight (n : ℕ) (Λ : ℝ) (g j : Point) (i : ℕ) : ℝ :=
  factor i * growth n (rateAt Λ g j i)

lemma factor_pos (i : ℕ) : 0 < factor i := by
  have ht := Nat.factorial_pos i
  unfold factor
  positivity

lemma factor_le (i : ℕ) : factor i ≤ 1 := by
  have h : (1:ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_one] at hs
  exact inv_le_one_of_one_le₀ hs

lemma factor_step (i : ℕ) : Real.sqrt ((i:ℝ)+1) * factor (i+1) = factor i := by
  have hs : 0 < Real.sqrt ((i:ℝ)+1) := by positivity
  rw [factor,factor,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.sqrt_mul (by positivity),
    mul_inv,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]

@[simp] lemma weight_zero (n : ℕ) (Λ : ℝ) (g j : Point) : weight n Λ g j 0 = 1 := by
  simp [weight,rateAt,factor]

lemma weight_pos (n : ℕ) (Λ : ℝ) (g j : Point) (i : ℕ) : 0 < weight n Λ g j i :=
  mul_pos (factor_pos _) (growth_pos _ _)

/-- Exact exponents excluding the constant 1/i! and any dyad coefficient.
Y and j are the divided labels y/z and Dg/z respectively. -/
def raw (Λ : ℝ) (g j x Y : Point) (i : ℕ) (t : Face) :=
  let A := sq (x-j) - sq x
  let b := positionAt g i
  rateAt Λ g j i + match t with
    | left => sq Y - sq (Y-b)
    | right => sq Y + A - Λ - sq (Y-b)
    | leftAdj => sq Y - sq (x-b)
    | rightAdj => sq Y + A - Λ - sq (x+g-j-b)

/-- The two environment labels coincide. -/
lemma slide {z : ℝ} (hz : 0 < z) (D g x : Point) (i : ℕ) :
    env z D (positionAt g (i+1)) (x+g-z⁻¹ • act D g) =
      env z D (positionAt g i) x := by
  have h : positionAt g (i+1) = positionAt g i + g := by
    rw [positionAt,positionAt,Nat.cast_succ,add_smul,one_smul]
  rw [env,env,h,act_add,show x+g-z⁻¹ • act D g-(positionAt g i+g) =
    x-positionAt g i-z⁻¹ • act D g by abel,smul_sub,smul_inv_smul₀ hz.ne']
  abel

/-- The real weights restore equality exactly at finite width. -/
lemma raw_step (Λ : ℝ) (g j x Y : Point) (i : ℕ) :
    raw Λ g j x Y (i+1) rightAdj = raw Λ g j x Y i leftAdj := by
  simp [raw,rateAt,positionAt,dotR,sq]
  ring

lemma weight_step (n : ℕ) (Λ : ℝ) (g j x Y : Point) (i : ℕ) :
    Real.sqrt ((i:ℝ)+1) * (weight n Λ g j (i+1) *
      growth n (sq Y + (sq (x-j)-sq x) - Λ - sq (x+g-j-positionAt g (i+1)))) =
    weight n Λ g j i * growth n (sq Y - sq (x-positionAt g i)) := by
  rw [weight,weight,mul_assoc (factor (i+1)),mul_assoc (factor i),← growth_add,← growth_add,
    ← mul_assoc,factor_step]
  exact congrArg (fun r => factor i * growth n r) (raw_step Λ g j x Y i)

structure Dyad (H : Device) (n J : ℕ) (U : ℕ → H.In) (c : ℕ → Face → ℝ) where
  L : H.Obs
  M : H.Obs
  shift : ∀ i < J, (Real.sqrt ((i:ℝ)+1):ℂ) • H.ev Mᴴ (U (i+1)) = H.ev Lᴴ (U i)
  exactNorm : ∀ i ≤ J, ∀ t,
    ‖H.ev (select (H := H) L M t) (U i)‖ = factor i * growth n (c i t)

end GaussianActivation.Strength
end
