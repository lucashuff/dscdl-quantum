module

public import GaussianActivationFull.RootBrackets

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

structure Example where
  k : ℚ
  l : ℚ
  s : ℚ
  r : ℚ

def Example.q (e : Example) := 1+e.k^2

def Example.data (e : Example) (f : Bool) :=
  if f then Other e.k (1/2) else Bob e.k (1/2)

def Example.α (e : Example) (f : Bool) : ℚ := if f then e.k^2/e.q else 0
def Example.β (e : Example) (f : Bool) : ℚ := if f then -e.k/e.q else e.k
def Example.scale (e : Example) (f : Bool) : ℚ := if f then e.q⁻¹ else 1

def Example.c (e : Example) := (e.r⁻¹-e.r)/(1+e.l)

lemma Example.q_val (e : Example) : (e.q:ℝ) = Strength.mass e.k ^2 := by
  rw [Strength.mass_sq,Example.q]
  push_cast
  rfl

lemma Example.data_val (e : Example) (f : Bool) :
    e.data f = ⟨e.scale f * Strength.mass e.k,1,e.α f,e.β f,2⟩ := by
  have hm : 0 < Strength.mass e.k := Strength.mass_pos _
  cases f
  · norm_num [data,Bob,scale,α,β,odds]
  norm_num [data,Other,scale,α,β,odds,q_val]
  field_simp

def Example.factor (e : Example) (f : Bool) (t : ℚ) : ℚ × ℚ :=
  let z := e.r+1+2*t
  let v := z+e.c*e.l
  ((e.r^2+e.scale f^2*e.q-t^2*(e.α f^2+e.β f^2))*v +
     e.c*z*(e.r+t*(e.α f*e.l+e.β f*e.s)),
   2*e.r*e.scale f*v + e.c*z*e.scale f)

lemma Example.factor_eval (e : Example) (f : Bool) (t : ℚ) :
    side (e.data f) e.l e.s e.r t =
      ((e.factor f t).1:ℝ)+(e.factor f t).2*Strength.mass e.k := by
  rw [side,data_val,minor]
  simp only [factor,c]
  push_cast
  rw [q_val]
  ring

def Example.coeff (e : Example) (f : Bool) (t : ℚ) : ℚ × ℚ :=
  let u := e.factor f t
  let v := e.factor f (-t)
  (u.1*v.1+u.2*v.2*e.q, u.1*v.2+u.2*v.1)

lemma Example.evaluate (e : Example) (f : Bool) (t : ℚ) :
    even (e.data f) e.l e.s e.r t =
      ((e.coeff f t).1:ℝ)+(e.coeff f t).2*Strength.mass e.k := by
  rw [even,e.factor_eval,← Rat.cast_neg,e.factor_eval]
  simp only [coeff]
  push_cast
  rw [q_val]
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

open Matrix

def positive (q : ℚ) (u : ℚ × ℚ) : Bool :=
  if u.2 ≤ 0 then decide (0 < u.1 ∧ u.2^2*q < u.1^2)
  else decide (0 ≤ u.1 ∨ u.1^2 < u.2^2*q)

lemma positive_eval (q : ℚ) (u : ℚ × ℚ) {m : ℝ} (hm : 0 < m) (he : (q:ℝ) = m^2)
    (h : positive q u) : 0 < (u.1:ℝ) + u.2*m := by
  unfold positive at h
  split at h
  · obtain ⟨hx,hy⟩ := of_decide_eq_true h
    have hh : (u.2:ℝ)^2 * q < u.1^2 := by exact_mod_cast hy
    rw [he,← mul_pow] at hh
    have hr : 0 < (u.1:ℝ) := by exact_mod_cast hx
    nlinarith
  next hn =>
    have hb : 0 < (u.2:ℝ) := by exact_mod_cast (lt_of_not_ge hn)
    have hh := mul_pos hb hm
    rcases of_decide_eq_true h with hx|hy
    · exact add_pos_of_nonneg_of_pos (by exact_mod_cast hx) hh
    have hq : (u.1:ℝ)^2 < (u.2:ℝ)^2 * q := by exact_mod_cast hy
    rw [he,← mul_pow] at hq
    nlinarith

def signed (q : ℚ) (u : ℚ × ℚ) (b : Bool) := positive q (if b then u else (-u.1,-u.2))

lemma signed_eval (e : Example) (f b : Bool) (t : ℚ) (h : signed e.q (e.coeff f t) b) :
    if b then 0 < even (e.data f) e.l e.s e.r t else even (e.data f) e.l e.s e.r t < 0 := by
  rw [Example.evaluate]
  cases b
  · have hx := positive_eval _ (-(e.coeff f t).1,-(e.coeff f t).2)
      (Strength.mass_pos _) e.q_val h
    simp only [Rat.cast_neg,neg_mul] at hx
    simp only [Bool.false_eq_true,ite_false]
    linarith
  exact positive_eval _ _ (Strength.mass_pos _) e.q_val h

def tick : ℚ := 1/1000000

def signFlip (e : Example) (f b : Bool) (t : ℚ) :=
  signed e.q (e.coeff f t) b && signed e.q (e.coeff f (t+tick)) (!b)

lemma signFlip_ok {e : Example} {f b : Bool} {t : ℚ} (h : signFlip e f b t) :
    even (e.data f) e.l e.s e.r t * even (e.data f) e.l e.s e.r ((t:ℝ)+step) < 0 := by
  have hh := Bool.and_eq_true_iff.mp h
  have hx := signed_eval e f b t hh.1
  have hy := signed_eval e f (!b) (t+tick) hh.2
  rw [Rat.cast_add,show (tick:ℝ) = step by norm_num [step,tick]] at hy
  cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at hx hy
  · exact mul_neg_of_neg_of_pos hx hy
  exact mul_neg_of_pos_of_neg hx hy

def ex1 : Example := ⟨1/2,3/5,4/5,4⟩
def ex2 : Example := ⟨1/2,20/29,21/29,8⟩
def ex3 : Example := ⟨1,7/25,24/25,8⟩


end GaussianActivation.Loss

end
