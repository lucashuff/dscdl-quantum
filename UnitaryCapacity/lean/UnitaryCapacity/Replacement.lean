module

public import UnitaryCapacity.Strict

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The classical part of fixed-reference contraction for independent
replacements. Compare Anantharam, Gohari, Kamath and Nair (2013),
and Raginsky (2016), Theorem 3.9. The full input law need not factor. -/
namespace UnitaryCapacity.Replacement
open Measurement

variable {S Ω : Type} [Fintype Ω] [DecidableEq S]

def energy (p : Ω → ℝ) := ∑ y,p y*Real.log (p y)

theorem convex {a : ℝ} (ha : 0 < a) (ha' : a < 1) {p q r : Ω → ℝ}
    (hp : ∀ y,0 < p y) (hq : ∀ y,0 < q y)
    (hr : ∀ y,r y=a*q y+(1-a)*p y) :
    energy r ≤ (1-a)*energy p+a*energy q := by
  rw [energy,energy,energy,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [hr]
  linarith [Strict.mix ha ha' (hp y).le (hq y)]

theorem lattice {p q r t : Ω → ℝ} (hp : ∀ y,0 < p y)
    (hq : ∀ y,0 < q y) (hr : ∀ y,0 < r y) (ht : ∀ y,0 < t y)
    (hw : (∑ y,p y) = ∑ y,q y*r y/t y)
    (h₁ : (∑ y,p y*Real.log (q y))=energy q)
    (h₂ : (∑ y,p y*Real.log (r y))=energy r)
    (h₃ : (∑ y,p y*Real.log (t y))=energy t) :
    energy q+energy r ≤ energy p+energy t := by
  have hh (y : Ω) : p y-q y*r y/t y ≤ p y*Real.log (p y)-p y*Real.log (q y)-
      p y*Real.log (r y)+p y*Real.log (t y) := by
    have h := log_minor (hp y).le (div_pos (mul_pos (hq y) (hr y)) (ht y))
    rw [Real.log_div (mul_pos (hq y) (hr y)).ne' (ht y).ne',
      Real.log_mul (hq y).ne' (hr y).ne'] at h
    linarith
  have hu := Finset.sum_le_sum (s := univ) fun y _ => hh y
  rw [Finset.sum_sub_distrib,hw,sub_self,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,h₁,h₂,h₃] at hu
  unfold energy at *
  linarith

theorem induction_step {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (D : Finset S → Finset S → ℝ)
    (hc : ∀ (W T : Finset S) (i : S),i ∉ T →
      D W (insert i T) ≤ (1-a)*D W T+a*D (insert i W) T)
    (hl : ∀ (W T : Finset S) (i : S),
      D (W ∪ T) ∅+D (insert i W) ∅ ≤ D W ∅+D (insert i (W ∪ T)) ∅)
    (T W : Finset S) :
    D W T ≤ (1-a)*D W ∅+a*D (W ∪ T) ∅ := by
  induction T using Finset.induction_on generalizing W with
  | empty => rw [Finset.union_empty]; exact le_of_eq (by ring)
  | @insert i T hi ih =>
    have h₁ := mul_le_mul_of_nonneg_left (ih W) (sub_nonneg.mpr ha'.le)
    have h₂ := mul_le_mul_of_nonneg_left (ih (insert i W)) ha.le
    have h₃ := mul_le_mul_of_nonneg_left (hl W T i)
      (mul_nonneg ha.le (sub_nonneg.mpr ha'.le))
    rw [Finset.insert_union] at h₂
    rw [Finset.union_insert]
    linarith [hc W T i hi]

end UnitaryCapacity.Replacement
