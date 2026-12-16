module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Variance.Signs
open Finset
open scoped ComplexConjugate

variable {X A D : Type*}

def sign (s : X → Bool) (i : X) : ℂ := if s i then -1 else 1

@[simp] lemma norm_sign (s : X → Bool) (i : X) : ‖sign s i‖ = 1 := by
  unfold sign
  split <;> simp

@[simp] lemma real_sign (s : X → Bool) (i : X) : conj (sign s i) = sign s i := by
  unfold sign
  split <;> simp

@[simp] lemma square_sign (s : X → Bool) (i : X) : sign s i * sign s i = 1 := by
  unfold sign
  split <;> simp

variable [DecidableEq X]

def flip (z : X) : Equiv.Perm (X → Bool) where
  toFun s x := if x = z then !(s x) else s x
  invFun s x := if x = z then !(s x) else s x
  left_inv s := by funext x; by_cases h : x = z <;> simp [h]
  right_inv s := by funext x; by_cases h : x = z <;> simp [h]

lemma sign_flip (z : X) (s : X → Bool) : sign (flip z s) z = -sign s z := by
  cases h : s z <;> simp [sign,flip,h]

lemma sign_keep {x z : X} (h : x ≠ z) (s : X → Bool) : sign (flip z s) x = sign s x := by
  simp [sign,flip,h]

def centered (s : X → Bool) (x y : X) : ℂ :=
  if x = y then 0 else sign s x * sign s y

lemma centered_eq (s : X → Bool) (x y : X) :
    centered s x y = sign s x * sign s y - if x = y then 1 else 0 := by
  by_cases h : x = y <;> simp [h,centered]

lemma norm_centered (s : X → Bool) (x y : X) : ‖centered s x y‖ ≤ 1 := by
  unfold centered
  split <;> simp

variable [Fintype X]

omit [Fintype X] in
lemma skew {x y z : X} (hxy : x ≠ y) (h : z = x ∨ z = y) (s : X → Bool) :
    centered (flip z s) x y = -centered s x y := by
  rcases h with rfl|rfl
  · simp [centered,hxy,sign_flip,sign_keep hxy.symm]
  · simp [centered,hxy,sign_flip,sign_keep hxy]

lemma vanish {x y u v : X} (h : ¬(x = u ∧ y = v)) (g : ¬(x = v ∧ y = u))
    (a b : ℂ) :
    ∑ s : X → Bool, (conj (centered s x y * a) * (centered s u v * b)).re = 0 := by
  by_cases hxy : x = y
  · simp [hxy,centered]
  have he : ∃ z, (z = x ∨ z = y) ∧ u ≠ z ∧ v ≠ z := by
    by_cases h₁ : u = x
    · subst u
      exact ⟨y,Or.inr rfl,hxy,fun h₂ => h ⟨rfl,h₂.symm⟩⟩
    by_cases h₂ : v = x
    · subst v
      exact ⟨y,Or.inr rfl,fun h₃ => g ⟨rfl,h₃.symm⟩,hxy⟩
    exact ⟨x,Or.inl rfl,h₁,h₂⟩
  obtain ⟨z,hz,hu,hv⟩ := he
  have hk (s : X → Bool) : centered (flip z s) u v = centered s u v := by
    simp [centered,sign_keep hu,sign_keep hv]
  have ht := Equiv.sum_comp (flip z) (fun s => (conj (centered s x y*a)*(centered s u v*b)).re)
  simp only [skew hxy hz,hk,neg_mul,map_neg,Complex.neg_re,Finset.sum_neg_distrib] at ht
  linarith

omit [Fintype X] in
lemma point (s : X → Bool) (x y u v : X) (a b : ℂ) :
    (conj (centered s x y * a) * (centered s u v * b)).re ≤ (‖a‖^2+‖b‖^2)/2 := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,RCLike.norm_conj,norm_mul,norm_mul]
  have hx : ‖centered s x y‖ * ‖a‖ ≤ ‖a‖ := mul_le_of_le_one_left (norm_nonneg _)
    (norm_centered _ _ _)
  have hu : ‖centered s u v‖ * ‖b‖ ≤ ‖b‖ := mul_le_of_le_one_left (norm_nonneg _)
    (norm_centered _ _ _)
  exact (mul_le_mul hx hu (by positivity) (by positivity)).trans (by nlinarith [sq_nonneg (‖a‖-‖b‖)])

variable [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]

lemma cross (i j : D) (p q : A × A) (z : A × A → ℂ) :
    ∑ s : D × A → Bool,
      (conj (centered s (i,p.1) (j,p.2)*z p) * (centered s (i,q.1) (j,q.2)*z q)).re ≤
    (Fintype.card (D × A → Bool) : ℝ) *
      ((if p = q then ‖z p‖^2 else 0) +
       (if p.swap = q then (‖z p‖^2+‖z p.swap‖^2)/2 else 0)) := by
  by_cases hp : p = q ∨ p.swap = q
  · apply le_trans (Finset.sum_le_sum (fun s _ => point s (i,p.1) (j,p.2) (i,q.1) (j,q.2)
      (z p) (z q)))
    rw [sum_const,card_univ,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases hp with rfl|rfl <;> simp only [ite_true] <;> split_ifs <;> nlinarith [sq_nonneg ‖z p‖,sq_nonneg ‖z p.swap‖]
  · push Not at hp
    rw [vanish,ite_eq_right hp.1,ite_eq_right hp.2,add_zero,mul_zero]
    · exact fun h => hp.1 (Prod.ext (congrArg (@Prod.snd D A) h.1) (congrArg (@Prod.snd D A) h.2))
    · exact fun h => hp.2 (Prod.ext (congrArg (@Prod.snd D A) h.2) (congrArg (@Prod.snd D A) h.1))

lemma square_sum {P : Type*} [Fintype P] (g : P → ℂ) :
    ‖∑ x, g x‖^2 = ∑ x, ∑ y, (conj (g x)*g y).re := by
  rw [show ‖∑ x, g x‖^2 = (conj (∑ x, g x)*(∑ y, g y)).re by
    simp [Complex.sq_norm, Complex.normSq_apply,Complex.mul_re]]
  simp only [map_sum,Finset.sum_mul_sum,Complex.re_sum]

/-- A finite second-moment estimate. Diagonal and reversed pairings
are counted separately, so real signs suffice for complex matrices. -/
theorem average (i j : D) (z : A × A → ℂ) :
    ∑ s : D × A → Bool, ‖∑ p, centered s (i,p.1) (j,p.2)*z p‖^2 ≤
    (Fintype.card (D × A → Bool) : ℝ) * (2 * ∑ p, ‖z p‖^2) := by
  simp only [square_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ p, ∑ q, (Fintype.card (D × A → Bool) : ℝ) *
      ((if p = q then ‖z p‖^2 else 0) +
       (if p.swap = q then (‖z p‖^2+‖z p.swap‖^2)/2 else 0)) := by
      apply Finset.sum_le_sum
      intro p _
      rw [Finset.sum_comm]
      exact sum_le_sum (fun q _ => cross i j p q z)
    _ = _ := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq,mem_univ,ite_true,
        ← Finset.sum_div]
      have hh : (∑ p : A × A, ‖z p.swap‖^2) = ∑ p, ‖z p‖^2 :=
        (Equiv.prodComm A A).sum_comp (fun p => ‖z p‖^2)
      rw [hh]
      ring

end Variance.Signs
end
