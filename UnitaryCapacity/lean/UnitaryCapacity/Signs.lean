module

public import UnitaryCapacity.Binary
public import UnitaryCapacity.Operators

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Orthogonality of sign pairs. We sum over every array of signs.
Diagonal pairs are removed before taking the second moment. -/
namespace UnitaryCapacity.Signs
open Binary Operators
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

def flip (a : I) (x : I → Bool) : I → Bool := fun b => if b=a then !(x b) else x b

theorem cancel (a : I) (f : (I → Bool) → ℂ) (hf : ∀ x,f (flip a x)= -(f x)) :
    ∑ x,f x=0 := by
  have h : Function.Involutive (flip a) := by
    intro x
    funext b
    by_cases hb : b=a <;> simp [flip,hb]
  have he := Equiv.sum_comp (h.toPerm) f
  change (∑ x,f (flip a x))=∑ x,f x at he
  simp_rw [hf,Finset.sum_neg_distrib] at he
  exact (neg_eq_self.mp he)

def term (a b : I) (c : ℂ) (x : I → Bool) :=
  if a=b then 0 else (sign (x a):ℂ)*sign (x b)*c

theorem first (a b : I) (c : ℂ) : ∑ x,term a b c x=0 := by
  by_cases h : a=b
  · simp [term,h]
  apply cancel a
  intro x
  cases ha : x a <;> simp [term,flip,h,Ne.symm h,ha,sign]

omit [Fintype I] in
theorem energy (a b : I) (c : ℂ) (x : I → Bool) :
    Complex.normSq (term a b c x) ≤ Complex.normSq c := by
  by_cases h : a=b
  · simpa [term,h] using Complex.normSq_nonneg c
  cases ha : x a <;> cases hb : x b <;> simp [term,h,ha,hb,sign]

theorem disjoint_left {a b u v : I} (ha : a ≠ u) (hb : a ≠ v) (c d : ℂ) :
    (∑ x,term a b c x * star (term u v d x))=0 := by
  by_cases h : a=b
  · simp [term,h]
  apply cancel a
  intro x
  have he : term u v d (flip a x)=term u v d x := by
    simp [term,flip,Ne.symm ha,Ne.symm hb]
  rw [he]
  cases hx : x a <;> simp [term,flip,h,Ne.symm h,hx,sign]

theorem orthogonal {a b u v : I} (hc : ¬(a=u ∧ b=v)) (hd : ¬(a=v ∧ b=u))
    (c d : ℂ) : (∑ x,term a b c x * star (term u v d x))=0 := by
  by_cases h : a=b
  · simp [term,h]
  by_cases h' : u=v
  · simp [term,h']
  by_cases ha : a=u ∨ a=v
  · have hu : b ≠ u := by grind
    have hv : b ≠ v := by grind
    have he : term a b c=term b a c := by
      funext x
      simp only [term,ite_eq_right h,ite_eq_right (Ne.symm h),mul_comm (sign (x a):ℂ)]
    rw [he]
    exact disjoint_left hu hv c d
  · exact disjoint_left (fun h => ha (.inl h)) (fun h => ha (.inr h)) c d

theorem cross {a b u v : I} (c d : ℂ) :
    (∑ x,(term a b c x * star (term u v d x)).re) ≤
      Fintype.card (I → Bool)*((Complex.normSq c+Complex.normSq d)/2) := by
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro x _
  have h (r s : ℂ) : (r*star s).re ≤ (Complex.normSq r+Complex.normSq s)/2 := by
    simp only [Complex.normSq_apply,Complex.star_def,Complex.mul_re,
      Complex.conj_re,Complex.conj_im]
    nlinarith [sq_nonneg (r.re-s.re),sq_nonneg (r.im-s.im)]
  exact (h _ _).trans (div_le_div_of_nonneg_right
    (add_le_add (energy _ _ _ _) (energy _ _ _ _)) (by norm_num))

theorem four {A M : Type*} [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M]
    (D : A × A → ℂ) (i j : M) (s t : A × A) :
    (∑ x,(term (s.1,i) (s.2,j) (D s) x * star (term (t.1,i) (t.2,j) (D t) x)).re) ≤
      (if t=s then (Fintype.card (A × M → Bool):ℝ)*Complex.normSq (D s) else 0) +
      (if t=s.swap then (Fintype.card (A × M → Bool):ℝ)*
         ((Complex.normSq (D s)+Complex.normSq (D t))/2) else 0) := by
  have h := cross (a := (s.1,i)) (b := (s.2,j)) (u := (t.1,i)) (v := (t.2,j)) (D s) (D t)
  by_cases h1 : t=s
  · rw [ite_eq_left h1]
    refine h.trans (le_add_of_le_of_nonneg ?_ ?_)
    · rw [h1]
      exact le_of_eq (by ring)
    · split
      · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg
          (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num))
      · exact le_rfl
  rw [ite_eq_right h1,zero_add]
  by_cases h2 : t=s.swap
  · rwa [ite_eq_left h2]
  rw [ite_eq_right h2,← Complex.re_sum,orthogonal,Complex.zero_re]
  · rintro ⟨ha,hb⟩
    exact h1 (Prod.ext (congrArg (fun z : A × M => z.1) ha.symm) (congrArg (fun z : A × M => z.1) hb.symm))
  · rintro ⟨ha,hb⟩
    exact h2 (Prod.ext (congrArg (fun z : A × M => z.1) hb.symm) (congrArg (fun z : A × M => z.1) ha.symm))

theorem expand {J X : Type*} [Fintype J] [Fintype X] (F : X → J → ℂ) :
    (∑ x,Complex.normSq (∑ j,F x j))=∑ j,∑ k,∑ x,(F x j * star (F x k)).re := by
  have h (z : ℂ) : Complex.normSq z = (z*star z).re := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  conv_rhs => rw [Finset.sum_comm]
  simp only [h,star_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

theorem second {A M : Type*} [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M]
    (D : A × A → ℂ) (i j : M) :
    (∑ x,Complex.normSq (∑ s : A × A,term (s.1,i) (s.2,j) (D s) x)) ≤
      (Fintype.card (A × M → Bool):ℝ)*(2*∑ s,Complex.normSq (D s)) := by
  rw [expand]
  refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => four D i j s t).trans ?_
  have he : (∑ s : A × A,Complex.normSq (D s.swap))=∑ s,Complex.normSq (D s) :=
    (Equiv.prodComm A A).sum_comp (fun s => Complex.normSq (D s))
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib,he]
  exact le_of_eq (by ring)

end UnitaryCapacity.Signs

