module

public import UnitaryCapacity.UniformTail

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Scalar exponential moments and arbitrary products of finite laws.
A common step works with varying spectra and support sizes. -/
namespace UnitaryCapacity.UniformLaw
open UniformTail

theorem cost_le {d r : ℝ} (hd : 1 ≤ d) (hr : r ≤ d^2) : 16*r ≤ cost d := by
  have h₁ : 0 ≤ d := by linarith
  have h₂ := mul_le_mul_of_nonneg_right hd (sq_nonneg d)
  unfold cost
  linarith [sq_nonneg d]

theorem tilted {A : Type} [Fintype A] {p : A → ℝ} (hp : ∀ a,0 < p a)
    (hm : ∑ a,p a=1) {x : A → ℝ} {m : ℝ} (hx : ∀ a,|x a| ≤ -Real.log (p a))
    (hμ : ∑ a,p a*x a=m)
    {d ε : ℝ} (hd : 1 ≤ d) (hA : (Fintype.card A:ℝ) ≤ d^2) (hε : 0 < ε) :
    let s := step d ε
    ∑ a,p a*Real.exp (s*(x a-m-ε/2)) ≤ 1 := by
  intro s
  have hd' : 0 < d := by linarith
  have hs : 0 < s := step_pos hd' hε
  have hl : ∑ a,p a*loss (s*x a) ≤ s*ε/2 := by
    have h := Finset.sum_le_sum (s := univ) fun a _ =>
      weight (hp a) (hx a) hs.le (step_half d ε)
    rw [Finset.sum_const,card_univ,nsmul_eq_mul] at h
    have he : cost d*s^2 ≤ s*ε/2 := spend hd' hε
    linarith [mul_le_mul_of_nonneg_right (cost_le hd hA) (sq_nonneg s)]
  have hi : (∑ a,p a*Real.exp (s*x a)) ≤ Real.exp (s*(m+ε/2)) := by
    have he : (∑ a,p a*loss (s*x a))=(∑ a,p a*Real.exp (s*x a))-1-s*m := by
      have hsum := congrArg (fun t => s*t) hμ
      simp only [loss,mul_sub,mul_one,Finset.sum_sub_distrib,hm]
      rw [← hsum,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith [Real.add_one_le_exp (s*(m+ε/2))]
  have hh (a) : p a*Real.exp (s*(x a-m-ε/2))=
      p a*Real.exp (s*x a) / Real.exp (s*(m+ε/2)) := by
    rw [mul_div_assoc,← Real.exp_sub]
    congr 2
    ring
  simp_rw [hh]
  rwa [← Finset.sum_div,div_le_one (Real.exp_pos _)]

variable {S : Type} [Fintype S] [DecidableEq S] {A : S → Type} [∀ i,Fintype (A i)]

theorem total {p : ∀ i,A i → ℝ} (hm : ∀ i,∑ a,p i a=1) :
    (∑ y : ∀ i,A i,∏ i,p i (y i))=1 := by
  rw [← Fintype.prod_sum p]
  simp [hm]

theorem tail {p : ∀ i,A i → ℝ} (hp : ∀ i a,0 < p i a)
    (hm : ∀ i,∑ a,p i a=1) {x : ∀ i,A i → ℝ} {m : S → ℝ}
    (hx : ∀ i a,|x i a| ≤ -Real.log (p i a)) (hμ : ∀ i,∑ a,p i a*x i a=m i)
    {d ε : ℝ} (hd : 1 ≤ d) (hA : ∀ i,(Fintype.card (A i):ℝ) ≤ d^2) (hε : 0 < ε)
    (bad : (∀ i,A i) → Prop) [DecidablePred bad]
    (hbad : ∀ y,bad y → (∑ i,m i)+(Fintype.card S:ℝ)*ε ≤ ∑ i,x i (y i)) :
    (∑ y : ∀ i,A i,if bad y then ∏ i,p i (y i) else 0) ≤
      Real.exp (-((Fintype.card S:ℝ)*(step d ε*ε/2))) := by
  let s := step d ε
  have hs : 0 < s := step_pos (by linarith) hε
  let u (y : ∀ i,A i) := ∑ i,s*(x i (y i)-m i-ε/2)
  refine rare (fun y => ∏ i,p i (y i)) u
    (fun y => Finset.prod_nonneg fun i _ => (hp i _).le) bad ?_ ?_
  · intro y hy
    unfold u
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,card_univ,nsmul_eq_mul]
    change (Fintype.card S:ℝ)*(s*ε/2) ≤ _
    linarith [mul_le_mul_of_nonneg_left (hbad y hy) hs.le]
  · simp only [u,Real.exp_sum,← Finset.prod_mul_distrib]
    exact factored (fun i a => p i a*Real.exp (s*(x i a-m i-ε/2)))
      (fun i a => mul_nonneg (hp i a).le (Real.exp_pos _).le)
      (fun i => tilted (hp i) (hm i) (hx i) (hμ i) hd (hA i) hε)

end UnitaryCapacity.UniformLaw
