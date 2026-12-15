module

public import UnitaryCapacity.UniformTail

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A finite two-index law controls the exponential remainder
of log(q/p), including arbitrarily small positive weights. -/
namespace UnitaryCapacity.ScalarMoment
open UniformTail

theorem estimate {B E : Type*} [Fintype B] [Fintype E]
    {p : B → ℝ} {q : E → ℝ} {w : E → B → ℝ}
    (hp : ∀ b,0 < p b) (hq : ∀ e,0 < q e)
    (hp' : ∀ b,p b ≤ 1) (hq' : ∀ e,q e ≤ 1)
    (hw : ∀ e b,0 ≤ w e b) (h₁ : ∀ b,∑ e,w e b=p b) (h₂ : ∀ e,∑ b,w e b=q e)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    ∑ e,∑ b,w e b*loss (s*(Real.log (q e)-Real.log (p b))) ≤
      16*((Fintype.card B:ℝ)+Fintype.card E)*s^2 := by
  have hb (b) : (∑ e,w e b*(16*s^2/p b))=16*s^2 := by
    rw [← Finset.sum_mul,h₁,mul_div_cancel₀ _ (hp _).ne']
  have he (e) : (∑ b,w e b*(16*s^2/q e))=16*s^2 := by
    rw [← Finset.sum_mul,h₂,mul_div_cancel₀ _ (hq _).ne']
  refine (Finset.sum_le_sum (s := univ) fun e _ =>
    Finset.sum_le_sum (s := univ) fun b _ =>
    mul_le_mul_of_nonneg_left (pair (hp b) (hq e) (hp' b) (hq' e) hs hs') (hw e b)).trans_eq ?_
  simp only [mul_add,Finset.sum_add_distrib,he]
  rw [Finset.sum_comm]
  simp only [hb,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem physical {d s : ℝ} (hd : 0 < d)
    {r n t : ℝ} (hr : r ≤ d) (hn : n ≤ d^2)
    (h : (2*d)⁻¹*t ≤ 16*(r+n)*s^2) :
    t ≤ cost d*s^2 := by
  have hh : t ≤ 16*(r+n)*s^2*(2*d) := (div_le_iff₀ (by positivity : 0 < 2*d)).mp
    (by rw [div_eq_inv_mul]; exact h)
  have hm := mul_le_mul_of_nonneg_right (add_le_add hr hn)
    (by positivity : 0 ≤ 32*d*s^2)
  unfold cost
  linarith

end UnitaryCapacity.ScalarMoment
