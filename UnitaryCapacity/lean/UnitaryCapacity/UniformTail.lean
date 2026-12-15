module

public import UnitaryCapacity.Tilt

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Uniform constants in nats for a list with each local dimension at most d.
The scalar remainder has no lower cutoff on the individual probabilities. -/
namespace UnitaryCapacity.UniformTail

def cost (d : ℝ) := 32*d*(d+d^2)

def step (d ε : ℝ) := min (1/2) (ε/(2*cost d))

def loss (x : ℝ) := Real.exp x-1-x

theorem step_pos {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) : 0 < step d ε := by
  unfold step cost
  positivity

theorem step_half (d ε : ℝ) : step d ε ≤ 1/2 := min_le_left _ _

theorem spend {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    cost d * step d ε ^ 2 ≤ step d ε * ε/2 := by
  have h : 0 < 2*cost d := by unfold cost; positivity
  have h₁ := (le_div_iff₀ h).mp (show step d ε ≤ ε/(2*cost d) from min_le_right _ _)
  linarith [mul_le_mul_of_nonneg_left h₁ (step_pos hd hε).le]

theorem nonnegative (x : ℝ) : 0 ≤ loss x := by
  unfold loss
  linarith [Real.add_one_le_exp x]

theorem upper (x : ℝ) : loss x ≤ x^2*max 1 (Real.exp x) := by
  have h : 1-x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
  have h₁ : loss x ≤ x*(Real.exp x-1) := by unfold loss; linarith
  apply h₁.trans
  rcases le_total x 0 with h₂|h₂
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg x))
    linarith [mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) h₂]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg x))
    linarith [mul_le_mul_of_nonneg_left hh h₂]

theorem weight {v t s : ℝ} (hv : 0 < v) (hl : |t| ≤ -Real.log v)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    v*loss (s*t) ≤ 16*s^2 := by
  let z := -Real.log v
  have hz : 0 ≤ z := (abs_nonneg _).trans hl
  have hx : s*t ≤ z/2 := calc
    _ ≤ s*z := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hl) hs
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hs' hz]
  have h₁ : (s*t)^2 ≤ (s*z)^2 := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hl.trans (le_abs_self z))) (sq_nonneg _)
  have h₂ : max 1 (Real.exp (s*t)) ≤ Real.exp (z/2) :=
    max_le (Real.one_le_exp_iff.mpr (by positivity)) (Real.exp_le_exp.mpr hx)
  have h₃ : z^2*Real.exp (z/2) ≤ 16*Real.exp z := by
    have hx' : z/4 ≤ Real.exp (z/4) := by linarith [Real.add_one_le_exp (z/4)]
    have he := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hx' 2) (Real.exp_pos (z/2)).le
    rw [sq (Real.exp _),← Real.exp_add,← Real.exp_add,show z/4+z/4+z/2=z by ring] at he
    linarith
  have h := (upper _).trans (mul_le_mul h₁ h₂ (le_max_of_le_left zero_le_one) (sq_nonneg _))
  have h' : loss (s*t) ≤ 16*s^2*Real.exp z := by
    linarith [mul_le_mul_of_nonneg_left h₃ (sq_nonneg s)]
  have he : v*Real.exp z=1 := by rw [show z= -Real.log v from rfl,Real.exp_neg,
    Real.exp_log hv,mul_inv_cancel₀ hv.ne']
  refine (mul_le_mul_of_nonneg_left h' hv.le).trans_eq ?_
  rw [mul_left_comm,he,mul_one]

theorem pair {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : p ≤ 1) (hq' : q ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    loss (s*(Real.log q-Real.log p)) ≤ 16*s^2/p+16*s^2/q := by
  rcases le_total p q with h|h
  · refine le_add_of_le_of_nonneg ((le_div_iff₀' hp).mpr (weight hp ?_ hs hs')) (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp h))]
    linarith [Real.log_nonpos hq.le hq']
  · refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀' hq).mpr (weight hq ?_ hs hs'))
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hq h))]
    linarith [Real.log_nonpos hp.le hp']

section Products
variable {S : Type} [Fintype S] [DecidableEq S] {A : S → Type}
    [∀ i,Fintype (A i)]

theorem factored (f : ∀ i,A i → ℝ) (hf : ∀ i a,0 ≤ f i a)
    (hs : ∀ i,∑ a,f i a ≤ 1) :
    (∑ x : ∀ i,A i, ∏ i,f i (x i)) ≤ 1 := by
  rw [← Fintype.prod_sum f]
  exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun a _ => hf i a) (fun i _ => hs i)

end Products

theorem rare {I : Type*} [Fintype I] (p u : I → ℝ) (hp : ∀ i,0 ≤ p i)
    {b : ℝ} (bad : I → Prop) [DecidablePred bad]
    (hbad : ∀ i,bad i → b ≤ u i) (h : ∑ i,p i*Real.exp (u i) ≤ 1) :
    (∑ i,if bad i then p i else 0) ≤ Real.exp (-b) := by
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),Finset.sum_mul]
  apply le_trans _ h
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : bad i
  · rw [ite_eq_left hi]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hbad i hi)) (hp _)
  · rw [ite_eq_right hi,zero_mul]
    exact mul_nonneg (hp _) (Real.exp_pos _).le

end UnitaryCapacity.UniformTail
