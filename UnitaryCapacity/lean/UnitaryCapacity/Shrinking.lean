module

public import UnitaryCapacity.UniformBound
public import UnitaryCapacity.UniformCode

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A dimension-dependent Gaussian upper bound on the two errors.
Only the scalar bounds enter here. -/
namespace UnitaryCapacity.Shrinking
open UniformTail Filter Topology

theorem bins {L ε n : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) (hn : 0 ≤ n)
    (ht : 1 ≤ n*ε^2) :
    (CappedBins.count L ε:ℝ)*Real.exp (-(n*ε)) ≤
      (1+2*L)*Real.exp (-(n*ε/2)) := by
  have hC : (CappedBins.count L ε:ℝ) ≤ 1+L*(n*ε) := by
    unfold CappedBins.count
    rw [Nat.cast_add,Nat.cast_one,add_comm]
    refine add_le_add_right ((Nat.floor_le (div_nonneg hL hε.le)).trans ?_) _
    rw [div_le_iff₀ hε]
    nlinarith [mul_le_mul_of_nonneg_left ht hL]
  have ht' : n*ε ≤ 2*Real.exp (n*ε/2) := by linarith [Real.add_one_le_exp (n*ε/2)]
  have hk : (CappedBins.count L ε:ℝ) ≤ (1+2*L)*Real.exp (n*ε/2) := by
    have hv := Real.one_le_exp (by positivity : 0 ≤ n*ε/2)
    linarith [mul_le_mul_of_nonneg_left ht' hL]
  refine (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  ring_nf

theorem comparison {d ε n : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hn : 0 ≤ n) (ht : 1 ≤ n*ε^2) :
    let u := Real.exp (-(n*ε^2*(4*cost d)⁻¹))
    UniformBound.estimate d ε n ≤ 4*(1+Real.log (2*d))*u ∧
    1-2*(4+Real.sqrt 2)*u ≤ UniformCode.estimate d ε n := by
  intro u
  have hc : 1 ≤ cost d := by
    unfold cost
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 1 ≤ d+d^2)
      (by linarith : 0 ≤ d)]
  have hc' : 0 < cost d := by linarith
  have he : step d ε=ε/(2*cost d) := by
    exact min_eq_right ((div_le_iff₀ (by positivity : 0 < 2*cost d)).mpr (by linarith))
  have hu : Real.exp (-(n*(step d ε*ε/2)))=u := by
    unfold u
    rw [he]
    congr 1
    ring
  have hmid : Real.exp (-(n*ε/2)) ≤ u := by
    rw [← hu,Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_right (step_half d ε) hε.le
    linarith [mul_le_mul_of_nonneg_left hh hn,mul_nonneg hn hε.le]
  have hl := Real.log_nonneg (by linarith : 1 ≤ 2*d)
  constructor
  · unfold UniformBound.estimate
    rw [hu]
    linarith [bins hl hε hn ht,mul_le_mul_of_nonneg_left hmid
      (show 0 ≤ 1+2*Real.log (2*d) by positivity)]
  unfold UniformCode.estimate
  rw [hu]
  have ha : Real.exp (-(n*ε)) ≤ u := le_trans
    (Real.exp_le_exp.mpr (by linarith [mul_nonneg hn hε.le])) hmid
  let t := 1-4*u-Real.sqrt 2*Real.exp (-(n*ε))
  change _ ≤ (max 0 t)^2
  have hm : 1-2*(4+Real.sqrt 2)*u ≤ 2*t-1 := by
    unfold t
    linarith [mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg 2)]
  exact hm.trans (by nlinarith [sq_nonneg (max 0 t-1),le_max_right (0:ℝ) t])

theorem window {d : ℝ} (hd : 1 ≤ d) {ε : ℕ → ℝ}
    (hε : ∀ n,0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (hr : Tendsto (fun n : ℕ => (n:ℝ)*(ε n)^2) atTop atTop)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, UniformBound.estimate d (ε n) n ≤ η ∧
      1-η ≤ UniformCode.estimate d (ε n) n := by
  have hd' : 0 < d := by linarith
  have hc : 0 < (4*cost d)⁻¹ := by unfold cost; positivity
  have ht : Tendsto (fun n : ℕ => Real.exp (-((n:ℝ)*(ε n)^2*(4*cost d)⁻¹))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hr.atTop_mul_const hc))
  have h₁ := ht.const_mul (4*(1+Real.log (2*d)))
  have h₂ := ht.const_mul (2*(4+Real.sqrt 2))
  rw [mul_zero] at h₁ h₂
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),hr.eventually (eventually_ge_atTop 1),
    h₁.eventually (gt_mem_nhds hη),h₂.eventually (gt_mem_nhds hη)] with n hn h hn₁ hn₂
  have ha := comparison hd (hε n) hn.le (Nat.cast_nonneg n) h
  exact ⟨ha.1.trans hn₁.le,(sub_le_sub_left hn₂.le 1).trans ha.2⟩

end UnitaryCapacity.Shrinking
