module

public import UnitaryCapacity.Coding

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A Bell measurement separates a channel from a unitary
center using only the Kraus overlaps with the center. -/
namespace UnitaryCapacity.BellTest
open Channel Distance Coding Exchange Spectral
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]

theorem lower [Nonempty A] {K : E → Matrix A A ℂ} {δ : ℝ}
    (htp : ∑ e, (K e)ᴴ*K e=1) (hd : near K δ)
    {P : Matrix A A ℂ} (hp : P.PosSemidef) (ht : P.trace=1) (hs : P*P=P) :
    1-δ ≤ (P*recv K P).trace.re := by
  let W := (2:ℂ) • P - 1
  have hw : W.IsHermitian := (hp.1.smul (by simp [IsSelfAdjoint])).sub Matrix.isHermitian_one
  have hh : W*W=1 := by
    unfold W
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,hs]
    simp only [two_smul]
    abel
  have hn : ‖W‖=1 :=
    CStarRing.norm_of_mem_unitary (show W ∈ unitary (Matrix A A ℂ) from
      ⟨by change Wᴴ*W=1; rw [hw.eq,hh],by change W*Wᴴ=1; rw [hw.eq,hh]⟩)
  have h := (expectation_abs hp ht ((dual_self K hw).sub hw)).trans (hd W)
  rw [hn,mul_one,Matrix.trace_mul_comm,Matrix.sub_mul,trace_sub,← trace_dual] at h
  have hh' := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h)
  simp only [W,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,hs,trace_sub,trace_smul,
    recv_trace htp,ht,smul_eq_mul,Complex.sub_re,Complex.mul_re] at hh'
  norm_num at hh'
  linarith

theorem necessary [Nonempty A] {K : E → Matrix A A ℂ} {δ : ℝ} {U : Matrix A A ℂ}
    (htp : ∑ e,(K e)ᴴ*K e=1) (hu : Uᴴ*U=1) (hv : U*Uᴴ=1)
    (hd : diamondAtMost K U δ) :
    1-δ ≤ ∑ e,Complex.normSq (Uᴴ*K e).trace/(Fintype.card A:ℝ)^2 := by
  obtain ⟨hp,ht,hs⟩ := bell_state (M := A)
  have h := lower (amp_tp (rotate_tp hv htp) A) (amplification hu hv hd A) hp ht hs
  simpa only [recv,amp,Matrix.mul_sum,trace_sum,Complex.re_sum,overlap,rotate] using h

end UnitaryCapacity.BellTest

