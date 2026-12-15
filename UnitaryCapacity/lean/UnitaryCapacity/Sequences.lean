module

public import UnitaryCapacity.Operational

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A single sequence of message dimensions, encoder and decoder
channels realizes every achievable rate, including an attained endpoint.
The lower-limit condition is expressed by all strict lower rates. -/
namespace UnitaryCapacity.Sequences
open Channel Additivity Coding Operational Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [Nonempty A]

theorem diagonal {P : ℕ → ℕ → Prop} (hz : ∀ n,P n 0)
    (he : ∀ j,∀ᶠ n in atTop,P n j) :
    ∃ u : ℕ → ℕ,Tendsto u atTop atTop ∧ ∀ n,P n (u n) := by
  classical
  refine ⟨fun n => Nat.findGreatest (P n) n,tendsto_atTop.2 fun j => ?_,
    fun n => Nat.findGreatest_spec (Nat.zero_le n) (hz n)⟩
  filter_upwards [eventually_ge_atTop j,he j] with n hn hn'
  exact Nat.le_findGreatest hn hn'

set_option maxHeartbeats 1200000 in
theorem codes {K : E → Matrix A A ℂ} (htp : ∑ e,(K e)ᴴ*K e=1) (R : ℝ) :
    achievable K R ↔ 0 ≤ R ∧
    ∃ (k f g : ℕ → ℕ)
      (C : ∀ n,Fin (f n) → Matrix (Fin n → A) (Fin (k n)) ℂ)
      (D : ∀ n,Fin (g n) → Matrix (Fin (k n)) (Fin n → A) ℂ),
      (∀ n,0 < k n) ∧ (∀ n,∑ i,(C n i)ᴴ*C n i=1) ∧ (∀ n,∑ j,(D n j)ᴴ*D n j=1) ∧
      (∀ r : ℝ,r < R → ∀ᶠ n : ℕ in atTop,r ≤ Real.log (k n)/(n:ℝ)) ∧
      Tendsto (fun n => fidelity (power K n) (C n) (D n)) atTop (𝓝 1) := by
  classical
  have ht (n : ℕ) : ∑ i,(power K n i)ᴴ*power K n i=1 := prodK_tp (fun _ => htp)
  constructor
  · rintro ⟨hR,h⟩
    let ε (j : ℕ) : ℝ := (R+1)*(1/((j:ℝ)+1))
    have h0 (j) : 0 < ε j := by unfold ε; positivity
    have htend : Tendsto ε atTop (𝓝 0) := by
      simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R+1)
    let P (n j : ℕ) := ∃ k : ℕ,0 < k ∧ (n:ℝ)*(R-ε j) ≤ Real.log k ∧
      feasible (power K n) k (1-ε j)
    have hz (n) : P n 0 := by
      refine ⟨1,one_pos,?_,unit_feasible (ht n) (by linarith [h0 0])⟩
      simp [ε]
    obtain ⟨u,hu,h'⟩ := diagonal hz (fun j => h _ (h0 j))
    unfold P feasible at h'
    choose k hk hr hcode using h'
    choose f g C D hC hD hlo using hcode
    refine ⟨hR,k,f,g,C,D,hk,hC,hD,fun r hlt => ?_,?_⟩
    · filter_upwards [eventually_gt_atTop 0,(htend.comp hu).eventually
        (gt_mem_nhds (sub_pos.mpr hlt))] with n hn hsmall
      apply (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr
      rw [mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_left
        (by change ε (u n) < R-r at hsmall; linarith) (Nat.cast_nonneg _)) (hr n)
    · have hupp (n) : fidelity (power K n) (C n) (D n) ≤ 1 := by
        let : NeZero (k n) := ⟨(hk n).ne'⟩
        exact fidelity_le_one (ht n) (hC n) (hD n)
      have hl : Tendsto (fun n => 1-ε (u n)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (htend.comp hu).const_sub 1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlo hupp
  · rintro ⟨hR,k,f,g,C,D,hk,hC,hD,hr,hf⟩
    refine ⟨hR,fun ε hε => ?_⟩
    filter_upwards [eventually_gt_atTop 0,hr _ (sub_lt_self R hε),
      hf.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) hε))] with n hn hle hge
    refine ⟨k n,hk n,?_,f n,g n,C n,D n,hC n,hD n,hge.le⟩
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hle

end UnitaryCapacity.Sequences

