module

public import UnitaryCapacity.ParallelMap
public import UnitaryCapacity.Primal
public import UnitaryCapacity.Sequences

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! An operational test using arbitrary Choi-positive linear encoder
and decoder maps and the Bell overlap along one sequence of codes. -/
namespace UnitaryCapacity.SignalRates
open ParallelMap Channel Stationary Choi Additivity Operational Coding
open Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]

def rates (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) : Set ℝ :=
  {R | 0 ≤ R ∧ ∃ (k : ℕ → ℕ)
    (C : ∀ n,Matrix (Fin (k n)) (Fin (k n)) ℂ →ₗ[ℂ] Matrix (Fin n → A) (Fin n → A) ℂ)
    (D : ∀ n,Matrix (Fin n → A) (Fin n → A) ℂ →ₗ[ℂ] Matrix (Fin (k n)) (Fin (k n)) ℂ),
    (∀ n,0 < k n) ∧
    (∀ n,(choi (C n)).PosSemidef) ∧ (∀ n X,(C n X).trace=X.trace) ∧
    (∀ n,(choi (D n)).PosSemidef) ∧ (∀ n X,(D n X).trace=X.trace) ∧
    (∀ r : ℝ, r < R → ∀ᶠ n : ℕ in atTop,r ≤ Real.log (k n)/(n:ℝ)) ∧
    Tendsto (fun n => (bell (Fin (k n)) * amplify
      ((D n).comp ((repeated Φ n).comp (C n))) (Fin (k n)) (bell (Fin (k n)))).trace.re)
      atTop (𝓝 1)}

theorem test [Nonempty A] {K : E → Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1)
    (R : ℝ) : R ∈ rates (recvL K) ↔ achievable K R := by
  constructor
  · rintro ⟨hR,k,C,D,hk,hc,hct,hd,hdt,hr,hf⟩
    refine ⟨hR,fun ε hε => ?_⟩
    filter_upwards [eventually_gt_atTop 0,hr _ (sub_lt_self R hε),
      hf.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) hε))] with n hn hle hge
    refine ⟨k n,hk n,?_,(Primal.feasible_iff (hk n) _).mpr
      ⟨C n,D n,hc n,hct n,hd n,hdt n,?_⟩⟩
    · rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hle
    rw [← copies]
    exact hge.le
  · intro h
    obtain ⟨hR,k,f,g,C,D,hk,hC,hD,hr,hf⟩ := (Sequences.codes ht R).mp h
    refine ⟨hR,k,fun n => recvL (C n),fun n => recvL (D n),hk,?_,
      fun n => recv_trace (hC n),?_,fun n => recv_trace (hD n),hr,?_⟩
    · intro n
      apply cp_iff.mp
      intro M _ _ X hx
      rw [amplified]
      exact recv_pos _ hx
    · intro n
      apply cp_iff.mp
      intro M _ _ X hx
      rw [amplified]
      exact recv_pos _ hx
    apply hf.congr'
    filter_upwards with n
    let : NeZero (k n) := ⟨(hk n).ne'⟩
    rw [copies,Primal.map_overlap]

theorem value [Nonempty A] {K : E → Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1) :
    sSup (rates (recvL K)) = capacity K := by
  unfold capacity
  exact congrArg sSup (Set.ext fun R => test ht R)

theorem interval [Nonempty A] {K : E → Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1)
    {u : ℝ} (h : ∀ R,achievable K R ↔ 0 ≤ R ∧ R ≤ u) :
    rates (recvL K)=Set.Icc 0 u ∧ IsGreatest (rates (recvL K)) u := by
  have he : rates (recvL K)=Set.Icc 0 u := Set.ext fun R => (test ht R).trans (h R)
  have hu := ((h 0).mp (zero_achievable ht)).2
  exact ⟨he,by rw [he]; exact ⟨⟨hu,le_rfl⟩,fun _ hh => hh.2⟩⟩

end UnitaryCapacity.SignalRates
