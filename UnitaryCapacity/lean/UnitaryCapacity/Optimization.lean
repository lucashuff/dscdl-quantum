module

public import UnitaryCapacity.Stationary
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Compact state spaces and continuity, including singular states.
The scalar function x ↦ x log x, with value zero at zero, enters
the continuous functional calculus on a common compact interval. -/
namespace UnitaryCapacity.Optimization
open Operators Channel Spectral Quadratic Stationary
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]

def states (A : Type*) [Fintype A] :=
  {X : Matrix A A ℂ | X.PosSemidef ∧ X.trace=1}

variable [DecidableEq A] [DecidableEq B] [DecidableEq E]

def uniform (A : Type*) [Fintype A] [DecidableEq A] : Matrix A A ℂ :=
  (((Fintype.card A:ℝ)⁻¹:ℝ):ℂ) • 1

theorem uniform_mem [Nonempty A] : uniform A ∈ states A := by
  have h : 0 < (Fintype.card A:ℝ) := by positivity
  constructor
  · exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr h.le,rfl⟩)
  · simp [uniform,Fintype.card_ne_zero]

theorem compact_states (A : Type*) [Fintype A] [DecidableEq A] :
    IsCompact (states A) := by
  have ht : IsClosed {M : Matrix A A ℂ | M.trace=1} :=
    isClosed_eq continuous_id.matrix_trace continuous_const
  have h : IsClosed (states A) := Matrix.posSemidef_is_closed.inter ht
  refine (isCompact_closedBall (0 : Matrix A A ℂ) 1).of_isClosed_subset h ?_
  intro X hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_le_trace hx.1).trans_eq (by rw [hx.2,Complex.one_re])

theorem entropy_cfc {X : Matrix A A ℂ} (hx : X.IsHermitian) :
    entropy X = - (cfc (fun t : ℝ => t*Real.log t) X).trace.re := by
  have h : (spectrum ℝ X).Finite := by
    rw [hx.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  rw [cfc_mul (fun t : ℝ => t) Real.log X continuousOn_id (h.continuousOn _),
    cfc_id' ℝ X hx.isSelfAdjoint]
  rfl

theorem entropy_continuous (A : Type*) [Fintype A] [DecidableEq A] :
    ContinuousOn (entropy (A := A)) (states A) := by
  have hc := continuousOn_cfc (Matrix A A ℂ) (isCompact_Icc (a := (0:ℝ)) (b := 1))
    (fun t => t * Real.log t) Real.continuous_mul_log.continuousOn
  have hm : ContinuousOn (cfc (fun t : ℝ => t * Real.log t)) (states A) := by
    refine hc.mono ?_
    intro X hx
    refine ⟨hx.1.1.isSelfAdjoint,?_⟩
    rw [hx.1.1.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i,rfl⟩
    exact ⟨hx.1.eigenvalues_nonneg _,eigen_small hx.1 hx.2 _⟩
  have ht : Continuous (fun X : Matrix A A ℂ => - X.trace.re) :=
    (Complex.continuous_re.comp continuous_id.matrix_trace).neg
  exact (ht.comp_continuousOn hm).congr fun X hx => entropy_cfc hx.1.1

theorem coherent_continuous {K : E → Matrix B A ℂ}
    (htp : ∑ k, (K k)ᴴ*K k = 1) : ContinuousOn (coherent K) (states A) := by
  have h₁ : Continuous (recv K) := (recvL K).continuous_of_finiteDimensional
  have h₂ : Continuous (env K) := (envL K).continuous_of_finiteDimensional
  exact ((entropy_continuous B).comp h₁.continuousOn (fun X hx =>
    ⟨recv_pos K hx.1,(recv_trace htp X).trans hx.2⟩)).sub
    ((entropy_continuous E).comp h₂.continuousOn (fun X hx =>
    ⟨env_pos K hx.1,(env_trace htp X).trans hx.2⟩))

theorem exists_maximum [Nonempty A] {K : E → Matrix B A ℂ}
    (htp : ∑ k, (K k)ᴴ*K k = 1) :
    ∃ θ : Matrix A A ℂ, θ.PosSemidef ∧ θ.trace=1 ∧
      ∀ M : Matrix A A ℂ, M.PosSemidef → M.trace=1 → coherent K M ≤ coherent K θ := by
  obtain ⟨θ,hθ,hm⟩ := (compact_states A).exists_isMaxOn ⟨uniform A,uniform_mem⟩
    (coherent_continuous htp)
  exact ⟨θ,hθ.1,hθ.2,fun M h ht => hm (show M ∈ states A from ⟨h,ht⟩)⟩

end UnitaryCapacity.Optimization

