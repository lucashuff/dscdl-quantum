module

public import UnitaryCapacity.Primal
public import UnitaryCapacity.Diamond

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! An unamplified estimate and continuity for a family given
in the diamond norm. No fixed Kraus rank is used. -/
namespace UnitaryCapacity.MetricControl
open Operators Channel Distance Spectral Stationary Quadratic Exchange
open Choi TraceNorm Diamond Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E F : Type} [Fintype A] [DecidableEq A] [Fintype E] [Fintype F]

theorem op_le (M : Matrix A A ℂ) : ‖M‖ ≤ traceNorm M := by
  obtain ⟨hp,he⟩ := Polar.root_props (posSemidef_conjTranspose_mul_self M)
  refine le_trans ?_ (norm_le_trace hp)
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (cfc Real.sqrt (Mᴴ*M))
  rw [hp.1.eq,he,Matrix.l2_opNorm_conjTranspose_mul_self] at hn
  exact le_of_sq_le_sq (by simpa only [sq] using hn.le) (norm_nonneg _)

theorem control {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ}
    (hK : ∑ e,(K e)ᴴ*K e=1) (hL : ∑ e,(L e)ᴴ*L e=1) (M : Matrix A A ℂ) :
    ‖recv K M-recv L M‖ ≤ diamondNorm (recvL K-recvL L)*traceNorm M := by
  let a := (Equiv.prodPUnit A : A × Unit ≃ A)
  have hh := controls hK hL Unit (M.submatrix a a)
  have he : amplify (recvL K-recvL L) Unit (M.submatrix a a)=
      (recv K M-recv L M).submatrix a a := by
    rw [linear,amplified,amplified]
    ext i j
    rw [Matrix.sub_apply,amplified_entry,amplified_entry]
    rfl
  rw [he,Primal.norm_invariant,Primal.norm_invariant] at hh
  exact (op_le _).trans hh

variable {X : Type} [TopologicalSpace X] {G : X → Type} [∀ x,Fintype (G x)]

theorem continuous {K : ∀ x,G x → Matrix A A ℂ} (ht : ∀ x,∑ e,(K x e)ᴴ*K x e=1)
    (hc : ∀ x,Tendsto (fun y => diamondNorm (recvL (K y)-recvL (K x))) (𝓝 x) (𝓝 0))
    (M : Matrix A A ℂ) : Continuous fun x => recv (K x) M := by
  rw [continuous_iff_continuousAt]
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := (hc x).mul_const (traceNorm M)
  rw [zero_mul] at h
  refine (h.eventually (gt_mem_nhds hε)).mono ?_
  intro y hy
  rw [dist_eq_norm_sub]
  exact lt_of_le_of_lt (control (ht y) (ht x) M) hy

end UnitaryCapacity.MetricControl

