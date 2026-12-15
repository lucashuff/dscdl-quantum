module

public import UnitaryCapacity.ReferenceBounds
public import UnitaryCapacity.CenteredMoment

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Reduction of the quantitative converse hypotheses to a site,
two lower bounds and a dimension bound. -/
namespace UnitaryCapacity.SiteMoments
open Operators Channel Spectral Stationary Site UniformTail
open scoped ComplexOrder Matrix.Norms.L2Operator
attribute [local instance] Witness.finF Witness.decF

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]
    {K : E → Matrix A A ℂ} {H : ℝ}

def p (W : Witness K H) := W.receiver.1.eigenvalues
def q (W : Witness K H) (i : W.F) := W.r i^4
def basis (W : Witness K H) := W.receiver.1.eigenvectorUnitary.val

theorem left (W : Witness K H) : (basis W)ᴴ*basis W=1 :=
  left_unitary W.receiver.1.eigenvectorUnitary

theorem right (W : Witness K H) : basis W*(basis W)ᴴ=1 :=
  right_unitary W.receiver.1.eigenvectorUnitary

theorem recv_eq (W : Witness K H) : recv W.L W.θ=basis W*diagR (p W)*(basis W)ᴴ :=
  diagonalize W.receiver.1

theorem env_eq (W : Witness K H) : env W.L W.θ=diagR (q W) :=
  W.diagonal.trans (Risk.spec_diag W.r)

theorem p_pos (W : Witness K H) : ∀ i,0 < p W i := W.receiver.eigenvalues_pos

theorem q_pos (W : Witness K H) (i) : 0 < q W i := pow_pos (W.weights i) _

theorem p_sum (W : Witness K H) : ∑ i,p W i=1 := by
  rw [p,← spectrum_sum,recv_trace W.tp,W.normalized,Complex.one_re]

theorem q_sum (W : Witness K H) : ∑ i,q W i=1 :=
  Risk.env_mass W.tp W.normalized (env_eq W)

theorem p_le (W : Witness K H) (i) : p W i ≤ 1 :=
  (Finset.single_le_sum (f := p W) (fun j _ => (p_pos W j).le) (mem_univ i)).trans_eq (p_sum W)

theorem q_le (W : Witness K H) (i) : q W i ≤ 1 :=
  (Finset.single_le_sum (f := q W) (fun j _ => (q_pos W j).le) (mem_univ i)).trans_eq (q_sum W)

theorem recv_entropy (W : Witness K H) :
    entropy (recv W.L W.θ)= -∑ b,p W b*Real.log (p W b) :=
  entropy_formula (left W) (right W) (recv_eq W)

theorem env_entropy (W : Witness K H) :
    entropy (env W.L W.θ)= -∑ e,q W e*Real.log (q W e) := by
  rw [env_eq,entropy_diagonal]

theorem rank (W : Witness K H) {d : ℝ} (hA : (Fintype.card A:ℝ) ≤ d) :
    (Fintype.card W.F:ℝ) ≤ d^2 := by
  calc
    _ ≤ ((Fintype.card A:ℝ))^2 := by exact_mod_cast ReferenceBounds.rank W
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hA _

theorem surprisal (W : Witness K H) {d : ℝ} (hd : 0 < d)
    (h : (((2*d)⁻¹:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ recv W.L W.θ)
    (i) : -Real.log (p W i) ≤ Real.log (2*d) := by
  have he := ReferenceBounds.spectrum (left W) (recv_eq W) h i
  have hl := Real.log_le_log (by positivity : 0 < (2*d)⁻¹) he
  rw [Real.log_inv] at hl
  linarith

theorem tilt (W : Witness K H) {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hA : (Fintype.card A:ℝ) ≤ d)
    (hf : (((2*d)⁻¹:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ W.θ) :
    Effects.effect W.L (basis W) (fun e b => Real.exp
      (step d ε*(Real.log (q W e)-Real.log (p W b)-H-ε/2))) ≤ 1 := by
  have hc (X) : tangent W.L W.θ X=X.trace*(H:ℂ) := by rw [W.stationarity,W.at_ref]
  exact CenteredMoment.bounded hd hε hA (rank W hA) W.tp hf W.faithful.posSemidef
    (left W) (right W) (p_pos W) (q_pos W) (p_le W) (q_le W)
    (recv_eq W) (env_eq W) hc

end UnitaryCapacity.SiteMoments
