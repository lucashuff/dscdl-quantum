module

public import UnitaryCapacity.WhiteNoise
public import UnitaryCapacity.ChoiState
public import UnitaryCapacity.ProjectionEntropy
public import UnitaryCapacity.Covariant

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Closed-form evaluation of coherent information at the uniform
input of a random replacement channel, for all system sizes. -/
namespace UnitaryCapacity.QuditValue
open Channel Spectral Exchange Choi Optimization Stationary Transport
open ChoiState ProjectionEntropy
open scoped ComplexOrder

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem split {K : E → Matrix A A ℂ} {t : ℝ}
    (h : ∀ X,recv K X=((1-t:ℝ):ℂ) • X+(t:ℂ) • (X.trace • uniform A)) :
    let d := (Fintype.card A:ℝ)
    let P := (Fintype.card A:ℂ)⁻¹ • (column (1 : Matrix A A ℂ)*(column 1)ᴴ)
    (Fintype.card A:ℂ)⁻¹ • choi (recvL K)=
      ((1-t+t/d^2:ℝ):ℂ) • P + ((t/d^2:ℝ):ℂ) • (1-P) := by
  intro d P
  have hb : (Fintype.card A:ℂ)⁻¹*((t/d:ℝ):ℂ)=((t/d^2:ℝ):ℂ) := by
    unfold d
    push_cast
    ring
  rw [WhiteNoise.gram (Φ := recvL K) h,smul_add,smul_comm _ ((1-t:ℝ):ℂ),
    smul_smul _ _ (1 : Matrix (A × A) (A × A) ℂ),hb,Complex.ofReal_add,
    add_smul,smul_sub,add_assoc,add_comm (((t/d^2:ℝ):ℂ) • P),sub_add_cancel]

theorem at_uniform [Nonempty A] {K : E → Matrix A A ℂ} {t : ℝ}
    (h : ∀ X,recv K X=((1-t:ℝ):ℂ) • X+(t:ℂ) • (X.trace • uniform A)) :
    let d := (Fintype.card A:ℝ)
    let b := t/d^2
    let a := 1-t+b
    coherent K (uniform A)=Real.log d+a*Real.log a+(d^2-1)*(b*Real.log b) := by
  intro d b a
  have hv : recv K (uniform A)=uniform A := by
    rw [h,(uniform_mem (A := A)).2,one_smul,← add_smul,← Complex.ofReal_add,
      sub_add_cancel,Complex.ofReal_one,one_smul]
  have hp : (choi (recvL K)).PosSemidef := by
    rw [← Choi.test,amplified]
    exact recv_pos _ (Matrix.posSemidef_self_mul_conjTranspose _)
  have hP := (hp.smul (show (0:ℂ) ≤ (Fintype.card A:ℂ)⁻¹ from inv_nonneg.mpr (Nat.cast_nonneg _))).1
  obtain ⟨_,ht,he⟩ := rank_one (A := A)
  have hs := entropy_two hP he ht (split h)
  rw [Fintype.card_prod,Nat.cast_mul,← sq] at hs
  rw [coherent,hv,uniform_entropy,exchange_value,hs,sub_neg_eq_add,← add_assoc]

theorem evaluated [Nonempty A] {K : E → Matrix A A ℂ} {t : ℝ}
    (h : ∀ X,recv K X=((1-t:ℝ):ℂ) • X+(t:ℂ) • (X.trace • uniform A))
    (hm : ∃! θ : Matrix A A ℂ,θ.PosSemidef ∧ θ.trace=1 ∧ coherent K θ=Q₁ K) :
    let d := (Fintype.card A:ℝ)
    let b := t/d^2
    let a := 1-t+b
    Q₁ K=Real.log d+a*Real.log a+(d^2-1)*(b*Real.log b) := by
  refine Eq.trans (Covariant.optimizer ?_ hm).symm (at_uniform h)
  exact fun U hu hv => ⟨U,hu,hv,WhiteNoise.covaries h hu hv⟩

end UnitaryCapacity.QuditValue

