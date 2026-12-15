module

public import UnitaryCapacity.NoiseMixture
public import UnitaryCapacity.QuditLower
public import UnitaryCapacity.QuditEndpoint

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exact half-diamond distance for random replacement, also showing
why the two qubit noise parameters differ. -/
namespace UnitaryCapacity.QuditDistance
open Channel Exchange Distance Optimization QuditEndpoint
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]

theorem available [Nonempty A] {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    ∃ K : Option (A × A) → Matrix A A ℂ,(∑ e,(K e)ᴴ*K e=1) ∧
      ∀ X,recv K X=((1-t:ℝ):ℂ) • X+(t:ℂ) • (X.trace • uniform A) := by
  obtain ⟨R,hR,h⟩ := WhiteNoise.erase (A := A)
  refine ⟨Mixture.mix 1 R t,Mixture.preserves (by simp) hR hl hu,fun X => ?_⟩
  rw [Mixture.receiver _ _ hl hu,h,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

theorem bound {K : E → Matrix A A ℂ} {t : ℝ}
    (hd : 2 ≤ Fintype.card A) (hl : 0 ≤ t) (hu : t ≤ 1)
    (h : ∀ X,recv K X=((1-t:ℝ):ℂ) • X+(t:ℂ) • (X.trace • uniform A)) :
    diamondAtMost K 1 (t*(1-1/(Fintype.card A:ℝ)^2)) := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  let c := 1-1/(Fintype.card A:ℝ)^2
  obtain ⟨hc,hc'⟩ : 0 < c ∧ c ≤ 1 := slack (by exact_mod_cast hd)
  obtain ⟨N,hN,he⟩ := endpoint (A := A) (inv_pos.mpr hc) (inv_mul_cancel₀ hc.ne')
  refine NoiseMixture.distance hN (mul_nonneg hl hc.le)
    ((mul_le_of_le_one_right hl hc').trans hu) ?_
  intro X
  have hv : (t*c)*c⁻¹=t := mul_inv_cancel_right₀ hc.ne' t
  have hw : 1-t*c+t*c*(1-c⁻¹)=1-t := by linarith
  rw [he,smul_add,smul_smul,smul_smul,← add_assoc,← add_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,hv,hw,h]

theorem exact_test {K : E → Matrix A A ℂ} {t δ : ℝ}
    (hd : 2 ≤ Fintype.card A) (hl : 0 ≤ t) (hu : t ≤ 1)
    (ht : ∑ e,(K e)ᴴ*K e=1)
    (h : ∀ X,recv K X=((1-t:ℝ):ℂ) • X+(t:ℂ) • (X.trace • uniform A)) :
    diamondAtMost K 1 δ ↔ t*(1-1/(Fintype.card A:ℝ)^2) ≤ δ := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  exact ⟨QuditLower.lower hl hu ht h,NoiseMixture.mono (bound hd hl hu h)⟩

end UnitaryCapacity.QuditDistance

