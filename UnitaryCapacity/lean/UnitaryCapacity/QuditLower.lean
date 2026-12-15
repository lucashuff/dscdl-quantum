module

public import UnitaryCapacity.WhiteNoise
public import UnitaryCapacity.ChoiState

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Testing the replacement channel on the normalized Bell
projection gives the exact dimension factor from below. -/
namespace UnitaryCapacity.QuditLower
open Operators Channel Spectral Exchange Distance Choi Optimization Stationary ChoiState
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype E]

theorem lower {K : E → Matrix A A ℂ} {t δ : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1)
    (htp : ∑ e,(K e)ᴴ*K e=1)
    (h : ∀ X,recv K X=((1-t:ℝ):ℂ) • X+(t:ℂ) • (X.trace • uniform A))
    (hd : diamondAtMost K 1 δ) : t*(1-1/(Fintype.card A:ℝ)^2) ≤ δ := by
  have ha : near (amp K A) δ := by
    intro X
    simpa only [one_kronecker_one,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
      using hd.2 A X
  let d := (Fintype.card A:ℝ)
  let P : Matrix (A × A) (A × A) ℂ :=
    (Fintype.card A:ℂ)⁻¹ • (column (1 : Matrix A A ℂ)*(column 1)ᴴ)
  obtain ⟨hp,ht,hs⟩ := rank_one (A := A)
  have hv : 1-δ ≤ ‖recv (amp K A) P‖ := projector_test (amp_tp htp A) ha hp ht hs
  have hn : ‖P‖ ≤ 1 := (norm_le_trace hp).trans_eq (by rw [ht,Complex.one_re])
  have he : recv (amp K A) P=((1-t:ℝ):ℂ) • P+((t/d^2:ℝ):ℂ) • 1 := by
    have hh (X) : recv (amp K A) ((Fintype.card A:ℂ)⁻¹ • X)=
        (Fintype.card A:ℂ)⁻¹ • recv (amp K A) X := map_smul (recvL (amp K A)) _ X
    have hb : (Fintype.card A:ℂ)⁻¹*((t/d:ℝ):ℂ)=((t/d^2:ℝ):ℂ) := by
      unfold d;push_cast;ring
    unfold P
    rw [hh,← amplified,Choi.test,WhiteNoise.gram (Φ := recvL K) h,smul_add,
      smul_comm _ ((1-t:ℝ):ℂ),smul_smul _ _ (1 : Matrix (A × A) (A × A) ℂ),hb]
  rw [he] at hv
  have he' := hv.trans (norm_add_le _ _)
  rw [norm_smul,norm_smul ((t/d^2:ℝ):ℂ) (1 : Matrix (A × A) (A × A) ℂ),Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hu),Real.norm_of_nonneg (by positivity),
    norm_one,mul_one] at he'
  have hh : t*(1-1/d^2)=t-t/d^2 := by ring
  change t*(1-1/d^2) ≤ δ
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr hu) hn]

end UnitaryCapacity.QuditLower

