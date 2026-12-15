module

public import UnitaryCapacity.Mixture
public import UnitaryCapacity.Compression

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! An identity component bounds the distance, independently of the
Kraus list of the noise and of the implementation of the mixture. -/
namespace UnitaryCapacity.NoiseMixture
open Channel Mixture Distance Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E F : Type} [Fintype A] [DecidableEq A] [Fintype E] [Fintype F]

theorem transfer {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ}
    {U : Matrix A A ℂ} {δ : ℝ} (he : recv K=recv L) (hd : diamondAtMost K U δ) :
    diamondAtMost L U δ := by
  refine ⟨fun X => ?_,?_⟩
  · rw [← Compression.dual_eq he]
    exact hd.1 X
  intro R _ _ X W
  rw [← Compression.dual_eq (amplified_eq he R)]
  exact hd.2 R X

theorem distance {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ} {t : ℝ}
    (hh : ∑ e,(L e)ᴴ*L e=1) (hl : 0 ≤ t) (hu : t ≤ 1)
    (h : ∀ X,recv K X=((1-t:ℝ):ℂ) • X+(t:ℂ) • recv L X) :
    diamondAtMost K 1 t := by
  refine transfer ?_ (Mixture.diamond (U := 1) (by simp) hh hl hu)
  funext X
  rw [receiver _ L hl hu,h,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

theorem mono {K : E → Matrix A A ℂ} {U : Matrix A A ℂ} {δ δ' : ℝ}
    (h : diamondAtMost K U δ) (hle : δ ≤ δ') :
    diamondAtMost K U δ' := by
  constructor
  · exact fun X => (h.1 X).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by norm_num)) (norm_nonneg _))
  intro R _ _ X
  exact (h.2 R X).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle (by norm_num)) (norm_nonneg _))

end UnitaryCapacity.NoiseMixture

