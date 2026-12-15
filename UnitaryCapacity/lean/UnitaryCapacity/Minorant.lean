module

public import UnitaryCapacity.Resampling

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Convert a lower bound on receiver effects into a common factor
for product measurement data processing. The reference probabilities
are uniform at each site. -/
namespace UnitaryCapacity.Minorant
open Operators Expect Context FilterGram Measurement Spectral
open scoped ComplexOrder

theorem split {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    {V : Y → Matrix A A ℂ} {a : ℝ} (ha' : a < 1)
    (hl : ∀ y,(V y-(a:ℂ) • (1 : Matrix A A ℂ)).PosDef)
    (hu : ∑ y,V y=(Fintype.card Y:ℂ) • (1 : Matrix A A ℂ))
    {τ : Matrix A A ℂ} (ht : τ.trace=1) (hq : ∀ y,(V y*τ).trace=1) :
    ∃ G : Y → Matrix A A ℂ,(∀ y,(G y).PosDef) ∧
      (∑ y,G y=(Fintype.card Y:ℂ) • (1 : Matrix A A ℂ)) ∧
      (∀ y,(G y*τ).trace=1) ∧
      ∀ y,V y=(a:ℂ) • (1 : Matrix A A ℂ)+((1-a:ℝ):ℂ) • G y := by
  let G (y) := (((1-a)⁻¹:ℝ):ℂ) • (V y-(a:ℂ) • (1 : Matrix A A ℂ))
  have hp : 0 < 1-a := sub_pos.mpr ha'
  have ho : 0 < (((1-a)⁻¹:ℝ):ℂ) :=
    Complex.pos_iff.mpr ⟨inv_pos.mpr hp,rfl⟩
  refine ⟨G,fun y => (hl y).smul ho,?_,?_,?_⟩
  · unfold G
    rw [← Finset.smul_sum,Finset.sum_sub_distrib,hu,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ,← smul_sub,smul_comm,
      show (1 : Matrix A A ℂ)-(a:ℂ) • (1 : Matrix A A ℂ) =
        ((1-a:ℝ):ℂ) • (1 : Matrix A A ℂ) by rw [Complex.ofReal_sub,Complex.ofReal_one,
          sub_smul,one_smul],smul_smul,smul_smul,mul_assoc,← Complex.ofReal_mul,
          inv_mul_cancel₀ hp.ne',Complex.ofReal_one,mul_one]
  · intro y
    simp only [G,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,trace_smul,trace_sub,hq,ht,
      smul_eq_mul,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul,
      inv_mul_cancel₀ hp.ne']
  intro y
  rw [show G y=_ from rfl,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hp.ne',
    Complex.ofReal_one,one_smul,add_sub_cancel]

variable {S : Type} [Fintype S] [DecidableEq S] {A Y : S → Type}
    [∀ s,DecidableEq (A s)] [∀ s,Fintype (A s)] [∀ s,Fintype (Y s)] [∀ s,Nonempty (Y s)]
    [∀ s,Nonempty (A s)] {V : Family Y A} {a : ℝ}

theorem scale (hv : ∀ s y,(V s y).PosDef)
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace=1) :
    divergence (outcome ρ (measure V)) (fun _ => (size Y)⁻¹) =
      (size Y)⁻¹*Replacement.energy (coefficient V ρ) := by
  have hs : 0 < size Y := Filters.size_pos
  rw [divergence,Replacement.energy,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : outcome ρ (measure V) y = (size Y)⁻¹ * coefficient V ρ y := by
    rw [outcome,Matrix.trace_mul_comm,FilterGram.measure,Matrix.smul_mul,trace_smul,smul_eq_mul,
      ← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  have hh : 0 < coefficient V ρ y := Expect.strict (Regroup.positive fun s => hv s (y s)) hp ht
  rw [he,Real.log_mul (inv_pos.mpr hs).ne' hh.ne']
  ring

theorem product (ha : 0 < a) (ha' : a < 1) (hv : ∀ s y,(V s y).PosDef)
    (hl : ∀ s y,(V s y-(a:ℂ) • (1 : Matrix (A s) (A s) ℂ)).PosDef)
    (hu : ∀ s,∑ y,V s y=(Fintype.card (Y s):ℂ) • (1 : Matrix (A s) (A s) ℂ))
    {τ : ∀ s,Matrix (A s) (A s) ℂ} (ht : ∀ s,(τ s).trace=1)
    (hy : (tensor τ).PosDef) (hq : ∀ s y,(V s y*τ s).trace=1)
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef) (hn : ρ.trace=1) :
    divergence (outcome ρ (measure V)) (outcome (tensor τ) (measure V)) ≤
      (1-a)*rel ρ (tensor τ) := by
  choose G hg hg' hq' he using fun s => split ha' (hl s) (hu s) (ht s) (hq s)
  have h₁ : outcome (tensor τ) (measure G) = fun _ => (size Y)⁻¹ :=
    funext (Filters.uniform hq')
  have h₂ : outcome (tensor τ) (measure V) = fun _ => (size Y)⁻¹ :=
    funext (Filters.uniform hq)
  have hd := data_processing (fun y => (Filters.definite hg y).posSemidef) (Filters.total hg')
    hp hy (by rw [h₁];exact fun _ => inv_pos.mpr Filters.size_pos)
  rw [h₁,scale hg hp hn] at hd
  rw [h₂,scale hv hp hn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ha'.le))
  rw [mul_left_comm (1-a)]
  exact mul_le_mul_of_nonneg_left (Resampling.contract ha ha' hv hg hg' he hp hn)
    (inv_pos.mpr Filters.size_pos).le

end UnitaryCapacity.Minorant
