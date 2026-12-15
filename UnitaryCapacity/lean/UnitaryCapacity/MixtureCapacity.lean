module

public import UnitaryCapacity.Capacity
public import UnitaryCapacity.Mixture

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A concrete nonempty family at every unitary, including the
boundary mixture weight and singular channels. -/
namespace UnitaryCapacity.MixtureCapacity
open Operators Channel Mixture Transport Operational Additivity Distance
open scoped ComplexOrder

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

theorem exact_mixture {K : E → Matrix A A ℂ} {U : Matrix A A ℂ} {t : ℝ}
    (hd : 2 ≤ Fintype.card A) (ht : ∑ i,(K i)ᴴ*K i=1)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hl : 0 ≤ t)
    (hb : t ≤ 1/(10^10*(Fintype.card A:ℝ)^14)) :
    (∀ X : Matrix A A ℂ,recv (mix U K t) X=
      ((1-t:ℝ):ℂ) • (U*X*Uᴴ)+(t:ℂ) • recv K X) ∧
    (∑ i,(mix U K t i)ᴴ*mix U K t i=1) ∧
    diamondAtMost (mix U K t) U t ∧
    capacity (mix U K t)=Q₁ (mix U K t) ∧
    ∀ n : ℕ,Q₁ (power (mix U K t) n)=n*Q₁ (mix U K t) := by
  have ha : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast (show 1 ≤ Fintype.card A by omega)
  have hb' : t ≤ 1 := hb.trans (div_le_self zero_le_one
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ha)))
  have hp := Mixture.preserves hu ht hl hb'
  have hn := Mixture.diamond hu ht hl hb'
  have h := Capacity.unitary hd hp hu hu' hl hb hn
  exact ⟨receiver U K hl hb',hp,hn,h.1,h.2.2.1⟩

end UnitaryCapacity.MixtureCapacity

