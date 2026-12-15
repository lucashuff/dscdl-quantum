module

public import UnitaryCapacity.PrivateSites
public import UnitaryCapacity.BinarySite
public import UnitaryCapacity.FullChoi

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! An operationally evaluated quantum term and a strictly larger
finite-ensemble private information whenever the Choi matrix is full. -/
namespace UnitaryCapacity.PrivateBall
open Operators Channel Stationary Spectral Transport Distance Choi
open UnitaryCapacity.Complement Regularized Operational Ensemble
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]
    [DecidableEq E] [Nonempty E]

theorem unitary {K : E → Matrix A A ℂ} {U : Matrix A A ℂ} {δ : ℝ}
    (hd : 2 ≤ Fintype.card A) (htp : ∑ i,(K i)ᴴ*K i=1)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hδ : 0 ≤ δ)
    (hb : δ ≤ 1/(10^10*(Fintype.card A:ℝ)^14)) (hn : diamondAtMost K U δ) :
    coherentRate K=capacity K ∧ capacity K ≤ privateRate K ∧
    (privateRate K=capacity K ↔ coherentRate (other K)=0) ∧
    ((choi (recvL K)).PosDef →
      capacity K < privateRate K ∧ 0 < coherentRate (other K) ∧
      ∃ (p : Option A → ℝ) (ρ : Option A → Matrix A A ℂ),
        (∀ i,0 ≤ p i) ∧ (∑ i,p i)=1 ∧ (∀ i,(ρ i).PosSemidef) ∧
        (∀ i,(ρ i).trace=1) ∧ coherent K (avg ρ p)=Q₁ K ∧
        capacity K < information K p ρ) := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨W⟩ := BinarySite.supply hd htp hu hu' hδ hb hn
  obtain ⟨hc,he,hl,hiff⟩ := PrivateSites.single W
  rw [hc]
  refine ⟨he,hl,hiff,fun h => ?_⟩
  obtain ⟨hg,p,ρ,hp,hm,hρ,ht,hav,hi⟩ :=
    FullChoi.advantage hd htp h W.faithful W.normalized
  have hv := (SingleSite.optimized W).2.1
  rw [hv] at hg hi
  have hz : 0 ≤ coherentRate (other K) :=
    le_csSup (bounded_coherent (UnitaryCapacity.Complement.tp htp)) (Regularized.zero _)
  exact ⟨hg,hz.lt_of_ne (fun hh => hg.ne (hiff.mpr hh.symm).symm),
    p,ρ,hp,hm,hρ,ht,by rw [hav,hv],hi⟩

end UnitaryCapacity.PrivateBall

