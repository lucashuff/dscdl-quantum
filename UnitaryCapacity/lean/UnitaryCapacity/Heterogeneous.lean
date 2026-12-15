module

public import UnitaryCapacity.Compound
public import UnitaryCapacity.Capacity

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exact operational capacity of an arbitrary fixed product of
qualifying channels, with a converse for arbitrary joint codes. -/
namespace UnitaryCapacity.Heterogeneous
open Operators Channel Spectral Stationary Transport Resolution Distance
open Operational Additivity Frames
open scoped ComplexOrder Matrix.Norms.L2Operator
open Filter Topology

variable {S : Type} [Fintype S] [DecidableEq S] {A E : S → Type}
    [∀ t,Fintype (A t)] [∀ t,Fintype (E t)] [∀ t,DecidableEq (A t)]
    [∀ t,DecidableEq (E t)] [DecidableEq (∀ t,A t)] [DecidableEq (∀ t,E t)]

set_option maxHeartbeats 1600000 in
omit [DecidableEq ((t : S) → E t)] in
theorem exponential {K : ∀ t,E t → Matrix (A t) (A t) ℂ}
    {U : ∀ t,Matrix (A t) (A t) ℂ} {δ : S → ℝ}
    (hd : ∀ t,2 ≤ Fintype.card (A t)) (htp : ∀ t,∑ i,(K t i)ᴴ*K t i=1)
    (hu : ∀ t,(U t)ᴴ*U t=1) (hu' : ∀ t,U t*(U t)ᴴ=1)
    (hδ : ∀ t,0 ≤ δ t) (hb : ∀ t,δ t ≤ 1/(10^10*(Fintype.card (A t):ℝ)^14))
    (hn : ∀ t, diamondAtMost (K t) (U t) (δ t))
    (g : ℝ) (hg : 0 < g) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, 0 < k → (n:ℝ)*((∑ t,Q₁ (K t))+g) ≤ Real.log k →
      ∀ u : ℝ, feasible (power (prodK K) n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
  classical
  choose p L r D R V hL ht hp htr htau hr he hst hval hdu hD hR hd₀ hv₀ hDP hVP hmatch hf
    using fun t => resolve (hd t) (htp t) (hu t) (hu' t) (hδ t) (hb t) (hn t)
  simp_rw [hval]
  refine Compound.align hu hu' hL (Compound.exponential ht htr htau hr he hst ?_ g hg)
  intro n _ L' R' Y X hx hx'
  obtain ⟨w,_,_,hw,hw',hcost⟩ :=
    finite_criterion (S := Fin n × S) (A := fun s => A s.2) (B := fun s => A s.2)
      (E := fun s => {i // 0 < p s.2 i}) (T := fun s => Fin (Fintype.card (A s.2)^2-1))
      (K := fun s => L s.2) (r := fun s => r s.2) (D := fun s => D s.2)
      (R := fun s => R s.2) (V := fun s => V s.2)
      (fun s => hr s.2) (fun s => he s.2) (fun s => (dims (hd s.2)).1)
      (fun s => hdu s.2) (fun s => hD s.2) (fun s => hR s.2)
      (fun s => hd₀ s.2) (fun s => hv₀ s.2)
      (fun s x => (hDP s.2 x).posSemidef) (fun s y => (hVP s.2 y).posSemidef)
      (fun s => hmatch s.2) (fun s => hf s.2) hx hx'
  exact ⟨_,hw',hw,hcost⟩

theorem product {K : ∀ t,E t → Matrix (A t) (A t) ℂ}
    {U : ∀ t,Matrix (A t) (A t) ℂ} {δ : S → ℝ}
    (hd : ∀ t,2 ≤ Fintype.card (A t)) (htp : ∀ t,∑ i,(K t i)ᴴ*K t i=1)
    (hu : ∀ t,(U t)ᴴ*U t=1) (hu' : ∀ t,U t*(U t)ᴴ=1)
    (hδ : ∀ t,0 ≤ δ t) (hb : ∀ t,δ t ≤ 1/(10^10*(Fintype.card (A t):ℝ)^14))
    (hn : ∀ t, diamondAtMost (K t) (U t) (δ t)) :
    capacity (prodK K)=(∑ t,capacity (K t)) ∧
    capacity (prodK K)=Q₁ (prodK K) ∧
    capacity (prodK K)=(∑ t,Q₁ (K t)) ∧
    ∀ R : ℝ, achievable (prodK K) R ↔ 0 ≤ R ∧ R ≤ ∑ t,Q₁ (K t) := by
  classical
  let : Nonempty (∀ t,A t) := ⟨fun t => Classical.choice
    (Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) (hd t)))⟩
  have h := (heterogeneous hd htp hu hu' hδ hb hn).1
  have h₁ (t) := (Capacity.unitary (hd t) (htp t) (hu t) (hu' t) (hδ t) (hb t) (hn t)).1
  have he := exponential hd htp hu hu' hδ hb hn
  rw [← h] at he
  obtain ⟨hQ,hR⟩ := Capacity.identify (prodK_tp htp) he
  simp_rw [h₁]
  rw [← h]
  exact ⟨hQ,hQ,hQ,hR⟩

end UnitaryCapacity.Heterogeneous

