module

public import UnitaryCapacity.Binary
public import UnitaryCapacity.Pauli
public import UnitaryCapacity.PauliSymmetry
public import UnitaryCapacity.Mixed
public import UnitaryCapacity.FiniteList
public import UnitaryCapacity.BoundedPauli

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Lists with arbitrary choices of Pauli center. Both the threshold
and finite-length performance use the local single-use rates. -/
namespace UnitaryCapacity.BoundedMixed
open Operators Channel Context Expect Site Stationary Spectral Transport
open Coding Exchange Operational Additivity Distance
open scoped ComplexOrder Matrix.Norms.L2Operator

open PauliData Pauli PauliReference Mixed Filter Topology

attribute [local instance] Witness.finF Witness.decF

variable {S T : Type} {A E : S → Type} [∀ s,Fintype (A s)] [∀ s,Fintype (E s)]
    [∀ s,DecidableEq (A s)] [∀ s,DecidableEq (E s)]

theorem supply {K : Family E A} {U : ∀ s,Matrix (A s) (A s) ℂ} {δ : S → ℝ}
    (hd : ∀ s,2 ≤ Fintype.card (A s)) (ht : ∀ s,∑ i,(K s i)ᴴ*K s i=1)
    (hu : ∀ s,(U s)ᴴ*U s=1) (hv : ∀ s,U s*(U s)ᴴ=1)
    (hδ : ∀ s,0 ≤ δ s) (hb : ∀ s,δ s ≤ 1/(10^10*(Fintype.card (A s):ℝ)^14))
    (hn : ∀ s,diamondAtMost (K s) (U s) (δ s))
    {p : T → Weights} {c : T → Label} (hp : ∀ t i,0 ≤ p t i) (hm : ∀ t,∑ i,p t i=1)
    (he : ∀ t i,i ≠ c t → p t i ≤ 1/600) :
    ∀ i,Nonempty (Witness (family K p i) (rate K p i)) := by
  rintro (s|t)
  · exact BinarySite.supply (hd s) (ht s) (hu s) (hv s) (hδ s) (hb s) (hn s)
  exact PauliSymmetry.witness (hp t) (hm t) (he t)

variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

theorem exact_capacity {K : Family E A} {U : ∀ s,Matrix (A s) (A s) ℂ} {δ : S → ℝ}
    (hd : ∀ s,2 ≤ Fintype.card (A s)) (ht : ∀ s,∑ i,(K s i)ᴴ*K s i=1)
    (hu : ∀ s,(U s)ᴴ*U s=1) (hv : ∀ s,U s*(U s)ᴴ=1)
    (hδ : ∀ s,0 ≤ δ s) (hb : ∀ s,δ s ≤ 1/(10^10*(Fintype.card (A s):ℝ)^14))
    (hn : ∀ s,diamondAtMost (K s) (U s) (δ s))
    {p : T → Weights} {c : T → Label} (hp : ∀ t i,0 ≤ p t i) (hm : ∀ t,∑ i,p t i=1)
    (he : ∀ t i,i ≠ c t → p t i ≤ 1/600) :
    let L := prodK (family K p)
    let H := (∑ s,Q₁ (K s)) + ∑ t,hashing (p t)
    capacity L=H ∧ Q₁ L=H ∧ capacity L=(∑ i,capacity (family K p i)) ∧
    (∀ R : ℝ,achievable L R ↔ 0 ≤ R ∧ R ≤ H) ∧
    (∀ ρ : Matrix (Tuple (Space A T)) (Tuple (Space A T)) ℂ,ρ.PosSemidef → ρ.trace=1 →
      coherent L ρ ≤ H) ∧
    (∃! ρ : Matrix (Tuple (Space A T)) (Tuple (Space A T)) ℂ,ρ.PosSemidef ∧ ρ.trace=1 ∧
      coherent L ρ=Q₁ L) ∧
    ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(H+g) ≤ Real.log k →
      ∀ u : ℝ,feasible (power L n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
  intro L H
  let : ∀ s,Nonempty (A s) := fun s => Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by decide) (hd s))
  let W (i) := Classical.choice (BoundedMixed.supply hd ht hu hv hδ hb hn hp hm he i)
  have heq : (∑ i,rate K p i)=H := by rw [Fintype.sum_sum_type];rfl
  have hc := LocalCapacity.product (A := Space A T) (E := Errors E T)
    (K := family K p) (h := rate K p) W
  have hg := LocalCapacity.compound (A := Space A T) (E := Errors E T)
    (K := family K p) (h := rate K p) W
  rw [heq] at hc hg
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hc
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,hg⟩

set_option maxHeartbeats 1400000 in
theorem estimates [Nonempty (S ⊕ T)] {K : Family E A} {U : ∀ s,Matrix (A s) (A s) ℂ} {δ : S → ℝ}
    (hd : ∀ s,2 ≤ Fintype.card (A s)) (ht : ∀ s,∑ i,(K s i)ᴴ*K s i=1)
    (hu : ∀ s,(U s)ᴴ*U s=1) (hv : ∀ s,U s*(U s)ᴴ=1)
    (hδ : ∀ s,0 ≤ δ s) (hb : ∀ s,δ s ≤ 1/(10^10*(Fintype.card (A s):ℝ)^14))
    (hn : ∀ s,diamondAtMost (K s) (U s) (δ s))
    {p : T → Weights} {c : T → Label} (hp : ∀ t i,0 ≤ p t i) (hm : ∀ t,∑ i,p t i=1)
    (he : ∀ t i,i ≠ c t → p t i ≤ 1/600)
    {d ε : ℝ} (hd' : 2 ≤ d) (hε : 0 < ε) (hA : ∀ s,(Fintype.card (A s):ℝ) ≤ d)
    {k : ℕ} (hk : 0 < k) :
    let n := (Fintype.card (S ⊕ T):ℝ)
    let h := (∑ s,Q₁ (K s)) + ∑ t,hashing (p t)
    (Real.log k ≤ h-n*(4*ε) → feasible (prodK (family K p)) k (UniformCode.estimate d ε n)) ∧
    (h+n*(4*ε) ≤ Real.log k →
      (∀ u : ℝ,feasible (prodK (family K p)) k u → u ≤ UniformBound.estimate d ε n) ∧
      ∀ (G : Type) [Fintype G] (D : G → Matrix (Fin k) (Tuple (Space A T)) ℂ), (∑ j,(D j)ᴴ*D j=1) →
        ∀ X : Matrix (Tuple (Space A T) × Fin k) (Tuple (Space A T) × Fin k) ℂ,
        X.PosSemidef → X.trace=1 →
        (bell (Fin k)*recv (amp D (Fin k)) (recv (amp (prodK (family K p)) (Fin k)) X)).trace.re ≤
          UniformBound.estimate d ε n) := by
  let : ∀ s,Nonempty (A s) := fun s => Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by decide) (hd s))
  let W (i) := Classical.choice (BoundedMixed.supply hd ht hu hv hδ hb hn hp hm he i)
  have hdim : ∀ i,(Fintype.card (Space A T i):ℝ) ≤ d := by
    rintro (s|t)
    · exact hA s
    change (Fintype.card Qubit:ℝ) ≤ d
    simpa [Qubit] using hd'
  have hD : 1 ≤ d := by linarith
  have hf : ∀ i,(((2*d)⁻¹:ℝ):ℂ) • (1 : Matrix (Space A T i) (Space A T i) ℂ) ≤ (W i).θ ∧
      (((2*d)⁻¹:ℝ):ℂ) • (1 : Matrix (Space A T i) (Space A T i) ℂ) ≤ recv (W i).L (W i).θ := by
    rintro (s|t)
    · exact ReferenceBounds.binary (A := A s) (E := E s) (K := K s)
        (W (.inl s)) (hd s) (hu s) (hv s) (hδ s) (hb s) (hn s) (hA s)
    exact BoundedPauli.floors (W (.inr t)) (hp t) (hm t) hD
  have hh := FiniteList.estimates (A := Space A T) (E := Errors E T)
    (K := family K p) (H := rate K p) W hD hε hdim (fun i => (hf i).1) (fun i => (hf i).2) hk
  have heq : (∑ i,rate K p i)=(∑ s,Q₁ (K s)) + ∑ t,hashing (p t) := by
    rw [Fintype.sum_sum_type];rfl
  dsimp only at hh
  rwa [heq] at hh

end UnitaryCapacity.BoundedMixed
