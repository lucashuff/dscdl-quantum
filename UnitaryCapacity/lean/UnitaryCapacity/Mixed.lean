module

public import UnitaryCapacity.PauliOperational
public import UnitaryCapacity.BinarySite

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Heterogeneous products. A disjoint union of site labels lets the
input spaces and the Kraus indices vary across the two classes. -/
namespace UnitaryCapacity.Mixed
open Operators Channel Context Expect Site Stationary Spectral Transport
open Operational Additivity Distance PauliData Pauli PauliReference
open Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {S T : Type}

def join (A : S → Type) (B : T → Type) : S ⊕ T → Type
  | .inl s => A s
  | .inr t => B t

abbrev finiteJoin {A : S → Type} {B : T → Type} [∀ s,Fintype (A s)] [∀ t,Fintype (B t)] :
    ∀ i,Fintype (join A B i)
  | .inl s => inferInstanceAs (Fintype (A s))
  | .inr t => inferInstanceAs (Fintype (B t))

abbrev decideJoin {A : S → Type} {B : T → Type}
    [∀ s,DecidableEq (A s)] [∀ t,DecidableEq (B t)] : ∀ i,DecidableEq (join A B i)
  | .inl s => inferInstanceAs (DecidableEq (A s))
  | .inr t => inferInstanceAs (DecidableEq (B t))

theorem inhabitedJoin {A : S → Type} {B : T → Type}
    [∀ s,Nonempty (A s)] [∀ t,Nonempty (B t)] : ∀ i,Nonempty (join A B i)
  | .inl s => inferInstanceAs (Nonempty (A s))
  | .inr t => inferInstanceAs (Nonempty (B t))

attribute [scoped instance] finiteJoin decideJoin inhabitedJoin

abbrev Space (A : S → Type) (T : Type) := join A (fun _ : T => Qubit)
abbrev Errors (E : S → Type) (T : Type) := join E (fun _ : T => Label)

variable {A E : S → Type} [∀ s,Fintype (A s)] [∀ s,Fintype (E s)]
    [∀ s,DecidableEq (A s)] [∀ s,DecidableEq (E s)]

def family (K : Family E A) (p : T → Weights) : Family (Errors E T) (Space A T)
  | .inl s => K s
  | .inr t => PauliChannel.K (p t)

def rate (K : Family E A) (p : T → Weights) : S ⊕ T → ℝ
  | .inl s => Q₁ (K s)
  | .inr t => hashing (p t)

theorem supply {K : Family E A} {U : ∀ s,Matrix (A s) (A s) ℂ} {δ : S → ℝ}
    (hd : ∀ s,2 ≤ Fintype.card (A s)) (ht : ∀ s,∑ i,(K s i)ᴴ*K s i=1)
    (hu : ∀ s,(U s)ᴴ*U s=1) (hv : ∀ s,U s*(U s)ᴴ=1)
    (hδ : ∀ s,0 ≤ δ s) (hb : ∀ s,δ s ≤ 1/(10^10*(Fintype.card (A s):ℝ)^14))
    (hn : ∀ s,diamondAtMost (K s) (U s) (δ s))
    {p : T → Weights} (hp : ∀ t i,0 ≤ p t i) (hm : ∀ t,∑ i,p t i=1)
    (he : ∀ t i,i ≠ 0 → p t i ≤ 1/600) :
    ∀ i,Nonempty (Witness (family K p i) (rate K p i)) := by
  rintro (s|t)
  · exact BinarySite.supply (hd s) (ht s) (hu s) (hv s) (hδ s) (hb s) (hn s)
  exact PauliOperational.witness (hp t) (hm t) (he t)

variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

theorem exact_capacity {K : Family E A} {U : ∀ s,Matrix (A s) (A s) ℂ} {δ : S → ℝ}
    (hd : ∀ s,2 ≤ Fintype.card (A s)) (ht : ∀ s,∑ i,(K s i)ᴴ*K s i=1)
    (hu : ∀ s,(U s)ᴴ*U s=1) (hv : ∀ s,U s*(U s)ᴴ=1)
    (hδ : ∀ s,0 ≤ δ s) (hb : ∀ s,δ s ≤ 1/(10^10*(Fintype.card (A s):ℝ)^14))
    (hn : ∀ s,diamondAtMost (K s) (U s) (δ s))
    {p : T → Weights} (hp : ∀ t i,0 ≤ p t i) (hm : ∀ t,∑ i,p t i=1)
    (he : ∀ t i,i ≠ 0 → p t i ≤ 1/600) :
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
  let W (i) := Classical.choice (supply hd ht hu hv hδ hb hn hp hm he i)
  have heq : (∑ i,rate K p i)=H := by rw [Fintype.sum_sum_type];rfl
  have hc := LocalCapacity.product (A := Space A T) (E := Errors E T)
    (K := family K p) (h := rate K p) W
  have hg := LocalCapacity.compound (A := Space A T) (E := Errors E T)
    (K := family K p) (h := rate K p) W
  rw [heq] at hc hg
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hc
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,hg⟩

end UnitaryCapacity.Mixed
