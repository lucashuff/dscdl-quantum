module

public import UnitaryCapacity.PauliOperational
public import UnitaryCapacity.PauliCorrection
public import UnitaryCapacity.PauliDistance
public import UnitaryCapacity.OutputUnitary

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Any one of the four Pauli unitary centers. -/
namespace UnitaryCapacity.PauliSymmetry
open Channel Stationary Transport Operational Additivity Site
open PauliData Pauli PauliChannel PauliReference Filter Topology
open scoped ComplexOrder

theorem witness {p : Weights} {c : Label} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ c → p i ≤ 1/600) :
    Nonempty (Witness (K p) (hashing p)) := by
  obtain ⟨hp',hm',hb',he⟩ := PauliCorrection.data hp hm hb
  rw [← he]
  exact OutputUnitary.supply (preserves hp hm) (PauliDistance.unit c).1
    (PauliDistance.unit c).2 (PauliCorrection.aligned hp c)
    (PauliOperational.witness hp' hm' hb')

theorem capacity_formula {p : Weights} {c : Label} (hp : ∀ i,0 ≤ p i)
    (hm : ∑ i,p i=1) (hb : ∀ i,i ≠ c → p i ≤ 1/600) :
    capacity (K p)=hashing p ∧ Q₁ (K p)=hashing p ∧
    capacity (K p)/Real.log 2=1-PauliOperational.bits p ∧
    (∀ n : ℕ,Q₁ (power (K p) n)=n*hashing p) ∧
    ∀ g : ℝ,0 < g → ∃ r : ℝ,0 < r ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(hashing p+g) ≤ Real.log k →
        ∀ u : ℝ,feasible (power (K p) n) k u → u ≤ Real.exp (-((n:ℝ)*r)) := by
  obtain ⟨W⟩ := witness hp hm hb
  obtain ⟨hc,hq,_⟩ := LocalCapacity.identify W
  exact ⟨hc,hq,by rw [hc,PauliOperational.in_bits],fun n => (SingleSite.powers W n).1,
    LocalCapacity.exponential W⟩

end UnitaryCapacity.PauliSymmetry
