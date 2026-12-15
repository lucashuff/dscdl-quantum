module

public import UnitaryCapacity.PauliOperational
public import UnitaryCapacity.Parity

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A fixed noisy Pauli site with a unique optimal state can have
arbitrarily small total losses at a fixed nonzero trace distance. -/
namespace UnitaryCapacity.NearTies
open Operators Channel Stationary Transport TraceNorm Optimization
open Additivity Pauli PauliData PauliChannel PauliReference Parity Physical
open scoped ComplexOrder

theorem parity_gap {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ 1/600) {i j : Label} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) (hpos : 0 < p j) :
    0 < eta p i ∧ eta p i < 1 ∧ ∀ n : ℕ,0 < n →
      ∃ ρ : Matrix (Reg n) (Reg n) ℂ,ρ.PosSemidef ∧ ρ.trace=1 ∧
        traceNorm (ρ-Optimization.uniform (Reg n))=1 ∧
        0 < Q₁ (power (K p) n)-coherent (power (K p) n) ρ ∧
        Q₁ (power (K p) n)-coherent (power (K p) n) ρ ≤ (eta p i^n)^2 := by
  refine ⟨eta_pos hp hm hb i,Nondegradable.strict hp hm hi hj hij hpos,fun n hn => ?_⟩
  obtain ⟨ρ,hρ,ht,hn',he⟩ := competitor hp hm hi hn
  obtain ⟨hv,hx,_⟩ := (PauliOperational.exact_capacity hp hm hb).2.2.2.2 n
  refine ⟨ρ,hρ,ht,hn',sub_pos.mpr ?_,by rw [hv];exact he⟩
  have hle := (hx ρ hρ ht).trans_eq hv.symm
  refine lt_of_le_of_ne hle fun h => ?_
  have hopt := (PauliOperational.optimizer hp hm hb n hρ ht).mp h
  have hmixed : ρ=Optimization.uniform (Reg n) := by
    rw [hopt]
    simp [Optimization.uniform,Reg,Qubit]
  have hzero : traceNorm (ρ-Optimization.uniform (Reg n))=0 := by
    rw [hmixed,sub_self]
    obtain ⟨Y,_,h⟩ := dual_test (0 : Matrix (Reg n) (Reg n) ℂ)
    simpa using h
  exact zero_ne_one (hzero.symm.trans hn')

end UnitaryCapacity.NearTies
