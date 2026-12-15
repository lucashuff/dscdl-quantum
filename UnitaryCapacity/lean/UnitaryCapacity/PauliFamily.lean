module

public import UnitaryCapacity.PauliOperational

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Heterogeneous lists of Pauli sites. This version names the
maximizer on the original joint qubit space. -/
namespace UnitaryCapacity.PauliFamily
open Operators Channel Stationary Transport Operational PauliData Pauli
open PauliChannel PauliReference Additivity Filter Topology
open scoped ComplexOrder

variable {S : Type} [Fintype S] [DecidableEq S]

def parallel (p : S → Weights) :=
  prodK (A := fun _ : S => Qubit) (E := fun _ => Label) (fun s => K (p s))

theorem optimized {p : S → Weights}
    (hp : ∀ s i,0 ≤ p s i) (hm : ∀ s,∑ i,p s i=1)
    (hb : ∀ s i,i ≠ 0 → p s i ≤ 1/600) :
    capacity (parallel p)=(∑ s,hashing (p s)) ∧
    Q₁ (parallel p)=(∑ s,hashing (p s)) ∧
    (∀ ρ : Matrix (S → Qubit) (S → Qubit) ℂ,ρ.PosSemidef → ρ.trace=1 →
      (coherent (parallel p) ρ ≤ ∑ s,hashing (p s)) ∧
      (coherent (parallel p) ρ=Q₁ (parallel p) ↔
       ρ=((2:ℂ)^Fintype.card S)⁻¹ • (1 : Matrix (S → Qubit) (S → Qubit) ℂ))) ∧
    ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*((∑ s,hashing (p s))+g) ≤ Real.log k →
      ∀ u : ℝ,feasible (power (parallel p) n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
  let W (s) := Classical.choice (PauliOperational.witness (hp s) (hm s) (hb s))
  obtain ⟨hc,hq,_,_,hv,hu⟩ := LocalCapacity.product
    (A := fun _ : S => Qubit) (E := fun _ => Label) (K := fun s => K (p s))
    (h := fun s => hashing (p s)) W
  refine ⟨hc,hq,?_,LocalCapacity.compound (A := fun _ : S => Qubit)
    (E := fun _ => Label) (K := fun s => K (p s)) (h := fun s => hashing (p s)) W⟩
  intro ρ hρ ht
  refine ⟨hv ρ hρ ht,?_⟩
  let X := fun _ : S => R 0
  let Z := tensor (A := fun _ : S => Qubit) (B := fun _ => Qubit) X
  have hpZ : Z.PosSemidef := tensor_psd (fun _ => faithful.posSemidef)
  have htZ : Z.trace=1 := by unfold Z;rw [tensor_trace];simp [X,tr_ref]
  have hZ : Z=((2:ℂ)^Fintype.card S)⁻¹ • (1 : Matrix (S → Qubit) (S → Qubit) ℂ) := by
    unfold Z X
    simp_rw [PauliChannel.theta,tensor_smul,tensor_one,Finset.prod_const,
      Finset.card_univ,inv_pow]
  have hopt : coherent (parallel p) Z=Q₁ (parallel p) := by
    have he := SingleTensor.coherent_product (S := S) (A := fun _ => Qubit)
      (E := fun _ => Label) (K := fun s => K (p s)) (X := X)
      (fun s => preserves (hp s) (hm s)) (fun _ => faithful.posSemidef) (fun _ => tr_ref)
    refine he.trans (Eq.trans ?_ hq.symm)
    refine Finset.sum_congr rfl fun s _ => ?_
    change coherent (K (p s)) (R 0)=hashing (p s)
    rw [PauliChannel.theta,PauliOperational.at_uniform (hp s) (hm s)]
  rw [← hZ]
  exact ⟨fun hx => hu.unique ⟨hρ,ht,hx⟩ ⟨hpZ,htZ,hopt⟩,fun hx => by rw [hx,hopt]⟩

end UnitaryCapacity.PauliFamily
