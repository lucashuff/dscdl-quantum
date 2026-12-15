module

public import UnitaryCapacity.BoundedMixed
public import UnitaryCapacity.Depolarizing
public import UnitaryCapacity.PauliPrivate
public import UnitaryCapacity.EndpointRate

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A closed statement without channel or analytic hypotheses.
Total Pauli error 1/200 is white replacement with probability 1/150. -/
namespace UnitaryCapacity.Endpoint
open Operators Channel Stationary Transport Additivity Operational GenerationCapacity
open Pauli PauliData PauliChannel PauliReference Isotropic Filter Topology
open scoped ComplexOrder

theorem depolarizing :
    let p := prob (1/200)
    let L := K p
    (∑ i,(L i)ᴴ*L i=1) ∧
    (∀ X : One,recv L X = ((1-1/150:ℝ):ℂ) • X + ((1/150:ℝ):ℂ) •
      ((X.trace/2) • (1 : One))) ∧
    (¬ ∃ D : One →ₗ[ℂ] Matrix Label Label ℂ,
      (∀ X : One,X.PosSemidef → (D X).PosSemidef) ∧
      (∀ X : One,D (recv L X)=env L X)) ∧
    capacity L=Q₁ L ∧ capacity L=hashing p ∧ generationCapacity L=capacity L ∧
    473/500 < capacity L/Real.log 2 ∧ capacity L/Real.log 2 < 947/1000 ∧
    capacity L < Regularized.privateRate L ∧
    (∀ n : ℕ,Q₁ (power L n)=n*capacity L) ∧
    ∀ g : ℝ,0 < g → ∃ r : ℝ,0 < r ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(capacity L+g) ≤ Real.log k →
        ∀ u : ℝ,feasible (power L n) k u → u ≤ Real.exp (-((n:ℝ)*r)) := by
  intro p L
  obtain ⟨hp,hm,hb,_⟩ := valid (by norm_num : (0:ℝ) ≤ 1/200) le_rfl
  have ht := preserves hp hm
  have h₁ : 0 < p 1 := by norm_num [p,prob]
  have h₂ : 0 < p 2 := by norm_num [p,prob]
  have hn := Nondegradable.obstruction hp hm hb (by decide : (1:Label) ≠ 0)
    (by decide : (2:Label) ≠ 0) (by decide) h₁ h₂
  have hv := (PauliPrivate.advantage hp hm hb (by decide : (1:Label) ≠ 0)
    (by decide : (2:Label) ≠ 0) (by decide) h₁ h₂).1
  obtain ⟨W⟩ := PauliOperational.witness hp hm hb
  have hc : capacity L=hashing p := (LocalCapacity.identify W).1
  refine ⟨ht,?_,hn,hc.trans (SingleSite.optimized W).1.symm,hc,GenerationCapacity.equal ht,
    by rw [hc];exact EndpointRate.interval.1,by rw [hc];exact EndpointRate.interval.2,
    hc.trans_lt hv,?_,?_⟩
  · intro X
    have h := (Depolarizing.replacement (by norm_num : (0:ℝ) ≤ 1/150) le_rfl).1 X
    rw [show 3*((1:ℝ)/150)/4=1/200 by norm_num] at h
    exact h
  · intro n
    rw [hc]
    exact (SingleSite.powers W n).1
  rw [hc]
  exact LocalCapacity.exponential W

end UnitaryCapacity.Endpoint
