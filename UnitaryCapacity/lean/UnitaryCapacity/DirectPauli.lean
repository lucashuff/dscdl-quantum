module

public import UnitaryCapacity.MapBounds
public import UnitaryCapacity.PauliSymmetry

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The Pauli formula directly from the action of the linear map.
The probability cap is per label other than the chosen center. -/
namespace UnitaryCapacity.DirectPauli
open Operators Channel Stationary Choi PauliData Pauli PauliReference
open PurifiedInfo ParallelMap SignalRates Filter Topology Coding
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option maxHeartbeats 1600000 in
theorem exact_capacity {Φ : One →ₗ[ℂ] One} {p : Weights} {a : Label}
    (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1) (hb : ∀ i,i ≠ a → p i ≤ 1/600)
    (he : ∀ X,Φ X=∑ i,(p i:ℂ) • (P i*X*P i)) :
    let H := Real.log 2 + ∑ i,p i*Real.log (p i)
    let θ := (2:ℂ)⁻¹ • (1 : One)
    sSup (rates Φ)=H ∧ optimum Φ=H ∧ sSup (rates Φ)/Real.log 2=1-PauliOperational.bits p ∧
    rates Φ=Set.Icc 0 H ∧ IsGreatest (rates Φ) H ∧
    (∀ X : One,X.PosSemidef → X.trace=1 → (information Φ X=H ↔ X=θ)) ∧
    (∀ n : ℕ,
      let T := tensor (S := Fin n) (A := fun _ => Qubit) (B := fun _ => Qubit) (fun _ => θ)
      let Ψ := repeated Φ n
      optimum Ψ=n*H ∧ T.PosDef ∧ T.trace=1 ∧ information Ψ T=n*H ∧
      ∀ X : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ,X.PosSemidef → X.trace=1 →
        X ≠ T → information Ψ X < n*H) ∧
    ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(H+g) ≤ Real.log k →
      ∀ D : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ,
        (choi D).PosSemidef → (∀ X,(D X).trace=X.trace) →
        (∀ C : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ,
          (choi C).PosSemidef → (∀ X,(C X).trace=X.trace) →
          (bell (Fin k)*amplify (D.comp ((repeated Φ n).comp C)) (Fin k)
            (bell (Fin k))).trace.re ≤ Real.exp (-((n:ℝ)*c))) ∧
        ∀ Y : Matrix ((Fin n → Qubit) × Fin k) ((Fin n → Qubit) × Fin k) ℂ,
          Y.PosSemidef → Y.trace=1 →
          (bell (Fin k)*amplify D (Fin k)
            (amplify (repeated Φ n) (Fin k) Y)).trace.re ≤ Real.exp (-((n:ℝ)*c)) := by
  have heq : Φ=recvL (PauliChannel.K p) :=
    LinearMap.ext fun X => (he X).trans (PauliChannel.formula hp X).symm
  subst Φ
  obtain ⟨W⟩ := PauliSymmetry.witness hp hm hb
  obtain ⟨hv,_,hr⟩ := LocalCapacity.identify W
  obtain ⟨hs,hg⟩ := interval W.tpK hr
  obtain ⟨ha,_,hu⟩ := MapBounds.single W
  intro H θ
  have ht : θ=W.θ := by
    have he' : θ=PauliChannel.R 0 := PauliChannel.theta.symm
    apply (SingleSite.optimized W).2.2 θ (he' ▸ PauliChannel.faithful.posSemidef)
      (he' ▸ PauliChannel.tr_ref)
    exact PauliOperational.at_uniform hp hm
  rw [SignalRates.value W.tpK,hv,ht]
  exact ⟨rfl,ha,PauliOperational.in_bits p,hs,hg,hu,MapBounds.powers W,
    fun g h => MapBounds.overlap W.tpK (LocalCapacity.exponential W g h)⟩

end UnitaryCapacity.DirectPauli
