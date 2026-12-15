module

public import UnitaryCapacity.DirectMap

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Heterogeneous parallel use of channel maps, with a channel at each
site and arbitrary code maps or joint prepared states for the full list. -/
namespace UnitaryCapacity.DirectProducts
open Operators Channel Stationary Site Choi DiamondResult
open PurifiedInfo ParallelMap SignalRates Filter Topology Coding
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {S : Type} [Fintype S] [DecidableEq S] {A : S → Type}
    [∀ t,Fintype (A t)] [∀ t,DecidableEq (A t)]

set_option maxHeartbeats 2200000 in
theorem unitary {Φ : ∀ t,Matrix (A t) (A t) ℂ →ₗ[ℂ] Matrix (A t) (A t) ℂ}
    {U : ∀ t,Matrix (A t) (A t) ℂ}
    (hd : ∀ t,2 ≤ Fintype.card (A t))
    (hc : ∀ t,(choi (Φ t)).PosSemidef) (ht : ∀ t X,(Φ t X).trace=X.trace)
    (hu : ∀ t,(U t)ᴴ*U t=1) (hv : ∀ t,U t*(U t)ᴴ=1)
    (hb : ∀ t,halfDistance (Φ t) (U t) ≤ 1/(10^10*(Fintype.card (A t):ℝ)^14)) :
    let Ψ := parallel Φ
    let H := ∑ t,optimum (Φ t)
    sSup (rates Ψ)=H ∧ optimum Ψ=H ∧ sSup (rates Ψ)=(∑ t,sSup (rates (Φ t))) ∧
    rates Ψ=Set.Icc 0 H ∧ IsGreatest (rates Ψ) H ∧
    (∃ θ : ∀ t,Matrix (A t) (A t) ℂ,(∀ t,(θ t).PosDef) ∧ (∀ t,(θ t).trace=1) ∧
      (∀ t,information (Φ t) (θ t)=optimum (Φ t)) ∧
      (tensor θ).PosDef ∧ (tensor θ).trace=1 ∧ information Ψ (tensor θ)=H ∧
      ∀ X : Matrix (∀ t,A t) (∀ t,A t) ℂ,X.PosSemidef → X.trace=1 →
        X ≠ tensor θ → information Ψ X < H) ∧
    ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(H+g) ≤ Real.log k →
      ∀ D : Matrix (Fin n → (∀ t,A t)) (Fin n → (∀ t,A t)) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ,
        (choi D).PosSemidef → (∀ X,(D X).trace=X.trace) →
        (∀ C : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin n → (∀ t,A t)) (Fin n → (∀ t,A t)) ℂ,
          (choi C).PosSemidef → (∀ X,(C X).trace=X.trace) →
          (bell (Fin k)*amplify (D.comp ((repeated Ψ n).comp C)) (Fin k)
            (bell (Fin k))).trace.re ≤ Real.exp (-((n:ℝ)*c))) ∧
        ∀ Y : Matrix ((Fin n → (∀ t,A t)) × Fin k) ((Fin n → (∀ t,A t)) × Fin k) ℂ,
          Y.PosSemidef → Y.trace=1 →
          (bell (Fin k)*amplify D (Fin k)
            (amplify (repeated Ψ n) (Fin k) Y)).trace.re ≤ Real.exp (-((n:ℝ)*c)) := by
  let : ∀ t,Nonempty (A t) := fun t => Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by decide) (hd t))
  choose K hφ hW using fun t => DirectMap.local_data (hd t) (hc t) (ht t) (hu t) (hv t) (hb t)
  have he : Φ=fun t => recvL (K t) := funext hφ
  subst Φ
  let W (t) := Classical.choice (hW t)
  have hk := prodK_tp (fun t => (W t).tpK)
  obtain ⟨ha,hb',hc',hr,_,_⟩ := LocalCapacity.product W
  obtain ⟨hs,hg⟩ := interval hk hr
  obtain ⟨hp,ht',hv',hx⟩ := LocalProducts.optimal W
  intro Ψ H
  unfold Ψ
  rw [of_family,identify,SignalRates.value hk]
  refine ⟨ha,hb',?_,hs,hg,?_,fun g h => MapBounds.overlap hk (LocalCapacity.compound W g h)⟩
  · refine hc'.trans (Finset.sum_congr rfl fun t _ => ?_)
    exact (SignalRates.value (W t).tpK).symm
  · refine ⟨fun t => (W t).θ,fun t => (W t).faithful,fun t => (W t).normalized,
      fun t => (MapBounds.single (W t)).2.1,hp,ht',?_,fun X hX htr hn => ?_⟩
    · exact (evaluate _ hp.posSemidef).trans hv'
    exact (evaluate _ hX).trans_lt (hx X hX htr hn)

end UnitaryCapacity.DirectProducts
