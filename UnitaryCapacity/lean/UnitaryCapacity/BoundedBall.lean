module

public import UnitaryCapacity.BinarySite
public import UnitaryCapacity.FiniteList

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Explicit bounds at fixed dimension and gap for any known list of
channels from the unitary neighborhoods. -/
namespace UnitaryCapacity.BoundedBall
open Operators Channel Context Expect Site Stationary Spectral Transport
open Coding Exchange Operational Additivity Distance
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {A E : S → Type} [∀ s,Fintype (A s)] [∀ s,Fintype (E s)]
    [∀ s,DecidableEq (A s)] [∀ s,DecidableEq (E s)]

theorem estimates {K : Family E A} {U : ∀ s,Matrix (A s) (A s) ℂ} {δ : S → ℝ}
    (hd : ∀ s,2 ≤ Fintype.card (A s)) (ht : ∀ s,∑ i,(K s i)ᴴ*K s i=1)
    (hu : ∀ s,(U s)ᴴ*U s=1) (hv : ∀ s,U s*(U s)ᴴ=1)
    (hδ : ∀ s,0 ≤ δ s) (hb : ∀ s,δ s ≤ 1/(10^10*(Fintype.card (A s):ℝ)^14))
    (hn : ∀ s,diamondAtMost (K s) (U s) (δ s))
    {d ε : ℝ} (hd' : 1 ≤ d) (hε : 0 < ε) (hA : ∀ s,(Fintype.card (A s):ℝ) ≤ d)
    {k : ℕ} (hk : 0 < k) :
    let n := (Fintype.card S:ℝ)
    let h := ∑ s,Q₁ (K s)
    (Real.log k ≤ h-n*(4*ε) → feasible (prodK K) k (UniformCode.estimate d ε n)) ∧
    (h+n*(4*ε) ≤ Real.log k →
      (∀ u : ℝ,feasible (prodK K) k u → u ≤ UniformBound.estimate d ε n) ∧
      ∀ (G : Type) [Fintype G] (D : G → Matrix (Fin k) (Tuple A) ℂ), (∑ j,(D j)ᴴ*D j=1) →
        ∀ X : Matrix (Tuple A × Fin k) (Tuple A × Fin k) ℂ,
        X.PosSemidef → X.trace=1 →
        (bell (Fin k)*recv (amp D (Fin k)) (recv (amp (prodK K) (Fin k)) X)).trace.re ≤
          UniformBound.estimate d ε n) := by
  let : ∀ s,Nonempty (A s) := fun s => Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by decide) (hd s))
  let W (s) := Classical.choice (BinarySite.supply (hd s) (ht s) (hu s) (hv s)
    (hδ s) (hb s) (hn s))
  have hf (s) := ReferenceBounds.binary (W s) (hd s) (hu s) (hv s)
    (hδ s) (hb s) (hn s) (hA s)
  exact FiniteList.estimates W hd' hε hA (fun s => (hf s).1) (fun s => (hf s).2) hk

end UnitaryCapacity.BoundedBall
