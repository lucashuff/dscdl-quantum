module

public import UnitaryCapacity.UniformSites
public import UnitaryCapacity.GenerationCapacity

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Two-sided, dimension-uniform operational bounds, retaining
arbitrary encoder and decoder alphabets. -/
namespace UnitaryCapacity.FiniteList
open Operators Channel Context Expect Site Stationary Spectral Transport
open Coding Exchange Operational SiteMoments
open scoped ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Witness.finF Witness.decF Witness.finI Witness.decI
  Witness.finY Witness.decY Witness.neY

variable {S : Type} [Fintype S] [DecidableEq S] {A E : S → Type}
    [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)] [∀ i,Nonempty (A i)]
    [∀ i,Fintype (E i)] [∀ i,DecidableEq (E i)]
    {K : Family E A} {H : S → ℝ}

set_option maxHeartbeats 1400000 in
theorem estimates [Nonempty S] (W : ∀ i,Witness (K i) (H i))
    {d ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (hA : ∀ i,(Fintype.card (A i):ℝ) ≤ d)
    (hf : ∀ i,(((2*d)⁻¹:ℝ):ℂ) • (1 : Matrix (A i) (A i) ℂ) ≤ (W i).θ)
    (hy : ∀ i,(((2*d)⁻¹:ℝ):ℂ) • (1 : Matrix (A i) (A i) ℂ) ≤ recv (W i).L (W i).θ)
    {k : ℕ} (hk : 0 < k) :
    let n := (Fintype.card S:ℝ)
    let h := ∑ i,H i
    (Real.log k ≤ h-n*(4*ε) → feasible (prodK K) k (UniformCode.estimate d ε n)) ∧
    (h+n*(4*ε) ≤ Real.log k →
      (∀ u : ℝ,feasible (prodK K) k u → u ≤ UniformBound.estimate d ε n) ∧
      ∀ (G : Type) [Fintype G] (D : G → Matrix (Fin k) (Tuple A) ℂ), (∑ j,(D j)ᴴ*D j=1) →
        ∀ X : Matrix (Tuple A × Fin k) (Tuple A × Fin k) ℂ,
        X.PosSemidef → X.trace=1 →
        (bell (Fin k)*recv (amp D (Fin k)) (recv (amp (prodK K) (Fin k)) X)).trace.re ≤
          UniformBound.estimate d ε n) := by
  intro n h
  let : NeZero k := ⟨hk.ne'⟩
  refine ⟨UniformSites.low W hd hε hA hk,fun hgap => ?_⟩
  have hr : h+n*(4*ε) ≤ Real.log (Fintype.card (Fin k)) := by rwa [Fintype.card_fin]
  constructor
  · intro u hcode
    obtain ⟨g,D,X,hD,hX,ht,he⟩ := GenerationCapacity.from_encoder hk hcode
    exact he.trans (UniformSites.high W hd hε hA hf hy hr hD hX ht)
  intro G _ D hD X hX ht
  exact UniformSites.high W hd hε hA hf hy hr hD hX ht

end UnitaryCapacity.FiniteList
