module

public import UnitaryCapacity.BinarySite
public import UnitaryCapacity.LocalCapacity
public import UnitaryCapacity.Variation
public import UnitaryCapacity.DiamondResult
public import UnitaryCapacity.MetricControl

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Continuous choice of the unique maximizing signal, also across
rank changes of the complementary state. -/
namespace UnitaryCapacity.Stability
open Operators Channel Spectral Stationary Optimization Transport Site
open Operational Distance Diamond DiamondResult Exchange Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X A : Type} [TopologicalSpace X] [Fintype A] [DecidableEq A]
    {E : X → Type} [∀ x,Fintype (E x)] [∀ x,DecidableEq (E x)]

theorem optimizer [Nonempty A] {K : ∀ x,E x → Matrix A A ℂ} {h : X → ℝ}
    (W : ∀ x,Witness (K x) (h x))
    (hc : ∀ i j,Continuous fun x => recv (K x) (Matrix.single i j 1)) :
    Continuous (fun x => (W x).θ) := by
  refine Variation.optimizer (K := K) (fun x => (W x).tpK) hc
    (fun x => ⟨(W x).faithful.posSemidef,(W x).normalized⟩) ?_ ?_
  · intro x ρ hρ
    obtain ⟨hv,he,_⟩ := SingleSite.optimized (W x)
    rw [he,← hv]
    exact (maximizing (W x).tpK).2 ⟨ρ,hρ,rfl⟩
  intro x ρ hρ heq
  obtain ⟨_,he,hu⟩ := SingleSite.optimized (W x)
  exact hu ρ hρ.1 hρ.2 (heq.trans he)

theorem values [Nonempty A] {K : ∀ x,E x → Matrix A A ℂ} {h : X → ℝ}
    (W : ∀ x,Witness (K x) (h x))
    (hc : ∀ i j,Continuous fun x => recv (K x) (Matrix.single i j 1)) :
    Continuous h ∧ Continuous (fun x => Q₁ (K x)) ∧ Continuous (fun x => capacity (K x)) := by
  have ht := optimizer W hc
  have hs (x) : (W x).θ ∈ states A := ⟨(W x).faithful.posSemidef,(W x).normalized⟩
  have hh : Continuous h := by
    have he : h=fun x => coherent (K x) (W x).θ :=
      funext fun x => (SingleSite.optimized (W x)).2.1.symm
    rw [he]
    exact Variation.value (fun x => (W x).tpK) hc ht hs
  have he : (fun x => Q₁ (K x))=h := funext fun x => (SingleSite.optimized (W x)).1
  have he' : (fun x => capacity (K x))=h := funext fun x => (LocalCapacity.identify (W x)).1
  rw [he,he']
  exact ⟨hh,hh,hh⟩

theorem unitary {K : ∀ x,E x → Matrix A A ℂ} {U : X → Matrix A A ℂ}
    (hd : 2 ≤ Fintype.card A) (ht : ∀ x,∑ i,(K x i)ᴴ*K x i=1)
    (hu : ∀ x,(U x)ᴴ*U x=1) (hv : ∀ x,U x*(U x)ᴴ=1)
    (hb : ∀ x,halfDistance (recvL (K x)) (U x) ≤ 1/(10^10*(Fintype.card A:ℝ)^14))
    (hc : ∀ x,Tendsto (fun y => diamondNorm (recvL (K y)-recvL (K x))) (𝓝 x) (𝓝 0)) :
    Continuous (fun x => capacity (K x)) ∧ Continuous (fun x => Q₁ (K x)) ∧
    ∃ θ : X → Matrix A A ℂ,Continuous θ ∧
      (∀ x,(θ x).PosDef ∧ (θ x).trace=1 ∧ coherent (K x) (θ x)=Q₁ (K x)) ∧
      (∀ x ρ,ρ ∈ states A → coherent (K x) ρ=Q₁ (K x) → ρ=θ x) ∧
      Continuous (fun x => recv (K x) (θ x)) ∧
      Continuous (fun x => entropy (env (K x) (θ x))) ∧
      Continuous (fun x =>
        let T := column (cfc Real.sqrt (θ x))
        recv (amp (K x) A) (T*Tᴴ)) := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hδ (x) := (DiamondResult.bounds (ht x) (hu x)).1
  have hn (x) := (DiamondResult.exact_test (ht x) (hu x) (hδ x)).mp le_rfl
  let W (x) := Classical.choice (BinarySite.supply hd (ht x) (hu x) (hv x)
    (hδ x) (hb x) (hn x))
  have hb' (i j : A) := MetricControl.continuous ht hc (Matrix.single i j 1)
  obtain ⟨_,hq,hcap⟩ := values W hb'
  have hθ := optimizer W hb'
  have hs (x) : (W x).θ ∈ states A := ⟨(W x).faithful.posSemidef,(W x).normalized⟩
  exact ⟨hcap,hq,fun x => (W x).θ,hθ,
    fun x => ⟨(W x).faithful,(W x).normalized,(SingleSite.optimized (W x)).2.1⟩,
    fun x ρ hρ he => (SingleSite.optimized (W x)).2.2 ρ hρ.1 hρ.2 he,
    Variation.receiver hb' hθ,Variation.environment ht hb' hθ hs,
    Variation.pair hb' hθ hs⟩

end UnitaryCapacity.Stability

