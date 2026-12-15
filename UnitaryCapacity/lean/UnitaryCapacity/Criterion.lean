module

public import UnitaryCapacity.Capacity
public import UnitaryCapacity.Compound

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The finite Gram criterion as an operational sufficient condition.
The stationarity identity and pointwise residual inequalities are
specified separately. No strictness or injectivity is needed here. -/
namespace UnitaryCapacity.Criterion
open Operators Channel Stationary Transport Packing Frames Additivity
open Operational Filter Topology
open scoped ComplexOrder

variable {S : Type} [Fintype S] [DecidableEq S] {A E T : S → Type}
    [∀ t,Fintype (A t)] [∀ t,DecidableEq (A t)] [∀ t,Nonempty (A t)]
    [∀ t,Fintype (E t)] [∀ t,DecidableEq (E t)]
    [∀ t,Fintype (T t)] [∀ t,DecidableEq (T t)]

set_option maxHeartbeats 1200000 in
theorem product
    {K : ∀ t,E t → Matrix (A t) (A t) ℂ} {r : ∀ t,E t → ℝ}
    {D R V : ∀ t,Option (T t) → Matrix (A t) (A t) ℂ}
    (htp : ∀ t,∑ k,(K t k)ᴴ*K t k=1)
    (hθ : ∀ t,(R t none).PosSemidef) (ht : ∀ t,(R t none).trace=1)
    (hτ : ∀ t,(recv (K t) (R t none)).PosDef)
    (hr : ∀ t k,0 < r t k) (he : ∀ t,env (K t) (R t none)=spec (r t))
    (hs : ∀ t X,tangent (K t) (R t none) X=X.trace*(coherent (K t) (R t none):ℂ))
    (hcard : ∀ t,Fintype.card (Option (T t)) = Fintype.card (A t)^2)
    (hd : ∀ t i j,(D t i*R t j).trace = if i=j then 1 else 0)
    (hD : ∀ t i,(D t i).IsHermitian) (hR : ∀ t i,(R t i).IsHermitian)
    (hd₀ : ∀ t,D t none=1) (hv₀ : ∀ t,V t none=1)
    (hDP : ∀ t x,(signs (D t) x).PosSemidef)
    (hVP : ∀ t y,(signs (V t) y).PosSemidef)
    (hc : ∀ t i j,(V t j*recv (K t) (R t i)).trace=(centre i j:ℂ))
    (hb : ∀ t (w : Pair (T t) → ℝ),∃ b : ℂ,
      hsSq (synthesis (K t) (r t) (R t) (V t) w - b • root (r t)) ≤
      budget (fun i j => w (i,j))) :
    let L := prodK K
    let H := ∑ t,coherent (K t) (R t none)
    Q₁ L=H ∧ capacity L=H ∧ coherent L (tensor (fun t => R t none))=H ∧
    (∀ ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ,ρ.PosSemidef → ρ.trace=1 → coherent L ρ ≤ H) ∧
    (∀ x : ℝ,achievable L x ↔ 0 ≤ x ∧ x ≤ H) ∧
    ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(H+g) ≤ Real.log k →
      ∀ u : ℝ,feasible (power L n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
  intro L H
  have hz (t) : (env (K t) (R t none)).PosDef := by
    rw [he];exact Resolution.faithful (hr t)
  obtain ⟨hv,hg⟩ := Products.maximize (θ := fun t => R t none) htp hθ ht hτ hz hs
    (fun _ hp hn => Strip.product_comparison htp hτ hr he hcard hd hD hR hd₀ hv₀
      hDP hVP hc hb hp hn)
  have hq : Q₁ L=H := hg.csSup_eq
  have hx : ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(H+g) ≤ Real.log k →
      ∀ u : ℝ,feasible (power L n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
    refine Compound.exponential (θ := fun t => R t none) (r := r) htp ht hτ hr he hs ?_
    intro n _ K' r' Y ρ hp hn
    obtain ⟨_,_,_,hw,hW,htest⟩ :=
      finite_criterion (S := Fin n × S) (A := fun p => A p.2) (B := fun p => A p.2)
        (E := fun p => E p.2) (T := fun p => T p.2) (K := fun p => K p.2)
        (r := fun p => r p.2) (D := fun p => D p.2) (R := fun p => R p.2)
        (V := fun p => V p.2) (fun p => hr p.2) (fun p => he p.2)
        (fun p => hcard p.2) (fun p => hd p.2) (fun p => hD p.2) (fun p => hR p.2)
        (fun p => hd₀ p.2) (fun p => hv₀ p.2) (fun p => hDP p.2) (fun p => hVP p.2)
        (fun p => hc p.2) (fun p => hb p.2) hp hn
    exact ⟨_,hW,hw,htest⟩
  refine ⟨hq,?_,hv,fun ρ hp hn => hg.2 ⟨ρ,⟨hp,hn⟩,rfl⟩,?_,hx⟩
  · rw [← hq] at hx ⊢
    exact (Capacity.identify (prodK_tp htp) hx).1
  rw [← hq] at hx ⊢
  exact (Capacity.identify (prodK_tp htp) hx).2

end UnitaryCapacity.Criterion

