module

public import UnitaryCapacity.Strong
public import UnitaryCapacity.Regroup

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Repeated use of a fixed finite product. Each block filter is
applied to a single state on the entire flattened set of sites. -/
namespace UnitaryCapacity.Compound
open Operators Channel Spectral Stationary Transport Resolution Distance
open Operational Additivity Frames
open scoped ComplexOrder Matrix.Norms.L2Operator
open Filter Topology

variable {S : Type} [Fintype S] [DecidableEq S] {A E : S → Type}
    [∀ t,Fintype (A t)] [∀ t,Fintype (E t)] [∀ t,DecidableEq (A t)]
    [∀ t,DecidableEq (E t)] [DecidableEq (∀ t,A t)] [DecidableEq (∀ t,E t)]

set_option maxHeartbeats 1400000 in
theorem exponential {K : ∀ t,E t → Matrix (A t) (A t) ℂ}
    {θ : ∀ t,Matrix (A t) (A t) ℂ} {r : ∀ t,E t → ℝ}
    (ht : ∀ t,∑ e,(K t e)ᴴ*K t e=1)
    (hn : ∀ t,(θ t).trace=1) (hy : ∀ t,(recv (K t) (θ t)).PosDef)
    (hr : ∀ t e,0 < r t e) (hz : ∀ t,env (K t) (θ t)=spec (r t))
    (hs : ∀ t X,tangent (K t) (θ t) X=X.trace * (coherent (K t) (θ t):ℂ))
    (hf : ∀ n : ℕ,0 < n →
      let L := prodK (S := Fin n × S) (A := fun p => A p.2) (B := fun p => A p.2)
        (E := fun p => E p.2) (fun p => K p.2)
      let R := prodR (S := Fin n × S) (E := fun p => E p.2) (fun p => r p.2)
      let Y := tensor (S := Fin n × S) (A := fun p => A p.2) (B := fun p => A p.2)
        (fun p => recv (K p.2) (θ p.2))
      ∀ X : Matrix ((p : Fin n × S) → A p.2) ((p : Fin n × S) → A p.2) ℂ,
        X.PosSemidef → X.trace=1 →
      ∃ W : Matrix ((p : Fin n × S) → A p.2) ((p : Fin n × S) → A p.2) ℂ,
        W.PosDef ∧ hsSq (weighted L R X W) ≤ 1 ∧
        ∀ T : Matrix ((p : Fin n × S) → A p.2) ((p : Fin n × S) → A p.2) ℂ,
          T.IsHermitian → T*T=Y → (T*W⁻¹*T*W⁻¹).trace.re ≤ 1)
    (g : ℝ) (hg : 0 < g) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, 0 < k → (n:ℝ)*((∑ t,coherent (K t) (θ t))+g) ≤ Real.log k →
      ∀ u : ℝ, feasible (power (prodK K) n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
  classical
  have hY : (recv (prodK K) (tensor θ)).PosDef := by
    rw [recv_tensor]
    exact Regroup.positive hy
  have hZ (t) : (env (K t) (θ t)).PosDef := by rw [hz]; exact faithful (hr t)
  have hR (e) : 0 < prodR r e := Finset.prod_pos fun _ _ => hr _ _
  have hE : env (prodK K) (tensor θ)=spec (prodR r) := by
    simp only [env_tensor,hz,spec_tensor]
  have hN : (tensor θ).trace=1 := by simp only [tensor_trace,hn,Finset.prod_const_one]
  refine Strong.exponential (prodK_tp ht) hN hY hR hE (Products.product_tangent ht hy hZ hs) ?_ g hg
  intro n h X hx hx'
  rw [recv_tensor]
  exact Regroup.transfer (Regroup.flatten (Fin n) A) (Regroup.flatten (Fin n) E)
    (Regroup.repeat_K K) (Regroup.repeat_r r)
    (Regroup.repeat_tensor (Fin n) (fun t => recv (K t) (θ t))) (hf n h) X hx hx'

omit [(t : S) → DecidableEq (E t)] [DecidableEq ((t : S) → E t)] in
theorem align {F : S → Type} [∀ t,Fintype (F t)]
    {K : ∀ t,E t → Matrix (A t) (A t) ℂ}
    {L : ∀ t,F t → Matrix (A t) (A t) ℂ}
    {U : ∀ t,Matrix (A t) (A t) ℂ}
    (hu : ∀ t,(U t)ᴴ*U t=1) (hu' : ∀ t,U t*(U t)ᴴ=1)
    (he : ∀ t, recv (rotate (U t) (K t))=recv (L t))
    {H g : ℝ}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, 0 < k → (n:ℝ)*(H+g) ≤ Real.log k →
      ∀ u : ℝ, feasible (power (prodK L) n) k u → u ≤ Real.exp (-((n:ℝ)*c))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, 0 < k → (n:ℝ)*(H+g) ≤ Real.log k →
      ∀ u : ℝ, feasible (power (prodK K) n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
  obtain ⟨c,hc,hb⟩ := h
  obtain ⟨hv,hv'⟩ := unitary_tensor hu hu'
  have hL : recv (rotate (tensor U) (prodK K))=recv (prodK L) := by
    rw [prod_rotate]
    exact prod_recv_eq he
  refine ⟨c,hc,hb.mono fun n hn k hk hr u hf => hn k hk hr u ?_⟩
  exact (powers_aligned hv hv' hL n hk u).mp hf

end UnitaryCapacity.Compound

