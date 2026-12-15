module

public import UnitaryCapacity.Site
public import UnitaryCapacity.Strict

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Simultaneous optimization and uniqueness for mixed finite products
from the local witnesses. No product assumption on the competing state. -/
namespace UnitaryCapacity.LocalProducts
open Operators Channel Context Expect Site Stationary Spectral Products Transport
open scoped ComplexOrder

attribute [local instance] Witness.finI Witness.finY Witness.finF
  Witness.decI Witness.decY Witness.decF Witness.neY

variable {S : Type} [Fintype S] [DecidableEq S] {A E : S → Type}
    [∀ s,Fintype (A s)] [∀ s,DecidableEq (A s)] [∀ s,Nonempty (A s)]
    [∀ s,Fintype (E s)] {K : Family E A} {h : S → ℝ}

theorem comparison (W : ∀ s,Witness (K s) (h s))
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace=1) :
    let L := prodK (E := fun s => (W s).F) (fun s => (W s).L)
    let θ := tensor (fun s => (W s).θ)
    rel (env L ρ) (env L θ) ≤ rel (recv L ρ) (recv L θ) ∧
    (ρ ≠ θ → coherent L ρ < (tangent L θ ρ).re) := by
  intro L θ
  let Y := fun s => (W s).Y
  let V : Family Y A := fun s => (W s).V
  let r := prodR (E := fun s => (W s).F) (fun s => (W s).r)
  have hc := Site.comparison W hp ht
  obtain ⟨f,hf,hw,hs,_,_⟩ := hc
  have hu := Filters.total (V := V) (fun s => (W s).total)
  have hv := Filters.definite (V := V) (fun s => (W s).definite)
  have hq (y) : 0 < (recv L θ * FilterGram.measure V y).trace.re := by
    unfold L θ
    rw [recv_tensor,Filters.uniform (V := V)
      (τ := fun s => recv (W s).L (W s).θ) (fun s => (W s).uniform)]
    exact inv_pos.mpr Filters.size_pos
  have hr (i) : 0 < r i := Finset.prod_pos fun s _ => (W s).weights _
  have he : env L θ=spec r := by
    unfold L θ r
    rw [env_tensor,spec_tensor]
    exact congrArg tensor (funext fun s => (W s).diagonal)
  have hy : (recv L θ).PosDef := by
    unfold L θ
    rw [recv_tensor]
    exact Regroup.positive (fun s => (W s).receiver)
  have htp := prodK_tp (E := fun s => (W s).F) (K := fun s => (W s).L)
    (fun s => (W s).tp)
  have htr : θ.trace=1 := by unfold θ; rw [tensor_trace]; simp [fun s => (W s).normalized]
  have hw' : (∑ y,(recv L θ * FilterGram.measure V y).trace.re*(f y)⁻¹^2)=1 := by
    unfold L θ
    rw [recv_tensor]
    exact hw
  constructor
  · rw [he]
    exact (Strip.fixed_null htp hp ht hy hr (fun y => (hv y).posSemidef) hu hq hf hw' hs).2
  intro hne
  have hi : Function.Injective (recv L) :=
    Strict.joint_injective (K := fun s => (W s).L) (E := fun s => (W s).F)
      (fun s => (W s).surjective)
  exact Strict.strict_upper htp htr hp ht hy hr he hv hu hq hf hw' hs (hi.ne hne)

variable [∀ s,DecidableEq (E s)]

theorem optimal (W : ∀ s,Witness (K s) (h s)) :
    let θ := tensor (fun s => (W s).θ)
    θ.PosDef ∧ θ.trace=1 ∧ coherent (prodK K) θ=∑ s,h s ∧
    ∀ ρ : Matrix (Tuple A) (Tuple A) ℂ,ρ.PosSemidef → ρ.trace=1 → ρ ≠ θ →
      coherent (prodK K) ρ < ∑ s,h s := by
  intro θ
  let F := fun s => (W s).F
  let L : Family F A := fun s => (W s).L
  have ht : θ.trace=1 := by unfold θ;rw [tensor_trace];simp [fun s => (W s).normalized]
  have hp : θ.PosDef := Regroup.positive fun s => (W s).faithful
  have he (s) : (env (L s) (W s).θ).PosDef := by
    unfold L
    rw [(W s).diagonal]
    exact Resolution.faithful (W s).weights
  have ha {X : Matrix (Tuple A) (Tuple A) ℂ} (hx : X.PosSemidef) :
      coherent (prodK K) X=coherent (prodK L) X :=
    prod_aligned (U := fun s => (W s).U) (fun s => (W s).left)
      (fun s => (W s).right) (fun s => (W s).aligned) hx
  have hv (X : Matrix (Tuple A) (Tuple A) ℂ) (hx : X.trace=1) :
      (tangent (prodK L) θ X).re=∑ s,h s := by
    have e := product_tangent (K := L) (θ := fun s => (W s).θ) (fun s => (W s).tp)
      (fun s => (W s).receiver) he (fun s => (W s).stationarity) X
    rw [hx,one_mul] at e
    rw [e,Complex.ofReal_re]
    exact Finset.sum_congr rfl fun s _ => (W s).at_ref
  refine ⟨hp,ht,?_,fun ρ hρ hn hne => ?_⟩
  · rw [ha hp.posSemidef,← tangent_at,hv θ ht]
  rw [ha hρ,← hv ρ hn]
  exact (comparison W hρ hn).2 hne

theorem optimized (W : ∀ s,Witness (K s) (h s)) :
    Q₁ (prodK K)=∑ s,h s ∧
    (∀ ρ : Matrix (Tuple A) (Tuple A) ℂ,ρ.PosSemidef → ρ.trace=1 →
      coherent (prodK K) ρ ≤ ∑ s,h s) ∧
    ∃! ρ : Matrix (Tuple A) (Tuple A) ℂ,ρ.PosSemidef ∧ ρ.trace=1 ∧
      coherent (prodK K) ρ=Q₁ (prodK K) := by
  let θ := tensor (fun s => (W s).θ)
  obtain ⟨hp,ht,hv,hu⟩ := optimal W
  have hm (ρ : Matrix (Tuple A) (Tuple A) ℂ) (hρ : ρ.PosSemidef) (hn : ρ.trace=1) :
      coherent (prodK K) ρ ≤ ∑ s,h s := by
    by_cases he : ρ=θ
    · subst ρ; exact hv.le
    exact (hu ρ hρ hn he).le
  have he := Transport.value (K := prodK K) hp.posSemidef ht
    (fun ρ hρ hn => (hm ρ hρ hn).trans_eq hv.symm)
  rw [he,hv]
  refine ⟨rfl,hm,θ,⟨hp.posSemidef,ht,hv⟩,?_⟩
  rintro ρ ⟨hρ,hn,heq⟩
  by_contra hne
  exact (hu ρ hρ hn hne).ne heq

end UnitaryCapacity.LocalProducts

