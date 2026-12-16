module

public import GaussianActivation.StateTests

@[expose] public section
noncomputable section

/-! # One-way secret key for Gaussian PPT states

Proposition 2.1. Start with the ordinary and partially transposed
normalized characteristic tests. The three-point argument recovers
both covariance inequalities. Complex Gram projection and a real
coupling give the extension, preserving the sender in both marginals.
The simulator works in any purifying representation. A positive
expectation on bounded weakly measurable fields describes the joint
classical and quantum output of the sender. Its constant observables
have the original receiver and purifier marginal. This relaxation
includes arbitrary measurable transcripts and needs no conditioning
on individual transcript values. See the theorem guide for the
trace-class interpretation and for the parallel ensemble formulation.
-/

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Filter
open scoped Topology ENNReal

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]

variable {I J : Type} [Fintype I] [Fintype J] (e : I → A) (u : J → B)
    {f : A × B → ℂ}

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

namespace GaussianPPT
variable (h : GaussianPPT e u f)
include h

/-- Gaussian state test formulation of the extension on all block lengths. -/
theorem extension (n : ℕ) :
    (∃ g, Extends (copies (modes e) n) (copies (modes u) n)
      (iid (modes e) (modes u) f n) g) ∧
    (∃ g, Extends (copies (modes u) n) (copies (modes e) n)
      (iid (modes u) (modes e) (fun p => f (p.2,p.1)) n) g) := by
  obtain ⟨S,rfl⟩ := h.covariance e u
  exact ⟨S.block_extension e u n,S.reverse_extension e u n⟩

/-- Proposition 2.1 in both directions. The two implications quantify
over their own protocol, including the public measurable space. -/
theorem finite_block (n d : ℕ) (ε δ : ℝ) :
    (Attains (modes e) (modes u) f n d ε δ → 1 - ε ≤ 1 / (d : ℝ) + δ) ∧
    (Attains (modes u) (modes e) (fun p => f (p.2,p.1)) n d ε δ →
      1 - ε ≤ 1 / (d : ℝ) + δ) := by
  obtain ⟨S,rfl⟩ := h.covariance e u
  exact ⟨S.forward_bound e u,S.reverse_bound e u⟩

/-- Even a sequence choosing a different one-way direction at
different block lengths must eventually have a singleton alphabet. -/
theorem eventually_one (n d : ℕ → ℕ) (ε δ : ℕ → ℝ)
    (ha : ∀ i, Attains (modes e) (modes u) f (n i) (d i) (ε i) (δ i) ∨
      Attains (modes u) (modes e) (fun p => f (p.2,p.1)) (n i) (d i) (ε i) (δ i))
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ i in atTop, d i = 1 := by
  refine vanishing (fun i => (ha i).elim And.left And.left) (fun i => ?_) hε hδ
  have hb := h.finite_block e u (n i) (d i) (ε i) (δ i)
  exact (ha i).elim hb.1 hb.2

theorem one_way_zero :
    keyRate (modes e) (modes u) f = 0 ∧
    keyRate (modes u) (modes e) (fun p => f (p.2,p.1)) = 0 := by
  obtain ⟨S,rfl⟩ := h.covariance e u
  exact S.one_way_zero e u

end GaussianPPT

end GaussianActivation.OneWay
end
