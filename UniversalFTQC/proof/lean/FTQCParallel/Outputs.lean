module
public import FTQCParallel.Outputs.Lookup
public import FTQCParallel.Outputs.Rates
public import FTQCParallel.Entropy.Realized
public import FTQCParallel.Entropy.Rates

/-! The two actual ensembles for G, before the choice of competing hardware.
The machine-specific exceptions retain exponentially small cardinality and
a positive lower bound on conditional weight on expensive paths. -/
@[expose] public section
noncomputable section
namespace FTQC.Outputs
open FTQCParallel.Entropy
open scoped Classical BigOperators

variable {W : Type} [Fintype W] [DecidableEq W] {K c p L d : ℕ} {ε : ℝ}

def TestedFamily (P : Set (W → ℂ)) (p K c : ℕ) (ε : ℝ) : Prop :=
  ∃ E : Ensemble W, InFamily E P ∧ Budget E.F p E.k ∧ K ≤ c*E.k ∧
    PhysicalLaw E K c ε ∧ MenuLaw E K c ε

theorem tested_family {P : Set (W → ℂ)} (h : Achieves P p K c)
    (nn : 0 ≤ ε) (a : Capacity.tol p ≤ 1-ε) : TestedFamily P p K c ε := by
  obtain ⟨E,inside,b,pay⟩ := h
  exact ⟨E,inside,b,pay,site_layers E b pay nn a⟩

theorem both_families (hl : threshold p ≤ L) (hd : 1 ≤ d)
    (nn : 0 ≤ ε) (a : Capacity.tol p ≤ 1-ε) :
    TestedFamily (States L (d+1)) p (stateRate L d) (baseC p) ε ∧
    TestedFamily (Permutations L d) p (permRate L d) (permC p) ε := by
  obtain ⟨s,t⟩ := realized hl hd
  exact ⟨tested_family s nn a,tested_family t nn a⟩

/-- Uniform in logical depth. The finite scales use floor log₂, with the
real base-two scales at most twice as large. -/
theorem physical_G (nn : 0 ≤ ε) (lt : ε < 1) :
    ∃ p : ℕ, Capacity.tol p ≤ 1-ε ∧
    ∀ L d : ℕ, max 2 (threshold p) ≤ L → 1 ≤ d →
      TestedFamily (States L (d+1)) p (stateRate L d) (baseC p) ε ∧
      TestedFamily (Permutations L d) p (permRate L d) (permC p) ε ∧
      scale L d (2^L) ≤ 2*(stateRate L d : ℝ) ∧
      scale L d (L*2^L) ≤ 2*(permRate L d : ℝ) := by
  obtain ⟨p,a⟩ := dyadic lt
  refine ⟨p,a,?_⟩
  intro L d h hd
  obtain ⟨hl,t⟩ := max_le_iff.mp h
  obtain ⟨s,r⟩ := both_families t hd nn a
  exact ⟨s,r,compare_scale hl d _,compare_scale hl d _⟩

end FTQC.Outputs
end
