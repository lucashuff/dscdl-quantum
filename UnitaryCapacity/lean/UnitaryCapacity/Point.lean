module

public import UnitaryCapacity.Bottleneck
public import UnitaryCapacity.RankTest
public import UnitaryCapacity.Transport

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Dimension one, including arbitrary Kraus families and all powers.
The upper bounds apply from the first use. -/
namespace UnitaryCapacity.Point
open Operators Channel Stationary Transport Additivity Operational GenerationCapacity
open Filter Topology
open scoped ComplexOrder

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    {K : E → Matrix A A ℂ}

omit [DecidableEq A] in
theorem state (hd : Fintype.card A=1) {ρ : Matrix A A ℂ} (ht : ρ.trace=1) :
    ρ=vecMulVec (fun _ => 1) (star (fun _ => 1)) := by
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hd
  have hh : ρ default default=1 := by simpa [Matrix.trace,Matrix.diag] using ht
  ext i j
  rw [Unique.eq_default i,Unique.eq_default j]
  simp [hh,vecMulVec]

theorem zero (hd : Fintype.card A=1) (ht : ∑ e,(K e)ᴴ*K e=1) : Q₁ K=0 := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ρ,⟨_,hρ⟩,he⟩ := (maximizing ht).1
  rw [← he,state hd hρ,RankTest.pure]

theorem unitary (hd : Fintype.card A=1) (ht : ∑ e,(K e)ᴴ*K e=1) :
    capacity K=0 ∧ generationCapacity K=0 ∧ Q₁ K=0 ∧ (∀ n : ℕ,Q₁ (power K n)=0) ∧
    (∀ R : ℝ,achievable K R ↔ R=0) ∧
    ∀ g : ℝ,∀ n k : ℕ,0 < k → (n:ℝ)*g ≤ Real.log k →
      (∀ u : ℝ,feasible (power K n) k u → u ≤ Real.exp (-((n:ℝ)*(2*g)))) ∧
      (∀ u : ℝ,generates (power K n) k u → u ≤ Real.exp (-((n:ℝ)*g))) := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hh : ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(0+g) ≤ Real.log k →
        ∀ u : ℝ,feasible (power K n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
    intro g hg
    refine ⟨2*g,by positivity,Eventually.of_forall fun n k hk hr => ?_⟩
    exact (Bottleneck.powers ht (g := g) n k hk (by simpa [hd] using hr)).1
  have hq := equality_of_rates (fun R hR h => (h.not_ge hR).elim) (zero_achievable ht) hh
  refine ⟨hq,(GenerationCapacity.equal ht).trans hq,zero hd ht,?_,?_,?_⟩
  · intro n
    exact zero (A := Fin n → A) (by simp [hd]) (prodK_tp (fun _ => ht))
  · intro R
    exact ⟨fun h => le_antisymm (achievable_le hh h) h.1,
      fun he => he.symm ▸ zero_achievable ht⟩
  intro g n k hk hr
  exact Bottleneck.powers ht n k hk (by simpa [hd] using hr)

end UnitaryCapacity.Point

