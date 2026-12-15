module

public import UnitaryCapacity.IID
public import UnitaryCapacity.BallConverse

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exact capacity in the diamond ball. Both directions are operational:
for all large block lengths, the direct part supplies codes and the
converse controls every allowed code. -/
namespace UnitaryCapacity.Capacity
open Operators Channel Additivity Coding Operational Transport Distance
open scoped ComplexOrder Matrix.Norms.L2Operator
open Filter Topology

variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]

omit [DecidableEq E] in
theorem closed {K : E → Matrix A A ℂ} {H : ℝ}
    (hd : ∀ R : ℝ, 0 ≤ R → R < H → achievable K R)
    (hz : achievable K 0) (hH : 0 ≤ H) :
    achievable K H := by
  refine ⟨hH,fun ε hε => ?_⟩
  rcases le_total H (ε/2) with h|h
  · filter_upwards [hz.2 (ε/2) (half_pos hε)] with n hn
    obtain ⟨k,hk,hr,hf⟩ := hn
    obtain ⟨f,g,C,D,hc,hD,hF⟩ := hf
    exact ⟨k,hk,(mul_le_mul_of_nonneg_left (by linarith : H-ε ≤ 0-ε/2)
      (Nat.cast_nonneg n)).trans hr,f,g,C,D,hc,hD,(by linarith : 1-ε ≤ 1-ε/2).trans hF⟩
  · have ht := hd (H-ε/2) (sub_nonneg.mpr h) (sub_lt_self _ (half_pos hε))
    filter_upwards [ht.2 (ε/2) (half_pos hε)] with n hn
    obtain ⟨k,hk,hr,hf⟩ := hn
    obtain ⟨f,g,C,D,hc,hD,hF⟩ := hf
    rw [show H-ε/2-ε/2=H-ε by ring] at hr
    exact ⟨k,hk,hr,f,g,C,D,hc,hD,(by linarith : 1-ε ≤ 1-ε/2).trans hF⟩

theorem identify [Nonempty A] {K : E → Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1)
    (hc : ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(Q₁ K+g) ≤ Real.log k →
      ∀ u : ℝ,feasible (power K n) k u → u ≤ Real.exp (-((n:ℝ)*c))) :
    capacity K=Q₁ K ∧ ∀ R : ℝ,achievable K R ↔ 0 ≤ R ∧ R ≤ Q₁ K := by
  have hz := zero_achievable ht
  have hd := IID.single_letter ht
  refine ⟨equality_of_rates hd hz hc,fun R => ⟨fun h => ⟨h.1,achievable_le hc h⟩,?_⟩⟩
  rintro ⟨hR,hq⟩
  rcases hq.eq_or_lt with h|h
  · rw [h]
    exact closed hd hz (achievable_le hc hz)
  · exact hd R hR h

theorem unitary {K : E → Matrix A A ℂ} {U : Matrix A A ℂ} {δ : ℝ}
    (hd : 2 ≤ Fintype.card A) (ht : ∑ i,(K i)ᴴ*K i=1)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hδ : 0 ≤ δ)
    (hb : δ ≤ 1/(10^10*(Fintype.card A:ℝ)^14)) (hn : diamondAtMost K U δ) :
    capacity K=Q₁ K ∧
    (∀ R : ℝ,achievable K R ↔ 0 ≤ R ∧ R ≤ Q₁ K) ∧
    (∀ n : ℕ,Q₁ (power K n)=n*Q₁ K) ∧
    ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(Q₁ K+g) ≤ Real.log k →
      ∀ (F G : Type) [Fintype F] [Fintype G]
        (C : F → Matrix (Fin n → A) (Fin k) ℂ) (D : G → Matrix (Fin k) (Fin n → A) ℂ),
        (∑ i,(C i)ᴴ*C i=1) → (∑ j,(D j)ᴴ*D j=1) →
        fidelity (power K n) C D ≤ Real.exp (-((n:ℝ)*c)) := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hc := BallConverse.exponential hd ht hu hu' hδ hb hn
  obtain ⟨hQ,hR⟩ := identify ht hc
  refine ⟨hQ,hR,fun n => (tensor_powers hd ht hu hu' hδ hb hn n).1,fun g hg => ?_⟩
  obtain ⟨c,hc',he⟩ := hc g hg
  refine ⟨c,hc',he.mono ?_⟩
  intro n h k hk hr F G _ _ C D hC hD
  exact h k hk hr _ (Operational.reindex hC hD le_rfl)

end UnitaryCapacity.Capacity

