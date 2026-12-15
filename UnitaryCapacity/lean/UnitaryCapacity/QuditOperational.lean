module

public import UnitaryCapacity.PrivateBall
public import UnitaryCapacity.QuditDistance
public import UnitaryCapacity.QuditValue

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Arbitrary-dimensional depolarization as a nontrivial application
of the unitarily centered theorem. The qubit certificate separately
gives a much larger range in dimension two. -/
namespace UnitaryCapacity.QuditOperational
open Channel Stationary Transport Optimization Distance Choi
open UnitaryCapacity.Complement Regularized Operational Additivity
open Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]
    [DecidableEq E] [Nonempty E]

theorem capacity_formula {K : E → Matrix A A ℂ} {t : ℝ}
    (hd : 2 ≤ Fintype.card A) (hl : 0 ≤ t) (hu : t ≤ 1)
    (ht : ∑ e,(K e)ᴴ*K e=1)
    (h : ∀ X,recv K X=((1-t:ℝ):ℂ) • X+(t:ℂ) • (X.trace • uniform A))
    (hb : t*(1-1/(Fintype.card A:ℝ)^2) ≤ 1/(10^10*(Fintype.card A:ℝ)^14)) :
    let d := (Fintype.card A:ℝ)
    let b := t/d^2
    let a := 1-t+b
    let q := Real.log d+a*Real.log a+(d^2-1)*(b*Real.log b)
    capacity K=q ∧ Q₁ K=q ∧ coherent K (uniform A)=q ∧
    (∀ n : ℕ,Q₁ (power K n)=n*q) ∧
    (0 < t → q < privateRate K ∧ 0 < coherentRate (other K)) ∧
    ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(q+g) ≤ Real.log k →
        ∀ u : ℝ,feasible (power K n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
  intro d b a q
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hn := QuditDistance.bound hd hl hu h
  have hi : (1 : Matrix A A ℂ)ᴴ*1=1 := by simp
  have hj : (1 : Matrix A A ℂ)*1ᴴ=1 := by simp
  have ht' : 0 ≤ t*(1-1/d^2) :=
    mul_nonneg hl (QuditEndpoint.slack (show 2 ≤ d by unfold d;exact_mod_cast hd)).1.le
  obtain ⟨W⟩ := BinarySite.supply hd ht hi hj ht' hb hn
  have hm : ∃! θ : Matrix A A ℂ,θ.PosSemidef ∧ θ.trace=1 ∧ coherent K θ=Q₁ K :=
    ⟨W.θ,⟨W.faithful.posSemidef,W.normalized,(SingleSite.optimized W).2.1⟩,
      fun X hx => (SingleSite.optimized W).2.2 _ hx.1 hx.2.1 hx.2.2⟩
  have he : Q₁ K=q := QuditValue.evaluated h hm
  have hc : capacity K=q := (LocalCapacity.identify W).1.trans he
  refine ⟨hc,he,QuditValue.at_uniform h,fun n => ?_,fun ht₀ => ?_,?_⟩
  · rw [(SingleSite.powers W n).1,he]
  · obtain ⟨hp,hp',_⟩ := (PrivateBall.unitary hd ht hi hj ht' hb hn).2.2.2
      (WhiteNoise.faithful ht₀ hu h)
    exact ⟨hc ▸ hp,hp'⟩
  rw [← he]
  exact LocalCapacity.exponential W

end UnitaryCapacity.QuditOperational

