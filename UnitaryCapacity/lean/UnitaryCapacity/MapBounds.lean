module

public import UnitaryCapacity.PurifiedInfo
public import UnitaryCapacity.SignalRates
public import UnitaryCapacity.GenerationCapacity
public import UnitaryCapacity.LocalCapacity

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Channel statements that eliminate all representation choices,
including those of the encoder and decoder. -/
namespace UnitaryCapacity.MapBounds
open Operators Channel Stationary Choi ParallelMap PurifiedInfo SignalRates
open Filter Topology Additivity Operational Coding Site
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {A E : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype E]

theorem overlap {K : E → Matrix A A ℂ} (ht : ∑ i,(K i)ᴴ*K i=1)
    {H : ℝ} (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*H ≤ Real.log k →
      ∀ u : ℝ,feasible (power K n) k u → u ≤ Real.exp (-((n:ℝ)*c))) :
    ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*H ≤ Real.log k →
      ∀ D : Matrix (Fin n → A) (Fin n → A) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ,
        (choi D).PosSemidef → (∀ X,(D X).trace=X.trace) →
        (∀ C : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin n → A) (Fin n → A) ℂ,
          (choi C).PosSemidef → (∀ X,(C X).trace=X.trace) →
          (bell (Fin k)*amplify (D.comp ((repeated (recvL K) n).comp C)) (Fin k)
            (bell (Fin k))).trace.re ≤ Real.exp (-((n:ℝ)*c))) ∧
        ∀ Y : Matrix ((Fin n → A) × Fin k) ((Fin n → A) × Fin k) ℂ,
          Y.PosSemidef → Y.trace=1 →
          (bell (Fin k)*amplify D (Fin k)
            (amplify (repeated (recvL K) n) (Fin k) Y)).trace.re ≤ Real.exp (-((n:ℝ)*c)) := by
  obtain ⟨c,hc,he⟩ := Generation.exponential ht H h
  refine ⟨c,hc,he.mono ?_⟩
  intro n hn k hk hr D hd htd
  rw [copies]
  constructor
  · intro C hC htC
    have hf := (Primal.feasible_iff (K := power K n) hk _).mpr ⟨C,D,hC,htC,hd,htd,le_rfl⟩
    obtain ⟨a,L,X,hL,hX,htr,hu⟩ := GenerationCapacity.from_encoder hk hf
    exact hu.trans (hn k hk hr (Fin a) L hL X hX htr)
  · obtain ⟨L,rfl⟩ := Choi.represent hd
    rw [amplified,amplified]
    exact hn k hk hr _ L (trace_preserving htd)

variable [DecidableEq E] {K : E → Matrix A A ℂ} {u : ℝ}

theorem single (W : Witness K u) :
    optimum (recvL K)=u ∧ information (recvL K) W.θ=u ∧
    ∀ X : Matrix A A ℂ,X.PosSemidef → X.trace=1 →
      (information (recvL K) X=u ↔ X=W.θ) := by
  obtain ⟨ha,hb,hc⟩ := SingleSite.optimized W
  rw [identify,evaluate _ W.faithful.posSemidef]
  refine ⟨ha,hb,fun X hp ht => ?_⟩
  rw [evaluate _ hp]
  exact ⟨hc X hp ht,fun hx => by rw [hx,hb]⟩

theorem powers (W : Witness K u) (n : ℕ) :
    let T := tensor (S := Fin n) (A := fun _ => A) (B := fun _ => A) (fun _ => W.θ)
    let Ψ := repeated (recvL K) n
    optimum Ψ=n*u ∧ T.PosDef ∧ T.trace=1 ∧ information Ψ T=n*u ∧
    ∀ X : Matrix (Fin n → A) (Fin n → A) ℂ,X.PosSemidef → X.trace=1 →
      X ≠ T → information Ψ X < n*u := by
  intro T Ψ
  have hh := LocalProducts.optimal (S := Fin n) (A := fun _ => A)
    (E := fun _ => E) (K := fun _ => K) (h := fun _ => u) (fun _ => W)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  obtain ⟨hp,ht,hv,hs⟩ := hh
  unfold Ψ
  rw [copies,identify,evaluate _ hp.posSemidef]
  refine ⟨(SingleSite.powers W n).1,hp,ht,hv,fun X hx ht' he => ?_⟩
  rw [evaluate _ hx]
  exact hs X hx ht' he

end UnitaryCapacity.MapBounds
