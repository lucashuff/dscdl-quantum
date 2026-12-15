module

public import UnitaryCapacity.MapBounds
public import UnitaryCapacity.DiamondResult
public import UnitaryCapacity.BinarySite

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The unitary ball entirely in linear maps. The conclusion refers to
the purifying reference, matrix-unit tensor product and sequences of
Choi-positive encoder and decoder maps. -/
namespace UnitaryCapacity.DirectMap
open Operators Channel Stationary Site Choi DiamondResult
open PurifiedInfo ParallelMap SignalRates Filter Topology Coding
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ} {U : Matrix A A ℂ}

theorem local_data
    (hd : 2 ≤ Fintype.card A)
    (hc : (choi Φ).PosSemidef) (ht : ∀ X,(Φ X).trace=X.trace)
    (hu : Uᴴ*U=1) (hv : U*Uᴴ=1)
    (hb : halfDistance Φ U ≤ 1/(10^10*(Fintype.card A:ℝ)^14)) :
    ∃ K : A × A → Matrix A A ℂ,Φ=recvL K ∧ Nonempty (Witness K (optimum Φ)) := by
  obtain ⟨K,rfl,hK⟩ := Choi.kraus.mp ⟨cp_iff.mpr hc,ht⟩
  have hδ := (bounds hK hu).1
  refine ⟨K,rfl,?_⟩
  rw [identify]
  exact BinarySite.supply hd hK hu hv hδ hb ((exact_test hK hu hδ).mp le_rfl)

set_option maxHeartbeats 1600000 in
theorem unitary
    (hd : 2 ≤ Fintype.card A)
    (hc : (choi Φ).PosSemidef) (ht : ∀ X,(Φ X).trace=X.trace)
    (hu : Uᴴ*U=1) (hv : U*Uᴴ=1)
    (hb : halfDistance Φ U ≤ 1/(10^10*(Fintype.card A:ℝ)^14)) :
    let H := optimum Φ
    sSup (rates Φ)=H ∧ rates Φ=Set.Icc 0 H ∧ IsGreatest (rates Φ) H ∧
    (∃ θ : Matrix A A ℂ,θ.PosDef ∧ θ.trace=1 ∧ information Φ θ=H ∧
      (∀ X : Matrix A A ℂ,X.PosSemidef → X.trace=1 → (information Φ X=H ↔ X=θ)) ∧
      ∀ n : ℕ,
        let T := tensor (S := Fin n) (A := fun _ => A) (B := fun _ => A) (fun _ => θ)
        let Ψ := repeated Φ n
        optimum Ψ=n*H ∧ T.PosDef ∧ T.trace=1 ∧ information Ψ T=n*H ∧
        ∀ X : Matrix (Fin n → A) (Fin n → A) ℂ,X.PosSemidef → X.trace=1 →
          X ≠ T → information Ψ X < n*H) ∧
    ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(H+g) ≤ Real.log k →
      ∀ D : Matrix (Fin n → A) (Fin n → A) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ,
        (choi D).PosSemidef → (∀ X,(D X).trace=X.trace) →
        (∀ C : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin n → A) (Fin n → A) ℂ,
          (choi C).PosSemidef → (∀ X,(C X).trace=X.trace) →
          (bell (Fin k)*amplify (D.comp ((repeated Φ n).comp C)) (Fin k)
            (bell (Fin k))).trace.re ≤ Real.exp (-((n:ℝ)*c))) ∧
        ∀ Y : Matrix ((Fin n → A) × Fin k) ((Fin n → A) × Fin k) ℂ,
          Y.PosSemidef → Y.trace=1 →
          (bell (Fin k)*amplify D (Fin k)
            (amplify (repeated Φ n) (Fin k) Y)).trace.re ≤ Real.exp (-((n:ℝ)*c)) := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨K,rfl,⟨W⟩⟩ := local_data hd hc ht hu hv hb
  intro H
  obtain ⟨hq,_,hr⟩ := LocalCapacity.identify W
  obtain ⟨hs,hg⟩ := interval W.tpK hr
  obtain ⟨_,hv',ht'⟩ := MapBounds.single W
  exact ⟨(SignalRates.value W.tpK).trans hq,hs,hg,
    ⟨W.θ,W.faithful,W.normalized,hv',ht',MapBounds.powers W⟩,
    fun g hg' => MapBounds.overlap W.tpK (LocalCapacity.exponential W g hg')⟩

end UnitaryCapacity.DirectMap
