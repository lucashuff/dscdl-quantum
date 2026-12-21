module

public import GaussianActivationFull.OutcomeUniqueness

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology ENNReal

variable {H K I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {d : ℕ}

namespace KeyModel

variable {X Y : System} {A B L F T : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B) [MeasurableSpace T]
    (R : Regular (X.prod Y) H) (v : H)
    (V : H ≃ₗᵢ[ℂ] Tensor I C.Space) (W : H ≃ₗᵢ[ℂ] Tensor J D.Space)
    (Z : H ≃ₗᵢ[ℂ] Tensor L (C.prod D).Space)
    (b : HilbertBasis F ℂ (C.prod D).Space)
    (M : Instrument C.Space K d T) (P : POVM D.Space d T)

lemma marginal_id (ρ : Trace (Tensor I H)) :
    (marginal (LinearIsometryEquiv.refl ℂ (Tensor I H)).toLinearIsometry).T ρ = reduce ρ := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  rw [marginal_eval,reduce_eval]
  refine congrArg ρ.val ?_
  apply ContinuousLinearMap.ext
  intro x
  rw [compress_equiv]
  rfl

omit [CompleteSpace K] in
set_option maxHeartbeats 480000 in
/-- The state space is AB tensored with the purifying space in an arbitrary
basis. No cyclicity or Schmidt rank assumption is needed. -/
theorem every_purification
    (ξ : Tensor L (C.prod D).Space) (hd : 0 < d) (hv : ‖ξ‖ = 1)
    {g : ((X.prod Y).prod Y.opp).V → ℂ}
    (he : OneWay.Extends X Y ((C.prod D).symbol (reduce (pure ξ ξ))) g) :
    let U := lifts L (C.prod D).weyl
    let Z := LinearIsometryEquiv.refl ℂ (Tensor L (C.prod D).Space)
    ∃ (I J : Type) (V : Tensor L (C.prod D).Space ≃ₗᵢ[ℂ] Tensor I C.Space)
      (W : Tensor L (C.prod D).Space ≃ₗᵢ[ℂ] Tensor J D.Space),
      Multiplicity C U.left V ∧ Multiplicity D U.right W ∧
      (∃ (μ : Measure T) (σ : Fin d → T → Trace (Tensor L (C.prod D).Space)),
        IsProbabilityMeasure μ ∧ Outcomes C U.left V M ξ μ σ ∧ ∀ s, MeasurableSet s →
          μ.real s = ∑ i, (tr ((M.branch i s).T (dyad (V ξ) (V ξ)))).re) ∧
      ∀ (μ : Measure T) [IsProbabilityMeasure μ] (σ : Fin d → T → Trace (Tensor L (C.prod D).Space)),
        Outcomes C U.left V M ξ μ σ → success D W P σ μ ≤ 1 / (d:ℝ) +
          integratedError (complement b Z.toLinearIsometry) σ μ := by
  intro U Z
  have hz : Multiplicity (C.prod D) U Z := fun _ _ => rfl
  obtain ⟨I,V,hV⟩ := multiplicity C U.left
  obtain ⟨J,W,hW⟩ := multiplicity D U.right
  refine ⟨I,J,V,W,hV,hW,?_⟩
  have hρ : (marginal Z.toLinearIsometry).T (pure ξ ξ) = reduce (pure ξ ξ) := marginal_id _
  rw [← hρ] at he
  exact instrument_bound C D U ξ V W Z b M P hd hv hV hW hz he

end KeyModel

end GaussianActivation.Oscillator

end
