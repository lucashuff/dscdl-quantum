module

public import GaussianActivationFull.ZooObstruction

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology ENNReal

variable {H K I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {d : ℕ}

open Quadrature
attribute [local instance] InnerProductSpace.complexToReal
variable {A B L M N : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (e : I → A) (u : J → B)
    (a : HilbertBasis L ℂ (standard e).Space)
    (b : HilbertBasis M ℂ (standard u).Space)
    (c : HilbertBasis N ℂ (standard u).op.Space)
    (ρ : Trace ((standard e).prod (standard u)).Space)

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
theorem bipartite_gaussian :
    GaussianState e u ρ ↔ GaussianLaw ((standard e).prod (standard u)) ρ := by
  let q := (WithLp.prodContinuousLinearEquiv 2 ℝ A B).toLinearEquiv
  constructor
  · rintro ⟨hp,V,d,h⟩
    refine ⟨V.reLin.compl₁₂ q.toLinearMap q.toLinearMap,d.comp q.toLinearMap,
      fun x y => V.re_comm _ _,hp,?_⟩
    intro x
    rw [h]
    change Complex.exp (-V (q x) (q x) / 2 + (d (q x):ℂ)*Complex.I) =
      Complex.exp (-((V (q x) (q x)).re:ℂ) / 2 + (d (q x):ℂ)*Complex.I)
    rw [V.real_self]
  rintro ⟨W,d,hw,hp,h⟩
  refine ⟨hp,(symmetricForm hw).pull q.symm.toLinearMap,d.comp q.symm.toLinearMap,?_⟩
  funext x
  exact h (q.symm x)

theorem covariance_ppt :
    GaussianLaw ((standard e).prod (standard u)) ρ ∧
      HasPPT (standard e) (standard u) a b c ρ ↔
    ∃ S : OneWay.PPTState A B, S.pair = ((standard e).prod (standard u)).symbol ρ := by
  rw [← bipartite_gaussian]
  refine Iff.trans ?_ (OneWay.gaussianPPT_iff e u
    (f := ((standard e).prod (standard u)).symbol ρ))
  constructor
  · exact fun h => (gaussian_ppt e u a b c ρ h.1).mp h.2
  intro h
  have ht := (state_iff ((standard e).prod (standard u)) _).mp h.2.1
  obtain ⟨σ,hσ,he⟩ := ht
  have hr : State ρ := ((standard e).prod (standard u)).injective he ▸ hσ
  have hg : GaussianState e u ρ := ⟨hr,h.1⟩
  exact ⟨hg,(gaussian_ppt e u a b c ρ hg).mpr h⟩

end GaussianActivation.Oscillator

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

omit [CompleteSpace K] in
/-- For every specified instrument, readout and purification. First the
transcript law and positive densities exist. The inequality holds for
*every* representation of these outcomes. -/
theorem instrument_bound {g : ((X.prod Y).prod Y.opp).V → ℂ}
    (hd : 0 < d) (hv : ‖v‖ = 1)
    (ha : Multiplicity C R.left V) (hb : Multiplicity D R.right W)
    (hz : Multiplicity (C.prod D) R Z)
    (he : OneWay.Extends X Y
      ((C.prod D).symbol ((marginal Z.toLinearIsometry).T (pure v v))) g) :
    (∃ (μ : Measure T) (σ : Fin d → T → Trace H), IsProbabilityMeasure μ ∧
      Outcomes C R.left V M v μ σ ∧ ∀ s, MeasurableSet s → μ.real s =
        ∑ i, (tr ((M.branch i s).T (dyad (V v) (V v)))).re) ∧
    ∀ (μ : Measure T) [IsProbabilityMeasure μ] (σ : Fin d → T → Trace H),
      Outcomes C R.left V M v μ σ →
        success D W P σ μ ≤ 1 / (d:ℝ) +
          integratedError (complement b Z.toLinearIsometry) σ μ := by
  refine ⟨outcomes C R.left V M v ha hv,?_⟩
  intro μ _ σ hs
  let A := hs.toEnsemble
  have hp := (reduced_purification _ Z hz v _).mpr ⟨hv,rfl⟩
  obtain ⟨B,hB⟩ := receiver_success D W P hb A
  have h := he.register_bound C.law D.law hp A.register B
  rw [hB,transcript_distance _ R Z hz b A hv hd] at h
  exact h

end KeyModel

end GaussianActivation.Oscillator

end
