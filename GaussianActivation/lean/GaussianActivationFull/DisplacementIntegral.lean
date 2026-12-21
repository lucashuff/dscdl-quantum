module

public import GaussianActivationFull.NumberGraph

@[expose] public section
noncomputable section

namespace GaussianActivation.Sensitivity.Noise
open Boson Oscillator MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate TraceTopology ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (D : Noise B) (N : Gaussian A B) (e : I → A) (u : J → B)

def sample (ρ : Trace (standard u).Space) (t : ℝ) (z : ClassicalSpace B) :=
  density z • (standard u).displace (D.shift t z) ρ

lemma sample_bound (ρ : Trace (standard u).Space) (t : ℝ) (z : ClassicalSpace B) :
    ‖D.sample u ρ t z‖ ≤ density z * ‖ρ‖ := by
  rw [sample,norm_smul,Real.norm_of_nonneg (density_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (density_pos _).le
  exact (isometric ((standard u).weyl.W ((standard u).test (D.shift t z)))).toOperation.contraction ρ

lemma sample_measurable (ρ : Trace (standard u).Space) (t : ℝ) :
    AEStronglyMeasurable (D.sample u ρ t) := by
  have h : Continuous (D.shift t) := by unfold shift; fun_prop
  exact density_integrable.aestronglyMeasurable.smul
    (((standard u).continuous_displace ρ).comp h).aestronglyMeasurable

theorem integrable (ρ : Trace (standard u).Space) (t : ℝ) :
    Integrable (D.sample u ρ t) :=
  (density_integrable.mul_const ‖ρ‖).mono' (D.sample_measurable u ρ t)
    (Eventually.of_forall fun z => D.sample_bound u ρ t z)

theorem bochner_channel {t : ℝ} (ht : 0 ≤ t)
    {S T : Channel (standard e).Space (standard u).Space}
    (hS : IsAction (standard e) (standard u) (channel N e u) S.T)
    (hT : IsAction (standard e) (standard u) (channel (D.add N t) e u) T.T)
    (ρ : Trace (standard e).Space) :
    T.T ρ = ∫ z, D.sample u (S.T ρ) t z := by
  symm
  apply (D.shift_channel N e u ht hS hT ρ _).mpr
  intro x
  change (∫ z, D.sample u (S.T ρ) t z).val ((standard u).weyl.W x).toContinuousLinearMap = _
  rw [trace_integral (D.integrable u (S.T ρ) t)]
  apply integral_congr_ae
  filter_upwards with z
  change density z • ((standard u).symbol ((standard u).displace (D.shift t z) (S.T ρ)) x) = _
  rw [Complex.real_smul]

end GaussianActivation.Sensitivity.Noise

namespace GaussianActivation.Sensitivity.Noise
open Boson Oscillator MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate TraceTopology ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (D : Noise B) (N : Gaussian A B) (e : I → A) (u : J → B)

theorem average_continuous (ρ : Trace (standard u).Space) :
    Continuous (fun t => ∫ z, D.sample u ρ t z) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_integral_filter_of_dominated_convergence (fun z => density z * ‖ρ‖)
  · exact Eventually.of_forall fun t => D.sample_measurable u ρ t
  · exact Eventually.of_forall fun t => ae_of_all _ (D.sample_bound u ρ t)
  · exact density_integrable.mul_const _
  apply ae_of_all
  intro z
  have h : Continuous (fun t => D.shift t z) := by unfold shift; fun_prop
  have hc : Continuous (fun _ : ℝ => density z) := continuous_const
  exact (hc.smul (((standard u).continuous_displace ρ).comp h)).tendsto s

theorem average_limit (ρ : Trace (standard u).Space) :
    Tendsto (fun t => ∫ z, D.sample u ρ t z) (𝓝[>] 0) (𝓝 ρ) := by
  have hz : (standard u).displace 0 ρ = ρ := by
    apply (standard u).injective
    funext x
    obtain ⟨y,rfl⟩ := (standard u).test.surjective x
    rw [Chart.displace_symbol]
    simp [Oscillator.phase]
  have hh : ∫ z, D.sample u ρ 0 z = ρ := by
    have he (z) : D.sample u ρ 0 z = density z • ρ := by simp [sample,shift,hz]
    simp_rw [he]
    rw [integral_smul_const,density_mass,one_smul]
  have h := (D.average_continuous u ρ).continuousWithinAt (s := Set.Ioi 0) (x := 0)
  change Tendsto (fun t => ∫ z, D.sample u ρ t z) (𝓝[>] 0)
    (𝓝 (∫ z, D.sample u ρ 0 z)) at h
  rw [hh] at h
  exact h

end GaussianActivation.Sensitivity.Noise

end
