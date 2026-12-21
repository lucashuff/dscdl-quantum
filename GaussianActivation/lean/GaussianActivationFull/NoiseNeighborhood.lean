module

public import GaussianActivationFull.DisplacementIntegral

@[expose] public section
noncomputable section

namespace GaussianActivation.Sensitivity
open Oscillator Boson Filter
open scoped Topology InnerProductSpace ComplexConjugate TraceTopology ENNReal

variable {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {κ : ℝ} (N : Gaussian A B)

def Small (D : Noise Fixed.Modes) (r : ℝ) := ∀ x, (D.Q x x).re ≤ r * ‖x‖^2

open Classical in
def perturbed (D : ℝ → Noise Fixed.Modes) (κ t : ℝ) :=
  if t = 0 then Hκ κ else helper (D t) κ 1

lemma perturbed_path (hk : 0 < κ) {D : ℝ → Noise Fixed.Modes}
    (h : ∀ r, 0 < r → Small (D r) r) : Path (Hκ κ) (perturbed D κ) := by
  classical
  refine ⟨by simp [perturbed],fun t => ?_,fun t => ?_,fun x => ?_⟩
  · by_cases ht : t = 0
    · simpa only [perturbed,ite_eq_left ht] using Strength.wire_valid hk
    simpa only [perturbed,ite_eq_right ht] using helper_valid (D t) hk 1
  · unfold perturbed
    split <;> rfl
  change Fixed.Modes at x
  have hs : Tendsto (fun r => ((D r).Q x x).re) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun r => (D r).psd x)
      (show ∀ᶠ r : ℝ in 𝓝[>] 0, ((D r).Q x x).re ≤ r * ‖x‖^2 from
        by filter_upwards [self_mem_nhdsWithin] with r hr; exact h r hr x)
    simpa only [id_eq,zero_mul] using!
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).mul_const
        (‖x‖^2)
  let f (r : ℝ) := Complex.exp (-((max (1:ℝ) 0 : ℝ):ℂ) * (r:ℂ) / 2) * (Hκ κ).amp x
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = (Hκ κ).amp x := by simp [f]
  rw [← h0]
  apply ((hf.tendsto _).comp hs).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [perturbed,ite_eq_right ht.ne',helper,(D t).amplitude]
  have he : (((D t).Q x x).re:ℂ) = (D t).Q x x := Complex.ext rfl (by rw [Complex.ofReal_im,(D t).real])
  simp only [Function.comp_apply,f,he]
  rfl

end GaussianActivation.Sensitivity

namespace GaussianActivation.Sensitivity
open Oscillator Boson Filter
open scoped Topology InnerProductSpace ComplexConjugate TraceTopology ENNReal

variable {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {κ : ℝ} (N : Gaussian A B)

lemma covariance_ball (hk : 0 < κ) (h : N.CP) (ht : ¬N.PPT) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D, Small D δ → ∀ E : ℝ, 0 < E →
      0 < Boson.Q ((process N).prod (helper D κ 1)) E ∧
      0 < Boson.P ((process N).prod (helper D κ 1)) E := by
  classical
  by_contra bad
  have hh (t : ℝ) (ht : 0 < t) :
      ∃ D, Small D t ∧ ¬ (∀ E : ℝ, 0 < E →
        0 < Boson.Q ((process N).prod (helper D κ 1)) E ∧
        0 < Boson.P ((process N).prod (helper D κ 1)) E) := by
    by_contra! hn
    apply bad
    exact ⟨t,ht,fun D hd => hn D hd⟩
  let : Nonempty (Noise Fixed.Modes) := ⟨Noise.isotropic _⟩
  choose! D hd hf using hh
  obtain ⟨G,x,w,O,⟨b,c,hb,hc⟩,hs⟩ := Strength.witness hk N h ht
  have ha := (physical_alphabet N hk h).place hc
  have hp := (Path.constant (process_valid h)).prod (perturbed_path hk hd)
  have hj := stability hp ((finiteModes A).prod pairModes) ((finiteModes B).prod pairModes)
    hb ha hs
  obtain ⟨r,hr,hg⟩ := (eventually_mem_nhdsWithin.and hj).exists
  have hr' : 0 < r := hr
  simp only [perturbed,ite_eq_right hr'.ne'] at hg
  exact hf r hr' hg

/-- A single positive-semidefinite covariance neighborhood at fixed
partner and strength. The bound concerns added covariance only. -/
theorem noise_neighborhood (hk : 0 < κ) (h : N.CP) (ht : ¬ N.PPT) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : Noise Fixed.Modes, (∀ x, (D.Q x x).re ≤ δ * ‖x‖^2) →
      (D.add (Strength.H κ) 1).CP ∧ (D.add (Strength.H κ) 1).PPT ∧
      Parallel.Zero pairModes pairModes (Parallel.perturbed D κ hk 1) ∧
      ∀ E : ℝ, 0 < E → ∀ p : Purpose, 0 <
        Parallel.jointCapacity p (finiteModes A) (finiteModes B) pairModes pairModes
          (Parallel.optical N h) (Parallel.perturbed D κ hk 1) (some E) := by
  obtain ⟨δ,hd,hh⟩ := covariance_ball N hk h ht
  refine ⟨δ,hd,fun D hu => ?_⟩
  have hv := helper_valid D hk 1
  have ha := Parallel.realize_acts pairModes pairModes hv
  refine ⟨D.cp _ (Strength.cp hk) _,D.ppt _ (Strength.ppt hk) _,
    (Parallel.zero_iff _ _ hv ha).mpr (helper_zero D hk _),fun E he p => ?_⟩
  apply lt_of_lt_of_eq _ (Parallel.tensor_capacity _ _ _ _ p (process_valid h) hv
    (Parallel.optical_action N h) ha _).symm
  rw [p.capacity_eq ((finiteModes A).prod pairModes) ((finiteModes B).prod pairModes)
    ((process_valid h).prod hv)]
  cases p
  · exact (hh D hu E he).1
  exact (hh D hu E he).2

end GaussianActivation.Sensitivity

end
