module

public import GaussianActivationFull.TraceTopology

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator.Spectral
open Boson InnerProductSpace MeasureTheory Filter FourierTransform SchwartzMap
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder SchwartzMap ENNReal

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

abbrev Waves (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] :=
  Lp (α := E) H 2 volume

def shift (y : E) (f : Waves E H) : Waves E H :=
  Lp.compMeasurePreserving (fun x => x+y) (measurePreserving_add_right volume y) f

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma shift_ae (y : E) (f : Waves E H) :
    ∀ᵐ x : E, shift y f x = f (x+y) :=
  Lp.coeFn_compMeasurePreserving _ _

def freq (y z : E) := (Real.fourierChar ⟪y,z⟫_ℝ : ℂ)

omit [CompleteSpace H] in
lemma shift_schwartz (y : E) (f : 𝓢(E,H)) :
    shift y (f.toLp 2 volume) = (f.compSubConstCLM ℂ (-y)).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [shift_ae y (f.toLp 2 volume),
    (measurePreserving_add_right volume y).quasiMeasurePreserving.ae (f.coeFn_toLp 2 volume),
    (f.compSubConstCLM ℂ (-y)).coeFn_toLp 2 volume] with x hx hf hg
  rw [hx,hg,compSubConstCLM_apply,sub_neg_eq_add]
  exact hf

lemma shift_fourier_schwartz (y : E) (f : 𝓢(E,H)) :
    ∀ᵐ z : E, 𝓕 (shift y (f.toLp 2 volume)) z = freq y z • 𝓕 (f.toLp 2 volume) z := by
  rw [shift_schwartz,SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (f.compSubConstCLM ℂ (-y))).coeFn_toLp 2 volume,
    (𝓕 f).coeFn_toLp 2 volume] with z hz hf
  rw [hz,hf]
  have he : ⇑(f.compSubConstCLM ℂ (-y)) = ⇑f ∘ (fun x => x+y) :=
    funext fun x => by rw [compSubConstCLM_apply,sub_neg_eq_add]; rfl
  change 𝓕 (⇑(f.compSubConstCLM ℂ (-y))) z = freq y z • 𝓕 (⇑f) z
  rw [he]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ E) (⇑f) y) z

end GaussianActivation.Oscillator.Spectral

namespace GaussianActivation.Oscillator.Spectral
open Boson InnerProductSpace MeasureTheory Filter FourierTransform SchwartzMap
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder SchwartzMap ENNReal

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

lemma shift_fourier (y : E) (f : Waves E H) :
    ∀ᵐ z : E, 𝓕 (shift y f) z = freq y z • 𝓕 f z := by
  have hd : DenseRange (fun g : 𝓢(E,H) => g.toLp 2 volume) :=
    SchwartzMap.denseRange_toLpCLM (F := H) ENNReal.ofNat_ne_top
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp (hd f)
  have hc : Continuous (shift (H := H) y) :=
    (Lp.isometry_compMeasurePreserving (measurePreserving_add_right volume y)).continuous
  have hl : Tendsto (fun n => 𝓕 (shift y (u n))) atTop (𝓝 (𝓕 (shift y f))) :=
    ((Lp.fourierTransformₗᵢ E H).continuous.comp hc).continuousAt.tendsto.comp hlim
  have hr : Tendsto (fun n => 𝓕 (u n)) atTop (𝓝 (𝓕 f)) :=
    (Lp.fourierTransformₗᵢ E H).continuous.continuousAt.tendsto.comp hlim
  obtain ⟨b,hb,hq⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  obtain ⟨a,ha',hp⟩ := (tendstoInMeasure_of_tendsto_Lp (hr.comp hb.tendsto_atTop)).exists_seq_tendsto_ae
  have he (n) : ∀ᵐ z : E, 𝓕 (shift y (u n)) z = freq y z • 𝓕 (u n) z := by
    obtain ⟨g,hg⟩ := hu n
    rw [← hg]
    exact shift_fourier_schwartz y g
  filter_upwards [hq,hp,ae_all_iff.mpr he] with z hz ht hu
  have ha := hz.comp (show Tendsto a atTop atTop from ha'.tendsto_atTop)
  refine tendsto_nhds_unique ha ?_
  apply (tendsto_const_nhds (x := freq y z) |>.smul ht).congr'
  exact Eventually.of_forall fun n => (hu _).symm

theorem overlap (y : E) (f g : Waves E H) :
    ∫ z, freq y z * ⟪𝓕 f z,𝓕 g z⟫_ℂ = ∫ x, ⟪f x,g (x+y)⟫_ℂ := by
  have he := Lp.inner_fourier_eq f (shift y g)
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [shift_fourier y g] with z hz
    rw [hz,inner_smul_right]
  apply integral_congr_ae
  filter_upwards [shift_ae y g] with x hx
  rw [hx]

end GaussianActivation.Oscillator.Spectral

namespace GaussianActivation.Oscillator.Spectral
open Boson InnerProductSpace MeasureTheory Filter FourierTransform
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def flat (E : Type) [NormedAddCommGroup E] : System where
  V := E
  phase _ _ := 1
  diag _ := rfl
  unit_phase _ _ := norm_one
  Axis := Empty
  line := fun e => nomatch e

omit [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flat_law : Law (flat E) where
  cont := continuous_const
  left _ _ _ := (one_mul _).symm
  right _ _ _ := (one_mul _).symm
  swap _ _ := (map_one _).symm

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma window_identity (x y : E) :
    Real.sqrt (density x) * Real.sqrt (density (x+y)) =
      density (x+(1/2:ℝ) • y) * Real.exp (-‖y‖^2/4) := by
  apply (sq_eq_sq₀ (by positivity) (mul_nonneg (density_pos _).le (Real.exp_pos _).le)).mp
  rw [mul_pow,Real.sq_sqrt (density_pos _).le,Real.sq_sqrt (density_pos _).le]
  unfold density
  have he : -‖x‖^2 + -‖x+y‖^2 =
      (-‖x+(1/2:ℝ) • y‖^2 + -‖y‖^2/4) + (-‖x+(1/2:ℝ) • y‖^2 + -‖y‖^2/4) := by
    rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_right,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  rw [mul_mul_mul_comm,← Real.exp_add,he,Real.exp_add,Real.exp_add]
  ring

variable (U : Regular (flat E) H)

def window (s : ℝ) (v : H) (x : E) :=
  (Real.sqrt (density x) : ℂ) • U.W (s⁻¹ • x) v

lemma window_lp (s : ℝ) (v : H) : MemLp (window U s v) 2 volume := by
  have hc : Continuous (window U s v) := by
    have hm : Continuous (fun x : E => U.W x v) := U.cont v
    exact (Complex.continuous_ofReal.comp (show Continuous (fun x : E => Real.sqrt (density x))
      by unfold density; fun_prop)).smul (hm.comp (continuous_const.smul continuous_id))
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  simp only [window,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    LinearIsometry.norm_map,mul_pow,Real.sq_sqrt (density_pos _).le]
  exact density_integrable.mul_const _

def wave (s : ℝ) (v : H) : Waves E H := (window_lp U s v).toLp _

lemma wave_ae (s : ℝ) (v : H) : ∀ᵐ x : E, wave U s v x = window U s v x :=
  (window_lp U s v).coeFn_toLp

end GaussianActivation.Oscillator.Spectral

namespace GaussianActivation.Oscillator.Spectral
open Boson InnerProductSpace MeasureTheory Filter FourierTransform
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {E H L : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

def damp (s : ℝ) (x : E) := (Real.exp (-‖s • x‖^2 / 4) : ℂ)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma damp_zero (x : E) : damp 0 x = 1 := by simp [damp]

variable (U : Regular (flat E) H)

theorem wave_formula {s : ℝ} (hs : s ≠ 0) (u v : H) (y : E) :
    ∫ z, freq (s • y) z * ⟪𝓕 (wave U s u) z,𝓕 (wave U s v) z⟫_ℂ =
      damp s y * ⟪u,U.W y v⟫_ℂ := by
  rw [overlap]
  have h (x : E) : ⟪window U s u x, window U s v (x+s • y)⟫_ℂ =
      (density (x+(1/2:ℝ) • s • y) : ℂ) * (damp s y * ⟪u,U.W y v⟫_ℂ) := by
    have hx : (s⁻¹ • (x+s • y) : E) - s⁻¹ • x = y := by rw [smul_add,inv_smul_smul₀ hs]; abel
    unfold window
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,
      window_identity]
    erw [U.pairing flat_law (s⁻¹ • x) (s⁻¹ • (x+s • y)) u v]
    change _ * (1 * ⟪u,U.W ((s⁻¹ • (x+s • y) : E) - s⁻¹ • x) v⟫_ℂ) = _
    rw [hx,one_mul,Complex.ofReal_mul,mul_assoc]
    rfl
  have he : (fun x => ⟪wave U s u x,wave U s v (x+s • y)⟫_ℂ) =ᵐ[volume]
      fun x => (density (x+(1/2:ℝ) • s • y) : ℂ) * (damp s y * ⟪u,U.W y v⟫_ℂ) := by
    filter_upwards [wave_ae U s u,
      (measurePreserving_add_right volume (s • y)).quasiMeasurePreserving.ae (wave_ae U s v)]
      with x hu hv
    change wave U s v (x+s • y) = _ at hv
    rw [hu,hv,h]
  rw [integral_congr_ae he,integral_mul_const,integral_complex_ofReal,
    integral_add_right_eq_self density,density_mass,Complex.ofReal_one,one_mul]

theorem classical_spectrum {F : L → L → E → ℂ} (h : Normal (flat E) F)
    {s : ℝ} (hs : s ≠ 0) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (f : L → Waves E K), ∀ i j y,
      ∫ z, freq (s • y) z * ⟪f i z,f j z⟫_ℂ = damp s y * F i j y := by
  obtain ⟨K,n,k,m,U,v,hv⟩ := (matrix_bochner flat_law _).mp h
  refine ⟨K,n,k,m,fun i => 𝓕 (wave U s (v i)),fun i j y => ?_⟩
  rw [wave_formula U hs]
  exact congrArg (damp s y * ·) (hv i j y)

end GaussianActivation.Oscillator.Spectral

end
