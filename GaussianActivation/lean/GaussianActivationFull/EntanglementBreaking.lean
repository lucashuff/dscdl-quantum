module

public import GaussianActivationFull.BreakingTests

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
lemma continuous_dyad : Continuous (fun p : Tensor I H × Tensor I H => dyad p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h (q : Tensor I H × Tensor I H) :
      dist (dyad q.1 q.2) (dyad p.1 p.2) ≤
        ‖q.1-p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2-p.2‖ := by
    have he : dyad q.1 q.2 - dyad p.1 p.2 =
        dyad (q.1-p.1) q.2 + dyad p.1 (q.2-p.2) := by
      apply Subtype.ext
      apply LinearMap.ext
      intro B
      change ⟪q.1,amplify I B q.2⟫_ℂ - ⟪p.1,amplify I B p.2⟫_ℂ =
        ⟪q.1-p.1,amplify I B q.2⟫_ℂ + ⟪p.1,amplify I B (q.2-p.2)⟫_ℂ
      rw [map_sub,inner_sub_right,inner_sub_left]
      abel
    rw [dist_eq_norm,he]
    exact (norm_add_le _ _).trans (add_le_add (traceNorm_dyad _ _) (traceNorm_dyad _ _))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) h ?_
  have ht : Continuous (fun q : Tensor I H × Tensor I H =>
      ‖q.1-p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2-p.2‖) := by fun_prop
  simpa only [sub_self,norm_zero,zero_mul,mul_zero,add_zero] using ht.tendsto p

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    {X : System} (C : Chart X A)

lemma Chart.continuous_displace (ρ : Trace C.Space) :
    Continuous (fun x => C.displace x ρ) := by
  obtain ⟨J,u,v,rfl⟩ := expansion ρ
  simp_rw [Chart.displace,push_dyad]
  change Continuous (fun x => dyad ((lifts J C.weyl).W (C.test x) u)
    ((lifts J C.weyl).W (C.test x) v))
  exact (continuous_dyad (I := J) (H := C.Space)).comp (f := fun x =>
    ((lifts J C.weyl).W (C.test x) u,(lifts J C.weyl).W (C.test x) v))
    ((((lifts J C.weyl).cont u).comp C.cont).prodMk
    (((lifts J C.weyl).cont v).comp C.cont))

lemma Chart.displace_state {ρ : Trace C.Space} (h : State ρ) (x : A) :
    State (C.displace x ρ) :=
  ⟨(isometric (C.weyl.W (C.test x))).positive h.1,
   ((isometric (C.weyl.W (C.test x))).tp ρ).trans h.2⟩

attribute [local instance] InnerProductSpace.complexToReal

def Chart.modulate (ρ : Trace C.Space) (s : ℝ) (z : A) :=
  C.displace (Real.pi • Complex.I • ((-s) • z)) ρ

lemma Chart.modulate_symbol (ρ : Trace C.Space) (s : ℝ) (y z : A) :
    C.symbol (C.modulate ρ s z) (C.test y) =
      Spectral.freq (s • y) z * C.symbol ρ (C.test y) := by
  rw [Chart.modulate,C.displace_symbol,phase_fourier,Spectral.freq,Real.fourierChar_apply,
    real_inner_smul_left,real_inner_smul_right]
  congr 4
  ring

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {L : Type} [Fintype L] {B : L → L → Op K}

omit [CompleteSpace K] in
lemma ProductTest.mixed (h : ProductTest B) (a : L → ℂ) {σ : Trace K} (hσ : Positive σ) :
    0 ≤ (∑ i, ∑ j, conj (a i) * a j * σ.val (B i j)).re := by
  obtain ⟨I,u,rfl⟩ := hσ
  have ht : HasSum (fun k =>
      ∑ i, ∑ j, conj (a i) * a j * ⟪u k,B i j (u k)⟫_ℂ)
      (∑ i, ∑ j, conj (a i) * a j * (dyad u u).val (B i j)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => (Tensor.inner_sum (B i j) u u).mul_left _
  exact hasSum_le (fun k => h a (u k)) hasSum_zero (ht.mapL Complex.reCLM)

omit [CompleteSpace K] in
lemma ProductTest.gram (h : ProductTest B) (f : L → H) {σ : Trace K} (hσ : Positive σ) :
    0 ≤ (∑ i, ∑ j, ⟪f i,f j⟫_ℂ * σ.val (B i j)).re := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ H
  have ht : HasSum (fun k =>
      ∑ i, ∑ j, ⟪f i,b k⟫_ℂ * ⟪b k,f j⟫_ℂ * σ.val (B i j))
      (∑ i, ∑ j, ⟪f i,f j⟫_ℂ * σ.val (B i j)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => (b.hasSum_inner_mul_inner _ _).mul_right _
  refine hasSum_le (fun k => ?_) hasSum_zero (ht.mapL Complex.reCLM)
  have he := h.mixed (fun i => ⟪b k,f i⟫_ℂ) hσ
  simp only [inner_conj_symm] at he
  exact he

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {E L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def mixture (σ : E → Trace K) (f g : Spectral.Waves E H) (z : E) :=
  ⟪f z,g z⟫_ℂ • σ z

omit [CompleteSpace H] [CompleteSpace K] in
lemma mixture_integrable {σ : E → Trace K} (hc : Continuous σ) (hp : ∀ z, State (σ z))
    (f g : Spectral.Waves E H) : Integrable (mixture σ f g) := by
  have ht := L2.integrable_inner (𝕜 := ℂ) f g
  refine ht.norm.mono' (ht.aestronglyMeasurable.smul hc.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  change ‖⟪f z,g z⟫_ℂ • σ z‖ ≤ ‖⟪f z,g z⟫_ℂ‖
  rw [norm_smul,trace_norm,(hp z).1.traceNorm_eq,(hp z).2,Complex.one_re,mul_one]

omit [CompleteSpace H] [CompleteSpace K] in
lemma mixture_eval (σ : E → Trace K) (f g : Spectral.Waves E H) (z : E) (B : Op K) :
    (mixture σ f g z).val B = ⟪f z,g z⟫_ℂ * (σ z).val B := rfl

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {E L : Type} [Fintype L] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem prepared_test {σ : E → Trace K} (hc : Continuous σ) (hp : ∀ z, State (σ z))
    (f : L → Spectral.Waves E H) {B : L → L → Op K} (h : ProductTest B) :
    0 ≤ (∑ i, ∑ j, (∫ z, mixture σ (f i) (f j) z).val (B i j)).re := by
  let g (i j : L) (z : E) := (mixture σ (f i) (f j) z).val (B i j)
  have hg (i j : L) : Integrable (g i j) :=
    (atOp (B i j)).integrable_comp (mixture_integrable hc hp (f i) (f j))
  have hi (i : L) : Integrable (fun z => ∑ j, g i j z) :=
    integrable_finsetSum _ fun j _ => hg i j
  have he (i : L) : (∑ j, (∫ z, mixture σ (f i) (f j) z).val (B i j)) =
      ∫ z, ∑ j, g i j z := by
    rw [integral_finsetSum _ (fun j _ => hg i j)]
    exact Finset.sum_congr rfl fun j _ => trace_integral (mixture_integrable hc hp _ _) _
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  change 0 ≤ Complex.reCLM _
  rw [← Complex.reCLM.integral_comp_comm (integrable_finsetSum _ (fun i _ => hi i))]
  apply integral_nonneg
  intro z
  simp only [g,mixture_eval]
  exact h.gram (fun i => f i z) (hp z).1

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Short InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology
attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (e : I → A) (u : J → B)

open Spectral Sensitivity

def soften (s : ℝ) := (Noise.isotropic B).add N (s^2/2)

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma soften_act (s : ℝ) (f : A → ℂ) (y : B) :
    (channel (soften N s) e u).act f y = damp s y * (channel N e u).act f y := by
  rw [soften,Noise.displacement,max_eq_left (by positivity : 0 ≤ s^2/2),damp,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Complex.ofReal_exp]
  change Complex.exp (-((s^2/2:ℝ):ℂ)* ((⟪y,y⟫_ℂ).re:ℂ)/2) * _ = _
  rw [ip_square,Complex.ofReal_re]
  congr 2
  push_cast
  ring

omit [FiniteDimensional ℝ A] in
lemma soften_family {T : Channel (standard e).Space (standard u).Space}
    (h : IsAction (standard e) (standard u) (channel N e u) T.T) (hc : N.CP) :
    ∃ U : ℝ → Channel (standard e).Space (standard u).Space,
      (∀ s ρ (y : B), (standard u).symbol ((U s).T ρ) y =
        damp s y * (standard u).symbol (T.T ρ) y) ∧ U 0 = T := by
  have hv (s : ℝ) := valid (soften N s) e u ((Noise.isotropic B).cp N hc _)
  choose U hu using fun s => (channel_exists (standard e) (standard u) (hv s)).exists
  have he (s : ℝ) ρ (y : B) : (standard u).symbol ((U s).T ρ) y =
        damp s y * (standard u).symbol (T.T ρ) y := by
    erw [hu,h,soften_act N e u s ((standard e).symbol ρ) y]
  refine ⟨U,he,(channel_exists _ _ (valid N e u hc)).unique ?_ h⟩
  intro ρ
  rw [← h ρ]
  funext y
  change B at y
  rw [he,damp_zero,one_mul]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Short InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology
attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (e : I → A) (u : J → B)

open Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace B] [BorelSpace B]

lemma mixture_symbol {σ : Trace (standard u).Space} (hσ : State σ) (s : ℝ)
    (f g : Waves B H) (y : B) :
    (standard u).symbol (∫ z, mixture ((standard u).modulate σ s) f g z) y =
      (standard u).symbol σ y * ∫ z, freq (s • y) z * ⟪f z,g z⟫_ℂ := by
  let C := standard u
  have hc : Continuous (C.modulate σ s) :=
    (C.continuous_displace σ).comp (show Continuous (fun z : B =>
      Real.pi • Complex.I • (-s) • z) by fun_prop)
  have hp : ∀ z, State (C.modulate σ s z) := fun z => C.displace_state hσ _
  change (∫ z, mixture (C.modulate σ s) f g z).val (C.weyl.W y).toContinuousLinearMap = _
  rw [trace_integral (mixture_integrable hc hp _ _),← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change ⟪f z,g z⟫_ℂ * C.symbol (C.modulate σ s z) (C.test y) =
    C.symbol σ (C.test y) * _
  rw [C.modulate_symbol]
  ring

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Short InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology
attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (e : I → A) (u : J → B)

open Spectral

omit [FiniteDimensional ℝ A] in
theorem smoothed_finite {T U : Channel (standard e).Space (standard u).Space}
    (h : IsAction (standard e) (standard u) (channel N e u) T.T) (hb : N.EB)
    {s : ℝ} (hs : s ≠ 0) (hu : ∀ ρ (y : B), (standard u).symbol (U.T ρ) y =
        damp s y * (standard u).symbol (T.T ρ) y) : BreaksFinite U := by
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  intro L _ ρ hp D hD
  obtain ⟨R,S,hRS,hR,hS⟩ := hb
  obtain ⟨σ,hσ,he⟩ := prepared N u hR
  have hc : Continuous ((standard u).modulate σ s) :=
    ((standard u).continuous_displace σ).comp (show Continuous (fun z : B =>
      Real.pi • Complex.I • (-s) • z) by fun_prop)
  have hn := (measured_valid N e hS).apply ((standard e).normal hp)
  obtain ⟨K,n,k,m,f,hf⟩ := classical_spectrum hn hs
  have hd (i j : L) : U.T (ρ i j) =
      ∫ z, mixture ((standard u).modulate σ s) (f i) (f j) z := by
    apply (standard u).injective
    funext y
    change B at y
    erw [hu,mixture_symbol u hσ,hf i j y,h,
      split_action N e u hS hRS he ((standard e).symbol (ρ i j)) y]
    exact mul_left_comm _ _ _
  simp_rw [hd]
  exact prepared_test hc (fun _ => (standard u).displace_state hσ _) f hD

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    {X : System} (C : Chart X A)

omit [CompleteSpace H] in
theorem Chart.operator_limit (T : ℝ → Channel H C.Space)
    (h : ∀ ρ x, Tendsto (fun t => C.symbol ((T t).T ρ) x) (𝓝[>] 0)
        (𝓝 (C.symbol ((T 0).T ρ) x)))
    (B : Op C.Space) (ρ : Trace H) :
    Tendsto (fun t => ((T t).T ρ).val B) (𝓝[>] 0) (𝓝 (((T 0).T ρ).val B)) := by
  let r := ‖B‖+1
  have hr : 0 < r := by unfold r; positivity
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  let D := (r:ℂ)⁻¹ • B
  have hb : Contractive D := by
    intro x
    rw [show D = (r:ℂ)⁻¹ • B from rfl,_root_.smul_apply,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr]
    exact (B.le_opNorm x).trans (mul_le_mul_of_nonneg_right (by unfold r; linarith) (norm_nonneg _))
  have ht := C.normal_limit T h (atOp D).toLinearMap (fun u v => dyad_bound u v hb) ρ
  have he (σ : Trace C.Space) : (r:ℂ) * (atOp D).toLinearMap σ = σ.val B := by
    change (r:ℂ) * σ.val ((r:ℂ)⁻¹ • B) = _
    rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ hn]
  simpa only [he] using ht.const_mul (r:ℂ)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Short InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology
attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (e : I → A) (u : J → B)

open Spectral

omit [FiniteDimensional ℝ A] in
theorem split_breaking {T : Channel (standard e).Space (standard u).Space}
    (h : IsAction (standard e) (standard u) (channel N e u) T.T)
    (hc : N.CP) (hb : N.EB) : EntanglementBreaking T := by
  obtain ⟨U,hu,h0⟩ := soften_family N e u h hc
  have hl (ρ : Trace (standard e).Space) (y : (modes u).V) :
      Tendsto (fun s => (standard u).symbol ((U s).T ρ) y) (𝓝[>] 0)
        (𝓝 ((standard u).symbol ((U 0).T ρ) y)) := by
    change B at y
    simp_rw [hu]
    have hh : Continuous (fun s : ℝ => damp s y * (standard u).symbol (T.T ρ) y) := by
      unfold damp
      fun_prop
    exact hh.continuousWithinAt
  apply BreaksFinite.all
  intro L _ ρ hp B hB
  have ht : Tendsto (fun s => ∑ i, ∑ j, ((U s).T (ρ i j)).val (B i j)) (𝓝[>] 0)
      (𝓝 (∑ i, ∑ j, ((U 0).T (ρ i j)).val (B i j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (standard u).operator_limit U hl _ _
  rw [← h0]
  apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact smoothed_finite N e u h hb (ne_of_gt (show 0 < s from hs)) (hu s) _ hp _ hB

theorem one_mode_breaking {T : Channel (standard e).Space (standard u).Space}
    (h : IsAction (standard e) (standard u) (channel N e u) T.T)
    (hc : N.CP) (hm : Module.finrank ℂ A ≤ 1 ∨ Module.finrank ℂ B ≤ 1) :
    EntanglementBreaking T ↔ N.PPT := by
  let : FiniteDimensional ℂ A := Module.Finite.of_restrictScalars_finite ℝ ℂ A
  let : FiniteDimensional ℂ B := Module.Finite.of_restrictScalars_finite ℝ ℂ B
  exact ⟨breaking_ppt N e u h hc,fun ht => split_breaking N e u h hc ((N.one_mode hc hm).mpr ht)⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Module
open scoped ENNReal

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    (N : Gaussian A B) {E κ : ℝ}

theorem breaking_criterion (T : Channel (finiteModes A).chart.Space (finiteModes B).chart.Space)
    (hT : IsAction (finiteModes A).chart (finiteModes B).chart (process N) T.T)
    (hm : finrank ℂ A ≤ 1 ∨ finrank ℂ B ≤ 1) (hk : 0 < κ) (he : 0 < E) (p : Purpose) :
    (0 < p.supremum ((process N).prod (Hκ κ)) (some E) ↔ ¬ EntanglementBreaking T) ∧
    (0 < p.supremum ((process N).prod smithSmolinYard) (some E) ↔ ¬ EntanglementBreaking T) := by
  let : FiniteDimensional ℝ A := Module.Finite.trans ℂ A
  let : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  have hc := (cp_iff_physical N (stdOrthonormalBasis ℂ A)
    (stdOrthonormalBasis ℂ B)).mpr ⟨T,hT⟩
  have hb := one_mode_breaking N (stdOrthonormalBasis ℂ A)
    (stdOrthonormalBasis ℂ B) hT hc hm
  erw [hb]
  exact ⟨universal N hc hk he p,universal_ssy N hc he p⟩

theorem minimum (h : N.CP) (ht : N.PPT) (p : Purpose)
    (hp : 0 < p.supremum ((process (GaussianActivation.phase 1 1)).prod (process N)) (some E)) :
    2 ≤ finrank ℂ A ∧ 2 ≤ finrank ℂ B := by
  have hv := process_valid (Phase.physical zero_le_one (by norm_num : max (1:ℝ) (1-1) ≤ 1))
  rw [Purpose.capacity_eq p ((finiteModes ℂ).prod (finiteModes A)) ((finiteModes ℂ).prod (finiteModes B))
    (hv.prod (process_valid h))] at hp
  apply minimum_size N (E := E) h ht
  cases p
  · exact Or.inl hp
  · exact Or.inr hp

end GaussianActivation.Oscillator

end
