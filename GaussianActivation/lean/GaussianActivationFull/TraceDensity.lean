module

public import GaussianActivationFull.Modulus

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open MeasureTheory Filter
variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]

structure RN (μ : Measure T) (F : Set T → ℂ) (g : T → ℂ) : Prop where
  measurable : Measurable g
  integrable : Integrable g μ
  integral : ∀ S, MeasurableSet S → ∫ t in S, g t ∂μ = F S

def Series (F : Set T → ℂ) : Prop :=
    F ∅ = 0 ∧ (∀ ⦃f : ℕ → Set T⦄, (∀ n, MeasurableSet (f n)) →
       Pairwise (Function.onFun Disjoint f) → HasSum (fun n => F (f n)) (F (⋃ n, f n)))

lemma Series.density_real {F : Set T → ℂ} (h : Series F)
    (hμ : ∀ S, MeasurableSet S → μ S = 0 → F S = 0) (L : ℂ →L[ℝ] ℝ) :
    ∃ g : T → ℝ, Measurable g ∧ Integrable g μ ∧
      ∀ S, MeasurableSet S → ∫ t in S, g t ∂μ = L (F S) := by
  classical
  let s : SignedMeasure T :=
    { measureOf' := fun S => if MeasurableSet S then L (F S) else 0
      empty' := by simp [h.1]
      not_measurable' := by intro S hs; simp [hs]
      m_iUnion' := by
        intro f hf hd
        simp only [hf,MeasurableSet.iUnion hf,ite_true]
        exact (h.2 hf hd).mapL L }
  have hs (S : Set T) (hS : MeasurableSet S) : s S = L (F S) := ite_eq_left hS
  have ha : s.AbsolutelyContinuous μ.toENNRealVectorMeasure := by
    refine .mk ?_
    intro S hS h0
    rw [hs S hS,hμ S hS (by simpa [hS] using h0),map_zero]
  refine ⟨s.rnDeriv μ,s.measurable_rnDeriv μ,s.integrable_rnDeriv μ,fun S hS => ?_⟩
  rw [← withDensityᵥ_apply (s.integrable_rnDeriv μ) hS,s.withDensityᵥ_rnDeriv_eq μ ha,hs S hS]

theorem Series.density {F : Set T → ℂ} (h : Series F)
    (hμ : ∀ S, MeasurableSet S → μ S = 0 → F S = 0) : ∃ g, RN μ F g := by
  obtain ⟨r,mr,ir,hr⟩ := h.density_real hμ Complex.reCLM
  obtain ⟨i,mi,ii,hi⟩ := h.density_real hμ Complex.imCLM
  refine ⟨fun t => (r t : ℂ) + (i t : ℂ) * Complex.I,by fun_prop,
    ir.ofReal.add (ii.ofReal.mul_const _),fun S hS => ?_⟩
  erw [integral_add (ir.ofReal.restrict (s := S)) ((ii.ofReal.mul_const Complex.I).restrict (s := S)),
    integral_mul_const,integral_ofReal (f := r) (𝕜 := ℂ),integral_ofReal (f := i) (𝕜 := ℂ),hr S hS,hi S hS]
  exact Complex.re_add_im _

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open MeasureTheory Filter
open scoped ComplexOrder
variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    {F : Set T → ℂ} {g : T → ℂ}

omit [IsFiniteMeasure μ] in
theorem RN.mul (h : RN μ F g) (z : ℂ) : RN μ (fun S => z * F S) (fun t => z * g t) :=
  ⟨measurable_const.mul h.measurable,h.integrable.const_mul z,
    fun S hS => by rw [integral_const_mul,h.integral S hS]⟩

omit [IsFiniteMeasure μ] in
theorem RN.sum {J : Type} (s : Finset J) {F : J → Set T → ℂ} {g : J → T → ℂ}
    (h : ∀ i, RN μ (F i) (g i)) :
    RN μ (fun S => ∑ i ∈ s, F i S) (fun t => ∑ i ∈ s, g i t) := by
  refine ⟨Finset.measurable_sum _ (fun i _ => (h i).measurable),
    integrable_finsetSum _ (fun i _ => (h i).integrable),fun S hS => ?_⟩
  rw [integral_finsetSum s (fun i _ => (h i).integrable.restrict)]
  exact Finset.sum_congr rfl fun i _ => (h i).integral S hS

theorem RN.nonneg (h : RN μ F g) (hp : ∀ S, MeasurableSet S → 0 ≤ F S) :
    ∀ᵐ t ∂μ, 0 ≤ g t := by
  have ha : ∀ᵐ t ∂μ, 0 ≤ (g t).re := by
    apply ae_le_of_forall_setIntegral_le (integrable_const (0 : ℝ)) h.integrable.re
    intro S hS _
    erw [integral_zero,Complex.reCLM.integral_comp_comm (h.integrable.restrict (s := S)),
      h.integral S hS]
    exact (hp S hS).1
  have hb : ∀ᵐ t ∂μ, (g t).im = 0 := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => h.integrable.im.integrableOn)
      (fun _ _ _ => (integrable_const (0 : ℝ)).integrableOn)
    intro S hS _
    erw [integral_zero,Complex.imCLM.integral_comp_comm (h.integrable.restrict (s := S)),
      h.integral S hS]
    exact (hp S hS).2.symm
  filter_upwards [ha,hb] with t ht hu using ⟨ht,hu.symm⟩

theorem RN.unit_bound (h : RN μ F g)
    (hp : ∀ S, MeasurableSet S → (F S).re ≤ μ.real S) :
    ∀ᵐ t ∂μ, (g t).re ≤ 1 := by
  apply ae_le_of_forall_setIntegral_le h.integrable.re (integrable_const (1 : ℝ))
  intro S hS _
  erw [Complex.reCLM.integral_comp_comm (h.integrable.restrict (s := S)),h.integral S hS]
  simpa using hp S hS

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson MeasureTheory Filter Matrix TopologicalSpace
open scoped ComplexConjugate ComplexOrder
variable {T J : Type} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]

theorem RN.unique {F G : Set T → ℂ} {g h : T → ℂ} (hg : RN μ F g) (hh : RN μ G h)
    (he : ∀ S, MeasurableSet S → F S = G S) : ∀ᵐ t ∂μ, g t = h t :=
  ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hg.integrable.integrableOn)
    (fun _ _ _ => hh.integrable.integrableOn)
    fun S hS _ => by rw [hg.integral S hS,hh.integral S hS,he S hS]

omit [IsFiniteMeasure μ] in
theorem RN.conjugate {F : Set T → ℂ} {g : T → ℂ} (hg : RN μ F g) :
    RN μ (fun S => conj (F S)) (fun t => conj (g t)) :=
  ⟨by have := hg.measurable; fun_prop,Complex.conjCLE.toContinuousLinearMap.integrable_comp hg.integrable,
    fun S hS => by rw [integral_conj,hg.integral S hS]⟩

theorem RN.psd {n : ℕ} {F : Fin n → Fin n → Set T → ℂ} {g : Fin n → Fin n → T → ℂ}
    (hg : ∀ i j, RN μ (F i j) (g i j))
    (hp : ∀ S, MeasurableSet S → (Matrix.of fun i j => F i j S).PosSemidef) :
    ∀ᵐ t ∂μ, (Matrix.of fun i j => g i j t).PosSemidef := by
  have hh : ∀ᵐ t ∂μ, ∀ i j, conj (g j i t) = g i j t := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (hg j i).conjugate.unique (hg i j) fun S hS => congrFun (congrFun (hp S hS).1 i) j
  let q (t : T) (v : Fin n → ℂ) := star v ⬝ᵥ ((Matrix.of fun i j => g i j t) *ᵥ v)
  have hu (v : Fin n → ℂ) : ∀ᵐ t ∂μ, 0 ≤ q t v := by
    have hm := RN.sum Finset.univ (fun i =>
      (RN.sum Finset.univ (fun j => (hg i j).mul (v j))).mul (conj (v i)))
    have he : ∀ S, MeasurableSet S →
        0 ≤ ∑ i, conj (v i) * ∑ j, v j * F i j S := by
      intro S hS
      simpa only [dotProduct,Matrix.mulVec,of_apply,Pi.star_apply,Complex.star_def,
        mul_comm (F _ _ S)] using (posSemidef_iff_dotProduct_mulVec.mp (hp S hS)).2 v
    simpa only [q,dotProduct,Matrix.mulVec,of_apply,Pi.star_apply,Complex.star_def,
      mul_comm (g _ _ _)] using hm.nonneg he
  filter_upwards [hh,ae_all_iff.mpr (fun m => hu (denseSeq _ m))] with t ht hu
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.ext fun i j => ht i j,?_⟩
  have hc : Continuous (q t) := by unfold q dotProduct Matrix.mulVec; unfold dotProduct; fun_prop
  intro v
  exact (denseRange_denseSeq (Fin n → ℂ)).induction_on (p := fun w => 0 ≤ q t w) v
    (isClosed_le continuous_const hc) hu

theorem RN.kernel [Countable J] {F : J → J → Set T → ℂ} {g : J → J → T → ℂ}
    (hg : ∀ i j, RN μ (F i j) (g i j))
    (hp : ∀ S, MeasurableSet S → PositiveKernel (fun i j => F i j S)) :
    ∀ᵐ t ∂μ, PositiveKernel (fun i j => g i j t) := by
  have ha : ∀ᵐ t ∂μ, ∀ n (f : Fin n → J),
      (Matrix.of fun i j => g (f i) (f j) t).PosSemidef :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun f =>
      RN.psd (fun i j => hg (f i) (f j)) (fun S hS => hp S hS f)
  filter_upwards [ha] with t ht
  intro I _ f
  let e := Fintype.equivFin I
  convert (ht _ (f ∘ e.symm)).submatrix e using 1
  ext i j
  simp only [of_apply,submatrix_apply,Function.comp_apply,Equiv.symm_apply_apply]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Boson.PositiveKernel InnerProductSpace Tensor
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {I J K H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem square_swap (v : Tensor J K) (b : HilbertBasis J ℂ H) (a : HilbertBasis I ℂ K) :
    ∃ u : Tensor I H, ∀ i j, ⟪b j,u i⟫_ℂ = ⟪v j,a i⟫_ℂ := by
  have hv (j : J) : HasSum (fun i => ‖⟪v j,a i⟫_ℂ‖^2) (‖v j‖^2) := by
    simp_rw [norm_inner_symm (v j)]
    exact parseval a _
  let z (j : J) : Tensor I ℂ := ⟨fun i => ⟪v j,a i⟫_ℂ,Tensor.mem (hv j).summable⟩
  have he (j : J) : ‖z j‖^2 = ‖v j‖^2 := (norm_sum (z j)).unique (hv j)
  let w : Tensor J (Tensor I ℂ) := ⟨z,Tensor.mem (by
    simp_rw [he]
    exact (norm_sum v).summable)⟩
  refine ⟨(rotate b I).symm w,fun i j => ?_⟩
  rw [← rotate_apply,(rotate b I).apply_symm_apply]

variable [CompleteSpace H]

lemma gram_trace (b : HilbertBasis J ℂ H) (v : Tensor J K) [CompleteSpace K] :
    ∃ ρ : Trace H, Positive ρ ∧ ∀ i j, ⟪b i,operator ρ (b j)⟫_ℂ = ⟪v i,v j⟫_ℂ := by
  obtain ⟨I,a,_⟩ := exists_hilbertBasis ℂ K
  obtain ⟨u,hu⟩ := square_swap v b a
  refine ⟨dyad u u,⟨I,u,rfl⟩,fun i j => ?_⟩
  rw [← (dyad_elements u u (b i) (b j)).tsum_eq,← (a.hasSum_inner_mul_inner (v i) (v j)).tsum_eq]
  apply tsum_congr
  intro k
  rw [← inner_conj_symm (𝕜 := ℂ) (u k) (b j),hu,hu,inner_conj_symm,mul_comm]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Boson.PositiveKernel InnerProductSpace Tensor
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {J H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis J ℂ H) (U : Set J)

def Supported (ρ : Trace H) : Prop := ∀ j, j ∉ U → operator ρ (b j) = 0

lemma Positive.kill {ρ : Trace H} (h : Positive ρ) {x : H}
    (hx : (⟪x,operator ρ x⟫_ℂ).re = 0) : operator ρ x = 0 := by
  obtain ⟨K,n,k,m,F,hF⟩ := positive_factor ((positive_operator ρ).mp h)
  rw [← hF,ip_square,Complex.ofReal_re] at hx
  have hz : F x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  apply ext_inner_left ℂ
  intro y
  rw [← hF,hz,inner_zero_right,inner_zero_right]

lemma basis_support {ρ : Trace H} (h : Positive ρ) :
    ∃ U : Set J, U.Countable ∧ Supported b U ρ := by
  have hs := ((basis_trace b ρ 1).mapL Complex.reCLM).summable
  exact ⟨_,hs.countable_support,fun _ hj => h.kill (not_ne_iff.mp hj)⟩

lemma Supported.series {ρ : Trace H} (h : Supported b U ρ) (B : Op H) :
    HasSum (fun i : U => ⟪b i,B (operator ρ (b i))⟫_ℂ) (ρ.val B) := by
  refine (hasSum_subtype_iff_of_support_subset ?_).mpr (basis_trace b ρ B)
  intro j hj
  by_contra hn
  exact hj (by simp [h j hn])

theorem kernel_trace (g : U → U → ℂ) (hg : PositiveKernel g)
    (hs : ∀ s : Finset U, (∑ i ∈ s, g i i).re ≤ 1) :
    ∃ ρ : Trace H, Positive ρ ∧ Supported b U ρ ∧ (tr ρ).re ≤ 1 ∧
      ∀ i j : U, ⟪b i,operator ρ (b j)⟫_ℂ = g i j := by
  classical
  let : Fact (PositiveKernel g) := ⟨hg⟩
  have hc (s : Finset U) : ∑ i ∈ s, ‖ray g i‖^2 ≤ 1 := by
    simpa only [← ray_ip (g := g),Complex.re_sum,ip_square,Complex.ofReal_re] using hs s
  have hm := summable_of_sum_le (fun i => sq_nonneg ‖ray g i‖) hc
  let V (j : J) := if h : j ∈ U then ray g ⟨j,h⟩ else 0
  have hv : Summable fun j => ‖V j‖^2 := by
    apply (summable_subtype_and_compl (s := U)).mp
    constructor
    · simpa [V] using hm
    · have hz (j : ↥Uᶜ) : V j = 0 := dite_eq_right j.property
      simp [hz]
  obtain ⟨ρ,hp,he⟩ := gram_trace b (⟨V,Tensor.mem hv⟩ : Tensor J (Hilbert g))
  have hu : Supported b U ρ := by
    intro j hj
    apply hp.kill
    rw [he]
    change (⟪V j,V j⟫_ℂ).re = 0
    simp [V,hj]
  have hd (i j : U) : ⟪b i,operator ρ (b j)⟫_ℂ = g i j := by
    rw [he]
    change ⟪V i,V j⟫_ℂ = _
    simp [V,ray_ip]
  refine ⟨ρ,hp,hu,?_,hd⟩
  have hh := ((hu.series b U 1).mapL Complex.reCLM)
  exact le_of_tendsto hh (Filter.Eventually.of_forall (fun s => by
    simpa only [Complex.reCLM_apply,Complex.re_sum,one_apply_eq_self,hd] using hs s))

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Filter MeasureTheory
open scoped Topology
variable {T J : Type} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]

theorem RN.limit {l : Filter J} [l.NeBot] [l.IsCountablyGenerated]
    {F : Set T → ℂ} {g : T → ℂ} {A : J → Set T → ℂ} {u : J → T → ℂ}
    (h : ∀ j, RN μ (A j) (u j)) {c : ℝ} (hb : ∀ j t, ‖u j t‖ ≤ c)
    (ha : ∀ S, MeasurableSet S → Tendsto (fun j => A j S) l (𝓝 (F S)))
    (hu : ∀ t, Tendsto (fun j => u j t) l (𝓝 (g t))) : RN μ F g := by
  have hm : Measurable g := measurable_of_tendsto_metrizable' l (fun j => (h j).measurable) (tendsto_pi_nhds.mpr hu)
  refine ⟨hm,(integrable_const c).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun t => le_of_tendsto (hu t).norm (Eventually.of_forall (fun j => hb j t))),?_⟩
  intro S hS
  have hl : Tendsto (fun j => ∫ t in S, u j t ∂μ) l (𝓝 (∫ t in S, g t ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => c)
      (Eventually.of_forall fun j => (h j).measurable.aestronglyMeasurable)
      (Eventually.of_forall fun j => ae_of_all _ (hb j)) (integrable_const c)
      (ae_of_all _ hu)
  simp_rw [fun j => (h j).integral S hS] at hl
  exact tendsto_nhds_unique hl (ha S hS)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
variable {J H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis J ℂ H) (U : Set J)

lemma cutoff_contract (s : Finset J) : Contractive (cutoff b s) := by
  intro x
  have h : (⟪cutoff b s x,rest b s x⟫_ℂ).re = 0 := by
    suffices ⟪cutoff b s x,rest b s x⟫_ℂ = 0 by rw [this,Complex.zero_re]
    rw [cutoff,_root_.sum_apply,sum_inner]
    exact Finset.sum_eq_zero fun i hi => by
      rw [rankOne_apply,inner_smul_left,rest_orthogonal b s hi,mul_zero]
  have he : cutoff b s x + rest b s x = x := add_sub_cancel _ _
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have ht := norm_add_sq (𝕜 := ℂ) (cutoff b s x) (rest b s x)
  rw [he] at ht
  change RCLike.re ⟪cutoff b s x,rest b s x⟫_ℂ = 0 at h
  rw [h] at ht
  nlinarith [sq_nonneg ‖rest b s x‖]

def restrictSet (s : Finset U) : Finset J := s.map (Function.Embedding.subtype _)

lemma inner_cutoff (s : Finset U) (x y : H) :
    ⟪x,cutoff b (restrictSet U s) y⟫_ℂ = ∑ i ∈ s, ⟪x,b i⟫_ℂ * ⟪b i,y⟫_ℂ := by
  simp only [cutoff,_root_.sum_apply,_root_.inner_sum,restrictSet,Finset.sum_map,
    Function.Embedding.subtype_apply,rankOne_apply,inner_smul_right,mul_comm]

variable [CompleteSpace H]

lemma Supported.vector_series {ρ : Trace H} (h : Supported b U ρ) (hp : Positive ρ)
    (x y : H) :
    HasSum (fun i : U => ⟪x,b i⟫_ℂ * ⟪b i,operator ρ y⟫_ℂ) ⟪x,operator ρ y⟫_ℂ := by
  refine (hasSum_subtype_iff_of_support_subset ?_).mpr (b.hasSum_inner_mul_inner x (operator ρ y))
  intro i hi
  by_contra hn
  apply hi
  dsimp only
  rw [← ((positive_operator _).mp hp).inner_left_eq_inner_right,h i hn,inner_zero_left,mul_zero]

lemma Supported.pair_formula {ρ : Trace H} (h : Supported b U ρ) (hp : Positive ρ) (B : Op H) :
    ρ.val B = ∑' i : U, ∑' j : U, ⟪b i,B (b j)⟫_ℂ * ⟪b j,operator ρ (b i)⟫_ℂ := by
  rw [← (h.series b U B).tsum_eq]
  apply tsum_congr
  intro i
  simp_rw [← B.adjoint_inner_left]
  exact (h.vector_series b U hp _ _).tsum_eq.symm

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
variable {J H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    (b : HilbertBasis J ℂ H) (U : Set J) [Countable U]

structure DensityEntries (μ : Measure T) (ρ : Set T → Trace H) (σ : T → Trace H) : Prop where
  supported : ∀ S, MeasurableSet S → Supported b U (ρ S)
  pos : ∀ S, MeasurableSet S → Positive (ρ S)
  support : ∀ t, Supported b U (σ t)
  positive : ∀ t, Positive (σ t)
  bound : ∀ t, (tr (σ t)).re ≤ 1
  entry : ∀ i j : U, RN μ (fun S => ⟪b i,operator (ρ S) (b j)⟫_ℂ)
                           (fun t => ⟪b i,operator (σ t) (b j)⟫_ℂ)

variable {b U} {ρ : Set T → Trace H} {σ : T → Trace H}

theorem DensityEntries.column (h : DensityEntries b U μ ρ σ) (x : H) (j : U) :
    RN μ (fun S => ⟪x,operator (ρ S) (b j)⟫_ℂ)
         (fun t => ⟪x,operator (σ t) (b j)⟫_ℂ) := by
  apply RN.limit (l := atTop) (fun s : Finset U =>
    RN.sum s fun i => (h.entry i j).mul ⟪x,b i⟫_ℂ) (c := ‖x‖)
  · intro s t
    rw [← inner_cutoff]
    apply (norm_inner_le_norm _ _).trans
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact (cutoff_contract _ _ _).trans (((h.positive t).bound _).trans
      (by rw [b.orthonormal.norm_eq_one,one_mul]; exact h.bound t))
  · exact fun S hS => (h.supported S hS).vector_series b U (h.pos S hS) _ _
  exact fun t => (h.support t).vector_series b U (h.positive t) _ _

theorem DensityEntries.pair (h : DensityEntries b U μ ρ σ) (B : Op H) :
    RN μ (fun S => (ρ S).val B) (fun t => (σ t).val B) := by
  apply RN.limit (l := atTop) (fun s : Finset U =>
    RN.sum s fun i => h.column (B.adjoint (b i)) i) (c := ‖B‖)
  · intro s t
    simp_rw [B.adjoint_inner_left]
    have he := (h.positive t).eval_le ((cutoff b (restrictSet U s)).comp B)
    rw [partial_trace_eval,restrictSet,Finset.sum_map] at he
    apply he.trans
    apply (mul_le_of_le_one_right (norm_nonneg _) (h.bound t)).trans
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
      (cutoff_contract _ _ _).trans (B.le_opNorm x)
  · intro S hS
    simp_rw [B.adjoint_inner_left]
    exact (h.supported S hS).series b U B
  intro t
  simp_rw [B.adjoint_inner_left]
  exact (h.support t).series b U B

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder
variable {J H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]

structure TraceMeasure (μ : Measure T) (ρ : Set T → Trace H) : Prop where
  pos : ∀ S, MeasurableSet S → Positive (ρ S)
  bounded : ∀ S, MeasurableSet S → (tr (ρ S)).re ≤ μ.real S
  additive : ∀ B, Series (fun S => (ρ S).val B)

variable {ρ : Set T → Trace H}

omit [CompleteSpace H] in
lemma Positive.null {σ : Trace H} (h : Positive σ) (ht : (tr σ).re ≤ 0) : σ = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  exact norm_le_zero_iff.mp ((h.eval_le B).trans (mul_nonpos_of_nonneg_of_nonpos
    (norm_nonneg _) ht))

omit [IsFiniteMeasure μ] [CompleteSpace H] in
lemma TraceMeasure.null (h : TraceMeasure μ ρ) (S : Set T) (hS : MeasurableSet S)
    (h0 : μ S = 0) : ρ S = 0 :=
  (h.pos S hS).null ((h.bounded _ hS).trans_eq (by simp [measureReal_def,h0]))

lemma Positive.diagonal (b : HilbertBasis J ℂ H) (U : Set J)
    {σ : Trace H} (h : Positive σ) (s : Finset U) :
    (∑ i ∈ s, ⟪b i,operator σ (b i)⟫_ℂ).re ≤ (tr σ).re := by
  have hh := (basis_trace b σ 1).mapL Complex.reCLM
  have hm := hh.summable.sum_le_tsum (restrictSet U s)
    (fun j _ => (((positive_operator _).mp h).inner_nonneg_right (b j)).1)
  rw [restrictSet,Finset.sum_map] at hm
  rw [Complex.re_sum]
  exact hm.trans_eq hh.tsum_eq

theorem TraceMeasure.entries (h : TraceMeasure μ ρ) (b : HilbertBasis J ℂ H)
    (U : Set J) [Countable U] :
    ∃ g : U → U → T → ℂ, (∀ i j : U, RN μ (fun S => ⟪b i,operator (ρ S) (b j)⟫_ℂ) (g i j)) ∧
      ∀ᵐ t ∂μ, PositiveKernel (fun i j => g i j t) ∧
        ∀ s : Finset U, (∑ i ∈ s, g i i t).re ≤ 1 := by
  have he (i j : U) : ∃ f, RN μ (fun S => ⟪b i,operator (ρ S) (b j)⟫_ℂ) f := by
    simp_rw [matrix_element]
    exact (h.additive _).density fun S hS h0 => by rw [h.null S hS h0]; rfl
  choose g hg using he
  refine ⟨g,hg,Filter.Eventually.and (RN.kernel hg ?_) (ae_all_iff.mpr ?_)⟩
  · intro S hS I _ f
    exact positive_kernel ((positive_operator _).mp (h.pos S hS)) (fun i => b (f i))
  intro s
  exact (RN.sum s fun i => hg i i).unit_bound fun S hS =>
    ((h.pos S hS).diagonal b U s).trans (h.bounded S hS)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder
variable {J H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ] {ρ : Set T → Trace H}

omit [IsFiniteMeasure μ] in
lemma RN.replace {F : Set T → ℂ} {g : T → ℂ} (h : RN μ F g)
    {f : T → ℂ} (hm : Measurable f) (he : g =ᵐ[μ] f) : RN μ F f := by
  refine ⟨hm,h.integrable.congr he,fun S hS => ?_⟩
  exact (integral_congr_ae (ae_restrict_of_ae he.symm)).trans (h.integral S hS)

theorem TraceMeasure.derivative (h : TraceMeasure μ ρ) (b : HilbertBasis J ℂ H)
    (U : Set J) [Countable U] (hu : ∀ S, MeasurableSet S → Supported b U (ρ S)) :
    ∃ σ, DensityEntries b U μ ρ σ := by
  classical
  obtain ⟨g,hg,ha⟩ := h.entries b U
  obtain ⟨N,hsub,hN,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  have he (t : T) : ∃ σ : Trace H, Positive σ ∧ Supported b U σ ∧ (tr σ).re ≤ 1 ∧
      ∀ i j : U, ⟪b i,operator σ (b j)⟫_ℂ = if t ∈ N then 0 else g i j t := by
    by_cases ht : t ∈ N
    · refine ⟨0,Positive.zero,fun j _ => ?_,by change (0 : ℂ).re ≤ 1; norm_num,?_⟩
      · apply ext_inner_left ℂ
        intro x
        rw [matrix_element,inner_zero_right]
        rfl
      intro i j
      rw [matrix_element,ite_eq_left ht]
      rfl
    simp only [ite_eq_right ht]
    have hp := not_not.mp (mt (@hsub t) ht)
    exact kernel_trace b U _ hp.1 hp.2
  choose σ hσ using he
  refine ⟨σ,hu,h.pos,fun t => (hσ t).2.1,fun t => (hσ t).1,fun t => (hσ t).2.2.1,?_⟩
  intro i j
  simp_rw [fun t => (hσ t).2.2.2 i j]
  refine (hg i j).replace (Measurable.ite hN measurable_const (hg i j).measurable) ?_
  filter_upwards [(ae_iff (μ := μ) (p := fun t => t ∉ N)).mpr (by simpa using h0)] with t ht using (ite_eq_right ht).symm

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder
variable {J H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ] {ρ : Set T → Trace H}

lemma TraceMeasure.ae_order (h : TraceMeasure μ ρ) (x : H)
    (S : Set T) (hS : MeasurableSet S) :
    (⟪x,operator (ρ S) x⟫_ℂ).re ≤ (⟪x,operator (ρ Set.univ) x⟫_ℂ).re := by
  obtain ⟨f,hf⟩ := (h.additive (rankOne ℂ x x)).density (μ := μ)
    fun s hs h0 => by rw [h.null s hs h0]; rfl
  have hn := hf.nonneg (fun s hs => by
    rw [← matrix_element]
    exact ((positive_operator _).mp (h.pos s hs)).inner_nonneg_right x)
  have he := setIntegral_le_integral hf.integrable.re (hn.mono fun t ht => ht.1)
    (s := S)
  have hr (s : Set T) (hs : MeasurableSet s) :
      ∫ t in s, RCLike.re (f t) ∂μ = (⟪x,operator (ρ s) x⟫_ℂ).re := by
    erw [Complex.reCLM.integral_comp_comm (hf.integrable.restrict (s := s)),hf.integral _ hs,
      matrix_element]
    rfl
  rw [hr S hS,← setIntegral_univ (μ := μ),hr _ MeasurableSet.univ] at he
  exact he

lemma TraceMeasure.support (h : TraceMeasure μ ρ) {b : HilbertBasis J ℂ H}
    {U : Set J} (hu : Supported b U (ρ Set.univ)) (S : Set T) (hS : MeasurableSet S) :
    Supported b U (ρ S) := by
  intro j hj
  apply (h.pos S hS).kill
  refine le_antisymm ((h.ae_order _ S hS).trans_eq ?_)
    (((positive_operator _).mp (h.pos S hS)).inner_nonneg_right _).1
  rw [hu j hj,inner_zero_right,Complex.zero_re]

theorem TraceMeasure.radon_nikodym (h : TraceMeasure μ ρ) :
    ∃ σ : T → Trace H, (∀ t, Positive (σ t)) ∧ (∀ t, (tr (σ t)).re ≤ 1) ∧
      (∀ B, RN μ (fun S => (ρ S).val B) (fun t => (σ t).val B)) ∧
      ∃ (I : Type) (b : HilbertBasis I ℂ H) (U : Set I), U.Countable ∧
        ∀ t, Supported b U (σ t) := by
  obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨U,hc,hu⟩ := basis_support b (h.pos _ MeasurableSet.univ)
  let := hc.to_subtype
  obtain ⟨σ,hσ⟩ := h.derivative b U (h.support hu)
  refine ⟨σ,hσ.positive,hσ.bound,hσ.pair,?_⟩
  exact ⟨_,b,U,hc,hσ.support⟩

end GaussianActivation.Oscillator

end
