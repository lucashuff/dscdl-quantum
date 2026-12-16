module

public import GaussianActivation.WaveSpace

@[expose] public section
noncomputable section
namespace GaussianActivation.Schmidt
open MeasureTheory Filter Topology Fixed WaveSpace
open scoped InnerProductSpace ComplexConjugate

lemma continuous_of_kernel {X F : Type} [TopologicalSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (f : X → F) (h : Continuous (fun p : X × X => ⟪f p.1,f p.2⟫_ℂ)) :
    Continuous f := by
  have hd (y : X) : Continuous (fun x => dist (f x) (f y)) := by
    have h1 : Continuous (fun x => (⟪f x,f x⟫_ℂ).re) :=
      Complex.continuous_re.comp (h.comp (continuous_id.prodMk continuous_id))
    have h2 : Continuous (fun x => (⟪f x,f y⟫_ℂ).re) :=
      Complex.continuous_re.comp (h.comp (continuous_id.prodMk continuous_const))
    convert ((h1.sub (continuous_const.mul h2 : Continuous (fun x =>
      (2:ℝ)*(⟪f x,f y⟫_ℂ).re))).add (continuous_const (y := ‖f y‖^2))).sqrt using 1
    funext x
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (f x - f y))]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    rw [@norm_sub_sq ℂ,ip_square,Complex.ofReal_re]
    rfl
  rw [continuous_iff_continuousAt]
  intro x
  change Tendsto f (𝓝 x) (𝓝 (f x))
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa [ContinuousAt] using (hd x).continuousAt (x := x))

lemma packet_mem {v : ℝ} (hv : 0 < v) (r : Point) :
    MemLp (fun x => (wave v r x : ℂ)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp (wave_continuous v r)).aestronglyMeasurable).mpr
  simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,← pow_two] using
    overlap_integrable hv r r

def realKet (r : Point) : Scalar := (packet_mem one_pos r).toLp _
lemma realKet_ae (r : Point) : ∀ᵐ x, realKet r x = (wave 1 r x : ℂ) :=
  (packet_mem one_pos r).coeFn_toLp

lemma realKet_gram (p q : Point) : ⟪realKet p,realKet q⟫_ℂ = (coherent p q : ℂ) := by
  rw [ip (realKet_ae p) (realKet_ae q),← overlap_coherent,← integral_complex_ofReal]
  simp only [RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul,mul_comm]

lemma realKet_unit (r : Point) : ‖realKet r‖ = 1 := ip_norm (by rw [realKet_gram,coherent_self]; rfl)

lemma realKet_continuous : Continuous realKet := by
  apply continuous_of_kernel
  simp only [realKet_gram,coherent,sq]
  fun_prop

def triple (z : ℝ) (D r x y : Point) : Scalar :=
  (joint z D r x y : ℂ) • realKet (tail z D r x y)

lemma triple_norm (z : ℝ) (D r x y : Point) : ‖triple z D r x y‖ = joint z D r x y := by
  rw [triple,norm_rc,realKet_unit,mul_one]
  exact abs_of_nonneg (mul_nonneg (wave_nonneg ..) (wave_nonneg ..))

lemma triple_inner (z : ℝ) (D r s x u y : Point) :
    ⟪triple z D r x y,triple z D s u y⟫_ℂ =
      ((joint z D r x y * joint z D s u y *
        coherent (tail z D r x y) (tail z D s u y) : ℝ) : ℂ) := by
  rw [triple,triple,inner_smul_left,inner_smul_right,realKet_gram,Complex.conj_ofReal,
    Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc]

lemma triple_continuous (z : ℝ) (D r : Point) :
    Continuous (fun p : Point × Point => triple z D r p.1 p.2) := by
  have h1 : Continuous (fun p : Point × Point => joint z D r p.1 p.2) := by
    unfold joint wave bell2 center act rot sq
    fun_prop
  have h2 : Continuous (fun p : Point × Point => tail z D r p.1 p.2) := by
    simp only [tail,act,rot]
    fun_prop
  exact (Complex.continuous_ofReal.comp h1).smul (realKet_continuous.comp h2)

lemma triple_mem {z : ℝ} {D : Point} (hz : 0 < z) (hu : z < 1) (hd : 1 < sq D)
    (r x : Point) : MemLp (triple z D r x) 2 volume := by
  have hm : Continuous (triple z D r x) := by
    have he : Continuous (fun y : Point => (x,y)) := by fun_prop
    have hh := (triple_continuous z D r).comp he
    simp only [Function.comp_def] at hh
    exact hh
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  simp only [triple_norm,joint,mul_pow]
  simp only [pow_two]
  exact (overlap_integrable (noise_pos hz hu hd) _ _).const_mul _

variable {z : ℝ} {D : Point} (hz : 0 < z) (hu : z < 1) (hd : 1 < sq D)
def sectionAt (r x : Point) : Vec Scalar := (triple_mem hz hu hd r x).toLp _
lemma section_ae (r x : Point) : ∀ᵐ y, sectionAt hz hu hd r x y = triple z D r x y :=
  (triple_mem hz hu hd r x).coeFn_toLp

lemma section_inner (r s x u : Point) :
    ⟪sectionAt hz hu hd r x,sectionAt hz hu hd s u⟫_ℂ = (kernel z D r s x u : ℂ) := by
  rw [ip (section_ae hz hu hd r x) (section_ae hz hu hd s u)]
  simp_rw [triple_inner]
  rw [integral_complex_ofReal,marginal hz hu hd]

lemma section_norm (r x : Point) :
    ‖sectionAt hz hu hd r x‖^2 = wave (nu z) r x * wave (nu z) r x := by
  rw [← Complex.ofReal_inj,← ip_square,section_inner,kernel]
  simp [sq]

lemma section_continuous (r : Point) :
    Continuous (sectionAt hz hu hd r) := by
  apply continuous_of_kernel
  simp only [section_inner,kernel,wave,bell2,sq,h,env]
  fun_prop

lemma section_mem (r : Point) : MemLp (sectionAt hz hu hd r) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (section_continuous hz hu hd r).aestronglyMeasurable]
  simp_rw [section_norm]
  exact overlap_integrable (nu_pos hz hu) _ _

def state (r : Point) : Vec (Vec Scalar) := (section_mem hz hu hd r).toLp _
lemma state_ae (r : Point) : ∀ᵐ x, state hz hu hd r x = sectionAt hz hu hd r x :=
  (section_mem hz hu hd r).coeFn_toLp

theorem state_gram {w : ℝ} (hw : 0 < w) (hd : 1 < sq (shiftD w))
    (hz : 0 < ratio w) (hu : ratio w < 1) (r s : Point) :
    ⟪state hz hu hd r,state hz hu hd s⟫_ℂ = (inputOverlap w r s : ℂ) := by
  rw [ip (state_ae hz hu hd r) (state_ae hz hu hd s)]
  simp_rw [section_inner]
  rw [integral_complex_ofReal,trace_input hw]

end GaussianActivation.Schmidt

namespace GaussianActivation.Schmidt
open MeasureTheory Filter Topology Fixed WaveSpace
open scoped InnerProductSpace ComplexConjugate

variable {z : ℝ} {D : Point} (hz : 0 < z) (hu : z < 1) (hd : 1 < sq D)

theorem projected (r s p q : Point) :
    ⟪select (realKet p) (state hz hu hd r),select (realKet q) (state hz hu hd s)⟫_ℂ =
      ((amp z r p * amp z s q * coherent (env z D r p) (env z D s q) : ℝ) : ℂ) := by
  rw [select_eq']
  conv_rhs => rw [← probe_gram hz hu,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [realKet_ae p,state_ae hz hu hd r] with x hp hr
  rw [hp]
  rw [select_eq,← integral_const_mul]
  conv_rhs => rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [realKet_ae q,state_ae hz hu hd s] with y hq hs
  have hi : ⟪state hz hu hd r x,state hz hu hd s y⟫_ℂ = (kernel z D r s x y : ℂ) :=
    (congrArg₂ (inner ℂ) hr hs).trans (section_inner hz hu hd r s x y)
  rw [hq,hi,Complex.conj_ofReal,Complex.ofReal_mul,
    Complex.ofReal_mul,mul_assoc]

theorem triple_swap (z : ℝ) (D r x y : Point)
    (hz : 0 < z) (hu : z < 1) (hd : 1 < sq D) :
    triple z (dual D) r y x = triple z D r x y := by
  rw [triple,triple,joint_flip hz hu hd,tail_flip]

lemma product_square (a : Scalar) :
    Integrable (fun x => ‖a x‖^2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).mp (Lp.memLp a)

lemma basis_product (a b : Scalar) :
    MemLp (fun xy : Point × Point => conj (a xy.1)*conj (b xy.2)) 2
      ((volume : Measure Point).prod volume) := by
  have ha : StronglyMeasurable (fun xy : Point × Point => a xy.1) :=
    (Lp.stronglyMeasurable a).comp_measurable measurable_fst
  have hb : StronglyMeasurable (fun xy : Point × Point => b xy.2) :=
    (Lp.stronglyMeasurable b).comp_measurable measurable_snd
  apply (memLp_two_iff_integrable_sq_norm
    ((Complex.continuous_conj.comp_stronglyMeasurable ha).mul
      (Complex.continuous_conj.comp_stronglyMeasurable hb)).aestronglyMeasurable).mpr
  simp only [Pi.mul_apply,norm_mul,RCLike.norm_conj,mul_pow]
  exact (product_square a).mul_prod (product_square b)

include hz hu hd in
theorem triple_L2 (r : Point) :
    MemLp (fun p : Point × Point => triple z D r p.1 p.2)
      2 ((volume : Measure Point).prod volume) := by
  have hc := triple_continuous z D r
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hs : Continuous (fun p : Point × Point => ‖triple z D r p.1 p.2‖^2) := hc.norm.pow 2
  rw [integrable_prod_iff hs.aestronglyMeasurable]
  constructor
  · exact ae_of_all _ fun x => (memLp_two_iff_integrable_sq_norm
      (triple_mem hz hu hd r x).aestronglyMeasurable).mp (triple_mem hz hu hd r x)
  · have he (x : Point) : (∫ y, ‖‖triple z D r x y‖ ^ 2‖) =
        wave (nu z) r x * wave (nu z) r x := by
      simp_rw [Real.norm_of_nonneg (sq_nonneg _),triple_norm,joint,mul_pow,pow_two,
        integral_const_mul,wave_unit (noise_pos hz hu hd),mul_one]
    simp_rw [he]
    exact overlap_integrable (nu_pos hz hu) _ _

end GaussianActivation.Schmidt

namespace GaussianActivation.Schmidt
open MeasureTheory Fixed WaveSpace
open scoped InnerProductSpace ComplexConjugate

variable {z : ℝ} {D : Point} (hz : 0 < z) (hu : z < 1) (hd : 1 < sq D)

lemma test_integrable (a b u : Scalar) (r : Point)
    (h : MemLp (fun p : Point × Point => triple z D r p.1 p.2)
      2 ((volume : Measure Point).prod volume)) :
    Integrable (Function.uncurry (fun x y => conj (a x) *
      (conj (b y) * ⟪u,triple z D r x y⟫_ℂ))) ((volume : Measure Point).prod volume) := by
  change Integrable (fun p : Point × Point => conj (a p.1) *
    (conj (b p.2) * ⟪u,triple z D r p.1 p.2⟫_ℂ)) _
  simpa only [Pi.mul_def,mul_assoc] using
    (basis_product a b).integrable_mul (h.const_inner (𝕜 := ℂ) u)

theorem two_select (r : Point) (a b : Scalar) (u : Scalar) :
    ⟪u, select b (select a (state hz hu hd r))⟫_ℂ =
      ∫ x, ∫ y, conj (a x) * (conj (b y) * ⟪u,triple z D r x y⟫_ℂ) := by
  rw [select_ip,select_eq]
  apply integral_congr_ae
  filter_upwards [state_ae hz hu hd r] with x hx
  rw [hx,← select_ip,select_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [section_ae hz hu hd r x] with y hy
  rw [hy]

theorem exchange (ht : 1 < sq (dual D)) (r : Point) (a b : Scalar) :
    select b (select a (state hz hu hd r)) =
      select a (select b (state hz hu ht r)) := by
  apply ext_inner_left ℂ
  intro u
  rw [two_select,two_select,integral_integral_swap (test_integrable a b u r (triple_L2 hz hu hd r))]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [triple_swap _ _ _ _ _ hz hu hd,mul_left_comm]

set_option maxHeartbeats 650000 in
theorem reverse_select (ht : 1 < sq (dual D)) (r : Point) (b : Scalar) :
    (select b : Vec Scalar →L[ℂ] Scalar).compLp (state hz hu hd r) =
      select b (state hz hu ht r) := by
  refine select_ext (F := Scalar) (fun a => ?_)
  exact Eq.trans (select_lift (F := Vec Scalar) (G := Scalar) (select b) a (state hz hu hd r))
    (exchange hz hu hd ht r a b)

end GaussianActivation.Schmidt
end
