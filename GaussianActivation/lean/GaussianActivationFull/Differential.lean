module

public import GaussianActivationFull.Field

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

def step (v : H) (t : ℝ) := t⁻¹ • (orbit C U x v t - v)

theorem field_iff (v w : H) : Field C U x v w ↔
    Tendsto (step C U x v) (𝓝[≠] (0:ℝ)) (𝓝 (Complex.I • w)) := by
  simp only [Field,hasDerivAt_iff_tendsto_slope_zero,zero_add,zero_time]
  rfl

lemma step_inner (v : H) (y : A) (s t : ℝ) :
    ⟪step C U x v s,step C U y v t⟫_ℂ =
      (⟪orbit C U x v s,orbit C U y v t⟫_ℂ -
       ⟪orbit C U x v s,v⟫_ℂ - ⟪v,orbit C U y v t⟫_ℂ + ⟪v,v⟫_ℂ) / ((s:ℂ)*t) := by
  simp only [step,← Complex.coe_smul,inner_smul_left,inner_smul_right,
    map_inv₀,Complex.conj_ofReal,Complex.ofReal_inv,inner_sub_left,inner_sub_right]
  rw [div_eq_mul_inv,mul_inv]
  ring

lemma of_inner_limit [CompleteSpace H] (v : H) (b : ℂ)
    (h : Tendsto (fun p : ℝ × ℝ => ⟪step C U x v p.1,step C U x v p.2⟫_ℂ)
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 b)) : ∃ w, Field C U x v w := by
  suffices hc : Cauchy (map (step C U x v) (𝓝[≠] 0)) by
    obtain ⟨w,hw⟩ := cauchy_map_iff_exists_tendsto.mp hc
    refine ⟨-Complex.I • w,(field_iff _ _ _ _ _).mpr ?_⟩
    rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
    exact hw
  rw [cauchy_map_iff',tendsto_uniformity_iff_dist_tendsto_zero]
  have hr := (Complex.continuous_re.tendsto _).comp h
  have hd := hr.comp (tendsto_id.prodMk tendsto_id)
  have hs : Tendsto (fun t => ‖step C U x v t‖^2) (𝓝[≠] 0) (𝓝 b.re) := by
    simpa only [Function.comp_def,id_eq,ip_square,Complex.ofReal_re] using hd
  have hl := (((hs.comp tendsto_fst).sub ((tendsto_const_nhds (x := (2:ℝ))).mul hr)).add
    (hs.comp tendsto_snd)).sqrt
  rw [show b.re - 2*b.re + b.re = 0 by ring,Real.sqrt_zero] at hl
  refine hl.congr (fun p => ?_)
  change Real.sqrt (‖step C U x v p.1‖^2 - 2 * (⟪step C U x v p.1,step C U x v p.2⟫_ℂ).re +
    ‖step C U x v p.2‖^2) = dist _ _
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (step C U x v p.1 - step C U x v p.2)),
    norm_sub_sq (𝕜 := ℂ)]
  rfl

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

lemma slope_limit {f : ℝ → ℂ} {b : ℂ} (hf : HasDerivAt f b 0) (h : f 0 = 1) :
    Tendsto (fun t : ℝ => (f t-1)/(t:ℂ)) (𝓝[≠] 0) (𝓝 b) := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf
  simp only [zero_add,h,← Complex.coe_smul,Complex.ofReal_inv,smul_eq_mul] at hf
  exact hf.congr (fun t => by rw [div_eq_mul_inv,mul_comm])

lemma exp_limit (b : ℂ) :
    Tendsto (fun p : ℝ × ℝ => (Complex.exp ((p.1:ℂ) * p.2 * b)-1)/((p.1:ℂ)*p.2))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 b) := by
  have h := (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const b).cexp).comp_ofReal
  simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] at h
  have ht : Tendsto (fun p : ℝ × ℝ => p.1*p.2) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hl : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 0) :=
        tendsto_fst.mono_right nhdsWithin_le_nhds
      have hr : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 0) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      simpa only [zero_mul] using hl.mul hr
    exact ((tendsto_fst.eventually self_mem_nhdsWithin).and
      (tendsto_snd.eventually self_mem_nhdsWithin)).mono fun _ hh => mul_ne_zero hh.1 hh.2
  simpa only [Function.comp_def,Complex.ofReal_mul] using (slope_limit h (by simp)).comp ht

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

abbrev near := 𝓝[≠] (0 : ℝ)
abbrev grid := near ×ˢ near

variable (f : A → ℂ) (x y : A)

def along (s : ℝ) := f (s • x)
def atPair (p : ℝ × ℝ) := f (p.2 • y - p.1 • x)
def apart (p : ℝ × ℝ) := along f (-x) p.1 * along f y p.2
def covDiff (p : ℝ × ℝ) := (atPair f x y p - apart f x y p) / ((p.1:ℂ)*p.2)

structure Differential (W : Cross A) (d : A →ₗ[ℝ] ℝ) : Prop where
  zero : f 0 = 1
  first : ∀ x, HasDerivAt (along f x) ((d x:ℂ)*Complex.I) 0
  mixed : ∀ x y, Tendsto (covDiff f x y) grid (𝓝 (W x y:ℂ))

lemma nearby_left : Tendsto (fun p : ℝ × ℝ => p.1) grid (𝓝 0) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

lemma nearby_right : Tendsto (fun p : ℝ × ℝ => p.2) grid (𝓝 0) :=
  tendsto_snd.mono_right nhdsWithin_le_nhds

lemma pair_limit (hf : ContinuousAt f 0) (hz : f 0 = 1) :
    Tendsto (atPair f x y) grid (𝓝 1) := by
  have he : Tendsto (fun p : ℝ × ℝ => p.2 • y - p.1 • x) grid (𝓝 0) := by
    simpa using (nearby_right.smul (tendsto_const_nhds (x:=y))).sub
      (nearby_left.smul (tendsto_const_nhds (x:=x)))
  rw [← hz]
  exact hf.tendsto.comp he

lemma apart_limit (hf : ∀ a, ContinuousAt (along f a) 0) (hz : f 0 = 1) :
    Tendsto (apart f x y) grid (𝓝 1) := by
  have hh (a : A) : Tendsto (along f a) (𝓝 0) (𝓝 1) := by
    simpa [along,hz] using (hf a).tendsto
  exact (one_mul (1:ℂ)) ▸ (((hh (-x)).comp nearby_left).mul ((hh y).comp nearby_right))

variable {f} {W V : Cross A} {d r : A →ₗ[ℝ] ℝ}

lemma Differential.mul {g : A → ℂ} (h : Differential f W d) (h' : Differential g V r)
    (hg : ContinuousAt g 0) :
    Differential (fun x => f x * g x) (W+V) (d+r) := by
  refine ⟨by rw [h.zero,h'.zero,one_mul],fun x => ?_,fun x y => ?_⟩
  · have hu := (h.first x).mul (h'.first x)
    have e : along f x 0 = 1 := by rw [along,zero_smul,h.zero]
    have e' : along g x 0 = 1 := by rw [along,zero_smul,h'.zero]
    rw [e,e',mul_one,one_mul,← add_mul,← Complex.ofReal_add] at hu
    exact hu
  have hu := ((h.mixed x y).mul (pair_limit g x y hg h'.zero)).add
    ((apart_limit f x y (fun a => (h.first a).continuousAt) h.zero).mul (h'.mixed x y))
  rw [mul_one,one_mul,← Complex.ofReal_add] at hu
  refine hu.congr fun p => ?_
  simp only [covDiff,atPair,apart,along,div_eq_mul_inv]
  ring

lemma Differential.pull (h : Differential f W d) (M : B →ₗ[ℝ] A) :
    Differential (fun b => f (M b)) (W.compl₁₂ M M) (d.comp M) := by
  refine ⟨by rw [map_zero,h.zero],fun x => ?_,fun x y => ?_⟩
  · rw [show along (fun b => f (M b)) x = along f (M x) by funext t; simp only [along,map_smul]]
    exact h.first _
  rw [show covDiff (fun b => f (M b)) x y = covDiff f (M x) (M y) by
    funext p; simp only [covDiff,atPair,apart,along,map_smul,map_neg,map_sub]]
  exact h.mixed _ _

end GaussianActivation.Oscillator.Quadrature

end
