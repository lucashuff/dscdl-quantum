module

public import GaussianActivationFull.Information
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

/-- Real phase space, including the trivial phase space. -/
structure Canonical (J : Cross V) : Prop where
  alt : Alternating J
  sep : ∀ x, (∀ y, J x y = 0) → x = 0

structure Definite (W : Cross V) : Prop where
  sym : Short.Symmetric W
  pos : ∀ x, x ≠ 0 → 0 < W x x

lemma Definite.nonneg (h : Definite W) (x : V) : 0 ≤ W x x := by
  by_cases hx : x = 0
  · simp [hx]
  exact (h.pos x hx).le

lemma cov_nonneg (hj : Alternating J) (h : Covers W J) : Nonnegative W := by
  intro x
  have ht := h.2 x x
  rw [alternating_diag hj] at ht
  linarith

lemma double_nonneg (hj : Alternating J) (h : Covers W J) : Nonnegative (double W J) := by
  rintro ⟨x,y⟩
  rw [double_diag hj]
  exact sub_nonneg.mpr (h.2 x y)

lemma definite_of_covers (hj : Canonical J) (h : Covers W J) : Definite W := by
  refine ⟨h.1, fun x hx => lt_of_le_of_ne (cov_nonneg hj.alt h x) ?_⟩
  intro hz
  apply hx
  apply hj.sep
  intro y
  have hh := Short.null (double_sym h.1 hj.alt) (double_nonneg hj.alt h)
    (u := (x,0)) (by simp [double_val,hz.symm]) (0,y)
  simp only [double_val,map_zero,LinearMap.zero_apply,add_zero,sub_zero,zero_add] at hh
  exact (hj.alt x y).trans (by rw [hh,neg_zero])

lemma scalar_alt (hj : Alternating J) (r : ℝ) : Alternating (r • J) := by
  intro x y
  simp only [LinearMap.smul_apply,smul_eq_mul,hj x y,mul_neg]

lemma scaled_cover (hj : Alternating J) (h : Covers W J) {t : ℝ} (ht : |t| ≤ 1) :
    Covers W (t • J) := by
  refine ⟨h.1,fun x y => ?_⟩
  have hh := h.2 y x
  rw [hj y x] at hh
  have hb : |2*J x y| ≤ W x x + W y y := abs_le.mpr ⟨by linarith, h.2 x y⟩
  change 2 * (t * J x y) ≤ _
  rw [mul_left_comm]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact
    (mul_le_of_le_one_left (abs_nonneg _) ht).trans hb)

lemma double_definite (hj : Alternating J) (h : Covers W J) (hw : Definite W)
    {t : ℝ} (ht : |t| < 1) : Definite (double W (t • J)) := by
  refine ⟨double_sym hw.sym (scalar_alt hj t),?_⟩
  rintro ⟨x,y⟩ hxy
  have hh := h.2 y x
  rw [hj y x] at hh
  have hb : |2*J x y| ≤ W x x + W y y := abs_le.mpr ⟨by linarith, h.2 x y⟩
  have hp : 0 < W x x + W y y := by
    by_cases hx : x = 0
    · exact add_pos_of_nonneg_of_pos (hw.nonneg x) (hw.pos y
        (fun hy => hxy (Prod.ext hx hy)))
    exact add_pos_of_pos_of_nonneg (hw.pos x hx) (hw.nonneg y)
  rw [double_diag (scalar_alt hj t),sub_pos]
  change 2 * (t * J x y) < _
  rw [mul_left_comm]
  apply (le_abs_self _).trans_lt
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg t)).trans_lt (mul_lt_of_lt_one_left hp ht)

end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

variable [FiniteDimensional ℝ V]

lemma continuous_form (F : Cross V) : Continuous (fun x : V × V => F x.1 x.2) := by
  let T : V →ₗ[ℝ] (V →L[ℝ] ℝ) := {
    toFun x := (F x).toContinuousLinearMap
    map_add' x y := by ext z; exact LinearMap.congr_fun (map_add F x y) z
    map_smul' r x := by ext z; exact LinearMap.congr_fun (map_smul F r x) z }
  exact (T.continuous_of_finiteDimensional.comp continuous_fst).clm_apply continuous_snd

def size (W : Cross V) (p : V × V) := W p.1 p.1 + W p.2 p.2

omit [FiniteDimensional ℝ V] in
lemma size_pos (hw : Definite W) {p : V × V} (h : p ≠ 0) : 0 < size W p := by
  by_cases hx : p.1 = 0
  · exact add_pos_of_nonneg_of_pos (hw.nonneg _) (hw.pos _
      (fun hy => h (Prod.ext hx hy)))
  exact add_pos_of_pos_of_nonneg (hw.pos _ hx) (hw.nonneg _)

def area (W J : Cross V) (p : V × V) := J p.1 p.2 / size W p

omit [FiniteDimensional ℝ V] in
lemma area_scale (W J : Cross V) {t : ℝ} (ht : t ≠ 0) (p : V × V) :
    area W J (t • p) = area W J p := by
  simp only [area,size,Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [← mul_add,← mul_add,mul_div_mul_left _ _ ht,mul_div_mul_left _ _ ht]

lemma area_max (hw : Definite W) (hj : Canonical J) [Nontrivial V] :
    ∃ p : V × V, 0 < area W J p ∧ ∀ q, area W J q ≤ area W J p := by
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨y,hy⟩ : ∃ y, 0 < J x y := by
    by_contra! hn
    exact hx (hj.sep x fun y => le_antisymm (hn y)
      (by simpa only [map_neg,neg_nonpos] using hn (-y)))
  have hp (p : V × V) (h : p ∈ Metric.sphere (0 : V × V) 1) : 0 < size W p :=
    size_pos hw (by intro hz; simp [hz] at h)
  have hc : ContinuousOn (area W J) (Metric.sphere (0 : V × V) 1) :=
    (continuous_form J).continuousOn.div
      (((continuous_form W).comp (continuous_fst.prodMk continuous_fst)).add
        ((continuous_form W).comp (continuous_snd.prodMk continuous_snd))).continuousOn
      (fun p h => (hp p h).ne')
  have hn (q : V × V) (h : q ≠ 0) :
      ‖q‖⁻¹ • q ∈ Metric.sphere (0 : V × V) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hz : (x,y) ≠ (0 : V × V) := fun he => hx (congrArg Prod.fst he)
  obtain ⟨p,_,h⟩ := (isCompact_sphere (0 : V × V) 1).exists_isMaxOn
    ⟨_,hn _ hz⟩ hc
  have hm (q : V × V) (hq : q ≠ 0) : area W J q ≤ area W J p := by
    have hh : area W J (‖q‖⁻¹ • q) ≤ area W J p := h (hn q hq)
    rwa [area_scale _ _ (inv_ne_zero (norm_ne_zero_iff.mpr hq))] at hh
  have hh : 0 < area W J p := (div_pos hy (size_pos hw hz)).trans_le (hm _ hz)
  refine ⟨p,hh,fun q => ?_⟩
  by_cases hq : q = 0
  · simpa [area,hq] using hh.le
  exact hm q hq

end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

structure Pair (W J : Cross V) (ν : ℝ) (x y : V) : Prop where
  freq : 0 < ν
  unit : J x y = 1
  first : ∀ z, W z x = ν * J z y
  second : ∀ z, W z y = ν * J x z

variable [FiniteDimensional ℝ V]

lemma sharp_bound (hw : Definite W) (hj : Canonical J) [Nontrivial V] :
    ∃ (ν : ℝ) (x y : V), 0 < ν ∧ 0 < J x y ∧ Covers W (ν • J) ∧
      W x x + W y y = 2*ν*J x y := by
  obtain ⟨⟨x,y⟩,ha,hm⟩ := area_max hw hj
  let m := area W J (x,y)
  let ν := (2*m)⁻¹
  have hn : 0 < ν := inv_pos.mpr (mul_pos (by norm_num) ha)
  have he : 2 * ν * m = 1 := by
    unfold ν
    have hh : m ≠ 0 := ha.ne'
    field_simp
  have hh (q : V × V) : J q.1 q.2 ≤ m * size W q := by
    by_cases hq : q = 0
    · simp [hq,size]
    exact (div_le_iff₀ (size_pos hw hq)).mp (hm q)
  have hz : (x,y) ≠ (0:V × V) := by
    intro h
    rw [h] at ha
    simp [area] at ha
  have hxy : m * size W (x,y) = J x y := div_mul_cancel₀ _ (size_pos hw hz).ne'
  refine ⟨ν,x,y,hn,(mul_pos ha (size_pos hw hz)).trans_eq hxy,⟨hw.sym,?_⟩,?_⟩
  · intro a b
    change 2*(ν*J a b) ≤ _
    rw [← mul_assoc]
    have ht := mul_le_mul_of_nonneg_left (hh (a,b)) (by positivity : 0 ≤ 2*ν)
    rw [← mul_assoc,he,one_mul] at ht
    exact ht
  rw [← hxy,← mul_assoc,he,one_mul]
  rfl

theorem pair_exists (hw : Definite W) (hj : Canonical J) [Nontrivial V] :
    ∃ (ν : ℝ) (x y : V), Pair W J ν x y := by
  obtain ⟨ν,x,y,hν,hjxy,h,he⟩ := sharp_bound hw hj
  have ha := scalar_alt hj.alt ν
  have hz : double W (ν • J) (x,y) (x,y) = 0 := by
    rw [double_diag ha,he,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,mul_assoc,sub_self]
  have hn := Short.null (double_sym h.1 ha) (double_nonneg ha h) hz
  let r := (Real.sqrt (J x y))⁻¹
  have hr : r * r * J x y = 1 := by
    unfold r
    rw [← mul_inv,Real.mul_self_sqrt hjxy.le,inv_mul_cancel₀ hjxy.ne']
  refine ⟨ν,r • x,r • y,hν,?_,?_,?_⟩
  · simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,hr]
  · intro z
    have hx := hn (z,0)
    simp only [double_val,LinearMap.smul_apply,smul_eq_mul,map_zero,LinearMap.zero_apply,
      add_zero,sub_eq_zero] at hx
    rw [map_smul,map_smul,hx,smul_eq_mul,smul_eq_mul,mul_left_comm]
  intro z
  have hy := hn (0,z)
  simp only [double_val,LinearMap.smul_apply,smul_eq_mul,map_zero,LinearMap.zero_apply,
    zero_add,sub_zero,hj.alt z x] at hy
  rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  rw [show W z y = ν * J x z by linarith]
  ring

omit [FiniteDimensional ℝ V] in
lemma Pair.ge {ν : ℝ} {x y : V} (p : Pair W J ν x y) (h : Covers W J) : 1 ≤ ν := by
  have he := h.2 x y
  rw [p.first,p.second,p.unit] at he
  linarith

end GaussianActivation.Williamson

end
