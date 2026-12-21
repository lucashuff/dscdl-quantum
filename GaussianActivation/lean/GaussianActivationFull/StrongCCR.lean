module

public import GaussianActivationFull.Moments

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

variable {C U x} {a b v w : H}

lemma Field.zero (C : Chart X A) (U : Regular X H) (x : A) : Field C U x 0 0 := by
  unfold Field orbit
  simp
  exact hasDerivAt_const _ _

lemma Field.plus (h : Field C U x v w) (k : Field C U x a b) : Field C U x (v+a) (w+b) := by
  rw [Field,smul_add]
  exact (HasDerivAt.add h k).congr_of_eventuallyEq (Eventually.of_forall fun _ => map_add _ _ _)

lemma Field.scale (h : Field C U x v w) (c : ℂ) : Field C U x (c • v) (c • w) := by
  rw [Field,smul_comm Complex.I c]
  exact (HasDerivAt.const_smul c h).congr_of_eventuallyEq (Eventually.of_forall fun _ => map_smul _ _ _)

def domain (C : Chart X A) (U : Regular X H) (x : A) : Submodule ℂ H where
  carrier := {v | ∃ w, Field C U x v w}
  zero_mem' := ⟨0,Field.zero C U x⟩
  add_mem' := by
    rintro v a ⟨w,h⟩ ⟨b,k⟩
    exact ⟨_,h.plus k⟩
  smul_mem' := by
    rintro c v ⟨w,h⟩
    exact ⟨_,h.scale c⟩

def action (C : Chart X A) (U : Regular X H) (x : A) : domain C U x →ₗ[ℂ] H where
  toFun z := z.property.choose
  map_add' u v := Field.unique (u+v).property.choose_spec
    (Field.plus u.property.choose_spec v.property.choose_spec)
  map_smul' c v := Field.unique (c • v).property.choose_spec (Field.scale v.property.choose_spec c)

lemma acts (u : domain C U x) : Field C U x u (action C U x u) := u.property.choose_spec

theorem dense_domain [CompleteSpace H] (C : Chart X A) (U : Regular X H) (x : A) :
    (domain C U x)ᗮ = ⊥ := by
  refine eq_bot_iff.mpr fun w hw => ?_
  have k := (selfadjoint C U x 0 w).mpr fun a b ha => by
    rw [inner_zero_right]; exact (Submodule.mem_orthogonal _ _).mp hw _ ⟨b,ha⟩
  exact k.unique (Field.zero C U x)

lemma weak_bound (h : Field C U x a b) (v : H) {r : ℝ}
    (hr : ∀ᶠ t in 𝓝[>] 0, ‖step C U x v t‖ ≤ r) : ‖⟪v,b⟫_ℂ‖ ≤ r*‖a‖ := by
  have hs := ((field_iff _ _ _ _ _).mp h).comp neg_near
  have hh := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hs
  have hu (t : ℝ) : ⟪v,step C U x a (-t)⟫_ℂ = -⟪step C U x v t,a⟫_ℂ := by
    simp only [step,← Complex.coe_smul,inner_smul_left,inner_smul_right,inner_sub_left,
      inner_sub_right,adjoint_orbit,neg_neg,inv_neg,Complex.ofReal_neg,Complex.conj_ofReal,neg_mul]
  rw [inner_smul_right] at hh
  have he := hh.norm.mono_left (show 𝓝[>] (0:ℝ) ≤ near from nhdsGT_le_nhdsNE _)
  rw [norm_mul,Complex.norm_I,one_mul] at he
  apply le_of_tendsto he
  filter_upwards [hr] with t ht
  change ‖⟪v,step C U x a (-t)⟫_ℂ‖ ≤ _
  rw [hu,norm_neg]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

theorem bounded_steps [CompleteSpace H] {r : ℝ} (hr : ∀ᶠ t in 𝓝[>] 0, ‖step C U x v t‖ ≤ r) :
    ∃ w, Field C U x v w := by
  let L := ((innerSL ℂ v).toLinearMap).comp (action C U x)
  let T := L.mkContinuous r (fun u => weak_bound (acts u) v hr)
  obtain ⟨F,hF,_⟩ := exists_extension_norm_eq (domain C U x) T
  let w := (toDual ℂ H).symm F
  refine ⟨w,(selfadjoint C U x v w).mpr fun a b h => ?_⟩
  have he : ⟪w,a⟫_ℂ = F a := toDual_symm_apply
  let z : domain C U x := ⟨a,b,h⟩
  have hu : action C U x z = b := (acts z).unique h
  rw [← inner_conj_symm (𝕜 := ℂ) a w,he,← inner_conj_symm (𝕜 := ℂ) b v]
  congr 1
  exact (hF z).trans (congrArg (inner ℂ v) hu)

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

lemma commutation (y : A) (v : H) (t : ℝ) :
    orbit C U x (U.W (C.test y) v) t =
      Complex.exp ((t:ℂ)*(-(2*(omega A x y:ℂ))*Complex.I)) •
        U.W (C.test y) (orbit C U x v t) := by
  rw [orbit,orbit,U.mul,U.mul,smul_smul,add_comm (C.test y),C.ccr,C.ccr,phase,phase,
    ← Complex.exp_add,← omega_eq,← omega_eq,map_smul (omega A y),map_smul (omega A),
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    show omega A y x = -omega A x y by
      rw [omega_eq,omega_eq,← inner_conj_symm (𝕜:=ℂ) x y,Complex.conj_im,neg_neg],
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_neg]
  congr 2
  ring

variable {C U x} {a b c v : H} {y : A}

lemma linear_exp (z : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.exp ((t:ℂ)*z)) z 0 := by
  simpa using (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const z).cexp).comp_ofReal

lemma Field.displace (h : Field C U x v a) (y : A) :
    Field C U x (U.W (C.test y) v)
      (U.W (C.test y) a - (2*(omega A x y:ℂ)) • U.W (C.test y) v) := by
  let V := U.W (C.test y)
  have hu : HasDerivAt (fun t => V (orbit C U x v t)) (Complex.I • V a) 0 := by
    rw [← map_smul]
    exact ((V.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h)
  have hh := (linear_exp (-(2*(omega A x y:ℂ))*Complex.I)).smul hu
  simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,zero_time] at hh
  rw [show Complex.I • V a + (-(2*(omega A x y:ℂ))*Complex.I) • V v =
      Complex.I • (V a - (2*(omega A x y:ℂ)) • V v) by
    rw [smul_sub,smul_smul,neg_mul,neg_smul,mul_comm _ Complex.I,sub_eq_add_neg]] at hh
  exact hh.congr_of_eventuallyEq (Eventually.of_forall fun t => commutation C U x y v t)

/-- Strong CCR. Existence of one of the two products suffices on the
common first-order domain. -/
theorem strong_ccr [CompleteSpace H] (hx : Field C U x v a) (hy : Field C U y v b)
    (hyx : Field C U y a c) :
    Field C U x b (c + (2*(omega A x y:ℂ)*Complex.I) • v) := by
  apply (selfadjoint C U x _ _).mpr
  intro u z hz
  have hh (t : ℝ) : ⟪u,orbit C U y a t - ((t:ℂ)*(2*(omega A x y:ℂ))) • orbit C U y v t⟫_ℂ =
      ⟪z,orbit C U y v t⟫_ℂ := by
    have hd := (hx.displace (t • y)).symmetric hz
    rw [map_smul (omega A x),smul_eq_mul,Complex.ofReal_mul,mul_left_comm] at hd
    exact hd
  have hl : HasDerivAt (fun t : ℝ => (t:ℂ)*(2*(omega A x y:ℂ))) (2*(omega A x y:ℂ)) 0 := by
    simpa using ((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const (2*(omega A x y:ℂ))).comp_ofReal
  have hr := (hasDerivAt_const (0:ℝ) u).inner ℂ
    (HasDerivAt.sub hyx (hl.smul (show HasDerivAt _ _ _ from hy)))
  have hk := (hasDerivAt_const (0:ℝ) z).inner ℂ hy
  have he := HasDerivAt.unique hr (hk.congr_of_eventuallyEq (Eventually.of_forall hh))
  simp only [Complex.ofReal_zero,zero_mul,zero_smul,zero_add,zero_time,inner_zero_left,add_zero,
    inner_sub_right,inner_smul_right] at he
  rw [inner_add_right,inner_smul_right]
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← he]
  linear_combination (norm := ring) 2*(omega A x y:ℂ)*⟪u,v⟫_ℂ * Complex.I_sq

end GaussianActivation.Oscillator.Quadrature

end
