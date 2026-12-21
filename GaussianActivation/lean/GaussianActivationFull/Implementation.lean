module

public import GaussianActivationFull.TensorEntropy

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator.Chart
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate TraceTopology

variable {X Y : System} {A B I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    (b : HilbertBasis I ℂ C.Space) (c : HilbertBasis J ℂ D.Space)

/-- A continuous change of tests, with an arbitrary real linear phase.
Surjectivity is used only to prove irreducibility. -/
structure Relabel (X Y : System) where
  gain : X.V →+ Y.V
  cont : Continuous gain
  onto : Function.Surjective gain
  phase : ∀ x y, Y.phase (gain x) (gain y) = X.phase x y
  shift : X.V →+ ℝ
  smooth : Continuous shift

namespace Relabel

variable (R : Relabel X Y)

def offset (x : X.V) := Complex.exp ((R.shift x : ℂ)*Complex.I)

lemma norm_offset (x : X.V) : ‖R.offset x‖ = 1 := by simp [offset,Complex.norm_exp]

lemma unit (x : X.V) : R.offset x ≠ 0 := Complex.exp_ne_zero _

def twist : Regular X D.Space where
  W x := LinearMap.isometryOfInner (𝕜 := ℂ)
    (R.offset x • (D.weyl.W (R.gain x)).toLinearMap) (fun a b => by
      simp only [LinearMap.smul_apply,LinearIsometry.coe_toLinearMap,inner_smul_left,
        inner_smul_right,LinearIsometry.inner_map_map,← mul_assoc]
      rw [Complex.mul_conj',R.norm_offset]
      simp)
  zero v := by
    change R.offset 0 • D.weyl.W (R.gain 0) v = _
    simp [offset,D.weyl.zero]
  mul x y v := by
    change R.offset x • D.weyl.W (R.gain x) (R.offset y • D.weyl.W (R.gain y) v) =
      _ • R.offset (x+y) • D.weyl.W (R.gain (x+y)) v
    rw [map_smul,D.weyl.mul,R.phase,map_add,offset,offset,offset,map_add,Complex.ofReal_add,
      add_mul,Complex.exp_add,smul_smul,smul_smul,smul_smul]
    congr 1
    ring
  cont v := by
    change Continuous (fun x => R.offset x • D.weyl.W (R.gain x) v)
    have hc : Continuous R.offset := Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp R.smooth).mul continuous_const)
    exact hc.smul ((D.weyl.cont v).comp R.cont)

end Relabel

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Chart
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate TraceTopology

variable {X Y : System} {A B I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    (b : HilbertBasis I ℂ C.Space) (c : HilbertBasis J ℂ D.Space)

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] (R : Relabel X Y)

omit [FiniteDimensional ℝ B] in
lemma intertwining_isometry :
    ∃ U : C.Space →ₗᵢ[ℂ] D.Space,
      ∀ x v, U (C.weyl.W x v) = (R.twist D).W x (U v) := by
  classical
  obtain ⟨J,T,hT⟩ := stone_von_neumann C (R.twist D)
  obtain ⟨j⟩ : Nonempty J := by
    by_contra hn
    have hh : T (D.ket 0) = T 0 := Tensor.ext fun j => (hn ⟨j⟩).elim
    have ht := D.ket_self 0
    rw [T.injective hh,inner_zero_right] at ht
    exact zero_ne_one ht
  let S := (incl (F := C.Space) j).toLinearMap.isometryOfInner
    (fun x y => by
      change ⟪incl j x,incl j y⟫_ℂ = _
      rw [incl_apply,incl_apply,lp.inner_single_left,lp.single_apply_self])
  refine ⟨T.symm.toLinearIsometry.comp S,fun x v => T.injective ?_⟩
  change T (T.symm (incl j (C.weyl.W x v))) =
    T ((R.twist D).W x (T.symm (incl j v)))
  rw [T.apply_symm_apply]
  apply Tensor.ext
  intro k
  rw [hT,T.apply_symm_apply]
  exact congrArg (fun w : Tensor J C.Space => w k)
    (Tensor.single (C.weyl.W x).toContinuousLinearMap j v).symm

omit [FiniteDimensional ℝ A] in
lemma Relabel.surjective {U : C.Space →ₗᵢ[ℂ] D.Space}
    (h : ∀ x v, U (C.weyl.W x v) = (R.twist D).W x (U v)) :
    Function.Surjective U := by
  let V := U.toContinuousLinearMap.adjoint
  have hi (v : C.Space) : V (U v) = v := by
    apply ext_inner_left ℂ
    intro w
    rw [show V = U.toContinuousLinearMap.adjoint from rfl,ContinuousLinearMap.adjoint_inner_right]
    exact U.inner_map_map w v
  have hv (x : X.V) (v : D.Space) : V ((R.twist D).W x v) = C.weyl.W x (V v) := by
    apply ext_inner_left ℂ
    intro w
    rw [weyl_adjoint C.weyl C.law]
    change ⟪w,U.toContinuousLinearMap.adjoint _⟫_ℂ =
      ⟪_,U.toContinuousLinearMap.adjoint _⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
    change ⟪U w,(R.twist D).W x v⟫_ℂ = ⟪U (C.weyl.W (-x) w),v⟫_ℂ
    rw [h,weyl_adjoint _ C.law]
  let P := U.toContinuousLinearMap.comp V
  have hc (y : Y.V) (v : D.Space) : P (D.weyl.W y v) = D.weyl.W y (P v) := by
    obtain ⟨x,rfl⟩ := R.onto y
    have he : P ((R.twist D).W x v) = (R.twist D).W x (P v) := by
      change U (V ((R.twist D).W x v)) = _
      rw [hv,h]; rfl
    change P (R.offset x • D.weyl.W (R.gain x) v) = R.offset x • D.weyl.W (R.gain x) (P v) at he
    rw [map_smul] at he
    exact (smul_right_injective _ (R.unit x)) he
  have hs := D.scalar_commutant P hc
  have hn : ⟪D.ket 0,P (D.ket 0)⟫_ℂ = 1 := by
    have he := congrArg (inner ℂ (U (C.ket 0))) (hs (U (C.ket 0)))
    rw [show P (U (C.ket 0)) = U (C.ket 0) from congrArg U (hi _),
      inner_smul_right,U.inner_map_map,C.ket_self,mul_one] at he
    exact he.symm
  intro v
  exact ⟨V v,(hs v).trans (by rw [hn,one_smul])⟩

theorem implement :
    ∃ U : C.Space ≃ₗᵢ[ℂ] D.Space,
      ∀ x v, U (C.weyl.W x v) = R.offset x • D.weyl.W (R.gain x) (U v) := by
  obtain ⟨U,h⟩ := C.intertwining_isometry D R
  exact ⟨LinearIsometryEquiv.ofSurjective U (R.surjective C D h),h⟩

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Chart
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate TraceTopology

variable {X Y : System} {A B I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    (b : HilbertBasis I ℂ C.Space) (c : HilbertBasis J ℂ D.Space)

variable (R : Relabel X Y)

def Implements (U : C.Space ≃ₗᵢ[ℂ] D.Space) :=
  ∀ x v, U (C.weyl.W x v) = R.offset x • D.weyl.W (R.gain x) (U v)

theorem implemented_symbol {U : C.Space ≃ₗᵢ[ℂ] D.Space} (h : C.Implements D R U)
    (σ : Trace D.Space) (x : X.V) :
    C.symbol (push U.symm.toContinuousLinearEquiv.toContinuousLinearMap σ) x =
      R.offset x * D.symbol σ (R.gain x) := by
  let V := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he : V.adjoint.comp ((C.weyl.W x).toContinuousLinearMap.comp V) =
      R.offset x • (D.weyl.W (R.gain x)).toContinuousLinearMap := by
    ext y
    apply ext_inner_left ℂ
    intro z
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
    change ⟪U.symm z,C.weyl.W x (U.symm y)⟫_ℂ = _
    rw [← U.inner_map_map,h x _,U.apply_symm_apply,U.apply_symm_apply]
    rfl
  change (push V σ).val (C.weyl.W x).toContinuousLinearMap = _
  rw [push_eval,he,map_smul]
  rfl

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

theorem relabel_entropy (ρ : Trace C.Space) (σ : Trace D.Space) {s : ℝ}
    (h : ∀ x, C.symbol ρ x = R.offset x * D.symbol σ (R.gain x))
    (hs : HasEntropy σ s) : HasEntropy ρ s := by
  obtain ⟨U,hU⟩ := C.implement D R
  have he : ρ = push U.symm.toContinuousLinearEquiv.toContinuousLinearMap σ := by
    apply C.injective
    funext x
    exact (h x).trans (C.implemented_symbol D R hU σ x).symm
  rw [he]
  exact hs.unitary U.symm

end GaussianActivation.Oscillator.Chart

end
