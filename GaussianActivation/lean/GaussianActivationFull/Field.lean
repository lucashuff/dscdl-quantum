module

public import GaussianActivationFull.Ultraweak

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

def orbit (v : H) (t : ℝ) := U.W (C.test (t • x)) v

lemma zero_time (v : H) : orbit C U x v 0 = v := by simp [orbit,U.zero]

lemma continuous_orbit (v : H) : Continuous (orbit C U x v) :=
  (U.cont v).comp (C.cont.comp (continuous_id.smul continuous_const))

lemma orbit_add (v : H) (s t : ℝ) :
    U.W (C.test (s • x)) (orbit C U x v t) = orbit C U x v (s+t) := by
  rw [orbit,U.mul,C.ccr,phase,orbit,add_smul,map_add]
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,ip_square]
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_im]
  simp

lemma adjoint_orbit (v w : H) (t : ℝ) :
    ⟪v,orbit C U x w t⟫_ℂ = ⟪orbit C U x v (-t),w⟫_ℂ := by
  rw [orbit,weyl_adjoint U C.law,orbit,neg_smul,map_neg]

/-- The graph of the self-adjoint quadrature R(x) for W(t x) = exp(i t R(x)). -/
def Field (v w : H) : Prop := HasDerivAt (orbit C U x v) (Complex.I • w) 0

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

variable [CompleteSpace H]

def primitive (v : H) (s : ℝ) := ∫ t in (0:ℝ)..s, orbit C U x v t

lemma deriv_primitive (v : H) (s : ℝ) :
    HasDerivAt (primitive C U x v) (orbit C U x v s) s := by
  have h := continuous_orbit C U x v
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma translate_primitive (v : H) (s t : ℝ) :
    orbit C U x (primitive C U x v s) t =
      primitive C U x v (t+s) - primitive C U x v t := by
  have h := continuous_orbit C U x v
  let F := (U.W (C.test (t • x))).toContinuousLinearMap
  change F (∫ u in (0:ℝ)..s, orbit C U x v u) = _
  rw [← F.intervalIntegral_comp_comm (h.intervalIntegrable _ _)]
  have he (u : ℝ) : F (orbit C U x v u) = orbit C U x v (t+u) := orbit_add C U x v t u
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_left,add_zero,eq_sub_iff_add_eq,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _)
    (h.intervalIntegrable _ _)

lemma field_primitive (v : H) (s : ℝ) :
    Field C U x (primitive C U x v s) (-Complex.I • (orbit C U x v s - v)) := by
  have h := (HasDerivAt.comp_add_const 0 s (deriv_primitive C U x v (0+s))).sub
    (deriv_primitive C U x v 0)
  rw [zero_add,zero_time] at h
  rw [Field,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => translate_primitive C U x v s t)

lemma adjoint_primitive (v w : H) (s : ℝ) :
    ⟪primitive C U x v s,w⟫_ℂ = ⟪v,-primitive C U x w (-s)⟫_ℂ := by
  let F : H →L[ℝ] ℂ :=
    { toFun := fun u => ⟪u,w⟫_ℂ
      map_add' := fun u v => inner_add_left _ _ _
      map_smul' := fun c u => by rw [← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal]; rfl
      cont := continuous_id.inner continuous_const }
  change F (∫ t in (0:ℝ)..s, orbit C U x v t) = innerSL ℂ v _
  have ht (t : ℝ) : F (orbit C U x v t) = innerSL ℂ v (orbit C U x w (-t)) := by
    change ⟪_,_⟫_ℂ = ⟪_,_⟫_ℂ
    rw [adjoint_orbit,neg_neg]
  rw [← F.intervalIntegral_comp_comm ((continuous_orbit C U x v).intervalIntegrable _ _),
    map_neg,primitive,← (innerSL ℂ v).intervalIntegral_comp_comm
      ((continuous_orbit C U x w).intervalIntegrable _ _)]
  simp_rw [ht]
  rw [intervalIntegral.integral_comp_neg (fun t => innerSL ℂ v (orbit C U x w t)),neg_zero,
    intervalIntegral.integral_symm]

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

variable {C U x} {v w a b : H}

lemma Field.unique (h : Field C U x v w) (k : Field C U x v b) : w = b :=
  (smul_right_injective H Complex.I_ne_zero) (HasDerivAt.unique h k)

lemma Field.symmetric (h : Field C U x v w) (k : Field C U x a b) :
    ⟪a,w⟫_ℂ = ⟪b,v⟫_ℂ := by
  have p := (hasDerivAt_const (0:ℝ) a).inner ℂ h
  have q := HasDerivAt.scomp (h := fun t : ℝ => -t) (0:ℝ)
    (show HasDerivAt (orbit C U x a) (Complex.I • b) (-0) from (neg_zero : -(0:ℝ) = 0).symm ▸ k)
    (hasDerivAt_id' (0:ℝ)).neg
  have hh := q.inner ℂ (hasDerivAt_const (0:ℝ) v)
  simp only [Function.comp_apply] at hh
  simp only [inner_zero_left,add_zero] at p
  simp_rw [adjoint_orbit] at p
  have hh' := p.unique hh
  simp only [inner_zero_right,zero_add,neg_smul,one_smul,
    inner_smul_right,inner_neg_left,inner_smul_left,Complex.conj_I,neg_mul,neg_neg] at hh'
  exact mul_left_cancel₀ Complex.I_ne_zero hh'

variable [CompleteSpace H]

theorem selfadjoint (C : Chart X A) (U : Regular X H) (x : A) (v w : H) :
    Field C U x v w ↔ ∀ a b, Field C U x a b → ⟪a,w⟫_ℂ = ⟪b,v⟫_ℂ := by
  refine ⟨fun h _ _ k => h.symmetric k,fun h => ?_⟩
  have he (s : ℝ) : orbit C U x v s = v + Complex.I • primitive C U x w s := by
    apply ext_inner_left ℂ
    intro a
    have hh := h _ _ (field_primitive C U x a (-s))
    rw [adjoint_primitive,neg_neg,inner_neg_right,inner_smul_left,map_neg,Complex.conj_I,
      neg_neg,inner_sub_left,← adjoint_orbit C U x a v s] at hh
    rw [inner_add_right,inner_smul_right,neg_eq_iff_eq_neg.mp hh,mul_neg,← mul_assoc,
      Complex.I_mul_I,neg_one_mul,neg_neg,add_sub_cancel]
  have hh := ((deriv_primitive C U x w 0).const_smul Complex.I).const_add v
  rw [zero_time] at hh
  exact hh.congr_of_eventuallyEq (Eventually.of_forall he)

end GaussianActivation.Oscillator.Quadrature

end
