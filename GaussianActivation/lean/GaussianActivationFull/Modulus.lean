module

public import GaussianActivationFull.Sensitivity
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Boson.PositiveKernel Tensor InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma retract_contract (T : H →ₗᵢ[ℂ] K) (x : K) : ‖retract T x‖ ≤ ‖x‖ := by
  apply norm_of_pairing (norm_nonneg _)
  intro y
  rw [inner_retract,← T.norm_map y]
  exact norm_inner_le_norm _ _

theorem same_gram (A B : Op H) (h : ∀ x y, ⟪A x,A y⟫_ℂ = ⟪B x,B y⟫_ℂ) :
    ∃ U V : Op H, Contractive U ∧ Contractive V ∧ U.comp B = A ∧ V.comp A = B := by
  let G (x y : H) := ⟪x,A.adjoint (A y)⟫_ℂ
  have hp : (A.adjoint.comp A).IsPositive := by
    rw [positive_iff]
    intro x
    rw [ContinuousLinearMap.comp_apply,A.adjoint_inner_right]
    exact (show 0 ≤ ⟪A x,A x⟫_ℂ by rw [inner_self_eq_norm_sq_to_K]; positivity)
  let : Fact (PositiveKernel G) := ⟨positive_kernel hp⟩
  obtain ⟨S,hS⟩ := PositiveKernel.isometry (g := G) A
    (fun x y => (A.adjoint_inner_right x (A y)).symm)
  obtain ⟨T,hT⟩ := PositiveKernel.isometry (g := G) B
    (fun x y => (h x y).symm.trans (A.adjoint_inner_right x (A y)).symm)
  refine ⟨S.toContinuousLinearMap.comp (retract T),T.toContinuousLinearMap.comp (retract S),
    fun x => (S.norm_map _).trans_le (retract_contract T x),
    fun x => (T.norm_map _).trans_le (retract_contract S x),?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change S (retract T (B x)) = A x
    rw [← hT,retract_apply,hS]
  · apply ContinuousLinearMap.ext
    intro x
    change T (retract S (A x)) = B x
    rw [← hS,retract_apply,hT]

def modulus (A : Op H) : Op H := CFC.sqrt (star A * A)

theorem modulus_positive (A : Op H) : (modulus A).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)

theorem modulus_square (A : Op H) :
    (modulus A).comp (modulus A) = A.adjoint.comp A :=
  CFC.sqrt_mul_sqrt_self (star A * A) (star_mul_self_nonneg _)

theorem polar (A : Op H) :
    ∃ U V : Op H, Contractive U ∧ Contractive V ∧
      U.comp (modulus A) = A ∧ V.comp A = modulus A := by
  apply same_gram
  intro x y
  rw [← A.adjoint_inner_right]
  exact (congrArg (inner ℂ x) (DFunLike.congr_fun (modulus_square A).symm y)).trans
    ((modulus_positive A).isSymmetric x (modulus A y)).symm

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem left_exists (A : Op H) (ρ : Trace H) :
    ∃ σ : Trace H, ∀ B, σ.val B = ρ.val (B.comp A) := by
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  exact ⟨dyad u (amplify I A v),fun _ => rfl⟩

def left (A : Op H) (ρ : Trace H) : Trace H := (left_exists A ρ).choose

omit [CompleteSpace H] in
lemma left_eval (A : Op H) (ρ : Trace H) (B : Op H) : (left A ρ).val B = ρ.val (B.comp A) :=
  (left_exists A ρ).choose_spec B

lemma operator_left (A : Op H) (ρ : Trace H) :
    operator (left A ρ) = A.comp (operator ρ) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [matrix_element,left_eval,ContinuousLinearMap.comp_apply,← A.adjoint_inner_left,
    matrix_element,rankOne_comp]

theorem positive_operator (ρ : Trace H) : Positive ρ ↔ (operator ρ).IsPositive := by
  constructor
  · rintro ⟨I,u,rfl⟩
    exact operator_positive u
  intro h
  obtain ⟨I,v,hv⟩ := (positive_trace_class _).mp ⟨h,finite_trace ρ⟩
  exact ⟨I,v,operator_injective hv.symm⟩

theorem trace_modulus (ρ : Trace H) :
    ∃ σ : Trace H, operator σ = modulus (operator ρ) ∧ Positive σ ∧ traceNorm ρ = (tr σ).re := by
  obtain ⟨U,V,hU,hV,hu,hv⟩ := polar (operator ρ)
  let σ := left V ρ
  have he : operator σ = modulus (operator ρ) := (operator_left V ρ).trans hv
  have hs := (positive_operator σ).mpr (he.symm ▸ modulus_positive _)
  have hr : left U σ = ρ := operator_injective (by rw [operator_left,he,hu])
  refine ⟨σ,he,hs,le_antisymm (traceNorm_le ?_) (by change (tr (left V ρ)).re ≤ _; unfold tr; rw [left_eval]; exact eval_le_traceNorm ρ hV)⟩
  intro B hB
  rw [← hr,left_eval,← hs.traceNorm_eq]
  exact eval_le_traceNorm σ (fun x => (hB _).trans (hU x))

/-- The bounded-test definition used in the secrecy proof is
Tr sqrt(ρ†ρ) in every orthonormal basis. -/
theorem traceNorm_spectral {I : Type} (b : HilbertBasis I ℂ H) (ρ : Trace H) :
    HasSum (fun i => (⟪b i,modulus (operator ρ) (b i)⟫_ℂ).re) (traceNorm ρ) := by
  obtain ⟨σ,hσ,_,he⟩ := trace_modulus ρ
  rw [← hσ,he]
  exact (basis_trace b σ 1).mapL Complex.reCLM

end GaussianActivation.Oscillator

end
