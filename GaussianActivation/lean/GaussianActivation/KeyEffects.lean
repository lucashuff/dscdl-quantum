module

public import GaussianActivation.LocalSupport

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Matrix
variable {X : System}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Any binary test in the commutant, with no Gaussian restriction. -/
structure Effect (R : Regular X H) where
  op : H →L[ℂ] H
  local_op : Commutes R op
  nonneg : ∀ w, 0 ≤ ⟪w,op w⟫_ℂ
  bounded : ∀ w, ⟪w,op w⟫_ℂ ≤ ⟪w,w⟫_ℂ

variable {R : Regular X H} {D : Type} [Fintype D]

def Effect.eval (P : Effect R) (w : H) := (⟪w,P.op w⟫_ℂ).re

lemma Effect.bounds (P : Effect R) (w : H) : 0 ≤ P.eval w ∧ P.eval w ≤ ‖w‖ ^ 2 := by
  refine ⟨(Complex.nonneg_iff.mp (P.nonneg w)).1,?_⟩
  have h := (Complex.le_def.mp (P.bounded w)).1
  rw [ip_square,Complex.ofReal_re] at h
  exact h

def Effect.none (R : Regular X H) : Effect R where
  op := 0
  local_op _ _ := by simp
  nonneg _ := by simp
  bounded _ := by simp

structure POVM (R : Regular X H) (D : Type) [Fintype D] where
  test : D → Effect R
  total : ∀ a b, ∑ j, ⟪a,(test j).op b⟫_ℂ = ⟪a,b⟫_ℂ

theorem POVM.mass (P : POVM R D) (v : H) : ∑ j, (P.test j).eval v = ‖v‖ ^ 2 := by
  simp only [Effect.eval,← Complex.re_sum,P.total,ip_square,Complex.ofReal_re]

variable [CompleteSpace H]

/-- A positive kernel linear in its second input with a diagonal bound
is represented by a positive contraction. -/
theorem represent_effect (k : H → H → ℂ) (hp : PositiveKernel k)
    (ha : ∀ u v w, k u (v+w) = k u v + k u w)
    (hs : ∀ (c : ℂ) u v, k u (c • v) = c * k u v)
    (hb : ∀ u, k u u ≤ ⟪u,u⟫_ℂ) :
    ∃ P : H →L[ℂ] H, ∀ a b, ⟪a,P b⟫_ℂ = k a b := by
  obtain ⟨K,_,_,_,w,hw⟩ := hp.features
  let T : H →ₗ[ℂ] K := {
    toFun := w
    map_add' a b := by
      have he (u) : ⟪w u,w (a+b) - (w a + w b)⟫_ℂ = 0 := by
        rw [inner_sub_right,inner_add_right,hw,hw,hw,ha,sub_self]
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [inner_sub_left,inner_add_left,he,he,he,add_zero,sub_zero]
    map_smul' c a := by
      have he (u) : ⟪w u,w (c • a) - c • w a⟫_ℂ = 0 := by
        rw [inner_sub_right,inner_smul_right,hw,hw,hs,sub_self]
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      change ⟪w (c • a) - c • w a,w (c • a) - c • w a⟫_ℂ = 0
      rw [inner_sub_left,inner_smul_left,he,he,mul_zero,sub_zero] }
  have ht (u) : ‖T u‖ ≤ 1 * ‖u‖ := by
    have hu := hb u
    rw [← hw,ip_square,ip_square] at hu
    have hh := (Complex.le_def.mp hu).1
    rw [Complex.ofReal_re,Complex.ofReal_re] at hh
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
  let L := T.mkContinuous 1 ht
  refine ⟨L.adjoint.comp L,fun a b => ?_⟩
  exact (ContinuousLinearMap.adjoint_inner_right L a (L b)).trans (hw a b)

end GaussianActivation.OneWay
end
