module

public import GaussianActivation.Register

@[expose] public section
noncomputable section
/- The pre-inner-product construction in this file adapts the formal
sum and completion argument of Mathlib.Analysis.InnerProductSpace.Reproducing
to scalar kernels with finite tests. PositiveKernel.re_sum and the
realization by point vectors are proved here for this convention.
Copyright (c) 2026 Hampus Nyberg. All rights reserved.
Released under Apache 2.0 license as described in licenses/Apache-2.0.txt.
Authors of the original module: Hampus Nyberg, Yaël Dillies
-/
namespace GaussianActivation.Boson
open Matrix
open scoped InnerProductSpace ComplexOrder ComplexConjugate
/-- Global kernels on arbitrary sets, tested only through their finite
submatrices. The Hilbert realization below uses the completion of formal
finite sums, following the construction in Mathlib's Reproducing module. -/
def PositiveKernel {A : Type} (g : A → A → ℂ) : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → A), (Matrix.of fun i j => g (x i) (x j)).PosSemidef

namespace PositiveKernel
variable {A : Type} {g : A → A → ℂ}

lemma hermitian (h : PositiveKernel g) (x y : A) : conj (g x y) = g y x :=
  (h (fun b : Bool => if b then x else y)).isHermitian.apply false true

lemma re_sum (h : PositiveKernel g) (v : A →₀ ℂ) :
    0 ≤ (v.sum fun i x => v.sum fun j y => star x * g i j * y).re := by
  let M : Mat v.support := Matrix.of fun i j => g i.val j.val
  let w : v.support → ℂ := fun i => v i.val
  have ht : 0 ≤ star w ⬝ᵥ (M *ᵥ w) := (posSemidef_iff_dotProduct_mulVec.mp
    (h (fun i : v.support => i.val))).2 _
  apply (Complex.nonneg_iff.mp _).1
  convert ht using 1
  simp only [Finsupp.sum,dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum,M,w,of_apply,
    mul_assoc]
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  exact (Finset.sum_attach _ _).symm

set_option linter.unusedVariables false in
/-- Formal vectors. Zero-norm vectors are identified on completion. -/
abbrev Pre (g : A → A → ℂ) := A →₀ ℂ

variable [hg : Fact (PositiveKernel g)]
instance geom : PreInnerProductSpace.Core ℂ (Pre g) where
  inner f v := f.sum fun i x => v.sum fun j y => star x * g i j * y
  conj_inner_symm f v := by
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum]
    congr! 6
    simp only [Complex.star_def,map_mul,Complex.conj_conj,hermitian (g := g) hg.out]
    ring
  add_left f v w := by
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add,add_mul]
  smul_left f c v := by
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum,← mul_assoc]
  re_inner_nonneg := re_sum (g := g) hg.out

instance preNorm : SeminormedAddCommGroup (Pre g) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
instance preIP : InnerProductSpace ℂ (Pre g) := .ofCore _

abbrev Hilbert (g : A → A → ℂ) [Fact (PositiveKernel g)] := UniformSpace.Completion (Pre g)

def ray (g : A → A → ℂ) [Fact (PositiveKernel g)] (x : A) : Hilbert g :=
  UniformSpace.Completion.coe' (Finsupp.single x 1 : Pre g)

lemma ray_ip (x y : A) : ⟪ray g x,ray g y⟫_ℂ = g x y := by
  rw [ray,ray,UniformSpace.Completion.inner_coe]
  change (Finsupp.single x (1:ℂ)).sum (fun i a =>
    (Finsupp.single y (1:ℂ)).sum fun j b => star a * g i j * b) = _
  simp

end PositiveKernel
end GaussianActivation.Boson
end
