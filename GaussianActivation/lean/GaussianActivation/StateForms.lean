module

public import GaussianActivation.Complement

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Module

/-- Physical and partially transposed uncertainty tests, with vacuum
covariance I and the displacement kept separately. The real part of
`H` is the whole covariance, including the cross block. -/
structure PPTState (A B : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] where
  H : Form (A × B)
  d : (A × B) →ₗ[ℝ] ℝ
  canonical : ∀ a b c e, (H (a,b) (c,e)).im = (⟪a,c⟫_ℂ).im + (⟪b,e⟫_ℂ).im
  physical : H.Positive
  ppt : ∀ a b c e, 2 * ((⟪a,c⟫_ℂ).im - (⟪b,e⟫_ℂ).im) ≤
    (H (a,b) (a,b)).re + (H (c,e) (c,e)).re

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- No nonsingularity hypothesis. Factor the Gram matrix in any real basis. -/
theorem finite_gram (F : Form V) (hf : F.Positive) :
    ∃ T : V →ₗ[ℝ] Ket (Fin (finrank ℝ V)), ∀ x y, ⟪T x,T y⟫_ℂ = F x y := by
  let b := Module.finBasis ℝ V
  obtain ⟨Z,hZ⟩ := factor (hf.gram b)
  let T := b.constr ℝ (column Z)
  let G := (Form.vacuum _).pull T
  have hb (i j : Fin (finrank ℝ V)) : G (b i) (b j) = F (b i) (b j) := by
    change ⟪T (b i),T (b j)⟫_ℂ = _
    simp only [T,Module.Basis.constr_basis,column_inner,← hZ,Matrix.of_apply]
  have hleft (i : Fin (finrank ℝ V)) : G.formLin (b i) = F.formLin (b i) :=
    b.ext (fun j => hb i j)
  refine ⟨T,fun x y => ?_⟩
  have he : G.formLin x = F.formLin x := by
    apply b.ext
    intro i
    change G x (b i) = F x (b i)
    rw [← G.herm,← F.herm]
    exact congrArg conj (congrArg (fun f : V →ₗ[ℝ] ℂ => f x) (hleft i))
  exact congrArg (fun f : V →ₗ[ℝ] ℂ => f y) he

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Complex span of vectors obtained from the sender's real test space. -/
def complexRange (U : A →ₗ[ℝ] E) : Submodule ℂ E where
  carrier := {v | ∃ a c, v = U a + Complex.I • U c}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,c,rfl⟩ ⟨b,d,rfl⟩
    exact ⟨a+b,c+d,by rw [map_add,map_add,smul_add]; abel⟩
  smul_mem' := by
    rintro z _ ⟨a,c,rfl⟩
    refine ⟨z.re • a - z.im • c,z.im • a + z.re • c,?_⟩
    have hI : z * Complex.I = -(z.im : ℂ) + z.re * Complex.I := by
      apply Complex.ext <;> simp
    rw [map_sub,map_add,map_smul,map_smul,map_smul,map_smul,
      ← Complex.coe_smul,← Complex.coe_smul,← Complex.coe_smul,← Complex.coe_smul]
    have e1 : z • U a = ((z.re : ℂ) + z.im * Complex.I) • U a :=
      congrArg (fun w : ℂ => w • U a) (Complex.re_add_im z).symm
    rw [smul_add,e1,smul_smul,hI]
    module

/-- The projection preserves both cross pairings. Its complex combinations
can be cancelled using real and imaginary sender coordinates. -/
theorem projected [FiniteDimensional ℂ E] (U : A →ₗ[ℝ] E) (V : B →ₗ[ℝ] E) :
    ∃ M : B →ₗ[ℝ] E, (∀ x a, ⟪M x,U a⟫_ℂ = ⟪V x,U a⟫_ℂ) ∧
      ∀ x y, ∃ a c, U a + M x + Complex.I • (U c + M y) = 0 := by
  let K := complexRange U
  let M := (K.starProjection.toLinearMap.restrictScalars ℝ).comp V
  have hm (x : B) : M x ∈ K := K.starProjection_apply_mem (V x)
  refine ⟨M,?_,?_⟩
  · intro x a
    have ha : U a ∈ K := ⟨a,0,by simp⟩
    have he := K.starProjection_inner_eq_zero (V x) (U a) ha
    rw [inner_sub_left,sub_eq_zero] at he
    exact he.symm
  intro x y
  obtain ⟨a,c,h⟩ := K.neg_mem (K.add_mem (hm x) (K.smul_mem Complex.I (hm y)))
  refine ⟨a,c,?_⟩
  rw [smul_add,add_add_add_comm,← h,neg_add_cancel]

namespace PPTState

/-- Reversal exchanges the parties. The new PPT test follows from
the old one on exchanged real and imaginary arguments. -/
def swap (S : PPTState A B) : PPTState B A where
  H := S.H.pull (LinearEquiv.prodComm ℝ B A).toLinearMap
  d := S.d.comp (LinearEquiv.prodComm ℝ B A).toLinearMap
  canonical a b c e := (S.canonical b a e c).trans (add_comm ..)
  physical := S.physical.pull _
  ppt a b c e := by
    change 2 * (_ - _) ≤ (S.H (b,a) (b,a)).re + (S.H (e,c) (e,c)).re
    have h := S.ppt e c b a
    rw [← inner_conj_symm (𝕜 := ℂ) e b,← inner_conj_symm (𝕜 := ℂ) c a,Complex.conj_im,Complex.conj_im] at h
    linarith only [h]

end PPTState

end GaussianActivation.OneWay
end
