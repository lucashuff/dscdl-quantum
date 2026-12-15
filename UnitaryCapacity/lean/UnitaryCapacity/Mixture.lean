module

public import UnitaryCapacity.Distance
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Nonvacuity and a directly checkable family inside the ball.
Mix any channel with a unitary. The mixture weight bounds the
half-diamond distance, in arbitrary dimension. -/
namespace UnitaryCapacity.Mixture
open Operators Channel Distance Exchange Spectral
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]

theorem schwarz {K : E → Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1)
    (X : Matrix A A ℂ) :
    (dual K X)ᴴ*dual K X ≤ dual K (Xᴴ*X) := by
  let Y := dual K X
  let Z (e) := X*K e-K e*Y
  have h₁ : ∑ e,(K e)ᴴ*Xᴴ*K e=Yᴴ := by
    simp only [Y,dual,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have h₂ : ∑ e,(K e)ᴴ*X*K e=Y := rfl
  have he : dual K (Xᴴ*X)-Yᴴ*Y=∑ e,(Z e)ᴴ*Z e := by
    have e1 (e) : (Z e)ᴴ*Z e =
        (K e)ᴴ*(Xᴴ*X)*K e - Yᴴ*((K e)ᴴ*X*K e) -
        (((K e)ᴴ*Xᴴ*K e)*Y - Yᴴ*((K e)ᴴ*K e)*Y) := by
      simp only [Z,conjTranspose_sub,conjTranspose_mul,Matrix.mul_sub,Matrix.sub_mul,
        Matrix.mul_assoc]
    simp_rw [e1,Finset.sum_sub_distrib,← Matrix.sum_mul,← Matrix.mul_sum]
    rw [ht,Matrix.mul_one,h₁,h₂,sub_self,sub_zero]
    rfl
  rw [Matrix.le_iff,he]
  exact Matrix.posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _

theorem contraction {K : E → Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1)
    (X : Matrix A A ℂ) : ‖dual K X‖ ≤ ‖X‖ := by
  have hw : Xᴴ*X ≤ ((‖X‖^2:ℝ):ℂ) • (1 : Matrix A A ℂ) :=
    upper (posSemidef_conjTranspose_mul_self X).1
      (by rw [Matrix.l2_opNorm_conjTranspose_mul_self,sq])
  have ht' : dual K (((‖X‖^2:ℝ):ℂ) • (1 : Matrix A A ℂ))=
      ((‖X‖^2:ℝ):ℂ) • (1 : Matrix A A ℂ) := by
    simp only [dual,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,← Finset.smul_sum,ht]
  have hh : (dual K X)ᴴ * dual K X ≤ ((‖X‖^2:ℝ):ℂ) • (1 : Matrix A A ℂ) := by
    refine (schwarz ht X).trans (le_trans ?_ ht'.le)
    unfold dual
    exact Finset.sum_le_sum fun e _ =>
      (Matrix.le_iff.mpr (by rw [← Matrix.sub_mul,← Matrix.mul_sub]
                             exact (Matrix.le_iff.mp hw).conjTranspose_mul_mul_same _))
  have h := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg ‖X‖)
    (posSemidef_conjTranspose_mul_self (dual K X)).nonneg).mpr
    (by rw [Algebra.algebraMap_eq_smul_one,← Complex.coe_smul];exact hh)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,← sq] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

def mix (U : Matrix A A ℂ) (K : E → Matrix A A ℂ) (t : ℝ) : Option E → Matrix A A ℂ
  | none => (Real.sqrt (1-t):ℂ) • U
  | some e => (Real.sqrt t:ℂ) • K e

omit [DecidableEq A] in
theorem dual_formula (U : Matrix A A ℂ) (K : E → Matrix A A ℂ) {t : ℝ}
    (hl : 0 ≤ t) (hu : t ≤ 1) (X : Matrix A A ℂ) :
    dual (mix U K t) X=((1-t:ℝ):ℂ) • (Uᴴ*X*U)+(t:ℂ) • dual K X := by
  unfold dual
  rw [Fintype.sum_option]
  simp only [mix,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt hl,
    Real.mul_self_sqrt (sub_nonneg.mpr hu),Finset.smul_sum]

omit [DecidableEq A] in
theorem receiver (U : Matrix A A ℂ) (K : E → Matrix A A ℂ) {t : ℝ}
    (hl : 0 ≤ t) (hu : t ≤ 1) (X : Matrix A A ℂ) :
    recv (mix U K t) X=((1-t:ℝ):ℂ) • (U*X*Uᴴ)+(t:ℂ) • recv K X := by
  unfold recv
  rw [Fintype.sum_option]
  simp only [mix,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt hl,
    Real.mul_self_sqrt (sub_nonneg.mpr hu),Finset.smul_sum]

theorem preserves {U : Matrix A A ℂ} {K : E → Matrix A A ℂ}
    (hU : Uᴴ*U=1) (ht : ∑ e,(K e)ᴴ*K e=1) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    ∑ i,(mix U K t i)ᴴ*mix U K t i=1 := by
  have h := dual_formula U K hl hu 1
  simp only [dual,Matrix.mul_one,hU,ht,← add_smul,← Complex.ofReal_add,
    sub_add_cancel,Complex.ofReal_one,one_smul] at h
  exact h

theorem unamplified {U : Matrix A A ℂ} {K : E → Matrix A A ℂ}
    (hU : Uᴴ*U=1) (ht : ∑ e,(K e)ᴴ*K e=1) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1)
    (X : Matrix A A ℂ) : ‖dual (mix U K t) X-Uᴴ*X*U‖ ≤ 2*t*‖X‖ := by
  have he : dual (mix U K t) X-Uᴴ*X*U=(t:ℂ) • (dual K X-Uᴴ*X*U) := by
    rw [dual_formula U K hl hu,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,
      one_smul,smul_sub]
    rw [sub_add_eq_add_sub,sub_right_comm,add_sub_cancel_left]
  have h : ‖Uᴴ*X*U‖ ≤ ‖X‖ := by
    have hw : ∑ _ : Unit,Uᴴ*U=1 := by simpa using hU
    simpa [dual] using contraction (K := fun _ : Unit => U) hw X
  rw [he,norm_smul,Complex.norm_real,Real.norm_of_nonneg hl]
  calc
    _ ≤ t*(‖X‖+‖X‖) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (contraction ht X) h)) hl
    _ = _ := by ring

theorem diamond {U : Matrix A A ℂ} {K : E → Matrix A A ℂ}
    (hU : Uᴴ*U=1) (ht : ∑ e,(K e)ᴴ*K e=1) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    diamondAtMost (mix U K t) U t := by
  refine ⟨unamplified hU ht hl hu,?_⟩
  intro R _ _ X W
  have hw : Wᴴ*W=1 := by
    rw [show W=U ⊗ₖ (1 : Matrix R R ℂ) from rfl,Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul,hU,conjTranspose_one,Matrix.mul_one,Matrix.one_kronecker_one]
  have hh : amp (mix U K t) R=mix W (amp K R) t := by
    funext i
    cases i <;> simp [amp,mix,Matrix.smul_kronecker,W]
  rw [hh]
  exact unamplified hw (amp_tp ht R) hl hu X

end UnitaryCapacity.Mixture

