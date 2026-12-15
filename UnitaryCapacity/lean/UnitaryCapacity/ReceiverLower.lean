module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import UnitaryCapacity.Construction

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Explicit minorization for the binary receiver. This argument
uses only the supplied trace match, the two positive sign frames and
the adjoint distance to the identity. -/
namespace UnitaryCapacity.ReceiverLower
open Operators Spectral Channel Distance Construction Frames Packing
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {I A E : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype E]

omit [DecidableEq I] in
theorem bound {V : Option I → Matrix A A ℂ} (hv : V none=1)
    (hp : ∀ x,(signs V x).PosDef) (x : I → Bool) : ‖signs V x‖ ≤ 2 := by
  have h : signed (fun i => V (some i)) (fun i => !(x i)) =
      -signed (fun i => V (some i)) x := by
    rw [signed,signed,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> simp [Binary.sign]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num : (0:ℝ) ≤ 2)
    (hp x).posSemidef.nonneg).mpr
  rw [Algebra.algebraMap_eq_smul_one,← Complex.coe_smul]
  apply Matrix.le_iff.mpr
  have ht := (hp (fun i => !(x i))).posSemidef
  rw [split_signs _ hv,h] at ht
  rw [split_signs _ hv,Complex.ofReal_ofNat,show (2:ℂ) • (1 : Matrix A A ℂ)=1+1 by
    rw [← one_add_one_eq_two,add_smul,one_smul]]
  convert ht using 1
  abel

theorem matching {K : E → Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1)
    (hc : Fintype.card (Option I)=Fintype.card A^2)
    {V D R : Option I → Matrix A A ℂ} (hv : V none=1) (hd : D none=1)
    (hu : ∀ i j,(D i*R j).trace=if i=j then 1 else 0)
    (hm : ∀ i j,(V j*recv K (R i)).trace=(centre i j:ℂ)) (x : I → Bool) :
    dual K (signs V x)=((1-Binary.z:ℝ):ℂ) • (1 : Matrix A A ℂ)+
      (Binary.z:ℂ) • signs D x := by
  have H (i) : dual K (V (some i))=(Binary.z:ℂ) • D (some i) := by
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro X
    rw [Matrix.trace_mul_comm X,Matrix.trace_mul_comm X,← reconstruct D R hc hu X]
    simp only [Matrix.mul_sum,trace_sum,Matrix.mul_smul,trace_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← trace_dual,hm,Matrix.smul_mul,trace_smul,hu]
    cases j with
    | none => simp [centre]
    | some j => by_cases h : i=j <;> simp [centre,h,Ne.symm]
  have ht' : dualL K 1=1 := by
    change dual K 1=1
    simpa [dual] using ht
  change dualL K _=_
  rw [split_signs _ hv,split_signs _ hd,map_add,ht',map_signs K H,smul_add,
    Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  abel

theorem floor {K : E → Matrix A A ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hb : δ ≤ 1/10000)
    (hn : near K δ) (ht : ∑ e,(K e)ᴴ*K e=1)
    (hc : Fintype.card (Option I)=Fintype.card A^2)
    {V D R : Option I → Matrix A A ℂ} (hv : V none=1) (hd : D none=1)
    (hu : ∀ i j,(D i*R j).trace=if i=j then 1 else 0)
    (hm : ∀ i j,(V j*recv K (R i)).trace=(centre i j:ℂ))
    (hp : ∀ x,(signs V x).PosDef) (hq : ∀ x,(signs D x).PosDef) (x : I → Bool) :
    (signs V x-((2/5:ℝ):ℂ) • (1 : Matrix A A ℂ)).PosDef := by
  let T := signs V x
  have hT : T.IsHermitian := (hp x).1
  have hh : ‖T-dual K T‖ ≤ 1/1000 := by
    rw [norm_sub_rev]
    refine (hn T).trans ?_
    have h : ‖T‖ ≤ 2 := bound hv hp x
    nlinarith
  have h₁ := Spectral.lower (hT.sub (dual_self K hT)) hh
  have h₂ : ((1-Binary.z:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ dual K T := by
    rw [show T=signs V x from rfl,matching ht hc hv hd hu hm]
    exact le_add_of_nonneg_right ((hq x).posSemidef.smul
      (Complex.nonneg_iff.mpr ⟨by norm_num [Binary.z],rfl⟩)).nonneg
  have h := add_le_add h₁ h₂
  rw [sub_add_cancel,← add_smul,← Complex.ofReal_neg,← Complex.ofReal_add] at h
  apply of_floor (by norm_num : (0:ℝ) < 1/1000)
  rw [le_sub_iff_add_le,← add_smul,← Complex.ofReal_add]
  exact (scalar_mono (by norm_num [Binary.z] :
    (1:ℝ)/1000+2/5 ≤ -(1/1000)+(1-Binary.z))).trans h

end UnitaryCapacity.ReceiverLower
