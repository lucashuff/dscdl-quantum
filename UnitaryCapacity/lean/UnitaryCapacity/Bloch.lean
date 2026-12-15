module

public import UnitaryCapacity.Operators
public import UnitaryCapacity.Walsh

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Pauli identities and positivity in Bloch coordinates. A shifted
square proves strict positivity inside the unit ball and semidefiniteness
on its sphere. -/
namespace UnitaryCapacity.Bloch
open Operators PauliData Pauli Walsh Exact
open scoped ComplexOrder

theorem identity : P 0=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,matrix,evalG,sig,Matrix.one_apply,Complex.ext_iff]

def commute (i j : Label) : ℤ := if i=0 ∨ j=0 ∨ i=j then 1 else -1

theorem conjugate (i j : Label) : P i * P j * P i = (commute i j:ℂ) • P j := by
  have h : every (fun a => every (fun b =>
    equal (productT (productT (sig a) (sig b)) (sig a))
      (times (commute a b) (sig b))))=true := by decide +kernel
  have he := congrArg matrix (equal_true (((every_true _).mp ((every_true _).mp h i)) j))
  rw [product_eval,product_eval,matrix_times] at he
  exact he

theorem involution (i : Label) : P i*P i=1 := by
  simpa [identity,commute] using conjugate i 0

theorem anti {i j : Slot} (h : i ≠ j) :
    P i.succ * P j.succ= -(P j.succ * P i.succ) := by
  have he := congrArg (fun X => X*P i.succ) (conjugate i.succ j.succ)
  simp only [Matrix.mul_assoc,involution,Matrix.mul_one] at he
  simpa [commute,Fin.succ_ne_zero,h] using he

def sumP (t : Slot → ℝ) : One := ∑ i,(t i:ℂ) • P i.succ

theorem symmetric (t : Slot → ℝ) : (sumP t).IsHermitian := by
  change (sumP t)ᴴ=sumP t
  simp only [sumP,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,(hermitian _).eq]

theorem square (t : Slot → ℝ) :
    sumP t*sumP t=((∑ i,t i^2:ℝ):ℂ) • (1 : One) := by
  let F (i : Slot) := (t i:ℂ) • P i.succ
  have hs (i j : Slot) :
      F i*F j + F j*F i = if i=j then (2*(t i:ℂ)^2) • (1 : One) else 0 := by
    by_cases h : i=j
    · subst j
      simp only [F,Matrix.smul_mul,Matrix.mul_smul,involution,smul_smul,sq,two_mul,add_smul,
        ite_true]
    · simp only [ite_eq_right h,F,Matrix.smul_mul,Matrix.mul_smul,smul_smul,anti h]
      rw [mul_comm (t i:ℂ),smul_neg,neg_add_cancel]
  have he : sumP t*sumP t=∑ i,∑ j,F i*F j := by
    unfold sumP
    rw [Matrix.sum_mul]
    simp only [Matrix.mul_sum,F]
  rw [he]
  apply_fun (fun X : One => X+X) using (by
    intro X Y h
    change X+X=Y+Y at h
    rw [← two_smul ℂ X,← two_smul ℂ Y] at h
    exact smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0) h)
  dsimp only
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib,hs,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← Finset.sum_smul,← Finset.mul_sum,Complex.ofReal_sum]
  simp only [Complex.ofReal_pow,two_mul,add_smul]

def coordinates (t : Slot → ℝ) : Label → ℝ := Fin.cases 1 t

theorem coord (t : Slot → ℝ) : avg P (coordinates t)=1+sumP t := by
  rw [avg,Fin.sum_univ_succ]
  simp only [coordinates,Fin.cases_zero,Fin.cases_succ,identity,Complex.ofReal_one,
    one_smul,sumP]

theorem shifted (t : Slot → ℝ) :
    1+sumP t = ((1/2:ℝ):ℂ) •
      ((1+sumP t)ᴴ*(1+sumP t)+((1-∑ i,t i^2:ℝ):ℂ) • (1 : One)) := by
  rw [conjTranspose_add,conjTranspose_one,(symmetric t).eq,Matrix.add_mul,
    Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,square,Complex.ofReal_sub,
    Complex.ofReal_one,sub_smul,one_smul]
  have he : ∀ Z U : One,(1+Z+(Z+U)+(1-U))=1+Z+(1+Z) := by intro Z U; abel
  rw [he,← two_smul ℂ,smul_smul]
  norm_num

theorem semidefinite {t : Slot → ℝ} (h : ∑ i,t i^2 ≤ 1) :
    (avg P (coordinates t)).PosSemidef := by
  rw [coord,shifted]
  exact ((Matrix.posSemidef_conjTranspose_mul_self _).add
    (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr h,rfl⟩))).smul
      (Complex.nonneg_iff.mpr ⟨by norm_num,rfl⟩)

theorem lift_pos {x : ℝ} (hx : 0 < x) : (0 : ℂ) < x :=
  lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨hx.le,rfl⟩)
    (Ne.symm (Complex.ofReal_ne_zero.mpr hx.ne'))

theorem definite {t : Slot → ℝ} (h : ∑ i,t i^2 < 1) :
    (avg P (coordinates t)).PosDef := by
  rw [coord,shifted]
  exact (Matrix.PosDef.posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self _)
    (Matrix.PosDef.one.smul (lift_pos (sub_pos.mpr h)))).smul (lift_pos (by norm_num))

theorem test_effect {z : ℝ} (hz : 3*z^2 < 1) (y : Mask) :
    (avg P (coordinates (fun i => z*χ (oneBit i) y))).PosDef := by
  refine definite ?_
  have hh (i) : (z*χ (oneBit i) y)^2 = z^2 := by
    rw [mul_pow,pow_two (χ _ _),Walsh.square,mul_one]
  simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  exact hz

end UnitaryCapacity.Bloch

