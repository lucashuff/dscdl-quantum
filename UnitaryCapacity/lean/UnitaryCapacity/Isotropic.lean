module

public import UnitaryCapacity.Frames
public import UnitaryCapacity.PauliReference

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Isotropic Pauli errors. The total nonidentity mass is e.
The conventional replacement probability is 4e/3. -/
namespace UnitaryCapacity.Isotropic
open Operators Channel Stationary PauliData Pauli
open PauliChannel PauliReference
open scoped ComplexOrder

def prob (e : ℝ) : Weights := fun i => if i=0 then 1-e else e/3

theorem valid {e : ℝ} (he : 0 ≤ e) (hb : e ≤ 1/200) :
    (∀ i,0 ≤ prob e i) ∧ (∑ i,prob e i)=1 ∧
    (∀ i,i ≠ 0 → prob e i ≤ 1/600) ∧
    prob e 1+prob e 2+prob e 3=e := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i;unfold prob;split <;> linarith
  · rw [Physical.four];norm_num [prob];ring
  · intro i hi;rw [prob,ite_eq_right hi];linarith
  norm_num [prob];ring

theorem twirl (X : One) : (∑ i,P i*X*P i)=(2*X.trace) • (1 : One) := by
  have aux (i : Label) : (∑ j,P j*R i*P j)=if i=0 then (2:ℂ) • (1 : One) else 0 := by
    simp only [R,Matrix.mul_smul,Matrix.smul_mul,Bloch.conjugate,smul_smul,
      ← Finset.sum_smul,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    fin_cases i <;> norm_num [Bloch.commute,Bloch.identity]
  have hr := Frames.reconstruct P R (by decide) orthogonal X
  calc
    _ = ∑ j,P j * (∑ i,(P i*X).trace • R i) * P j := by rw [hr]
    _ = _ := by
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum,aux,smul_ite,smul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true,Bloch.identity,Matrix.one_mul,smul_smul,mul_comm]

theorem channel {e : ℝ} (he : 0 ≤ e) (hb : e ≤ 1/200) (X : One) :
    recv (K (prob e)) X = ((1-4*e/3:ℝ):ℂ) • X +
      ((4*e/3:ℝ):ℂ) • ((X.trace/2) • (1 : One)) := by
  have f (i) : prob e i = (if i=0 then 1-4*e/3 else 0)+e/3 := by
    unfold prob;split <;> ring
  rw [formula (valid he hb).1]
  simp only [f,Complex.ofReal_add,apply_ite Complex.ofReal,Complex.ofReal_zero,
    add_smul,ite_smul,zero_smul,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Bloch.identity,Matrix.one_mul,Matrix.mul_one,← Finset.smul_sum]
  rw [twirl,smul_smul,smul_smul]
  congr 2
  push_cast
  ring

end UnitaryCapacity.Isotropic

