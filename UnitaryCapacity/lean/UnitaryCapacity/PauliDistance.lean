module

public import UnitaryCapacity.BellTest
public import UnitaryCapacity.NoiseMixture
public import UnitaryCapacity.UnitaryNoise
public import UnitaryCapacity.PauliReference

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The half distance from each of the four Pauli unitary channels
is exactly the total probability of all other labels. -/
namespace UnitaryCapacity.PauliDistance
open Stationary Channel Operators PauliData Pauli PauliChannel PauliReference
open Physical Bloch Distance
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem unit (i : Label) : (P i)ᴴ*P i=1 ∧ P i*(P i)ᴴ=1 := by
  rw [(hermitian i).eq,involution]
  exact ⟨rfl,rfl⟩

theorem value {p : Weights} (hp : ∀ i,0 ≤ p i) (c i : Label) :
    Complex.normSq ((P c)ᴴ*K p i).trace/(Fintype.card Qubit:ℝ)^2=
      if i=c then p i else 0 := by
  have ht : (P c * P i).trace=(2:ℂ)*(if c=i then (1:ℂ) else 0) := by
    rw [← orthogonal c i,R,Matrix.mul_smul,trace_smul,smul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_mul]
  rw [K,(hermitian c).eq,Matrix.mul_smul,trace_smul,smul_eq_mul,ht]
  by_cases he : i=c
  · subst i
    simp only [ite_true,mul_one,map_mul,Complex.normSq_ofReal,Real.mul_self_sqrt (hp _)]
    norm_num [Qubit]
  simp [he,Ne.symm he]

theorem exact_test {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1) (c : Label) (δ : ℝ) :
    diamondAtMost (K p) (P c) δ ↔ 1-p c ≤ δ := by
  constructor
  · intro h
    have hl := BellTest.necessary (preserves hp hm) (unit c).1 (unit c).2 h
    simp only [value hp,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hl
    linarith
  exact NoiseMixture.mono (UnitaryNoise.bound hp hm (fun i => (unit i).1) c)

end UnitaryCapacity.PauliDistance

