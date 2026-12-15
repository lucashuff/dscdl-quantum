module

public import UnitaryCapacity.Frames
public import UnitaryCapacity.Nondegradable

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! An arbitrary Pauli label can be moved to zero by correcting the
receiver. The proof is on the entire complex matrix space. -/
namespace UnitaryCapacity.PauliCorrection
open Stationary Channel Operators PauliData Pauli PauliChannel PauliReference
open Physical Bloch Distance
open scoped ComplexOrder

def shift (c : Label) : Equiv.Perm Label where
  toFun i := Phases.tag c i 0
  invFun i := Phases.tag c i 0
  left_inv := by intro i;fin_cases c <;> fin_cases i <;> decide
  right_inv := by intro i;fin_cases c <;> fin_cases i <;> decide

theorem zero (c : Label) : shift c 0=c := by fin_cases c <;> decide

theorem twice (c i : Label) : shift c (shift c i)=i := (shift c).left_inv i

theorem character (c i j : Label) :
    commute (shift c i) j=commute i j*commute c j := by
  fin_cases c <;> fin_cases i <;> fin_cases j <;> decide

def corrected (p : Weights) (c : Label) : Weights := fun i => p (shift c i)

theorem data {p : Weights} {c : Label} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ c → p i ≤ 1/600) :
    (∀ i,0 ≤ corrected p c i) ∧ (∑ i,corrected p c i)=1 ∧
    (∀ i,i ≠ 0 → corrected p c i ≤ 1/600) ∧ hashing (corrected p c)=hashing p := by
  refine ⟨fun i => hp _, (Equiv.sum_comp (shift c) p).trans hm,fun i hi => hb _ ?_,?_⟩
  · exact fun he => hi ((shift c).injective (he.trans (zero c).symm))
  exact congrArg (Real.log 2 + ·) (Equiv.sum_comp (shift c) fun i => p i * Real.log (p i))

theorem eigenvalue (p : Weights) (c j : Label) :
    eta (corrected p c) j=eta p j*(commute c j:ℝ) := by
  unfold eta
  rw [← Equiv.sum_comp (shift c) (fun i => corrected p c i*(commute i j:ℝ)),Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [corrected,twice,character,Int.cast_mul,mul_assoc]

theorem aligned {p : Weights} (hp : ∀ i,0 ≤ p i) (c : Label) :
    recv (rotate (P c) (K p))=recv (K (corrected p c)) := by
  have h (j : Label) :
      recvL (rotate (P c) (K p)) (R j)=recvL (K (corrected p c)) (R j) := by
    change recv (rotate (P c) (K p)) (R j)=recv (K (corrected p c)) (R j)
    rw [recv_rotate,Nondegradable.eigen hp,Nondegradable.eigen
      (p := corrected p c) (fun i => hp _),eigenvalue,(hermitian c).eq,
      R,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      conjugate,smul_smul,smul_smul,smul_smul,Complex.ofReal_mul,Complex.ofReal_intCast]
    congr 1
    ring
  funext X
  change recvL (rotate (P c) (K p)) X=recvL (K (corrected p c)) X
  rw [← Frames.reconstruct P R (by decide) orthogonal X,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,h]

end UnitaryCapacity.PauliCorrection

