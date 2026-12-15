module

public import UnitaryCapacity.Frames
public import UnitaryCapacity.PauliDistance
public import UnitaryCapacity.DiamondResult

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Distance to the full set of qubit unitary conjugations.
Use Parseval in the Pauli basis and retain the maximally entangled
test for a general center. -/
namespace UnitaryCapacity.PauliNearest
open Stationary Channel Operators PauliData Pauli PauliChannel PauliReference
open Distance DiamondResult
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem parseval {U : One} (hu : Uᴴ*U=1) :
    ∑ i,Complex.normSq (Uᴴ*P i).trace/(Fintype.card Qubit:ℝ)^2=1 := by
  have hx (i : Label) : ((P i*U).trace*(Uᴴ*R i).trace).re=
      Complex.normSq (Uᴴ*P i).trace/2 := by
    have h : (P i*U).trace=star (Uᴴ*P i).trace := by
      rw [← trace_conjTranspose,conjTranspose_mul,(hermitian i).eq,conjTranspose_conjTranspose]
    rw [h,R,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_comm,
      mul_assoc,Complex.star_def,Complex.mul_conj]
    norm_num
    ring
  have h := congrArg (fun X : One => (Uᴴ*X).trace.re)
    (Frames.reconstruct P R (by decide) orthogonal U)
  simp only [Matrix.mul_sum,trace_sum,Complex.re_sum,Matrix.mul_smul,trace_smul,smul_eq_mul,
    hx,hu,Matrix.trace_one] at h
  rw [← Finset.sum_div] at h ⊢
  norm_num [Qubit] at h ⊢
  linarith

theorem lower {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    {b : ℝ} (hb : ∀ i,p i ≤ b) (U : One) (hu : Uᴴ*U=1) (hv : U*Uᴴ=1) :
    1-b ≤ halfDistance (recvL (K p)) U := by
  have ht := preserves hp hm
  have h := BellTest.necessary ht hu hv
    ((DiamondResult.exact_test ht hu (DiamondResult.bounds ht hu).1).mp le_rfl)
  have he (i : Label) : Complex.normSq (Uᴴ*K p i).trace=
      p i*Complex.normSq (Uᴴ*P i).trace := by
    rw [K,Matrix.mul_smul,trace_smul,smul_eq_mul,map_mul,Complex.normSq_ofReal,
      Real.mul_self_sqrt (hp _)]
  have h' : 1-halfDistance (recvL (K p)) U ≤ b := by
    refine h.trans ?_
    calc
      _ ≤ ∑ i,b*(Complex.normSq (Uᴴ*P i).trace/(Fintype.card Qubit:ℝ)^2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [he,mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (hb _) (div_nonneg (Complex.normSq_nonneg _)
          (sq_nonneg _))
      _ = b := by rw [← Finset.mul_sum,parseval hu,mul_one]
  linarith

theorem nearest {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    {c : Label} (hc : ∀ i,p i ≤ p c) :
    halfDistance (recvL (K p)) (P c)=1-p c ∧
    ∀ U : One,Uᴴ*U=1 → U*Uᴴ=1 → 1-p c ≤ halfDistance (recvL (K p)) U := by
  obtain ⟨hu,hv⟩ := PauliDistance.unit c
  have h : p c ≤ 1 := (Finset.single_le_sum (f := p) (fun i _ => hp i)
    (Finset.mem_univ c)).trans_eq hm
  refine ⟨le_antisymm ?_ (lower hp hm hc _ hu hv),lower hp hm hc⟩
  exact (DiamondResult.exact_test (preserves hp hm) hu (sub_nonneg.mpr h)).mpr
    ((PauliDistance.exact_test hp hm c _).mpr le_rfl)

end UnitaryCapacity.PauliNearest
