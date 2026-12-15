module

public import UnitaryCapacity.PauliChannel
public import UnitaryCapacity.Stationary

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Stationarity, the hashing value in nats, invertibility, and the
physical receiver effects of a Pauli site. -/
namespace UnitaryCapacity.PauliReference
open Operators Spectral Channel Stationary PauliData Pauli Walsh Bloch
open PauliChannel
open scoped ComplexOrder

abbrev Weights := Corners.Vec
def hashing (p : Weights) := Real.log 2 + ∑ i,p i*Real.log (p i)

theorem log_ref : cfc Real.log (R 0) = (-(Real.log 2:ℂ)) • (1 : One) := by
  have hd : R 0=diagR (fun _ : Qubit => (2:ℝ)⁻¹) := by
    rw [PauliChannel.theta]
    ext i j
    simp [diagR,Matrix.one_apply,Matrix.diagonal_apply,mul_ite]
  rw [hd,fc_diagonal]
  ext i j
  simp [diagR,Matrix.one_apply,Matrix.diagonal_apply,Real.log_inv,mul_ite]

theorem reduce_sum (p : Weights) (hp : ∀ i,0 ≤ p i) :
    ∑ i : Support p,p i.val*Real.log (p i.val) = ∑ i,p i*Real.log (p i) := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < p i)
    (fun i => p i*Real.log (p i))
  have hz : ∑ i : {i // ¬0 < p i},p i.val*Real.log (p i.val)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [(hp i.val).antisymm (not_lt.mp i.property) |>.symm,zero_mul]
  rwa [hz,add_zero] at h

theorem env_diag {p : Weights} (hp : ∀ i,0 ≤ p i) (X : One) (i : Support p) :
    env (L p) X i i=X.trace*(p i.val:ℂ) := by
  rw [env,joint,of_apply,Matrix.one_mul,L,operate hp,trace_smul,smul_eq_mul,
    Matrix.trace_mul_cycle,involution,Matrix.one_mul,mul_comm]

theorem tangent_value {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1) (X : One) :
    tangent (L p) (R 0) X = X.trace*(hashing p:ℂ) := by
  have he : (env (L p) X*cfc Real.log (env (L p) (R 0))).trace =
      X.trace*(((∑ i,p i*Real.log (p i)):ℝ):ℂ) := by
    rw [env_small hp,fc_diagonal,← reduce_sum p hp,Complex.ofReal_sum,Finset.mul_sum]
    simp only [Matrix.trace,Matrix.diag,diagR,Matrix.mul_diagonal,env_diag hp,
      Function.comp_apply,Complex.ofReal_mul,mul_assoc]
  rw [tangent_apply,he,fixed_ref hp hm,log_ref,Matrix.mul_smul,Matrix.mul_one,
    trace_smul,recv_trace (reduced_tp hp hm),smul_eq_mul,hashing,Complex.ofReal_add]
  ring

theorem value {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1) :
    coherent (L p) (R 0) = hashing p := by
  rw [← tangent_at,tangent_value hp hm,tr_ref,one_mul,Complex.ofReal_re]

theorem stationary {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1) (X : One) :
    tangent (L p) (R 0) X = X.trace*(coherent (L p) (R 0):ℂ) := by
  rw [value hp hm,tangent_value hp hm]

open Phases Physical Distance

theorem effect {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ Corners.pMax) (y : Mask) : (V p y).PosDef := by
  let t := fun i : Slot => tilt p i.succ*χ (oneBit i) y
  have he : V p y = avg P (coordinates t) := by
    unfold V
    congr 1
    funext i
    cases i using Fin.cases
    · simp [coordinates,gate,show axis 0=0 from rfl,Walsh.zero]
    · simp [coordinates,gate,t,oneBit]
  rw [he]
  refine definite (lt_of_le_of_lt (b := ∑ _ : Slot, Corners.upper^2) ?_ ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    dsimp [t]
    rw [mul_pow,pow_two (χ _ _),Walsh.square,mul_one]
    have hh := tilt_box hp hm hb i.succ
    exact pow_le_pow_left₀ (le_trans (by norm_num [Corners.z]) hh.1) hh.2 _
  · norm_num [Corners.upper,Corners.z,Corners.pMax,Slot]

theorem total (p : Weights) : ∑ y,V p y=(Fintype.card Mask:ℂ) • (1 : One) := by
  have hz (b : Label) : axis b=0 ↔ b=0 := by fin_cases b <;> decide
  unfold V avg
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,← Complex.ofReal_sum,← Finset.mul_sum,
    half_sum,hz,mul_ite,mul_zero,apply_ite Complex.ofReal,Complex.ofReal_zero,
    ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [show Fintype.card Mask=8 from rfl]
  norm_num [gate,identity]

theorem uniform (p : Weights) (y : Mask) : (V p y * R 0).trace=1 := by
  simp only [V,avg,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,
    smul_eq_mul,PauliChannel.orthogonal,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [gate,show axis 0=0 from rfl,Walsh.zero]

theorem dual_pauli {p : Weights} (hp : ∀ i,0 ≤ p i) (i : Label) :
    dualL (L p) (P i) = (eta p i:ℂ) • P i := by
  change dual (L p) _=_
  rw [← Compression.dual_eq (same_output p)]
  have hv (j : Label) : (K p j)ᴴ=K p j := by
    simp [K,conjTranspose_smul,(hermitian j).eq]
  have hs (j) : K p j * P i * K p j = (p j:ℂ) • (P j*P i*P j) := by
    simpa only [hv] using operate hp (P i) j
  simp only [dual,hv,hs,conjugate,smul_smul,← Finset.sum_smul,eta,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]

end UnitaryCapacity.PauliReference

