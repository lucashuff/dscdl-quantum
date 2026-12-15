module

public import UnitaryCapacity.Physical
public import UnitaryCapacity.Compression

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The physical Pauli channel and its reduced dilation. Zero
probabilities are dropped only from the dilation used for comparison. -/
namespace UnitaryCapacity.PauliChannel
open Operators Spectral Channel PauliData Pauli Walsh Bloch Corners Phases Physical
open scoped ComplexOrder

abbrev Support (p : Vec) := {i // 0 < p i}
def K (p : Vec) (i : Label) : One := (Real.sqrt (p i):ℂ) • P i
def L (p : Vec) (i : Support p) := K p i.val
def r (p : Vec) (i : Support p) := Real.sqrt (Real.sqrt (p i.val))
def R (i : Label) := (2:ℂ)⁻¹ • P i
def V (p : Vec) (y : Mask) := avg P (fun b => gate (tilt p) b*χ (axis b) y)

theorem r_pos (p : Vec) (i : Support p) : 0 < r p i :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr i.property)

theorem r_sq (p : Vec) (i : Support p) : (r p i)^2=Real.sqrt (p i.val) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

theorem r_four (p : Vec) (i : Support p) : (r p i)^4=p i.val := by
  rw [show (4:ℕ)=2*2 from rfl,pow_mul,r_sq,Real.sq_sqrt i.property.le]

theorem fixed (i : Label) : (R i).IsHermitian := by
  change (R i)ᴴ=R i
  simp [R,conjTranspose_smul,(hermitian i).eq]

theorem orthogonal (i j : Label) : (P i * R j).trace = if i=j then 1 else 0 := by
  have h : (P i * P j).trace/2 = if i=j then 1 else 0 := by
    have he := trace_eq i 0 j 0
    have ha : tag 0 0 j=j := same _ _
    have hb : phase 0 0 j=(1,0) := by rw [diag_phase];simp [Bloch.commute]
    rw [identity,Matrix.mul_one,Matrix.mul_one,ha,hb,Exact.real_eval,Int.cast_one] at he
    exact he
  rw [R,Matrix.mul_smul,trace_smul,smul_eq_mul,← h,div_eq_inv_mul]

theorem operate {p : Vec} (hp : ∀ i,0 ≤ p i) (X : One) (i : Label) :
    K p i * X * (K p i)ᴴ=(p i:ℂ) • (P i*X*P i) := by
  rw [K,conjTranspose_smul,(hermitian i).eq,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,
    Real.mul_self_sqrt (hp i)]

theorem formula {p : Vec} (hp : ∀ i,0 ≤ p i) (X : One) :
    recv (K p) X=∑ i,(p i:ℂ) • (P i*X*P i) := by simp only [recv,operate hp]

theorem preserves {p : Vec} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1) :
    ∑ i,(K p i)ᴴ*K p i=1 := by
  simp only [K,conjTranspose_smul,(hermitian _).eq,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,involution,smul_smul,← Complex.ofReal_mul,
    Real.mul_self_sqrt (hp _),← Finset.sum_smul,← Complex.ofReal_sum,hm,
    Complex.ofReal_one,one_smul]

theorem same_output (p : Vec) : recv (K p)=recv (L p) := by
  refine Compression.recv_trim (p := p) _ ?_
  intro i hi
  simp [K,Real.sqrt_eq_zero_of_nonpos (not_lt.mp hi)]

theorem reduced_tp {p : Vec} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1) :
    ∑ i,(L p i)ᴴ*L p i=1 :=
  Compression.tp_eq (same_output p) (preserves hp hm)

theorem theta : R 0=(2:ℂ)⁻¹ • (1 : One) := by rw [R,identity]

theorem faithful : (R 0).PosDef := by
  rw [theta]
  exact Matrix.PosDef.one.smul (inv_pos.mpr (by norm_num : (0:ℂ) < 2))

theorem tr_ref : (R 0).trace=1 := by
  simp [theta,trace_smul]

theorem fixed_ref {p : Vec} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1) :
    recv (L p) (R 0)=R 0 := by
  rw [← same_output,formula hp]
  have he (i) : P i*R 0*P i=R 0 := by
    rw [theta,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,involution]
  simp only [he,← Finset.sum_smul,← Complex.ofReal_sum,hm,Complex.ofReal_one,one_smul]

theorem env_ref {p : Vec} (hp : ∀ i,0 ≤ p i) :
    env (K p) (R 0)=diagR p := by
  ext i j
  have he : R 0 * P j = R j := by rw [theta,Matrix.smul_mul,Matrix.one_mul,R]
  rw [env,joint,of_apply,Matrix.one_mul,K,K,conjTranspose_smul,(hermitian j).eq,
    Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc,he,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,orthogonal,diagR,
    Matrix.diagonal_apply]
  split
  · subst j
    rw [mul_one,← Complex.ofReal_mul,Real.mul_self_sqrt (hp _)]
  · simp

theorem env_small {p : Vec} (hp : ∀ i,0 ≤ p i) :
    env (L p) (R 0)=diagR (fun i : Support p => p i.val) :=
  Compression.trim_env (env_ref hp)

theorem spectrum {p : Vec} (hp : ∀ i,0 ≤ p i) :
    env (L p) (R 0)=spec (r p) := by
  rw [env_small hp]
  simp only [diagR,spec,← Complex.ofReal_pow,r_four]

end UnitaryCapacity.PauliChannel

