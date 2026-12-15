module

public import UnitaryCapacity.PauliReference

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A direct separation from degradability. Under the low-noise
probability hypotheses with two distinct positive nonidentity weights,
no positive linear degradation can give the complementary channel. -/
namespace UnitaryCapacity.Nondegradable
open Stationary Channel Operators PauliData Pauli PauliChannel PauliReference Physical Bloch
open scoped ComplexOrder

theorem eigen {p : Weights} (hp : ∀ i,0 ≤ p i) (i : Label) :
    recv (K p) (R i)=(eta p i:ℂ) • R i := by
  rw [formula hp]
  simp only [R,Matrix.mul_smul,Matrix.smul_mul,conjugate,smul_smul,← Finset.sum_smul,
    eta,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
  congr 1
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pure_axis (i : Label) : (R 0+R i).PosSemidef := by
  have he : R 0+R i=(4:ℂ)⁻¹ • (((1 : One)+P i)ᴴ*(1+P i)) := by
    rw [PauliChannel.theta,R,conjTranspose_add,conjTranspose_one,(hermitian i).eq,
      Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,involution,
      add_comm (P i) 1,← two_smul ℂ (1+P i),smul_smul,smul_add]
    norm_num
  rw [he]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (inv_nonneg.mpr (by norm_num : (0:ℂ) ≤ 4))

theorem preimage {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    {i : Label} (he : 0 < eta p i) :
    (recv (K p) (R 0+((eta p i:ℂ)⁻¹) • R i)).PosSemidef := by
  have h0 : recv (K p) (R 0)=R 0 := by rw [same_output,fixed_ref hp hm]
  change (recvL (K p) _).PosSemidef
  rw [map_add,map_smul]
  change (recv (K p) (R 0)+(eta p i:ℂ)⁻¹ • recv (K p) (R i)).PosSemidef
  rw [h0,eigen hp,smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr he.ne'),one_smul]
  exact pure_axis i

theorem diag {p : Weights} (hp : ∀ i,0 ≤ p i) {i : Label} (hi : i ≠ 0)
    (s : ℝ) (j : Label) : env (K p) (R 0+(s:ℂ) • R i) j j=(p j:ℂ) := by
  have htr := orthogonal 0 i
  rw [ite_eq_right (Ne.symm hi),identity,Matrix.one_mul] at htr
  rw [env,joint,of_apply,Matrix.one_mul,operate hp,trace_smul,smul_eq_mul,
    Matrix.trace_mul_cycle,involution,Matrix.one_mul,trace_add,tr_ref,trace_smul,
    htr,smul_zero,add_zero,mul_one]

theorem off (p : Weights) {i : Label} (hi : i ≠ 0) (s : ℝ) :
    env (K p) (R 0+(s:ℂ) • R i) 0 i =
      ((Real.sqrt (p 0)*Real.sqrt (p i)*s:ℝ):ℂ) ∧
    env (K p) (R 0+(s:ℂ) • R i) i 0 =
      ((Real.sqrt (p 0)*Real.sqrt (p i)*s:ℝ):ℂ) := by
  have h : (P i*(R 0+(s:ℂ) • R i)).trace=(s:ℂ) := by
    rw [Matrix.mul_add,trace_add,Matrix.mul_smul,trace_smul,orthogonal,
      orthogonal,ite_eq_right hi,ite_eq_left rfl,zero_add,smul_eq_mul,mul_one]
  have h' := (Matrix.trace_mul_comm _ _).trans h
  simp only [env,joint,of_apply,K,conjTranspose_smul,(hermitian _).eq,Complex.star_def,
    Complex.conj_ofReal,identity,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,trace_smul,smul_eq_mul,h,h',Complex.ofReal_mul]
  constructor <;> ring

theorem strict {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    {i j : Label} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hpos : 0 < p j) : eta p i < 1 := by
  rw [← hm]
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j,mem_univ j,?_⟩
  · unfold Bloch.commute
    split <;> norm_num
    linarith [hp k]
  · simp [Bloch.commute,hi,hj,hij.symm]
    linarith

theorem bad_corner {p : Weights} (hp : ∀ i,0 ≤ p i) (h0 : 0 < p 0)
    {i : Label} (hi : i ≠ 0) (hpi : 0 < p i) {s : ℝ} (hs : 1 < s) :
    ¬(env (K p) (R 0+(s:ℂ) • R i)).PosSemidef := by
  intro hw
  have h := (hw.submatrix ![0,i]).det_nonneg
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.submatrix_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    diag hp hi,(off p hi s).1,(off p hi s).2,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.zero_le_real] at h
  rw [← sq,mul_pow,mul_pow,Real.sq_sqrt (hp 0),Real.sq_sqrt (hp i)] at h
  exact (not_lt_of_ge h) (sub_neg.mpr (lt_mul_of_one_lt_right
    (mul_pos h0 hpi) (one_lt_pow₀ hs (by decide : (2:ℕ) ≠ 0))))

theorem obstruction {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ 1/600) {i j : Label}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hpi : 0 < p i) (hpj : 0 < p j) :
    ¬ ∃ D : One →ₗ[ℂ] Matrix Label Label ℂ,
      (∀ X : One,X.PosSemidef → (D X).PosSemidef) ∧
      (∀ X : One,D (recv (K p) X)=env (K p) X) := by
  rintro ⟨D,hD,h⟩
  have h0 : 0 < p 0 := by
    rw [Physical.four] at hm
    linarith [hb 1 (by decide),hb 2 (by decide),hb 3 (by decide)]
  have he := eta_pos hp hm hb i
  have hx := strict hp hm hi hj hij hpj
  have hw := hD _ (preimage hp hm he)
  rw [h,← Complex.ofReal_inv] at hw
  exact bad_corner hp h0 hi hpi ((one_lt_inv₀ he).mpr hx) hw

end UnitaryCapacity.Nondegradable

