module

public import UnitaryCapacity.Moments

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The positive effect of a tilted spectral observation.
Subunitality tensors before a correlated input is evaluated. -/
namespace UnitaryCapacity.Effects
open Operators Spectral Channel Moments Products
open scoped ComplexOrder Matrix.Norms.L2Operator

section Single
variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E] [DecidableEq B]

def effect (K : E → Matrix B A ℂ) (U : Matrix B B ℂ) (w : E → B → ℝ) :=
  ∑ e,(Uᴴ*K e)ᴴ*diagR (w e)*(Uᴴ*K e)

theorem positive (K : E → Matrix B A ℂ) (U : Matrix B B ℂ) {w : E → B → ℝ}
    (hw : ∀ e b,0 ≤ w e b) : (effect K U w).PosSemidef := by
  refine Matrix.posSemidef_sum univ fun e _ => ?_
  have h : (diagR (w e)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun b => Complex.nonneg_iff.mpr ⟨hw e b,rfl⟩
  exact h.conjTranspose_mul_mul_same _

theorem pairing (K : E → Matrix B A ℂ) (U : Matrix B B ℂ)
    (w : E → B → ℝ) (X : Matrix A A ℂ) :
    (X*effect K U w).trace=moment K U w X := by
  rw [effect,Matrix.mul_sum,trace_sum,moment_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Matrix.mul_assoc X,Matrix.trace_mul_cycle,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc,entry]
  simpa only [Matrix.mul_assoc] using
    diag_trace (Uᴴ*(K e*X*(K e)ᴴ)*U) (w e)

theorem determine {M P : Matrix A A ℂ} (h : ∀ X : Matrix A A ℂ,(X*M).trace=(X*P).trace) :
    M=P := by
  classical
  ext i j
  simpa only [Matrix.trace_single_mul,one_smul] using h (Matrix.single j i 1)

theorem scaled (K : E → Matrix B A ℂ) (U : Matrix B B ℂ)
    (w : E → B → ℝ) (t : ℝ) :
    effect K U (fun e b => t*w e b)=(t:ℂ) • effect K U w := by
  apply determine
  intro X
  rw [Matrix.mul_smul,Matrix.trace_smul,pairing,pairing]
  simp only [moment_apply,Complex.ofReal_mul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by ring

end Single

section Product
variable {S : Type} [Fintype S] [DecidableEq S] {A B E : S → Type}
    [∀ i,Fintype (A i)] [∀ i,Fintype (B i)] [∀ i,Fintype (E i)]
    [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]

theorem contract {X : ∀ i,Matrix (A i) (A i) ℂ} (hx : ∀ i,(X i).PosSemidef)
    (hh : ∀ i,X i ≤ 1) : tensor X ≤ 1 := by
  let T := fun i (b : Bool) => if b then X i else 1-X i
  have ht (i) (b) : (T i b).PosSemidef := by
    cases b
    · exact Matrix.le_iff.mp (hh i)
    exact hx i
  have h : ∑ j : S → Bool,tensor (fun i => T i (j i))=1 := by
    rw [← tensor_sum (J := fun _ => Bool) T]
    have he (i) : ∑ j,T i j=1 := by simp [T]
    simp_rw [he]
    exact tensor_one
  have h' := Finset.single_le_sum (s := univ) (f := fun j : S → Bool =>
      tensor (fun i => T i (j i))) (fun j _ => (tensor_psd (fun i => ht i (j i))).nonneg)
      (mem_univ (fun _ => true))
  exact h'.trans_eq h

theorem factor (K : ∀ i,E i → Matrix (B i) (A i) ℂ)
    (U : ∀ i,Matrix (B i) (B i) ℂ) (w : ∀ i,E i → B i → ℝ) :
    effect (prodK K) (tensor U) (fun e b => ∏ i,w i (e i) (b i))=
      tensor (fun i => effect (K i) (U i) (w i)) := by
  apply determine
  intro X
  rw [pairing]
  have h (Y : ∀ i,Matrix (A i) (A i) ℂ) :
      moment (prodK K) (tensor U) (fun e b => ∏ i,w i (e i) (b i)) (tensor Y)=
      (tensor Y*tensor (fun i => effect (K i) (U i) (w i))).trace := by
    rw [moment_tensor,tensor_mul,tensor_trace]
    simp_rw [pairing]
  have hu (i j : ∀ t,A t) := h (fun t => Matrix.single (i t) (j t) 1)
  simp_rw [tensor_single] at hu
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum,Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hm : Matrix.single i j (X i j) = X i j • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [hm,map_smul,Matrix.smul_mul,Matrix.trace_smul,hu]

theorem tested {K : ∀ i,E i → Matrix (B i) (A i) ℂ}
    {U : ∀ i,Matrix (B i) (B i) ℂ} {w : ∀ i,E i → B i → ℝ}
    (hw : ∀ i e b,0 ≤ w i e b) (hh : ∀ i,effect (K i) (U i) (w i) ≤ 1)
    {X : Matrix (∀ i,A i) (∀ i,A i) ℂ} (hx : X.PosSemidef) (ht : X.trace=1) :
    (∑ e, ∑ b,(entry (prodK K) (tensor U) X e b).re*∏ i,w i (e i) (b i)) ≤ 1 := by
  have he := trace_order (contract (fun i => positive _ _ (hw i)) hh) hx
  rw [← factor,Matrix.mul_one,ht,pairing] at he
  simpa only [moment_apply,Complex.re_sum,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using he

end Product

end UnitaryCapacity.Effects
