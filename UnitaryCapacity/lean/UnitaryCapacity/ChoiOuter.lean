module

public import UnitaryCapacity.Sandwich
public import UnitaryCapacity.Choi

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Transform one outer product by a linear map. The coefficient
matrix has its reference index first. The unnormalized Choi matrix
has its output index first. -/
namespace UnitaryCapacity.ChoiOuter
open Operators Spectral Channel Estimates TraceNorm Exchange Choi
open scoped ComplexOrder

variable {A B R : Type} [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]

def ket (T : Matrix R A ℂ) : Matrix (A × R) Unit ℂ :=
  Matrix.of fun i _ => T i.2 i.1

omit [DecidableEq A] [DecidableEq R] in
theorem ket_sq (T : Matrix R A ℂ) : hsSq (ket T)=hsSq T := by
  rw [hsSq_entries,hsSq_entries,Fintype.sum_prod_type,Finset.sum_comm]
  simp [ket]

omit [Fintype B] [DecidableEq B] in
theorem entry (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (X : Matrix A A ℂ) (b c : B) :
    Φ X b c=∑ i,∑ j,X i j*choi Φ (b,i) (c,j) := by
  have he (i j : A) (x : ℂ) : Matrix.single i j x=x • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [he,map_smul,Matrix.smul_apply,smul_eq_mul]
  rfl

omit [Fintype R] [DecidableEq A] [DecidableEq R] in
theorem sides (T U : Matrix R A ℂ) (Z : Matrix (B × A) (B × A) ℂ)
    (b c : B) (r s : R) :
    (((1 : Matrix B B ℂ) ⊗ₖ T)*Z*((1 : Matrix B B ℂ) ⊗ₖ U)ᴴ) (b,r) (c,s)=
    ∑ i,∑ j,T r i*star (U s j)*Z (b,i) (c,j) := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,conjTranspose_apply,
    Matrix.one_apply,ite_mul,one_mul,zero_mul,apply_ite star,star_zero,mul_ite,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype R] [DecidableEq R] in
theorem outer (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (T U : Matrix R A ℂ) :
    amplify Φ R (ket T*(ket U)ᴴ)=
      ((1 : Matrix B B ℂ) ⊗ₖ T)*choi Φ*((1 : Matrix B B ℂ) ⊗ₖ U)ᴴ := by
  ext ⟨b,r⟩ ⟨c,s⟩
  rw [sides,amplify,of_apply,entry]
  simp [Matrix.mul_apply,ket]

theorem polar {a : ℝ} (ha : 0 ≤ a)
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (h : ∀ X,traceNorm (amplify Φ A X) ≤ a*traceNorm X) (T U : Matrix R A ℂ) :
    traceNorm (amplify Φ R (ket T*(ket U)ᴴ)) ≤ a*((hsSq T+hsSq U)/2) := by
  obtain ⟨L,T',hl,he,ht⟩ := Sandwich.split T
  obtain ⟨M,U',hm,hf,hu⟩ := Sandwich.split U
  have hi := Sandwich.ideal (by norm_num : (0:ℝ) ≤ 1)
    (Sandwich.lift B (L := L) (a := 1) (by simpa using hl))
    (Sandwich.lift B (L := M) (a := 1) (by simpa using hm))
    (amplify Φ A (ket T'*(ket U')ᴴ))
  have hs : amplify Φ R (ket T*(ket U)ᴴ)=
      (1 ⊗ₖ L)*amplify Φ A (ket T'*(ket U')ᴴ)*(1 ⊗ₖ M)ᴴ := by
    have hprod (N : Matrix R A ℂ) (P : Matrix A A ℂ) :
        (1 : Matrix B B ℂ) ⊗ₖ (N*P)=((1 : Matrix B B ℂ) ⊗ₖ N)*((1 : Matrix B B ℂ) ⊗ₖ P) := by
      rw [← mul_kronecker_mul,Matrix.one_mul]
    rw [outer,outer,he,hf,hprod,hprod,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hs,← ht,← hu]
  rw [show (1+1:ℝ)/2=1 by norm_num,one_mul] at hi
  refine hi.trans ((h _).trans (mul_le_mul_of_nonneg_left ?_ ha))
  simpa only [ket_sq] using Sandwich.pair (ket T') (ket U')

theorem via_choi (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (T U : Matrix R A ℂ) :
    traceNorm (amplify Φ R (ket T*(ket U)ᴴ)) ≤
      traceNorm (choi Φ)*((hsSq T+hsSq U)/2) := by
  rw [outer,mul_comm]
  exact Sandwich.ideal (hsSq_nonneg T) (Sandwich.lift B (Sandwich.trace_cap T))
    (Sandwich.lift B (Sandwich.trace_cap U)) _

end UnitaryCapacity.ChoiOuter
