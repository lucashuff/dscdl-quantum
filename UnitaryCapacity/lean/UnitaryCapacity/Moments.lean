module

public import UnitaryCapacity.Products

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Spectral statistics of the isometric output. Tensorization concerns
a linear functional on input matrices and therefore includes correlated
joint signals. -/
namespace UnitaryCapacity.Moments
open Operators Channel Spectral Stationary Products
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
def entry (K : E → Matrix B A ℂ) (U : Matrix B B ℂ)
    (X : Matrix A A ℂ) (e : E) (b : B) :=
  (Uᴴ*(K e*X*(K e)ᴴ)*U) b b

def moment (K : E → Matrix B A ℂ) (U : Matrix B B ℂ)
    (w : E → B → ℝ) : Matrix A A ℂ →ₗ[ℂ] ℂ where
  toFun X := ∑ e, ∑ b,entry K U X e b*(w e b:ℂ)
  map_add' X Y := by simp [entry,Matrix.mul_add,Matrix.add_mul,add_mul,Finset.sum_add_distrib]
  map_smul' c X := by
    simp [entry,Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,mul_assoc]

theorem moment_apply (K : E → Matrix B A ℂ) (U : Matrix B B ℂ)
    (w : E → B → ℝ) (X : Matrix A A ℂ) :
    moment K U w X=∑ e, ∑ b,entry K U X e b*(w e b:ℂ) := rfl

omit [Fintype E] in
theorem observed_nonneg (K : E → Matrix B A ℂ) (U : Matrix B B ℂ)
    {X : Matrix A A ℂ} (hx : X.PosSemidef) (e : E) (b : B) :
    0 ≤ (entry K U X e b).re :=
  (Complex.nonneg_iff.mp (((hx.mul_mul_conjTranspose_same (K e)).conjTranspose_mul_mul_same U).diag_nonneg)).1

theorem rows (K : E → Matrix B A ℂ) (U : Matrix B B ℂ) (X : Matrix A A ℂ) (b : B) :
    ∑ e, entry K U X e b=(Uᴴ*recv K X*U) b b := by
  simp only [entry,recv,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]

variable [DecidableEq B]

omit [Fintype E] in
theorem cols (K : E → Matrix B A ℂ) {U : Matrix B B ℂ} (hu' : U*Uᴴ=1)
    (X : Matrix A A ℂ) (e : E) :
    ∑ b,entry K U X e b=env K X e e := by
  change (Uᴴ*(K e*X*(K e)ᴴ)*U).trace=_
  rw [Matrix.trace_mul_cycle,hu']
  rfl

theorem spectral_pair {K : E → Matrix B A ℂ} {U : Matrix B B ℂ}
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (X : Matrix A A ℂ)
    {Y : Matrix B B ℂ} {p : B → ℝ} (hy : Y=U*diagR p*Uᴴ) :
    (recv K X*cfc Real.log Y).trace=
      ∑ b,(∑ e,entry K U X e b)*(Real.log (p b):ℂ) := by
  simp_rw [rows K U]
  rw [spectral_fc hu hu' hy,← Matrix.mul_assoc,Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc,Products.diag_trace]
  rfl

variable [DecidableEq A] [DecidableEq E]

theorem neutral {K : E → Matrix B A ℂ} {U : Matrix B B ℂ}
    {θ : Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {p : B → ℝ} {q : E → ℝ}
    (hy : recv K θ=U*diagR p*Uᴴ) (hz : env K θ=diagR q)
    {H : ℝ} (hs : ∀ X,tangent K θ X=X.trace * (H:ℂ))
    (s : ℝ) (X : Matrix A A ℂ) :
    moment K U (fun e b => 1+s*(Real.log (q e)-Real.log (p b)-H)) X=X.trace := by
  have ht' : (∑ e, ∑ b, entry K U X e b)=X.trace := by
    simp_rw [cols K hu']
    exact env_trace ht X
  have he : (∑ e, ∑ b, entry K U X e b*(Real.log (q e):ℂ))=
      (env K X*cfc Real.log (env K θ)).trace := by
    simp_rw [← Finset.sum_mul,cols K hu']
    rw [hz,fc_diagonal,diag_trace]
    rfl
  have hb : (∑ e, ∑ b,entry K U X e b*(Real.log (p b):ℂ))=
      (recv K X*cfc Real.log (recv K θ)).trace := by
    rw [spectral_pair hu hu' X hy,Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [moment_apply]
  have hstep (e b) : entry K U X e b * (↑(1+s*(Real.log (q e)-Real.log (p b)-H)):ℂ) =
      entry K U X e b + (s:ℂ)*(entry K U X e b*(Real.log (q e):ℂ) -
      entry K U X e b*(Real.log (p b):ℂ) - entry K U X e b*(H:ℂ)) := by
    push_cast
    ring
  simp_rw [hstep,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [he,hb,← tangent_apply,hs,ht']
  simp_rw [← Finset.sum_mul,ht']
  ring

section Family

variable {S : Type*} [Fintype S] [DecidableEq S] {A B E : S → Type*}
    [∀ i,Fintype (A i)] [∀ i,Fintype (B i)] [∀ i,Fintype (E i)]

theorem moment_tensor (K : ∀ i,E i → Matrix (B i) (A i) ℂ)
    (U : ∀ i, Matrix (B i) (B i) ℂ) (w : ∀ i,E i → B i → ℝ)
    (X : ∀ i, Matrix (A i) (A i) ℂ) :
    moment (prodK K) (tensor U) (fun e b => ∏ i,w i (e i) (b i)) (tensor X) =
      ∏ i, moment (K i) (U i) (w i) (X i) := by
  simp only [moment_apply,Complex.ofReal_prod]
  rw [Fintype.prod_sum (κ := E)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.prod_sum (κ := B)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib]
  simp only [entry,prodK,tensor_conj,tensor_mul]
  rfl

variable [∀ i, DecidableEq (A i)] [DecidableEq (∀ i,A i)]

theorem moment_correlated {K : ∀ i,E i → Matrix (B i) (A i) ℂ}
    {U : ∀ i, Matrix (B i) (B i) ℂ} {w : ∀ i,E i → B i → ℝ}
    (h : ∀ i X, moment (K i) (U i) (w i) X=X.trace)
    (X : Matrix (∀ i,A i) (∀ i,A i) ℂ) :
    moment (prodK K) (tensor U) (fun e b => ∏ i,w i (e i) (b i)) X=X.trace := by
  have ht (Y : ∀ i,Matrix (A i) (A i) ℂ) :
      moment (prodK K) (tensor U) (fun e b => ∏ i,w i (e i) (b i)) (tensor Y)=
        (tensor Y).trace := by
    rw [moment_tensor,tensor_trace]
    simp_rw [h]
  have hu (i j : ∀ t,A t) := ht (fun t => Matrix.single (i t) (j t) 1)
  simp_rw [tensor_single] at hu
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hm : Matrix.single i j (X i j) = X i j • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [hm,map_smul,Matrix.trace_smul,hu]

end Family

end UnitaryCapacity.Moments

