module

public import UnitaryCapacity.Spectral
public import UnitaryCapacity.Channel

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exchange entropy as the entropy of the purified receiver.
The proof works with any number of Kraus operators, including redundant
or zero operators. -/
namespace UnitaryCapacity.Exchange
open Operators Channel Spectral
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B R E : Type*} [Fintype A] [Fintype B] [Fintype R] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq R] [DecidableEq E]

theorem intertwined {X : Matrix A A ℂ} {Y : Matrix B B ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) {U : Matrix A B ℂ}
    (h : X*U=U*Y) (f : ℝ → ℝ) : cfc f X*U=U*cfc f Y := by
  let V := hY.eigenvectorUnitary
  have e : X*(U*V.val)=U*V.val*diagR hY.eigenvalues := by
    rw [← Matrix.mul_assoc,h]
    refine (congrArg (fun Z => U*Z*V.val) (diagonalize hY)).trans ?_
    change U*(V.val*diagR _*V.valᴴ)*V.val=_
    rw [Matrix.mul_assoc U,Matrix.mul_assoc _ V.valᴴ V.val,left_unitary,Matrix.mul_one,
      Matrix.mul_assoc]
  have he := fc_action hX e f
  calc
    cfc f X * U = cfc f X*(U*V.val)*V.valᴴ := by
      rw [Matrix.mul_assoc,Matrix.mul_assoc U,right_unitary,Matrix.mul_one]
    _ = _ := by rw [he,fc_diag hY]; simp only [Matrix.mul_assoc]; rfl

theorem entropy_swap (U : Matrix A B ℂ) : entropy (U*Uᴴ) = entropy (Uᴴ*U) := by
  have he := intertwined (Matrix.posSemidef_self_mul_conjTranspose U).1
    (Matrix.posSemidef_conjTranspose_mul_self U).1 (Matrix.mul_assoc U Uᴴ U) Real.log
  rw [entropy,entropy,Matrix.trace_mul_cycle,he,Matrix.trace_mul_cycle]

theorem entropy_transpose {X : Matrix A A ℂ} (h : X.IsHermitian) :
    entropy Xᵀ = entropy X := by
  let U := h.eigenvectorUnitary
  have h₁ : ((U.valᴴ)ᵀ)ᴴ * (U.valᴴ)ᵀ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,conjTranspose_conjTranspose,
      ← Matrix.transpose_mul,left_unitary,transpose_one]
  have h₂ : (U.valᴴ)ᵀ * ((U.valᴴ)ᵀ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,conjTranspose_conjTranspose,
      ← Matrix.transpose_mul,right_unitary,transpose_one]
  have ht : Xᵀ=(U.valᴴ)ᵀ*diagR h.eigenvalues*((U.valᴴ)ᵀ)ᴴ := by
    have hh := congrArg Matrix.transpose (diagonalize h)
    rw [Matrix.transpose_mul,Matrix.transpose_mul,← Matrix.mul_assoc] at hh
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,conjTranspose_conjTranspose]
    simpa only [diagR,Matrix.diagonal_transpose] using hh
  rw [entropy_formula h₁ h₂ ht,entropy_eigen h]

def amp (K : E → Matrix B A ℂ) (R : Type*) [DecidableEq R] (e : E) :=
  K e ⊗ₖ (1 : Matrix R R ℂ)

def column (T : Matrix A R ℂ) : Matrix (A × R) Unit ℂ := Matrix.of fun i _ => T i.1 i.2
def array (K : E → Matrix B A ℂ) (T : Matrix A R ℂ) : Matrix (B × R) E ℂ :=
  Matrix.of fun i e => (K e*T) i.1 i.2

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem column_mul (X : Matrix B A ℂ) (T : Matrix A R ℂ) :
    (X ⊗ₖ (1 : Matrix R R ℂ)) * column T = column (X*T) := by
  ext i j
  simp [column,Matrix.mul_apply,Matrix.kroneckerMap_apply,Fintype.sum_prod_type,Matrix.one_apply]

omit [DecidableEq A] [DecidableEq R] in
theorem column_trace (T : Matrix A R ℂ) :
    (column T * (column T)ᴴ).trace = (T*Tᴴ).trace := by
  simp [column,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type]

omit [DecidableEq E] in
omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem purification (K : E → Matrix B A ℂ) (T : Matrix A R ℂ) :
    recv (amp K R) (column T * (column T)ᴴ) = array K T * (array K T)ᴴ := by
  have he (e) : amp K R e * (column T*(column T)ᴴ) * (amp K R e)ᴴ =
      column (K e*T) * (column (K e*T))ᴴ := by
    rw [amp,← column_mul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [recv]
  simp_rw [he]
  ext i j
  simp [array,Matrix.mul_apply,column,Matrix.sum_apply]

omit [Fintype E] [DecidableEq A] [DecidableEq R] [DecidableEq E] in
theorem exchange (K : E → Matrix B A ℂ) (T : Matrix A R ℂ) :
    (array K T)ᴴ * array K T = (env K (T*Tᴴ))ᵀ := by
  have he (e f : E) : K f*(T*Tᴴ)*(K e)ᴴ = (K f*T)*(K e*T)ᴴ := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  ext e f
  simp only [env,joint,Matrix.transpose_apply,Matrix.of_apply,Matrix.one_mul,he]
  simp only [Matrix.mul_apply,conjTranspose_apply,array,Matrix.of_apply,
    Fintype.sum_prod_type,Matrix.trace,Matrix.diag]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq A] in
theorem exchange_entropy (K : E → Matrix B A ℂ) (T : Matrix A R ℂ) :
    entropy (recv (amp K R) (column T * (column T)ᴴ)) = entropy (env K (T*Tᴴ)) := by
  have hp := joint_pos K (Matrix.posSemidef_self_mul_conjTranspose T) Matrix.PosSemidef.one
  rw [purification,entropy_swap,exchange]
  exact entropy_transpose hp.1

omit [Fintype A] [DecidableEq B] [DecidableEq E] in
theorem amp_tp {K : E → Matrix B A ℂ} (h : ∑ e, (K e)ᴴ*K e=1)
    (R : Type*) [Fintype R] [DecidableEq R] :
    ∑ e, (amp K R e)ᴴ * amp K R e = 1 := by
  simp only [amp,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    conjTranspose_one,Matrix.mul_one]
  have he : (∑ e, ((K e)ᴴ*K e) ⊗ₖ (1 : Matrix R R ℂ)) =
      (∑ e, (K e)ᴴ*K e) ⊗ₖ (1 : Matrix R R ℂ) := by
    ext i j
    simp [Matrix.sum_apply,Finset.sum_mul]
  rw [he,h,Matrix.one_kronecker_one]

omit [DecidableEq E] [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem amplified_entry (K : E → Matrix B A ℂ) (X : Matrix (A × R) (A × R) ℂ)
    (i j : B × R) :
    recv (amp K R) X i j =
      recv K (Matrix.of fun a b => X (a,i.2) (b,j.2)) i.1 j.1 := by
  simp [recv,amp,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]

omit [DecidableEq E] [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem amplified_eq {F : Type*} [Fintype F] {K : E → Matrix B A ℂ}
    {L : F → Matrix B A ℂ} (h : recv K = recv L) (R : Type*) [Fintype R] [DecidableEq R] :
    recv (amp K R) = recv (amp L R) := by
  funext X
  ext i j
  rw [amplified_entry,amplified_entry,h]

theorem env_entropy_congr {F : Type*} [Fintype F] [DecidableEq F]
    {K : E → Matrix B A ℂ} {L : F → Matrix B A ℂ} (h : recv K = recv L)
    {X : Matrix A A ℂ} (hx : X.PosSemidef) :
    entropy (env K X) = entropy (env L X) := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  have hh : X=Aᴴ*(Aᴴ)ᴴ := by rw [conjTranspose_conjTranspose]; exact hA
  rw [hh,← exchange_entropy,← exchange_entropy,amplified_eq h]

theorem unitary_entropy {P : Matrix B B ℂ} (hp : Pᴴ*P=1) (hp' : P*Pᴴ=1)
    {X : Matrix B B ℂ} (hx : X.IsHermitian) :
    entropy (P*X*Pᴴ) = entropy X := by
  let U := hx.eigenvectorUnitary
  have h₁ : (P*U.val)ᴴ*(P*U.val)=1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Pᴴ,hp,
      Matrix.mul_one,left_unitary]
  have h₂ : (P*U.val)*(P*U.val)ᴴ=1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ U.val,right_unitary,
      Matrix.mul_one,hp']
  have he : P*X*Pᴴ=(P*U.val)*diagR hx.eigenvalues*(P*U.val)ᴴ := by
    have h := diagonalize hx
    change X=U.val*diagR _*U.valᴴ at h
    refine (congrArg (fun Z => P*Z*Pᴴ) h).trans ?_
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [entropy_formula h₁ h₂ he,entropy_eigen hx]

end UnitaryCapacity.Exchange
