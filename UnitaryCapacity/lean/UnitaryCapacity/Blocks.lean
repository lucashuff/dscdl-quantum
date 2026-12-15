module

public import UnitaryCapacity.Polar

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Rectangular blocks, partial trace Kraus operators and contractions. -/
namespace UnitaryCapacity.Blocks
open Operators Spectral Polar
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B C J M : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype J]
    [Fintype M]

theorem order {X Y : Matrix B B ℂ} (h : X ≤ Y) (T : Matrix B A ℂ) :
    Tᴴ*X*T ≤ Tᴴ*Y*T := by
  rw [Matrix.le_iff,← Matrix.sub_mul,← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).conjTranspose_mul_mul_same T

theorem contract [DecidableEq B] {X : Matrix B B ℂ} (h : X ≤ 1) (T : Matrix B A ℂ) :
    Tᴴ*X*T ≤ Tᴴ*T := by simpa only [Matrix.mul_one] using order h T

def stack (X : J → Matrix B A ℂ) : Matrix (B × J) A ℂ := Matrix.of fun u a => X u.2 u.1 a

omit [Fintype A] [Fintype C] in
theorem stack_eq (X : J → Matrix B A ℂ) (Y : J → Matrix B C ℂ) :
    (stack X)ᴴ*stack Y=∑ e,(X e)ᴴ*Y e := by
  ext i j
  simp only [Matrix.mul_apply,conjTranspose_apply,stack,Matrix.of_apply,Fintype.sum_prod_type_right,
    Matrix.sum_apply]

theorem row_bound [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq J]
    {X : J → Matrix B A ℂ} {Y : J → Matrix B C ℂ}
    (hx : ∑ e,(X e)ᴴ*X e ≤ 1) (hy : ∑ e,(Y e)ᴴ*Y e ≤ 1) :
    (∑ e,(X e)ᴴ*Y e)ᴴ*(∑ e,(X e)ᴴ*Y e) ≤ 1 := by
  rw [← stack_eq] at hx hy
  rw [← stack_eq,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc (stack Y)ᴴ]
  have hh : stack X*(stack X)ᴴ ≤ 1 := by
    simpa only [conjTranspose_conjTranspose] using
      flip (X := (stack X)ᴴ) (by simpa only [conjTranspose_conjTranspose] using hx)
  exact (contract hh (stack Y)).trans hy

variable [DecidableEq J] [DecidableEq M]

def ins (M : Type) [DecidableEq M] (e : J) : Matrix (M × J) M ℂ :=
  Matrix.of fun u i => if u=(i,e) then 1 else 0

omit [Fintype A] in
theorem slice (M : Type) [DecidableEq M] [Fintype M] (e : J)
    (T : Matrix (M × J) A ℂ) (i : M) (a : A) :
    ((ins M e)ᴴ*T) i a = T (i,e) a := by
  simp [ins,Matrix.mul_apply,ite_mul]

omit [Fintype A] in
theorem attach (e : J) (T : Matrix A (M × J) ℂ) (a : A) (i : M) :
    (T*ins M e) a i=T a (i,e) := by
  simp [ins,Matrix.mul_apply,mul_ite]

theorem unit_sum (M : Type) [DecidableEq M] [Fintype M] :
    (∑ e : J,ins M e*(ins M e)ᴴ)=1 := by
  ext u v
  simp only [Matrix.mul_apply,Matrix.sum_apply,conjTranspose_apply,ins,Matrix.of_apply]
  rw [← Fintype.sum_prod_type_right (fun a : M × J =>
    (if u=a then (1:ℂ) else 0)*star (if v=a then (1:ℂ) else 0))]
  simp [mul_ite,Matrix.one_apply]

theorem block (M : Type) [DecidableEq M] [Fintype M] (X : Matrix J J ℂ) (e f : J) :
    (ins M e)ᴴ*((1 : Matrix M M ℂ) ⊗ₖ X)*ins M f=X e f • (1 : Matrix M M ℂ) := by
  ext i j
  rw [attach,slice]
  simp [Matrix.kroneckerMap_apply,mul_comm]

omit [Fintype A] in
theorem recover (X : Matrix A (M × J) ℂ) :
    (∑ e : J, X*ins M e*(ins M e)ᴴ)=X := by
  simp only [Matrix.mul_assoc,← Matrix.mul_sum,unit_sum,Matrix.mul_one]

omit [Fintype B] in
theorem partial_trace {D : Matrix (M × J) B ℂ} [DecidableEq B] (hd : Dᴴ*D ≤ 1) :
    ∑ j,((ins M j)ᴴ*D)ᴴ*((ins M j)ᴴ*D) ≤ 1 := by
  calc
    _ = Dᴴ*(∑ j : J,ins M j*(ins M j)ᴴ)*D := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      simp only [Matrix.mul_assoc,conjTranspose_mul,conjTranspose_conjTranspose]
    _ ≤ _ := by rwa [unit_sum,Matrix.mul_one]

theorem root_unique {X : Matrix J J ℂ} (hx : X.PosSemidef) :
    cfc Real.sqrt (X*X)=X := by
  let U := hx.1.eigenvectorUnitary
  let p := hx.1.eigenvalues
  have h : X=U.val*diagR p*U.valᴴ := diagonalize hx.1
  have h' : X*X=U.val*diagR (fun j => p j*p j)*U.valᴴ := by
    rw [h,diag_factors (left_unitary U)]
  rw [spectral_fc (left_unitary U) (right_unitary U) h',h]
  have he : Real.sqrt ∘ (fun j => p j*p j)=p := by
    funext j
    exact Real.sqrt_mul_self (hx.eigenvalues_nonneg j)
  rw [he]

theorem root_kronecker (M : Type) [Fintype M] [DecidableEq M] {X : Matrix J J ℂ}
    (hx : X.PosSemidef) :
    cfc Real.sqrt ((1 : Matrix M M ℂ) ⊗ₖ X) =
      (1 : Matrix M M ℂ) ⊗ₖ cfc Real.sqrt X := by
  have h := root_unique ((Matrix.PosSemidef.one (n := M)).kronecker (root_props hx).1)
  rwa [← Matrix.mul_kronecker_mul,Matrix.one_mul,(root_props hx).2] at h

theorem block_budget (M : Type) [Fintype M] [DecidableEq M]
    {X : Matrix J J ℂ} (hx : X.PosSemidef) (ht : X.trace.re ≤ 1) :
    let Z := (1 : Matrix M M ℂ) ⊗ₖ X
    ∑ e : J,(ins M e)ᴴ*Z*ins M e ≤ 1 := by
  dsimp only
  simp only [block,← Finset.sum_smul]
  have ht' : X.trace=(X.trace.re:ℂ) :=
    (Complex.ext rfl (Complex.nonneg_iff.mp hx.trace_nonneg).2.symm)
  change X.trace • (1 : Matrix M M ℂ) ≤ 1
  rw [ht']
  simpa using scalar_mono (A := M) ht

end UnitaryCapacity.Blocks

