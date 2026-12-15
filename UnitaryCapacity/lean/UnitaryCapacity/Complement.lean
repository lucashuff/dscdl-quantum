module

public import UnitaryCapacity.Stationary

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The complementary channel in Kraus coordinates, including
rectangular tensor powers and the sign of coherent information. -/
namespace UnitaryCapacity.Complement
open Operators Channel Spectral Stationary
open scoped ComplexOrder

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]

def other (K : E → Matrix B A ℂ) (b : B) : Matrix E A ℂ :=
  Matrix.of fun e a => K e b a

omit [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem twice (K : E → Matrix B A ℂ) : other (other K)=K := by
  funext e;ext; rfl

omit [Fintype E] [DecidableEq A] [DecidableEq E] in
theorem receives (K : E → Matrix B A ℂ) (X : Matrix A A ℂ) :
    recv (other K) X=env K X := by
  ext i j
  rw [env,joint,of_apply,Matrix.one_mul]
  simp only [recv,trace,Matrix.diag,Matrix.sum_apply,
    Matrix.mul_apply,other,Matrix.conjTranspose_apply,Matrix.of_apply]

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem environment (K : E → Matrix B A ℂ) (X : Matrix A A ℂ) :
    env (other K) X=recv K X := by rw [← receives,twice]

omit [Fintype A] [DecidableEq B] [DecidableEq E] in
theorem tp {K : E → Matrix B A ℂ} (h : ∑ e,(K e)ᴴ*K e=1) :
    ∑ b,(other K b)ᴴ*other K b=1 := by
  rw [← h]
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,other,of_apply]
  exact Finset.sum_comm

omit [DecidableEq A] in
theorem neg (K : E → Matrix B A ℂ) (X : Matrix A A ℂ) :
    coherent (other K) X= -coherent K X := by
  rw [coherent,coherent,receives,environment,neg_sub]

def block (K : E → Matrix B A ℂ) (n : ℕ) :=
  prodK (S := Fin n) (A := fun _ => A) (B := fun _ => B) (E := fun _ => E)
    (fun _ => K)

omit [Fintype A] [DecidableEq B] [DecidableEq E] in
theorem block_tp {K : E → Matrix B A ℂ} (h : ∑ e,(K e)ᴴ*K e=1) (n : ℕ) :
    (∑ e,(block K n e)ᴴ*block K n e)=1 :=
  prodK_tp (S := Fin n) (A := fun _ => A) (B := fun _ => B) (E := fun _ => E)
    (K := fun _ => K) (fun _ => h)

omit [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem swap (K : E → Matrix B A ℂ) (n : ℕ) :
    block (other K) n=other (block K n) := by
  funext i
  ext j k
  rfl

omit [DecidableEq A] in
theorem powers (K : E → Matrix B A ℂ) (n : ℕ)
    (X : Matrix (Fin n → A) (Fin n → A) ℂ) :
    coherent (block (other K) n) X= -coherent (block K n) X := by rw [swap,neg]

end UnitaryCapacity.Complement

