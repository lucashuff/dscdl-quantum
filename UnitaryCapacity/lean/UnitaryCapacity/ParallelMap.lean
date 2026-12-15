module

public import UnitaryCapacity.Products
public import UnitaryCapacity.Choi
public import UnitaryCapacity.Additivity

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A tensor product constructed on matrix units.  No choice of
representation is made to specify the product channel. -/
namespace UnitaryCapacity.ParallelMap
open Operators Channel Stationary Products Choi Additivity
open scoped ComplexOrder Matrix.Norms.L2Operator

section Parallel

variable {S : Type} [Fintype S] [DecidableEq S] {A B E : S → Type}
    [∀ t,Fintype (A t)] [∀ t,DecidableEq (A t)]
    [∀ t,Fintype (B t)] [∀ t,Fintype (E t)]

def parallel (Φ : ∀ t,Matrix (A t) (A t) ℂ →ₗ[ℂ] Matrix (B t) (B t) ℂ) :
    Matrix (∀ t,A t) (∀ t,A t) ℂ →ₗ[ℂ] Matrix (∀ t,B t) (∀ t,B t) ℂ where
  toFun X := ∑ i,∑ j, X i j • tensor (fun t => Φ t (Matrix.single (i t) (j t) 1))
  map_add' X Y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c X := by simp [mul_smul,Finset.smul_sum]

omit [∀ t,Fintype (B t)] in
theorem of_family (K : ∀ t,E t → Matrix (B t) (A t) ℂ) :
    parallel (fun t => recvL (K t)) = recvL (prodK K) := by
  apply LinearMap.ext
  intro X
  change (∑ i,∑ j,X i j • tensor (fun t => recv (K t) (Matrix.single (i t) (j t) 1)))=_
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hm : Matrix.single i j (X i j) = X i j • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [hm,map_smul,← tensor_single i j]
  exact congrArg (X i j • ·) (recv_tensor K _).symm

variable [∀ t,DecidableEq (B t)] [DecidableEq (∀ t,A t)] [DecidableEq (∀ t,B t)]

omit [DecidableEq ((t : S) → B t)] in
theorem channel {Φ : ∀ t,Matrix (A t) (A t) ℂ →ₗ[ℂ] Matrix (B t) (B t) ℂ}
    (hc : ∀ t,(choi (Φ t)).PosSemidef) (ht : ∀ t X,(Φ t X).trace=X.trace) :
    (choi (parallel Φ)).PosSemidef ∧ (∀ X,(parallel Φ X).trace=X.trace) ∧
    ∀ X : ∀ t,Matrix (A t) (A t) ℂ,
      parallel Φ (tensor X)=tensor (fun t => Φ t (X t)) := by
  choose K he using fun t => represent (hc t)
  have heq : Φ = fun t => recvL (K t) := funext he
  subst Φ
  have hk (t) : ∑ e,(K t e)ᴴ*K t e=1 := trace_preserving (ht t)
  rw [of_family]
  refine ⟨cp_iff.mp ?_,recv_trace (prodK_tp hk),recv_tensor K⟩
  intro R _ _ X hX
  rw [amplified]
  exact recv_pos _ hX

end Parallel

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype E]

def repeated (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (n : ℕ) :=
  parallel (S := Fin n) (A := fun _ => A) (B := fun _ => B) (fun _ => Φ)

theorem copies (K : E → Matrix A A ℂ) (n : ℕ) :
    repeated (recvL K) n = recvL (power K n) :=
  of_family (S := Fin n) (A := fun _ => A) (B := fun _ => A) (E := fun _ => E) (fun _ => K)

end UnitaryCapacity.ParallelMap
