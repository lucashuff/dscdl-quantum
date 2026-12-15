module

public import UnitaryCapacity.Stationary
public import UnitaryCapacity.Distance

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Finite-dimensional complete positivity and the Kraus convention.
The Choi matrix uses the unnormalized maximally entangled vector,
with the output index first. -/
namespace UnitaryCapacity.Choi
open Operators Spectral Channel Stationary Exchange Distance
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E] [DecidableEq A]

def amplify (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (R : Type)
    (X : Matrix (A × R) (A × R) ℂ) : Matrix (B × R) (B × R) ℂ :=
  Matrix.of fun i j => Φ (Matrix.of fun a b => X (a,i.2) (b,j.2)) i.1 j.1

def choi (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Matrix (B × A) (B × A) ℂ :=
  Matrix.of fun i j => Φ (Matrix.single i.2 j.2 1) i.1 j.1

omit [Fintype B] [DecidableEq A] in
theorem amplified (K : E → Matrix B A ℂ) (R : Type) [Fintype R] [DecidableEq R] :
    amplify (recvL K) R=recv (amp K R) := by
  classical
  funext X
  ext i j
  exact (amplified_entry K X i j).symm

omit [Fintype A] [Fintype B] in
theorem test (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    amplify Φ A (column (1 : Matrix A A ℂ)*(column 1)ᴴ)=choi Φ := by
  ext i j
  have he : (Matrix.of fun a b => (column (1 : Matrix A A ℂ)*(column 1)ᴴ) (a,i.2) (b,j.2)) =
      Matrix.single i.2 j.2 (1:ℂ) := by
    ext a b
    simp [Matrix.mul_apply,column,Matrix.one_apply,Matrix.single,eq_comm,mul_ite,ite_and]
    split_ifs <;> rfl
  rw [amplify,choi,of_apply,of_apply,he]

omit [Fintype B] in
theorem single (K : E → Matrix B A ℂ) (a b : A) (i j : B) :
    recv K (Matrix.single a b 1) i j=∑ e, K e i a * star (K e j b) := by
  simp [recv,Matrix.sum_apply,Matrix.mul_apply,Matrix.single,ite_and,mul_ite,ite_mul]

theorem represent {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (h : (choi Φ).PosSemidef) :
    ∃ K : B × A → Matrix B A ℂ,Φ=recvL K := by
  classical
  obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  change choi Φ=Zᴴ*Z at hZ
  let K := fun e => Matrix.of fun i a => Zᴴ (i,a) e
  have he (a b : A) : Φ (Matrix.single a b 1)=recvL K (Matrix.single a b 1) := by
    ext i j
    have h' := congrArg (fun W => W (i,a) (j,b)) hZ
    change _=recv _ _ i j
    rw [single]
    simpa only [K,choi,of_apply,Matrix.mul_apply,conjTranspose_apply,star_star] using h'
  refine ⟨K,?_⟩
  apply LinearMap.ext
  intro X
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hh : Matrix.single i j (X i j)= X i j • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [hh,map_smul,map_smul,he]

theorem trace_preserving [DecidableEq B] {K : E → Matrix B A ℂ}
    (ht : ∀ X,(recv K X).trace=X.trace) :
    ∑ i,(K i)ᴴ*K i=1 := by
  have h : dual K 1=1 := by
    ext i j
    have he := trace_dual K (1 : Matrix B B ℂ) (Matrix.single j i 1)
    rw [Matrix.one_mul,ht,Matrix.trace_mul_comm (dual K _),trace_single_mul] at he
    have h' := Matrix.trace_single_mul j i (1:ℂ) (1 : Matrix A A ℂ)
    rw [Matrix.mul_one] at h'
    simpa using he.symm.trans h'
  simpa only [dual,Matrix.mul_one] using h

theorem cp_iff {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} :
    (∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ),
      X.PosSemidef → (amplify Φ R X).PosSemidef) ↔ (choi Φ).PosSemidef := by
  constructor
  · intro h
    rw [← test]
    exact h _ _ (Matrix.posSemidef_self_mul_conjTranspose _)
  · intro h R _ _ X hx
    obtain ⟨K,rfl⟩ := represent h
    rw [amplified]
    exact recv_pos _ hx

theorem kraus [DecidableEq B] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} :
    ((∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ),
      X.PosSemidef → (amplify Φ R X).PosSemidef) ∧ (∀ X,(Φ X).trace=X.trace)) ↔
    ∃ K : B × A → Matrix B A ℂ,Φ=recvL K ∧ ∑ i,(K i)ᴴ*K i=1 := by
  constructor
  · rintro ⟨h,ht⟩
    obtain ⟨K,rfl⟩ := represent (cp_iff.mp h)
    exact ⟨K,rfl,trace_preserving ht⟩
  · rintro ⟨K,rfl,ht⟩
    refine ⟨?_,recv_trace ht⟩
    intro R _ _ X hx
    rw [amplified]
    exact recv_pos _ hx

end UnitaryCapacity.Choi

