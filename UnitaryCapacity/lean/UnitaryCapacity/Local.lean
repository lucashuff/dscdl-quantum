module

public import UnitaryCapacity.Operators

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! One-site comparisons in a finite context. Matrix entries in the
second argument are indexed by the local input label and the local
sign string. The surrounding input labels have been summed out. -/
namespace UnitaryCapacity.Local
open Operators
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {I Y J A : Type} [Fintype I] [Fintype Y] [Fintype J] [Fintype A]

def pair (D : I → Matrix A A ℂ) (Z : I → I → ℝ) : Matrix (A × A) (A × A) ℂ :=
  ∑ i,∑ j,(Z i j:ℂ) • ((D i)ᵀ ⊗ₖ D j)

def slice (G : Matrix (I × Y) (I × Y) ℝ) (y z : Y) (i j : I) := G (i,y) (j,z)

def integrate (C : Matrix (J × I) (J × I) ℝ) (j k : J) (Z : I → I → ℝ) :=
  ∑ i,∑ l,C (j,i) (k,l)*Z i l

def mean (r : J → I → ℝ) (a : Y → I → ℝ) (j : J) (y : Y) := ∑ i,r j i*a y i

def test (r : J → I → ℝ) (a : Y → I → ℝ) (j : J) (y : Y) :=
  (Real.sqrt (mean r a j y))⁻¹

def cost (C : Matrix (J × I) (J × I) ℝ) (G : Matrix (I × Y) (I × Y) ℝ)
    (f g : J → Y → ℝ) :=
  ∑ j,∑ k,∑ y,∑ z, integrate C j k (slice G y z)*(f j y*g k z)

def terminal [DecidableEq Y] (a : Y → I → ℝ) : Matrix (I × Y) (I × Y) ℝ :=
  Matrix.of fun u v => if u.2=v.2 then (Fintype.card Y:ℝ)*a u.2 u.1*a u.2 v.1 else 0

omit [Fintype A] in
theorem pair_tensor (D : I → Matrix A A ℂ) (f g : I → ℝ) :
    pair D (fun i j => f i*g j)=(avg D f)ᵀ ⊗ₖ avg D g := by
  ext u v
  simp only [pair,avg,Matrix.sum_apply,Matrix.smul_apply,Matrix.kroneckerMap_apply,
    Matrix.transpose_apply,smul_eq_mul,Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pair_rank (D : I → Matrix A A ℂ) {f g : I → ℝ}
    (hf : (avg D f).PosSemidef) (hg : (avg D g).PosSemidef) :
    (pair D (fun i j => f i*g j)).PosSemidef := by
  rw [pair_tensor]
  exact hf.transpose.kronecker hg

omit [Fintype A] in
theorem pair_sum {K : Type} [Fintype K] (D : I → Matrix A A ℂ)
    (w : K → ℝ) (Z : K → I → I → ℝ) :
    pair D (fun i j => ∑ k,w k*Z k i j)=∑ k,(w k:ℂ) • pair D (Z k) := by
  simp only [pair,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm (s := univ) (t := (univ : Finset I))
    (f := fun k i => ∑ j,((w k:ℂ)*(Z k i j:ℂ)) • ((D i)ᵀ ⊗ₖ D j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem terminal_psd [DecidableEq Y] (a : Y → I → ℝ) :
    (terminal a).PosSemidef := by
  let F : Matrix Y (I × Y) ℝ :=
    Matrix.of fun y u => if u.2=y then a y u.1 else 0
  have h : terminal a=(Fintype.card Y:ℝ) • (Fᴴ*F) := by
    ext u v
    by_cases he : u.2=v.2
    · simp [terminal,he,F,Matrix.mul_apply,ite_mul,mul_ite,mul_assoc]
    · simp [terminal,he,F,Matrix.mul_apply,ite_mul,mul_ite]
  rw [h]
  exact (posSemidef_conjTranspose_mul_self F).smul (Nat.cast_nonneg _)

theorem terminal_pair [DecidableEq Y] {D : I → Matrix A A ℂ}
    {a : Y → I → ℝ} (ha : ∀ y,(avg D (a y)).PosSemidef) (y z : Y) :
    (pair D (slice (terminal a) y z)).PosSemidef := by
  by_cases h : y=z
  · subst z
    have he : pair D (slice (terminal a) y y)=
        (Fintype.card Y:ℂ) • pair D (fun i j => a y i*a y j) := by
      simp only [terminal,pair,slice,of_apply,ite_true,Complex.ofReal_mul,
        Complex.ofReal_natCast,Finset.smul_sum,smul_smul,mul_assoc]
    rw [he]
    exact (pair_rank D (ha y) (ha y)).smul (Nat.cast_nonneg _)
  · simp [pair,slice,terminal,h]
    exact Matrix.PosSemidef.zero

theorem transport_psd {X : Type} [Fintype X] {C : Matrix (J × I) (J × I) ℝ}
    (hc : C.PosSemidef) (T : J → X → I → ℝ) :
    (Matrix.of fun u v : J × X => integrate C u.1 v.1
      (fun i l => T u.1 u.2 i * T v.1 v.2 l)).PosSemidef := by
  classical
  let V : Matrix (J × I) (J × X) ℝ := Matrix.of fun r u =>
    if r.1=u.1 then T u.1 u.2 r.2 else 0
  convert hc.conjTranspose_mul_mul_same V using 1
  · ext u v
    simp only [Matrix.mul_apply,conjTranspose_apply,V,of_apply,Fintype.sum_prod_type_right,
      star_trivial,Finset.sum_mul,ite_mul,mul_ite,zero_mul,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,integrate]
    rw [Finset.sum_comm]
    simp only [mul_assoc,mul_left_comm,mul_comm]

theorem tensor_weight {C : Matrix (J × I) (J × I) ℝ} (hc : C.PosSemidef)
    {G : Matrix (I × Y) (I × Y) ℝ} (hg : G.PosSemidef) :
    (Matrix.of fun u v : J × Y => integrate C u.1 v.1 (slice G u.2 v.2)).PosSemidef := by
  classical
  let V : Matrix ((J × Y) × I) (J × Y) ℝ :=
    Matrix.of fun r u => if r.1=u then 1 else 0
  let X (r : (J × Y) × I) := ((r.1.1,r.2),(r.2,r.1.2))
  have h := ((hc.kronecker hg).submatrix X).conjTranspose_mul_mul_same V
  convert h using 1
  ext u v
  simp only [Matrix.mul_apply,conjTranspose_apply,V,of_apply,Fintype.sum_prod_type_right,
    star_trivial,ite_mul,mul_ite,zero_mul,mul_zero,mul_one,one_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,integrate,slice,X,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm]

end UnitaryCapacity.Local

