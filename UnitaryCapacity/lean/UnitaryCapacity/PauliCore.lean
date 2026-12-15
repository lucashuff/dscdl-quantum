module

public import UnitaryCapacity.PauliData

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The local Pauli matrices with the first copy transposed. Joint
changes of the two sign outcomes are implemented by a congruence,
possibly following a transpose of the entire two-qubit matrix. -/
namespace UnitaryCapacity.Pauli
open Exact Bernstein PauliData
open scoped ComplexOrder

abbrev Qubit := Fin 2
abbrev Pair := Qubit × Qubit
abbrev Two := Matrix Pair Pair ℂ
abbrev One := Matrix Qubit Qubit ℂ

def sig : Label → Table 2 :=
  ![![![(1,0),(0,0)],![(0,0),(1,0)]],
    ![![(0,0),(1,0)],![(1,0),(0,0)]],
    ![![(0,0),(0,-1)],![(0,1),(0,0)]],
    ![![(1,0),(0,0)],![(0,0),(-1,0)]]]

def P (i : Label) : One := matrix (sig i)
def cross (i j : Label) : Two := (P i)ᵀ ⊗ₖ P j
def encode : Pair ≃ Label := finProdFinEquiv
def crossT (i j : Label) : Table 4 := fun s t =>
  mulG (sig i (encode.symm t).1 (encode.symm s).1)
    (sig j (encode.symm s).2 (encode.symm t).2)

theorem cross_eval (i j : Label) :
    matrix (crossT i j) = (cross i j).submatrix encode.symm encode.symm := by
  ext s t
  exact mul_eval _ _

def productT {n} (A B : Table n) : Table n := fun s t => sumG fun j => mulG (A s j) (B j t)
def adjT {n} (A : Table n) : Table n := fun s t => conjG (A t s)
def trT {n} (A : Table n) : Table n := fun s t => A t s

theorem product_eval {n} (A B : Table n) :
    matrix (productT A B) = matrix A * matrix B := by
  ext s t
  simp only [matrix,Matrix.of_apply,productT,eval_sum,mul_eval,Matrix.mul_apply]

theorem adj_eval {n} (A : Table n) : matrix (adjT A) = (matrix A)ᴴ := by
  ext s t
  exact conj_eval _

theorem tr_eval {n} (A : Table n) : matrix (trT A) = (matrix A)ᵀ := rfl

theorem hermitian (i : Label) : (P i).IsHermitian := by
  have ht : every (fun l => equal (adjT (sig l)) (sig l)) = true := by decide +kernel
  have e := congrArg matrix (equal_true ((every_true _).mp ht i))
  rw [adj_eval] at e
  exact e

def switch : Mask → Label := ![0,3,0,3,1,2,1,2]

def twistT (y : Mask) (M : Table 2) : Table 2 :=
  let U := sig (switch y)
  productT (productT U (if bits y % 2 = 1 then trT M else M)) (adjT U)

def twistTest (y : Mask) (i : Label) :=
  let a := parity (axis i) y
  equal (twistT y (sig i)) (times a (sig i)) &&
  equal (twistT y (trT (sig i))) (times a (trT (sig i)))

theorem twist_checks : every (fun y => every (twistTest y)) = true := by decide +kernel

def flipM {I : Type*} (y : Mask) (A : Matrix I I ℂ) :=
  if bits y % 2 = 1 then Aᵀ else A

theorem swap_eval (y : Mask) (M : Table 2) :
    matrix (twistT y M) = P (switch y) * flipM y (matrix M) * (P (switch y))ᴴ := by
  simp only [twistT,product_eval,adj_eval,apply_ite matrix,tr_eval,P,flipM]

def U (y : Mask) : Two := P (switch y) ⊗ₖ P (switch y)

theorem swap_pair (y : Mask) (i j : Label) :
    U y * flipM y (cross i j) * (U y)ᴴ =
    ((parity (axis i) y:ℂ) * parity (axis j) y) • cross i j := by
  have test (a : Label) := Bool.and_eq_true _ _ |>.mp
    ((every_true _).mp ((every_true _).mp twist_checks y) a)
  have e₁ := congrArg matrix (equal_true (test i).2)
  have e₂ := congrArg matrix (equal_true (test j).1)
  simp only [swap_eval,matrix_times,tr_eval] at e₁ e₂
  unfold P at e₁ e₂
  have e₃ : flipM y (cross i j) = flipM y (P i)ᵀ ⊗ₖ flipM y (P j) := by
    unfold flipM cross
    split <;> rfl
  rw [e₃,U,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  unfold P
  rw [e₁,e₂,Matrix.smul_kronecker,Matrix.kronecker_smul,
    smul_smul]
  rfl

theorem parity_xor (a b y : Mask) :
    parity (toggle a b) y = parity a y * parity b y := by
  have e : every (fun a => every (fun b => every (fun y =>
      decide (parity (toggle a b) y = parity a y * parity b y)))) = true := by decide +kernel
  simp only [every_true,decide_eq_true_eq] at e
  exact e a b y

theorem parity_sym (a b : Mask) : parity a b = parity b a := by
  have e : every (fun a => every (fun b => decide (parity a b = parity b a))) = true := by
    decide +kernel
  simp only [every_true,decide_eq_true_eq] at e
  exact e a b

theorem parity_zero (a : Mask) : parity a 0 = 1 := by fin_cases a <;> decide
theorem parity_sq (a b : Mask) : parity a b * parity a b = 1 := by
  unfold parity
  split <;> decide

def sign (d y w : Mask) (i j : Label) :=
  parity (toggle d (axis i)) y * parity (toggle d (axis j)) w

theorem sign_covariant (d y w : Mask) (i j : Label) :
    sign d 0 (toggle y w) i j * (parity (axis i) y * parity (axis j) y) = sign d y w i j := by
  have ex : parity (toggle d (axis j)) (toggle y w) =
      parity (toggle d (axis j)) y * parity (toggle d (axis j)) w := by
    rw [parity_sym _ (toggle y w),parity_xor,parity_sym y,parity_sym w]
  rw [sign,sign,parity_zero,ex,parity_xor d (axis i),parity_xor d (axis j) y]
  linear_combination parity d y * parity (axis i) y * parity (toggle d (axis j)) w *
    parity_sq (axis j) y

def theta (G : Mask → Label → Label → ℝ) (y w : Mask) : Two :=
  ∑ i, ∑ j, ∑ d, ((G d i j:ℂ) * sign d y w i j) • cross i j

theorem theta_sym (G : Mask → Label → Label → ℝ) (y w : Mask) :
    U y * flipM y (theta G 0 (toggle y w)) * (U y)ᴴ = theta G y w := by
  have hsum {I : Type} [Fintype I] (M : I → Two) :
      flipM y (∑ j, M j) = ∑ j, flipM y (M j) := by
    unfold flipM
    by_cases h : bits y % 2 = 1 <;> simp [h,Matrix.transpose_sum]
  have hsmul (c : ℂ) (M : Two) : flipM y (c • M) = c • flipM y M := by
    unfold flipM
    split <;> rfl
  simp only [theta,hsum,hsmul,Finset.mul_sum,Finset.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,swap_pair,smul_smul]
  simp only [mul_assoc,← Int.cast_mul,sign_covariant]

theorem all_pairs {G : Mask → Label → Label → ℝ}
    (h : ∀ u, (theta G 0 u).PosSemidef) (y w : Mask) :
    (theta G y w).PosSemidef := by
  rw [← theta_sym]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  unfold flipM
  split
  · exact (h _).transpose
  · exact h _

/-- Polynomial numerators in z = 4000 β. All sites use the same
piecewise-affine interpolation in β². -/
def low (l : Interval) (d : Mask) (i j : Label) : ℤ :=
  beta (terminal l)^2 * node (initial l) d i j -
  beta (initial l)^2 * node (terminal l) d i j

def slope (l : Interval) (d : Mask) (i j : Label) : ℤ :=
  node (terminal l) d i j - node (initial l) d i j

def H (l : Interval) (b : ℝ) (d : Mask) (i j : Label) : ℝ :=
  ((low l d i j:ℝ) + (4000*b)^2 * slope l d i j) / (10^10*(gap l:ℝ))

def G (l : Interval) (b : ℝ) (d : Mask) (i j : Label) : ℝ :=
  H l b d i j / b^(degree d i j)

def power (d : Mask) (i j : Label) : Fin 9 := ⟨6-degree d i j, by omega⟩
def upperPower (d : Mask) (i j : Label) : Fin 9 := ⟨6-degree d i j + 2, by omega⟩

def coeff (l : Interval) (u : Mask) (i j : Label) (d : Mask) (m : Fin 9) : ℤ :=
  sign d 0 u i j * 4000^(degree d i j) *
  ((if m = power d i j then low l d i j else 0) +
    (if m = upperPower d i j then slope l d i j else 0))

def sumZ : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0,_ => 0
  | _+1,f => f 0 + sumZ fun i => f i.succ

theorem sumZ_eval {n} (f : Fin n → ℤ) : sumZ f = ∑ i, f i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sumZ,Fin.sum_univ_succ,ih]

def kernel (l : Interval) (u : Mask) (m : Fin 9) (i j : Label) :=
  sumZ fun d => coeff l u i j d m

def poly (l : Interval) (u : Mask) (m : Fin 9) : Table 4 :=
  total fun i => total fun j => times (kernel l u m i j) (crossT i j)

theorem increasing (l : Interval) :
    0 < (beta (initial l):ℝ) ∧ (beta (initial l):ℝ) < beta (terminal l) ∧
    0 < (gap l:ℝ) := by
  fin_cases l <;> norm_num [initial,terminal,gap,beta]

theorem power_eval (l : Interval) (u d : Mask) (i j : Label) (z : ℝ) :
    (∑ m : Fin 9, z^m.val * (coeff l u i j d m:ℝ)) =
    (sign d 0 u i j : ℝ) * 4000^(degree d i j) *
    (z^(6-degree d i j) * ((low l d i j:ℝ) + z^2 * slope l d i j)) := by
  simp only [coeff,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_add,
    apply_ite (fun v : ℤ => (v:ℝ)),Int.cast_zero,mul_add,mul_ite_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [power,upperPower,pow_add]
  ring

def common (l : Interval) (b : ℝ) := (4000*b)^6 * (10^10 * (gap l:ℝ))

theorem scaled_eval (l : Interval) (u d : Mask) (i j : Label) {b : ℝ} (hb : 0 < b) :
    (∑ m : Fin 9, (4000*b)^m.val * (coeff l u i j d m:ℝ)) =
    common l b * (G l b d i j * sign d 0 u i j) := by
  rw [power_eval]
  have hp : (4000*b)^(6-degree d i j) * 4000^(degree d i j) * b^(degree d i j) =
      (4000*b)^6 := by
    rw [mul_assoc,← mul_pow,← pow_add,Nat.sub_add_cancel (degree_le d i j)]
  unfold G H common
  have hq := (increasing l).2.2
  field_simp
  linear_combination (sign d 0 u i j:ℝ) * ((low l d i j:ℝ) + (4000*b)^2 * slope l d i j) * hp

theorem eval_kernel (l : Interval) (u : Mask) (i j : Label) {b : ℝ} (hb : 0 < b) :
    (∑ m : Fin 9, (((↑(4000*b:ℝ)):ℂ)^m.val * (kernel l u m i j:ℂ))) =
    (common l b:ℂ) * (∑ d, (G l b d i j:ℂ) * sign d 0 u i j) := by
  simp only [kernel,sumZ_eval,Int.cast_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_intCast] using congrArg Complex.ofReal (scaled_eval l u d i j hb)

theorem reindex_sum {I : Type} [Fintype I] (M : I → Two) :
    (∑ i, M i).submatrix encode.symm encode.symm =
    ∑ i, (M i).submatrix encode.symm encode.symm := by
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.sum_apply]

theorem eval_poly (l : Interval) (u : Mask) {b : ℝ} (hb : 0 < b) :
    polynomial (poly l u) (4000*b) =
      (common l b:ℂ) • (theta (G l b) 0 u).submatrix encode.symm encode.symm := by
  simp only [polynomial,poly,matrix_total,matrix_times,cross_eval,Finset.smul_sum,smul_smul,
    theta,reindex_sum,show ∀ (c : ℂ) (M : Two), (c • M).submatrix encode.symm encode.symm =
      c • M.submatrix encode.symm encode.symm from fun _ _ => rfl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul,← Finset.sum_smul,eval_kernel l u i j hb,Finset.mul_sum]

theorem cover_theta (l : Interval)
    (h : ∀ u (z : ℝ), (beta (initial l):ℝ) ≤ z → z ≤ (beta (terminal l):ℝ) →
      (polynomial (poly l u) z).PosSemidef)
    {b : ℝ} (hl : (beta (initial l):ℝ) / 4000 ≤ b)
    (hr : b ≤ (beta (terminal l):ℝ) / 4000) (y w : Mask) :
    (theta (G l b) y w).PosSemidef := by
  obtain ⟨h₁,_,h₃⟩ := increasing l
  have hb : 0 < b := by linarith
  refine all_pairs ?_ y w
  intro u
  have he := h u (4000*b) (by linarith) (by linarith)
  rw [eval_poly _ _ hb] at he
  rw [← Matrix.posSemidef_submatrix_equiv encode.symm]
  exact Exact.unscale (by unfold common; positivity : 0 < common l b) he

end UnitaryCapacity.Pauli

