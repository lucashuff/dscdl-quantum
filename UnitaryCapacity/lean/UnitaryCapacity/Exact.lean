module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A small exact checker for Hermitian matrices over Gaussian integers.
The decision procedure uses no division, rounding or compiled evaluation.
The soundness statement is over the ordinary complex numbers. -/
namespace UnitaryCapacity.Exact
open scoped ComplexOrder

abbrev GI := ℤ × ℤ
abbrev Table (n : ℕ) := Fin n → Fin n → GI

def conjG (a : GI) : GI := (a.1,-a.2)
def mulG (a b : GI) : GI := (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1)
def scaleG (c : ℤ) (a : GI) : GI := (c*a.1,c*a.2)
def subG (a b : GI) : GI := (a.1-b.1,a.2-b.2)
def addG (a b : GI) : GI := (a.1+b.1,a.2+b.2)

def evalG (a : GI) : ℂ := ⟨a.1,a.2⟩
def matrix {n} (X : Table n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => evalG (X i j)

theorem conj_eval (a) : evalG (conjG a) = star (evalG a) := by
  apply Complex.ext <;> simp [conjG,evalG]
theorem mul_eval (a b) : evalG (mulG a b) = evalG a*evalG b := by
  apply Complex.ext <;> simp [mulG,evalG]
theorem add_eval (a b) : evalG (addG a b) = evalG a+evalG b := by
  apply Complex.ext <;> simp [addG,evalG]
theorem sub_eval (a b) : evalG (subG a b) = evalG a-evalG b := by
  apply Complex.ext <;> simp [subG,evalG]
theorem scale_eval (c a) : evalG (scaleG c a) = (c:ℂ)*evalG a := by
  apply Complex.ext <;> simp [scaleG,evalG]
theorem real_eval (c : ℤ) : evalG (c,0) = (c:ℂ) := by
  apply Complex.ext <;> simp [evalG]

def every : {n : ℕ} → (Fin n → Bool) → Bool
  | 0,_ => true
  | _+1,f => f 0 && every (fun i => f i.succ)

theorem every_true {n} (f : Fin n → Bool) :
    every f = true ↔ ∀ i, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih => rw [every,Bool.and_eq_true,ih,Fin.forall_fin_succ]

def tail {n} (M : Table (n+1)) : Table n := fun i j => M i.succ j.succ

def residual {n} (M : Table (n+1)) : Table n := fun i j =>
  subG (scaleG (M 0 0).1 (M i.succ j.succ)) (mulG (M i.succ 0) (M 0 j.succ))

/-- Check the first row against the first column. With positive pivot
recurse on the cleared Schur complement. Otherwise accept only a zero
row and column, and recurse on the remaining principal submatrix. -/
def check : {n : ℕ} → Table n → Bool
  | 0,_ => true
  | _+1,M =>
    every (fun i => decide (M 0 i = conjG (M i 0))) &&
    (if 0 < (M 0 0).1 then check (residual M)
     else every (fun i => decide (M 0 i = (0,0))) && check (tail M))

section Padding
variable {n : ℕ}

def incl (n : ℕ) : Matrix (Fin (n+1)) (Fin n) ℂ :=
  Matrix.of fun i j => Fin.cases 0 (fun k => if k=j then 1 else 0) i

theorem incl_zero (j : Fin n) : incl n 0 j = 0 := by simp [incl]
theorem incl_succ (i j : Fin n) : incl n i.succ j = if i=j then 1 else 0 := by
  simp [incl]

def pad (M : Matrix (Fin n) (Fin n) ℂ) := incl n*M*(incl n)ᴴ

theorem pad_zero (M : Matrix (Fin n) (Fin n) ℂ) (j) : pad M 0 j = 0 := by
  simp [pad,Matrix.mul_apply,incl_zero]
theorem pad_zero' (M : Matrix (Fin n) (Fin n) ℂ) (i) : pad M i 0 = 0 := by
  simp [pad,Matrix.mul_apply,incl_zero]
theorem pad_succ (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    pad M i.succ j.succ = M i j := by
  simp [pad, Matrix.mul_apply,incl_succ,apply_ite]

theorem zero_pivot {M : Table (n+1)}
    (hs : ∀ i, M 0 i = conjG (M i 0)) (hz : ∀ i, M 0 i = (0,0))
    (ht : (matrix (tail M)).PosSemidef) : (matrix M).PosSemidef := by
  have hv (i) : M i 0 = (0,0) := by
    have h := (hs i).symm.trans (hz i)
    simpa [conjG] using congrArg conjG h
  have he : matrix M = pad (matrix (tail M)) := by
    ext i j
    cases i using Fin.cases with
    | zero => simp [matrix,hz,pad_zero,real_eval]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [matrix,hv,pad_zero',real_eval]
      | succ j => rw [pad_succ]; rfl
  rw [he]
  exact ht.mul_mul_conjTranspose_same (incl n)

theorem kernel_split {M : Table (n+1)} (hs : ∀ i, M 0 i = conjG (M i 0)) :
    ((M 0 0).1:ℂ) • matrix M =
      vecMulVec (fun i => evalG (M i 0)) (star (fun i => evalG (M i 0))) +
      pad (matrix (residual M)) := by
  have hr (i) : star (evalG (M i 0)) = evalG (M 0 i) := by rw [← conj_eval,← hs]
  have hp : evalG (M 0 0) = ((M 0 0).1:ℂ) := by
    have h := congrArg Prod.snd (hs 0)
    have h' : (M 0 0).2 = 0 := by simp only [conjG] at h; omega
    apply Complex.ext <;> simp [evalG,h']
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply,smul_eq_mul, matrix,Matrix.of_apply,
    vecMulVec_apply, Pi.star_apply,hr]
  cases i using Fin.cases with
  | zero => rw [pad_zero,add_zero,hp]
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [pad_zero',add_zero,hp,mul_comm]
    | succ j => rw [pad_succ,Matrix.of_apply,residual,sub_eval,scale_eval,mul_eval]; ring

end Padding

theorem unscale {I : Type*} {P : Matrix I I ℂ} {q : ℝ} (hq : 0 < q)
    (h : ((q:ℂ) • P).PosSemidef) : P.PosSemidef := by
  have hc := h.smul (inv_nonneg.mpr
    (Complex.nonneg_iff.mpr ⟨hq.le,rfl⟩ : 0 ≤ (q:ℂ)))
  rwa [smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hq.ne'),one_smul] at hc

theorem sound {n : ℕ} {M : Table n} (h : check M=true) : (matrix M).PosSemidef := by
  induction n with
  | zero =>
    have hz : matrix M = 0 := by ext i; exact Fin.elim0 i
    rw [hz]; exact Matrix.PosSemidef.zero
  | succ n ih =>
    rw [check,Bool.and_eq_true,every_true] at h
    have hs (i) := of_decide_eq_true (h.1 i)
    by_cases hq : 0 < (M 0 0).1
    · simp only [hq,ite_true] at h
      apply unscale (q := ((M 0 0).1:ℝ)) (by exact_mod_cast hq)
      rw [Complex.ofReal_intCast,kernel_split hs]
      exact (Matrix.posSemidef_vecMulVec_self_star _).add
        ((ih h.2).mul_mul_conjTranspose_same _)
    · simp only [hq,ite_false,Bool.and_eq_true,every_true] at h
      exact zero_pivot hs (fun i => of_decide_eq_true (h.2.1 i)) (ih h.2.2)

def sumG : {n : ℕ} → (Fin n → GI) → GI
  | 0,_ => (0,0)
  | _+1,f => addG (f 0) (sumG fun i => f i.succ)

theorem eval_sum {n} (f : Fin n → GI) :
    evalG (sumG f) = ∑ i, evalG (f i) := by
  induction n with
  | zero => simp [sumG,real_eval]
  | succ n ih => rw [sumG,add_eval,Fin.sum_univ_succ,ih]

def plus {n} (X Y : Table n) : Table n := fun i j => addG (X i j) (Y i j)
def minus {n} (X Y : Table n) : Table n := fun i j => subG (X i j) (Y i j)
def times {n} (a : ℤ) (X : Table n) : Table n := fun i j => scaleG a (X i j)
def total {n m} (X : Fin m → Table n) : Table n := fun i j => sumG fun t => X t i j
def equal {n} (X Y : Table n) : Bool :=
  every fun i => every fun j => decide (X i j = Y i j)

theorem equal_true {n} {X Y : Table n} (h : equal X Y = true) : X=Y := by
  simp only [equal,every_true,decide_eq_true_eq] at h
  exact funext fun i => funext fun j => h i j

theorem matrix_plus {n} (X Y : Table n) : matrix (plus X Y) = matrix X + matrix Y := by
  ext i j
  exact add_eval _ _
theorem matrix_minus {n} (X Y : Table n) : matrix (minus X Y) = matrix X - matrix Y := by
  ext i j
  exact sub_eval _ _
theorem matrix_times {n} (c : ℤ) (X : Table n) : matrix (times c X) = (c:ℂ) • matrix X := by
  ext i j
  exact scale_eval _ _
theorem matrix_total {n m} (X : Fin m → Table n) :
    matrix (total X) = ∑ i, matrix (X i) := by
  ext i j
  simp only [total,matrix,Matrix.sum_apply,Matrix.of_apply,eval_sum]

theorem checked_scaled {n} {X : Table n} (h : check X = true)
    {M : Matrix (Fin n) (Fin n) ℂ} {q : ℝ} (hq : 0 < q) (he : matrix X = (q:ℂ) • M) :
    M.PosSemidef := unscale hq (he ▸ sound h : ((q:ℂ) • M).PosSemidef)

theorem scale_psd {I : Type*} {M : Matrix I I ℂ} (hm : M.PosSemidef)
    {a : ℝ} (ha : 0 ≤ a) : ((a:ℂ) • M).PosSemidef :=
  hm.smul (Complex.nonneg_iff.mpr ⟨ha,rfl⟩ : 0 ≤ (a:ℂ))

theorem sum_psd {I J : Type*} [Fintype J] {M : J → Matrix I I ℂ}
    (hm : ∀ j, (M j).PosSemidef) {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) :
    (∑ j, (a j:ℂ) • M j).PosSemidef :=
  Matrix.posSemidef_sum univ (fun j _ => scale_psd (hm j) (ha j))

theorem finite_checks {m n : ℕ} {X : Fin m → Table n}
    (h : every (fun i => check (X i)) = true) (i : Fin m) :
    (matrix (X i)).PosSemidef :=
  sound ((every_true _).mp h i)

end UnitaryCapacity.Exact

/-! Homogeneous degree-eight Bernstein conversion on a closed interval.
The integer kernel is obtained by the binomial expansion and verified
as a polynomial identity for every possible input monomial. -/
namespace UnitaryCapacity.Bernstein
open Exact
open scoped ComplexOrder

def basis (j : Fin 9) (x y : ℝ) := x^(8-j.val) * y^j.val

def row0 (_l _r : ℤ) : Fin 9 → ℤ :=
  ![1, 8, 28, 56, 70, 56, 28, 8, 1]

def row1 (l r : ℤ) : Fin 9 → ℤ :=
  ![l, 7*l+r, 21*l+7*r, 35*l+21*r, 35*l+35*r, 21*l+35*r, 7*l+21*r, l+7*r, r]

def row2 (l r : ℤ) : Fin 9 → ℤ :=
  ![l^2, 6*l^2+2*l*r, 15*l^2+12*l*r+r^2, 20*l^2+30*l*r+6*r^2, 15*l^2+40*l*r+15*r^2, 6*l^2+30*l*r+20*r^2, l^2+12*l*r+15*r^2, 2*l*r+6*r^2, r^2]

def row3 (l r : ℤ) : Fin 9 → ℤ :=
  ![l^3, 5*l^3+3*l^2*r, 10*l^3+15*l^2*r+3*l*r^2, 10*l^3+30*l^2*r+15*l*r^2+r^3, 5*l^3+30*l^2*r+30*l*r^2+5*r^3, l^3+15*l^2*r+30*l*r^2+10*r^3, 3*l^2*r+15*l*r^2+10*r^3, 3*l*r^2+5*r^3, r^3]

def row4 (l r : ℤ) : Fin 9 → ℤ :=
  ![l^4, 4*l^4+4*l^3*r, 6*l^4+16*l^3*r+6*l^2*r^2, 4*l^4+24*l^3*r+24*l^2*r^2+4*l*r^3, l^4+16*l^3*r+36*l^2*r^2+16*l*r^3+r^4, 4*l^3*r+24*l^2*r^2+24*l*r^3+4*r^4, 6*l^2*r^2+16*l*r^3+6*r^4, 4*l*r^3+4*r^4, r^4]

def row5 (l r : ℤ) : Fin 9 → ℤ :=
  ![l^5, 3*l^5+5*l^4*r, 3*l^5+15*l^4*r+10*l^3*r^2, l^5+15*l^4*r+30*l^3*r^2+10*l^2*r^3, 5*l^4*r+30*l^3*r^2+30*l^2*r^3+5*l*r^4, 10*l^3*r^2+30*l^2*r^3+15*l*r^4+r^5, 10*l^2*r^3+15*l*r^4+3*r^5, 5*l*r^4+3*r^5, r^5]

def row6 (l r : ℤ) : Fin 9 → ℤ :=
  ![l^6, 2*l^6+6*l^5*r, l^6+12*l^5*r+15*l^4*r^2, 6*l^5*r+30*l^4*r^2+20*l^3*r^3, 15*l^4*r^2+40*l^3*r^3+15*l^2*r^4, 20*l^3*r^3+30*l^2*r^4+6*l*r^5, 15*l^2*r^4+12*l*r^5+r^6, 6*l*r^5+2*r^6, r^6]

def row7 (l r : ℤ) : Fin 9 → ℤ :=
  ![l^7, l^7+7*l^6*r, 7*l^6*r+21*l^5*r^2, 21*l^5*r^2+35*l^4*r^3, 35*l^4*r^3+35*l^3*r^4, 35*l^3*r^4+21*l^2*r^5, 21*l^2*r^5+7*l*r^6, 7*l*r^6+r^7, r^7]

def row8 (l r : ℤ) : Fin 9 → ℤ :=
  ![l^8, 8*l^7*r, 28*l^6*r^2, 56*l^5*r^3, 70*l^4*r^4, 56*l^3*r^5, 28*l^2*r^6, 8*l*r^7, r^8]

def weights (l r : ℤ) : Fin 9 → Fin 9 → ℤ :=
  ![row0 l r, row1 l r, row2 l r, row3 l r, row4 l r, row5 l r, row6 l r, row7 l r, row8 l r]

set_option maxHeartbeats 380000 in
theorem expand0 (l r : ℤ) (x y : ℝ) :
    (∑ j, basis j x y * (row0 l r j:ℝ)) =
    ((l:ℝ)*x+(r:ℝ)*y)^0 * (x+y)^8 := by
  norm_num [Fin.sum_univ_succ, basis, row0]
  ring

set_option maxHeartbeats 380000 in
theorem expand1 (l r : ℤ) (x y : ℝ) :
    (∑ j, basis j x y * (row1 l r j:ℝ)) =
    ((l:ℝ)*x+(r:ℝ)*y)^1 * (x+y)^7 := by
  norm_num [Fin.sum_univ_succ, basis, row1]
  ring

set_option maxHeartbeats 380000 in
theorem expand2 (l r : ℤ) (x y : ℝ) :
    (∑ j, basis j x y * (row2 l r j:ℝ)) =
    ((l:ℝ)*x+(r:ℝ)*y)^2 * (x+y)^6 := by
  norm_num [Fin.sum_univ_succ, basis, row2]
  ring

set_option maxHeartbeats 380000 in
theorem expand3 (l r : ℤ) (x y : ℝ) :
    (∑ j, basis j x y * (row3 l r j:ℝ)) =
    ((l:ℝ)*x+(r:ℝ)*y)^3 * (x+y)^5 := by
  norm_num [Fin.sum_univ_succ, basis, row3]
  ring

set_option maxHeartbeats 380000 in
theorem expand4 (l r : ℤ) (x y : ℝ) :
    (∑ j, basis j x y * (row4 l r j:ℝ)) =
    ((l:ℝ)*x+(r:ℝ)*y)^4 * (x+y)^4 := by
  norm_num [Fin.sum_univ_succ, basis, row4]
  ring

set_option maxHeartbeats 380000 in
theorem expand5 (l r : ℤ) (x y : ℝ) :
    (∑ j, basis j x y * (row5 l r j:ℝ)) =
    ((l:ℝ)*x+(r:ℝ)*y)^5 * (x+y)^3 := by
  norm_num [Fin.sum_univ_succ, basis, row5]
  ring

set_option maxHeartbeats 380000 in
theorem expand6 (l r : ℤ) (x y : ℝ) :
    (∑ j, basis j x y * (row6 l r j:ℝ)) =
    ((l:ℝ)*x+(r:ℝ)*y)^6 * (x+y)^2 := by
  norm_num [Fin.sum_univ_succ, basis, row6]
  ring

set_option maxHeartbeats 380000 in
theorem expand7 (l r : ℤ) (x y : ℝ) :
    (∑ j, basis j x y * (row7 l r j:ℝ)) =
    ((l:ℝ)*x+(r:ℝ)*y)^7 * (x+y)^1 := by
  norm_num [Fin.sum_univ_succ, basis, row7]
  ring

set_option maxHeartbeats 380000 in
theorem expand8 (l r : ℤ) (x y : ℝ) :
    (∑ j, basis j x y * (row8 l r j:ℝ)) =
    ((l:ℝ)*x+(r:ℝ)*y)^8 * (x+y)^0 := by
  norm_num [Fin.sum_univ_succ, basis, row8]
  ring

theorem monomial (l r : ℤ) (x y : ℝ) (m : Fin 9) :
    (∑ j, basis j x y * (weights l r m j:ℝ)) =
    ((l:ℝ)*x+(r:ℝ)*y)^m.val * (x+y)^(8-m.val) := by
  fin_cases m
  · exact expand0 l r x y
  · exact expand1 l r x y
  · exact expand2 l r x y
  · exact expand3 l r x y
  · exact expand4 l r x y
  · exact expand5 l r x y
  · exact expand6 l r x y
  · exact expand7 l r x y
  · exact expand8 l r x y

variable {n : ℕ}

def controls (C : Fin 9 → Table n) (l r : ℤ) (j : Fin 9) :=
  total fun m => times (weights l r m j) (C m)

def polynomial (C : Fin 9 → Table n) (x : ℝ) :=
  ∑ m, ((x:ℂ)^m.val) • matrix (C m)

theorem convert_poly (C : Fin 9 → Table n) (l r : ℤ) (x y : ℝ) (h : x+y=1) :
    polynomial C ((l:ℝ)*x+(r:ℝ)*y) =
    ∑ j, (basis j x y:ℂ) • matrix (controls C l r j) := by
  simp only [polynomial,controls,matrix_total,matrix_times,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm ]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hm := monomial l r x y m
  rw [h,one_pow,mul_one] at hm
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
    Complex.ofReal_pow] using congrArg Complex.ofReal hm.symm

def valid (C : Fin 9 → Table n) (l r : ℤ) :=
  every fun j => check (controls C l r j)

/-- Each test covers the two endpoints as well as the open interval.
A zero coefficient, including the terminal zero, causes no exception. -/
theorem cover {C : Fin 9 → Table n} {l r : ℤ} (h : valid C l r = true)
    (hlr : (l:ℝ) < r) {z : ℝ} (hl : l ≤ z) (hr : z ≤ r) :
    (polynomial C z).PosSemidef := by
  let x := ((r:ℝ)-z)/((r:ℝ)-l)
  let y := (z-(l:ℝ))/((r:ℝ)-l)
  have h0 := sub_pos.mpr hlr
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hr) h0.le
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) h0.le
  have h1 : x+y=1 := by unfold x y; field_simp; ring
  have h2 : (l:ℝ)*x+(r:ℝ)*y=z := by unfold x y; field_simp; ring
  rw [← h2,convert_poly C l r x y h1]
  exact sum_psd (finite_checks (X := controls C l r) h) (fun j => by unfold basis; positivity)

/-- Join pieces with closed shared endpoints. -/
theorem join {C : Fin 9 → Table n} {l m r : ℝ}
    (a : ∀ z, l ≤ z → z ≤ m → (polynomial C z).PosSemidef)
    (b : ∀ z, m ≤ z → z ≤ r → (polynomial C z).PosSemidef)
    (z : ℝ) (hl : l ≤ z) (hr : z ≤ r) : (polynomial C z).PosSemidef := by
  rcases le_total z m with h|h
  · exact a z hl h
  · exact b z h hr

end UnitaryCapacity.Bernstein

