module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Consecutive flags with thick columns

Work with raw determinants. Removing two columns at a single node
takes two rows from the flag. Contracting one column between the two
flags takes one row from each. Both statements include zero minors.
-/

@[expose] public section
noncomputable section
namespace FTQC.JetFlags

open Matrix
open scoped BigOperators Classical
variable {K : Type} [Field K] [CharP K 2]

abbrev Col (K : Type) := ℕ → K

def tail (v : Col K) : Col K := fun i => v (i+1)
def diff (a : K) (v : Col K) : Col K := fun i => v (i+2) - a * v i

variable (l : List (Col K))
def table : Matrix (Fin l.length) (Fin l.length) K := of fun i j => l.get j i.val
def D : K := (table l).det

theorem order {α : Type} {a b : List α} (h : a.Perm b) :
    ∃ e : Fin a.length ≃ Fin b.length, ∀ i, a.get i = b.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons x h ih =>
    obtain ⟨e,k⟩ := ih
    refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr e).trans (finSuccEquiv _).symm),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using k i
  | swap x y l =>
    refine ⟨Equiv.swap 0 (Fin.succ (0 : Fin (l.length+1))),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rw [Equiv.swap_apply_left]; rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rw [Equiv.swap_apply_right]; rfl
      | succ i =>
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero i (Fin.succ_inj.mp h))]
        rfl
  | trans _ _ ih ik =>
    obtain ⟨e,h⟩ := ih
    obtain ⟨f,k⟩ := ik
    exact ⟨e.trans f,fun i => (h i).trans (k _)⟩

theorem perm {a b : List (Col K)} (h : a.Perm b) : D a = D b := by
  obtain ⟨e,he⟩ := order h
  let f : Fin a.length ≃ Fin b.length := finCongr h.length_eq
  have r : table a = Matrix.reindex f.symm e.symm (table b) := by
    ext i j
    exact congrFun (he j) i.val
  rw [D,r,Matrix.det_reindex,D]
  rcases Int.isUnit_eq_one_or (Equiv.Perm.sign (e.symm.trans f)).isUnit with h|h <;>
    simp [h,CharTwo.neg_eq]

omit [CharP K 2] [Field K] in
theorem first (u v : Col K) :
    table (u::l) = (table (v::l)).updateCol 0 (fun i => u i.val) := by
  ext i j
  cases j using Fin.cases with
  | zero => rw [updateCol_self]; rfl
  | succ j => rw [updateCol_ne (Fin.succ_ne_zero j)]; rfl

omit [CharP K 2] in
theorem add (u v : Col K) : D ((u+v)::l) = D (u::l) + D (v::l) := by
  unfold D
  rw [first l (u+v) 0,first l u 0,first l v 0]
  exact det_updateCol_add _ _ _ _

omit [CharP K 2] in
theorem scale (x : K) (v : Col K) : D ((x • v)::l) = x * D (v::l) := by
  unfold D
  rw [first l (x • v) 0,first l v 0]
  exact det_updateCol_smul _ _ _ _

omit [CharP K 2] in
theorem repeated {v : Col K} (h : v ∈ l) : D (v::l) = 0 := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
  exact Matrix.det_zero_of_column_eq (i:=0) (j:=i.succ) (Fin.succ_ne_zero i).symm (fun _ => rfl)

omit [CharP K 2] in
theorem shift (m : ℕ) (A : Matrix (Fin l.length) (Fin l.length) K)
    (h : ∀ i j, A i j = l.get j (i.val+m)) :
    A.det = D (l.map fun v i => v (i+m)) := by
  let f := finCongr (List.length_map (f:=fun (v : Col K) i => v (i+m)) (as:=l))
  have t : table (l.map fun v i => v (i+m)) = A.submatrix f f := by
    ext i j
    rw [submatrix_apply,h]
    simp [table,f]
  rw [D,t,det_submatrix_equiv_self]

def functional : Col K →ₗ[K] K where
  toFun v := D (v::l)
  map_add' := add l
  map_smul' := scale l

def unit (i : ℕ) : Col K := fun j => if i = j then 1 else 0

omit [CharP K 2] in
theorem expansion (v : Col K) :
    ∑ i : Fin (l.length+2), D (unit i.val::l) * v i.val = D (v::l) := by
  let w := ∑ i : Fin (l.length+2), (v i.val) • (unit i.val : Col K)
  have a : functional l w = ∑ i : Fin (l.length+2), D (unit i.val::l) * v i.val := by
    unfold w
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  rw [← a]
  change (table (w::l)).det = (table (v::l)).det
  rw [first l w 0,first l v 0]
  have e (j : Fin (l.length+1)) : w j.val = v j.val := by
    unfold w
    rw [Finset.sum_apply,Finset.sum_eq_single j.castSucc]
    · simp [unit]
    · intro i _ h
      simp [unit,show i.val ≠ j.val from fun g => h (Fin.ext g)]
    simp
  erw [funext e]
  rfl

omit [CharP K 2] in
theorem head_unit : D (unit 0::l) = D (l.map tail) := by
  rw [D,det_succ_column_zero,Fin.sum_univ_succ]
  have h (i : Fin l.length) : table (unit 0::l) i.succ 0 = 0 := by
    change unit 0 i.succ.val = (0:K)
    simp [unit]
  simp only [h,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,
    one_mul,Fin.succAbove_zero]
  rw [show table (unit 0::l) 0 0 = 1 by rfl, one_mul]
  exact shift l 1 _ (fun _ _ => rfl)

theorem consecutive (u v : Col K) :
    D (u::l) * D ((v::l).map tail) + D (v::l) * D ((u::l).map tail) =
      D (l.map tail) * D (u::v::l) := by
  let r := u::v::l
  let c (i : Fin (l.length+2)) := D (unit i.val::l)
  let A : Matrix (Fin (l.length+2)) (Fin (l.length+2)) K := table r
  let row := ∑ i : Fin (l.length+2), (c i) • A i
  let B := A.updateRow 0 row
  have ext (j : Fin (l.length+2)) : B 0 j = D (r.get j :: l) := by
    change A.updateRow 0 row 0 j = _
    rw [updateRow_self]
    unfold row
    rw [Finset.sum_apply]
    exact expansion l _
  have keep (i : Fin (l.length+1)) (j : Fin (l.length+2)) :
      B i.succ j = r.get j (i.val + 1) := by
    change A.updateRow 0 row i.succ _ = _
    rw [updateRow_ne (Fin.succ_ne_zero i)]
    rfl
  have h (j : Fin l.length) : B 0 j.succ.succ = 0 := by
    rw [ext]; exact repeated l (List.get_mem _ _)
  have a : (B.submatrix Fin.succ Fin.succ).det = D ((v::l).map tail) :=
    shift (v::l) 1 _ (fun i j => keep i j.succ)
  have b : (B.submatrix Fin.succ (Fin.succ (0 : Fin (l.length+1))).succAbove).det =
      D ((u::l).map tail) := by
    apply shift (u::l) 1
    intro i j
    rw [submatrix_apply,keep]
    cases j using Fin.cases with
    | zero => rw [Fin.succ_succAbove_zero]; rfl
    | succ j => rw [Fin.succ_succAbove_succ,Fin.zero_succAbove]; rfl
  have bd : B.det = c 0 * A.det := det_updateRow_sum _ _ _
  change _ = _ * A.det
  rw [← head_unit l,show D (unit 0::l) = c 0 by rfl,← bd,det_succ_row_zero,Fin.sum_univ_succ,
    Fin.sum_univ_succ]
  simp only [h,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,CharTwo.neg_eq,
    one_pow,one_mul,Fin.succAbove_zero]
  rw [a,b,ext,ext]
  rfl

section
variable {n : ℕ}

def sweep (n : ℕ) (a : K) : Matrix (Fin n) (Fin n) K :=
  1 - of (fun i j => if i.val = j.val + 2 then a else 0)

omit [CharP K 2] in
theorem sweep_det (n : ℕ) (a : K) : (sweep n a).det = 1 := by
  have h : (sweep n a).IsLowerTriangular := by
    intro i j h
    have f : i < j := h
    simp [sweep,one_apply,f.ne,show i.val ≠ j.val+2 by omega]
  rw [det_of_isLowerTriangular _ h]
  simp [sweep]

omit [CharP K 2] in
theorem sweep_top (a : K) (A : Matrix (Fin n) (Fin n) K)
    (i : Fin n) (hi : i.val < 2) (j : Fin n) :
    (sweep n a * A) i j = A i j := by
  rw [sweep,sub_mul,one_mul,Matrix.sub_apply,Matrix.mul_apply]
  have h (k : Fin n) : i.val ≠ k.val+2 := by omega
  simp [h]

omit [CharP K 2] in
theorem sweep_rest (a : K) (A : Matrix (Fin (n+2)) (Fin (n+2)) K)
    (i : Fin n) (j : Fin (n+2)) :
    (sweep (n+2) a * A) i.succ.succ j = A i.succ.succ j - a * A i.castSucc.castSucc j := by
  rw [sweep,sub_mul,one_mul,Matrix.sub_apply,Matrix.mul_apply,Finset.sum_eq_single i.castSucc.castSucc]
  · simp
  · intro k _ h
    simp [show i.val ≠ k.val from fun a => h (Fin.ext a.symm)]
  simp

omit [CharP K 2] in
theorem one_col (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (z : ∀ i : Fin n, A i.succ 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_column_zero,Fin.sum_univ_succ]
  simp only [z,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,
    pow_zero,one_mul,Fin.succAbove_zero]

theorem two_cols (A : Matrix (Fin (n+2)) (Fin (n+2)) K)
    (z : ∀ i : Fin n, A i.succ.succ 0 = 0)
    (w : ∀ i : Fin n, A i.succ.succ 1 = 0) :
    A.det = (A 0 0 * A 1 1 + A 1 0 * A 0 1) *
      (A.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ)).det := by
  let f := (Fin.succ (0 : Fin (n+1))).succAbove
  have h : (A.submatrix f Fin.succ).submatrix Fin.succ Fin.succ =
      A.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ) := by
    ext i j
    simp [f]
  have b (i : Fin n) : (A.submatrix f Fin.succ) i.succ 0 = 0 := by
    rw [submatrix_apply]
    unfold f
    rw [Fin.succ_succAbove_succ,Fin.zero_succAbove]
    exact w i
  have c : (A.submatrix f Fin.succ) 0 0 = A 0 1 := by
    simp only [submatrix_apply,f,Fin.succ_succAbove_zero]
    rfl
  rw [det_succ_column_zero,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [z,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,CharTwo.neg_eq,
    one_pow,one_mul,Fin.succAbove_zero]
  rw [one_col _ w,one_col (A.submatrix f Fin.succ) b,h,c,add_mul,mul_assoc,mul_assoc]
  rfl
end

theorem peel (a : K) (u v : Col K) (hu : diff a u = 0) (hv : diff a v = 0) :
    D (u::v::l) = (u 0 * v 1 + u 1 * v 0) * D (l.map (diff a)) := by
  let A := table (u::v::l)
  let B := sweep (l.length+2) a * A
  have top (j : Fin (l.length+2)) : B 0 j = A 0 j := sweep_top a A _ (by simp) j
  have sec (j : Fin (l.length+2)) : B 1 j = A 1 j := sweep_top a A _ (by simp) j
  have h (i : Fin l.length) (j : Fin (l.length+2)) :
      B i.succ.succ j = diff a ((u::v::l).get j) i.val := sweep_rest a A i j
  have z (i : Fin l.length) : B i.succ.succ 0 = 0 := (h _ _).trans (congrFun hu _)
  have w (i : Fin l.length) : B i.succ.succ 1 = 0 := (h _ _).trans (congrFun hv _)
  let e := finCongr (List.length_map (f:=diff a) (as:=l))
  let C := B.submatrix (fun i : Fin l.length => i.succ.succ) (fun i : Fin l.length => i.succ.succ)
  have c : table (l.map (diff a)) = C.submatrix e e := by
    ext i j
    change table _ i j = B (e i).succ.succ (e j).succ.succ
    rw [h]
    change table _ i j = diff a (l.get (e j)) (e i).val
    simp [table,e]
  have d : B.det = D (u::v::l) := by unfold B; rw [det_mul,sweep_det,one_mul]; rfl
  rw [← d,two_cols B z w,top,top,sec,sec,D,c,det_submatrix_equiv_self]
  rfl

theorem cycle (v : Col K) (q : List (Col K)) : D (l ++ v::q) = D (v::(l ++ q)) :=
  perm (List.perm_middle ..)

def Wedge (u v : Col K) := u 0 * v 1 + u 1 * v 0

def Strand (a : K) (p : ℕ → Col K) :=
  diff a (p 0) = 0 ∧ ∀ i, diff a (p (i+1)) = p i

def block (p : ℕ → Col K) : ℕ → List (Col K)
  | 0 => []
  | n+1 => p n :: block p n

def Eigen (a w : K) := ∀ r, D (l.map (diff a) ++ r) = w * D (l ++ r)

variable {l} {a b w : K} {p : ℕ → Col K}

theorem Eigen.join {l r : List (Col K)} {x y : K} (h : Eigen l a x) (g : Eigen r a y) :
    Eigen (l ++ r) a (x*y) := by
  intro z
  rw [List.map_append,List.append_assoc,h]
  rw [← List.append_assoc,mul_assoc]
  have t (L : List (Col K)) : D (l ++ L ++ z) = D (L ++ l ++ z) :=
    perm ((List.perm_append_comm).append_right z)
  rw [t,t r,List.append_assoc,List.append_assoc,g]

omit [CharP K 2] in
theorem basic {u : Col K} (h : diff b u = 0) (a : K) : diff a u = (b-a) • u := by
  funext i
  have c : u (i+2) - b*u i = 0 := congrFun h i
  change u (i+2) - a*u i = (b-a)*u i
  rw [sub_eq_zero.mp c,sub_mul]

omit [CharP K 2] in
theorem Eigen.value (h : Eigen l a w) : D (l.map (diff a)) = w * D l := by
  simpa using h []

theorem Eigen.cons {v : Col K} (h : Eigen l a w)
    (k : ∀ r, D (diff a v::(l ++ r)) = b * D (v::(l ++ r))) : Eigen (v::l) a (w*b) := by
  intro r
  rw [List.map_cons,List.cons_append,List.cons_append,← cycle,h,cycle,k,mul_assoc]

theorem Eigen.simple {v : Col K} (h : Eigen l a w) (k : diff b v = 0) :
    Eigen (v::l) a (w*(b-a)) := by
  apply h.cons
  intro r
  rw [basic k,scale]

theorem Strand.eigen (h : Strand b p) (a : K) (n : ℕ) :
    Eigen (block p n) a ((b-a)^n) := by
  induction n with
  | zero => intro r; simp [block]
  | succ n ih =>
    rw [block,pow_succ]
    cases n with
    | zero => exact ih.simple h.1
    | succ n =>
      have t : diff a (p (n+1)) = p n + (b-a) • p (n+1) := by
        funext i
        have u : p (n+1) (i+2) - b*p (n+1) i = p n i := congrFun (h.2 n) i
        simp only [diff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← u]
        ring
      apply ih.cons
      intro r
      rw [t,add,scale,repeated _ (show p n ∈ block p (n+1) ++ r by simp [block]),zero_add]

theorem Eigen.back (h : Eigen l a w) (r : List (Col K)) :
    D (r ++ l.map (diff a)) = w * D (r ++ l) := by
  rw [perm (List.perm_append_comm (l₁:=r)),h,perm (List.perm_append_comm (l₁:=l))]

def rest (p : ℕ → Col K) : ℕ → List (Col K)
  | 0 => []
  | n+1 => p (n+1)::rest p n

omit [CharP K 2] [Field K] in
theorem split (p : ℕ → Col K) (n : ℕ) : block p (n+1) = rest p n ++ [p 0] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [block,ih,rest,List.cons_append]

omit [CharP K 2] in
theorem Strand.lower (h : Strand a p) (n : ℕ) :
    (rest p n).map (diff a) = block p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rest,List.map_cons,h.2,ih,block]

theorem Strand.remove (h : Strand a p) (v : Col K) (hv : diff a v = 0) (n : ℕ)
    (e : Eigen l a w) :
    D (v::(block p (n+1) ++ l)) = Wedge (p 0) v * w * D (block p n ++ l) := by
  rw [split,List.append_assoc,List.singleton_append]
  have k : (v::(rest p n ++ p 0::l)).Perm (p 0::v::(rest p n ++ l)) :=
    (List.perm_middle.cons _).trans (List.Perm.swap ..)
  rw [perm k,peel _ a _ _ h.1 hv,List.map_append,h.lower,e.back,mul_assoc]
  rfl

/-- The residue step is valid for arbitrary old data, including either
of the vanishing walking minors. -/
theorem contract {u v : Col K} (hu : diff a u = 0) (hv : diff a v = 0)
    (e : Eigen l a w) :
    D (u::l) * D ((v::l).map tail) + D (v::l) * D ((u::l).map tail) =
      Wedge u v * w * (D l * D (l.map tail)) := by
  rw [consecutive,peel _ a u v hu hv,e.value]
  unfold Wedge
  ring

omit [CharP K 2] in
theorem Strand.tail (h : Strand a p) : Strand a (fun i => JetFlags.tail (p i)) :=
  ⟨congrArg JetFlags.tail h.1,fun i => congrArg JetFlags.tail (h.2 i)⟩

omit [CharP K 2] in
theorem diff_tail {u : Col K} (h : diff a u = 0) :
    diff a (tail u) = 0 := congrArg tail h

omit [CharP K 2] in
theorem wedge_tail {u v : Col K} (h : diff a u = 0) (k : diff a v = 0) :
    Wedge (tail u) (tail v) = a * Wedge u v := by
  have g (x : Col K) (hx : diff a x = 0) : x 2 = a * x 0 := sub_eq_zero.mp (congrFun hx 0)
  simp only [Wedge,tail,zero_add,one_add_one_eq_two,g u h,g v k]
  ring

section
variable {J : Type}

def stack (q : List J) (p : J → List (Col K)) (l : List (Col K)) := q.flatMap p ++ l

omit [CharP K 2] [Field K] in
theorem stack_cons (j : J) (q : List J) (p : J → List (Col K)) (l : List (Col K)) :
    stack (j::q) p l = p j ++ stack q p l := by simp [stack]

theorem rotate (j : J) (q : List J) (p : J → List (Col K)) (l : List (Col K)) :
    D (stack (j::q) p l) = D (stack q p (p j ++ l)) := by
  simp only [stack,List.flatMap_cons,← List.append_assoc]
  exact perm (List.perm_append_comm.append_right _)

def weight (q : List J) (f : J → K) := (q.map f).prod

omit [CharP K 2] in
theorem weight_ne {q : List J} {f : J → K} (h : ∀ i ∈ q, f i ≠ 0) : weight q f ≠ 0 := by
  induction q with
  | nil => exact one_ne_zero
  | cons j q ih =>
    exact mul_ne_zero (h _ (List.mem_cons_self ..)) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem accumulated {q : List J} (p : J → List (Col K)) (v : J → K)
    (ep : ∀ i ∈ q, Eigen (p i) a (v i)) (b : Eigen l a w) :
    Eigen (stack q p l) a (weight q v * w) := by
  induction q with
  | nil => simpa [weight,stack] using b
  | cons j q ih =>
    rw [stack_cons,weight,List.map_cons,List.prod_cons,mul_assoc]
    exact (ep _ (List.mem_cons_self ..)).join (ih fun i hi => ep _ (List.mem_cons_of_mem _ hi))

def Cost (q : List J) (x : J → K) (n : ℕ) (e u : J → K) : K :=
  match q with
  | [] => 1
  | j::q => u j * (weight q (fun i => (x i - x j)^(n+2)) * e j) *
      Cost q x n (fun i => (x j - x i)^n * e i) u

omit [CharP K 2] in
theorem cost_ne {q : List J} {x : J → K} {n : ℕ} {e u : J → K}
    (nd : q.Nodup) (inj : Function.Injective x)
    (he : ∀ i ∈ q, e i ≠ 0) (hu : ∀ i ∈ q, u i ≠ 0) :
    Cost q x n e u ≠ 0 := by
  induction q generalizing e with
  | nil => exact one_ne_zero
  | cons j q ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
    have m (i : J) (hi : i ∈ q) : x j ≠ x i := fun b => h (inj b ▸ hi)
    rw [Cost]
    refine mul_ne_zero (mul_ne_zero (hu j (by simp))
      (mul_ne_zero (weight_ne fun i hi => pow_ne_zero _ (sub_ne_zero.mpr (m i hi).symm))
        (he j (by simp)))) (ih nd ?_ (fun i hi => hu i (List.mem_cons_of_mem _ hi)))
    exact fun i hi => mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (m i hi)))
      (he i (List.mem_cons_of_mem _ hi))

/-- A node with thickness d contributes the first d Taylor coefficients,
highest first. Changing the last coefficient at every node leaves
thickness d-2 at every node, with a fixed explicit multiplier. -/
theorem lowered (q : List J) (x : J → K) (p : J → ℕ → Col K) (v : J → Col K)
    (n : ℕ) {e u : J → K}
    (hp : ∀ i, Strand (x i) (p i)) (hv : ∀ i, diff (x i) (v i) = 0)
    (wedge : ∀ i, Wedge (p i 0) (v i) = u i)
    (he : ∀ i, Eigen l (x i) (e i)) :
    D (stack q (fun i => v i :: block (p i) (n+1)) l) =
      Cost q x n e u * D (stack q (fun i => block (p i) n) l) := by
  induction q generalizing l e with
  | nil => simp [Cost,stack]
  | cons j q ih =>
    have left : Eigen (stack q (fun i => v i :: block (p i) (n+1)) l)
        (x j) (weight q (fun i => (x i-x j)^(n+2)) * e j) := by
      apply accumulated _ _ _ (he j)
      intro i _
      rw [pow_succ]
      exact ((hp i).eigen (x j) (n+1)).simple (hv i)
    rw [stack_cons,List.cons_append,(hp j).remove _ (hv j) n left,wedge,Cost,mul_assoc]
    have h (r : J → List (Col K)) :
        D (block (p j) n ++ stack q r l) = D (stack q r (block (p j) n ++ l)) := by
      simp only [stack,← List.append_assoc]
      exact perm (List.perm_append_comm.append_right _)
    rw [h,ih (l:=block (p j) n ++ l) (e:=fun i => (x j-x i)^n*e i)
      (fun i => ((hp j).eigen _ _).join (he i)),rotate j q]
    simp only [mul_assoc]

def paired (l : List (Col K)) := D l * D (l.map tail)

def bind (p : J → Bool → Col K) : List J → List (Col K) → List (Col K) → K
  | [],l,r => D l * D (r.map tail)
  | i::q,l,r => bind p q (p i false::l) (p i true::r) + bind p q (p i true::l) (p i false::r)

theorem bind_perm (p : J → Bool → Col K) (q : List J) {l r m s : List (Col K)}
    (a : l.Perm m) (b : r.Perm s) : bind p q l r = bind p q m s := by
  induction q generalizing l r m s with
  | nil => rw [bind,bind,perm a,perm (b.map _)]
  | cons i q ih =>
    rw [bind,bind,ih (a.cons _) (b.cons _),ih (a.cons _) (b.cons _)]

theorem bind_left (p : J → Bool → Col K) (q : List J) (l r : List (Col K)) (u v : Col K) :
    bind p q ((u+v)::l) r = bind p q (u::l) r + bind p q (v::l) r := by
  induction q generalizing l r with
  | nil => simp only [bind,add,add_mul]
  | cons i q ih =>
    have h (z : Col K) (m : List (Col K)) :
        bind p q (z::(u+v)::l) m = bind p q (z::u::l) m + bind p q (z::v::l) m := by
      rw [bind_perm p q (List.Perm.swap _ _ _) (List.Perm.refl m),ih,
        bind_perm p q (List.Perm.swap z u _) (List.Perm.refl m),
        bind_perm p q (List.Perm.swap z v _) (List.Perm.refl m)]
    rw [bind,bind,bind,h,h,add_add_add_comm]

theorem bind_right (p : J → Bool → Col K) (q : List J) (l r : List (Col K)) (u v : Col K) :
    bind p q l ((u+v)::r) = bind p q l (u::r) + bind p q l (v::r) := by
  induction q generalizing l r with
  | nil =>
    have h : tail (u+v) = tail u + tail v := rfl
    simp only [bind,List.map_cons,h,add,mul_add]
  | cons i q ih =>
    have h (z : Col K) (m : List (Col K)) :
        bind p q m (z::(u+v)::r) = bind p q m (z::u::r) + bind p q m (z::v::r) := by
      rw [bind_perm p q (List.Perm.refl m) (List.Perm.swap _ _ _),ih,
        bind_perm p q (List.Perm.refl m) (List.Perm.swap z u _),
        bind_perm p q (List.Perm.refl m) (List.Perm.swap z v _)]
    rw [bind,bind,bind,h,h,add_add_add_comm]

def Gain (x e u : J → K) : List J → K
  | [] => 1
  | i::q => Gain x (fun j => e j * (x i - x j)) u q * (u i * e i)

omit [CharP K 2] in
theorem gain_ne {q : List J} {x e u : J → K} (nd : q.Nodup)
    (inj : Function.Injective x) (he : ∀ i ∈ q, e i ≠ 0) (hu : ∀ i ∈ q, u i ≠ 0) :
    Gain x e u q ≠ 0 := by
  induction q generalizing e with
  | nil => exact one_ne_zero
  | cons j q ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
    rw [Gain]
    refine mul_ne_zero (ih nd ?_ (fun i hi => hu _ (List.mem_cons_of_mem _ hi)))
      (mul_ne_zero (hu _ (by simp)) (he _ (by simp)))
    exact fun i hi => mul_ne_zero (he _ (List.mem_cons_of_mem _ hi))
      (sub_ne_zero.mpr (fun eq => h (inj eq ▸ hi)))

/-- Polarization leaves the same old list under both flags in the
induction, even though each summand has complementary columns. -/
theorem contraction (q : List J) (x e u : J → K) (p : J → Bool → Col K)
    (he : ∀ i, Eigen l (x i) (e i))
    (hp : ∀ i b, diff (x i) (p i b) = 0)
    (h : ∀ i, Wedge (p i false) (p i true) = u i) :
    bind p q l l = Gain x e u q * paired l := by
  induction q generalizing l e with
  | nil => rw [bind,Gain,one_mul]; rfl
  | cons j q ih =>
    let a := p j false
    let b := p j true
    let c := Gain x (fun i => e i * (x j - x i)) u q
    have step (v : Col K) (hv : diff (x j) v = 0) :
        bind p q (v::l) (v::l) = c * paired (v::l) :=
      ih _ (fun i => (he i).simple hv)
    have both : diff (x j) (a+b) = 0 := by
      have g : diff (x j) (a+b) = diff (x j) a + diff (x j) b := by
        funext k
        simp only [diff,Pi.add_apply]
        ring
      rw [g,hp j false,hp j true,add_zero]
    have e' := step _ both
    have t : tail (a+b) = tail a + tail b := rfl
    rw [bind_left,bind_right,bind_right,step a (hp j false),step b (hp j true),
      paired,paired,paired,List.map_cons,List.map_cons,List.map_cons,t,add,add] at e'
    rw [bind,Gain,← h]
    have r := contract (hp j false) (hp j true) (he j)
    change bind p q (a::l) (b::l) + bind p q (b::l) (a::l) =
      c * (Wedge a b * e j) * (D l * D (l.map tail))
    rw [mul_assoc c,← r]
    change _ = c * (D (a::l) * D (tail b::l.map tail) + D (b::l) * D (tail a::l.map tail))
    linear_combination e'

variable {Z : Type}

def partner (q : List J) (p : J → Bool → Col K) (b : J → Bool)
    (l r : List (Col K)) : K :=
  D (stack q (fun i => [p i (b i)]) l) * D ((stack q (fun i => [p i (!b i)]) r).map tail)

theorem partner_cons (j : J) {q : List J} (n : j ∉ q) (p : J → Bool → Col K) (b : J → Bool)
    (l r : List (Col K)) (c : Bool) :
    partner (j::q) p (Function.update b j c) l r = partner q p b (p j c::l) (p j (!c)::r) := by
  have aux (f : J → Bool → Col K) (m : List (Col K)) :
      (stack (j::q) (fun i => [f i (Function.update b j c i)]) m).Perm
        (stack q (fun i => [f i (b i)]) (f j c::m)) := by
    have h : q.flatMap (fun i => [f i (Function.update b j c i)]) =
        q.flatMap (fun i => [f i (b i)]) := by
      apply List.flatMap_congr
      intro i hi
      rw [Function.update_of_ne (by rintro rfl; exact n hi)]
    simp only [stack,List.flatMap_cons,h,Function.update_self,
      List.cons_append]
    exact List.perm_middle.symm
  rw [partner,partner,perm (aux p l),perm ((aux (fun i v => p i (!v)) r).map tail)]

theorem bind_mem (W : Submodule K (Z → K)) (g : Z → K)
    (p : Z → J → Bool → Col K) (q : List J) (nd : q.Nodup)
    (l r : Z → List (Col K))
    (h : ∀ b, (fun z => g z * partner q (p z) b (l z) (r z)) ∈ W) :
    (fun z => g z * bind (p z) q (l z) (r z)) ∈ W := by
  induction q generalizing l r with
  | nil => exact h (fun _ => false)
  | cons i q ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    have m (c : Bool) :
        (fun z => g z * bind (p z) q (p z i c::l z) (p z i (!c)::r z)) ∈ W := by
      apply ih nd
      intro b
      simp only [← partner_cons i n _ b]
      exact h _
    simp only [bind,mul_add]
    exact W.add_mem (m false) (m true)

omit [CharP K 2] in
theorem unscale (W : Submodule K (Z → K)) (g : Z → K)
    {k : K} (a : k ≠ 0) (h : (fun z => k * g z) ∈ W) : g ∈ W := by
  have t := W.smul_mem k⁻¹ h
  simpa [Pi.smul_def,smul_eq_mul,inv_mul_cancel_left₀ a] using t

theorem contract_mem (W : Submodule K (Z → K)) (g : Z → K)
    (p : Z → J → Bool → Col K) (q : List J) (nd : q.Nodup)
    (x e u : J → K) (l : Z → List (Col K))
    (inj : Function.Injective x) (ne : ∀ i, e i ≠ 0) (nz : ∀ i, u i ≠ 0)
    (he : ∀ z i, Eigen (l z) (x i) (e i))
    (hp : ∀ z i b, diff (x i) (p z i b) = 0)
    (hu : ∀ z i, Wedge (p z i false) (p z i true) = u i)
    (h : ∀ b, (fun z => g z * partner q (p z) b (l z) (l z)) ∈ W) :
    (fun z => g z * paired (l z)) ∈ W := by
  apply unscale W _ (gain_ne nd inj (fun i _ => ne i) (fun i _ => nz i))
  have m := bind_mem W g p q nd l l h
  simp only [fun z => contraction q x e u (p z) (he z) (hp z) (hu z),
    mul_left_comm (g _) (Gain _ _ _ _)] at m
  exact m

end

namespace Digits
open Finset

variable {k M : Type} [Field k] [Fintype k] [CharP k 2] {j : ℕ}
  [AddCommGroup M] [Module K M]

theorem high : ∑ x : k, x^(Fintype.card k - 1) = 1 := by
  have e (x : k) : x^(Fintype.card k - 1) = 1 - (if x = 0 then 1 else 0) := by
    by_cases h : x = 0
    · rw [h,zero_pow (by have : 1 < Fintype.card k := Fintype.one_lt_card; omega)]
      simp
    rw [FiniteField.pow_card_sub_one_eq_one x h,ite_eq_right h,sub_zero]
  simp [e,sum_sub_distrib,CharTwo.neg_eq]

theorem bits (j : ℕ) : ∑ i : Fin j, 2^i.val = 2^j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,pow_succ]
    have : 0 < 2^j := by positivity
    omega

abbrev Tensor (J K M : Type) [Field K] [AddCommGroup M] [Module K M] :=
  MultilinearMap K (fun _ : J => M) K

def input (r : k →+* K) (u v : Fin j → M) (x : k) : Fin j → M :=
  fun i => r (x^(2^i.val)) • v i + u i

omit [CharP K 2] [CharP k 2] [Fintype k] in
theorem expand (r : k →+* K) (F : Tensor (Fin j) K M) (u v : Fin j → M) (x : k) :
    F (input r u v x) = ∑ s : Finset (Fin j), r (x^(∑ i ∈ s, 2^i.val)) * F (s.piecewise v u) := by
  let c (i : Fin j) := r (x^(2^i.val))
  change F ((fun i => c i • v i) + u) = _
  rw [F.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have m : s.piecewise (fun i => c i • v i) u =
      s.piecewise (fun i => c i • s.piecewise v u i) (s.piecewise v u) := by
    funext i
    by_cases h : i ∈ s <;> simp [h]
  rw [m,F.map_piecewise_smul,smul_eq_mul,Finset.prod_congr rfl (g:=fun i => r (x^(2^i.val)))
    (fun i _ => show c i = _ from rfl),← map_prod,Finset.prod_pow_eq_pow_sum]

omit [CharP K 2] in
/-- Summing one tangent coordinate over the residue field takes the
last-column change at every conjugate node exactly once. -/
theorem sum (r : k →+* K) (card : Fintype.card k = 2^j)
    (F : Tensor (Fin j) K M) (u v : Fin j → M) :
    ∑ x : k, F (input r u v x) = F v := by
  simp only [expand]
  rw [Finset.sum_comm,Finset.sum_eq_single (Finset.univ : Finset (Fin j))]
  · rw [← Finset.sum_mul,← map_sum,bits,← card,high,map_one,one_mul,Finset.piecewise_univ]
  · intro s _ h
    have m : ∑ i ∈ s, 2^i.val < Fintype.card k - 1 := by
      rw [card,← bits]
      obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.eq_univ_of_forall h)
      exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ i)
        hi (by positivity) (fun _ _ _ => Nat.zero_le _)
    rw [← Finset.sum_mul,← map_sum,FiniteField.sum_pow_lt_card_sub_one k _ m,map_zero,zero_mul]
  simp

section
variable {J : Type}

def mux (b : J → Bool) (x y : J → M) : J → M := fun i => if b i then x i else y i

omit [AddCommGroup M] in
theorem mux_update [DecidableEq J] (b : J → Bool) (x y : J → M) (i : J) (v : M) :
    mux b (Function.update x i v) y =
      if b i then Function.update (mux b x y) i v else mux b x y := by
  funext a
  by_cases e : a = i
  · subst a; cases h : b i <;> simp [h,mux]
  cases h : b i <;> simp [mux,e]

omit [AddCommGroup M] in
theorem mux_other [DecidableEq J] (b : J → Bool) (x y : J → M) (i : J) (v : M) :
    mux b y (Function.update x i v) =
      if b i then mux b y x else Function.update (mux b y x) i v := by
  funext a
  by_cases e : a = i
  · subst a; cases h : b i <;> simp [h,mux]
  cases h : b i <;> simp [mux,e]

def cross (b : J → Bool) (F G : Tensor J K M) (y : J → M) : Tensor J K M where
  toFun x := F (mux b x y) * G (mux b y x)
  map_update_add' x i v w := by
    cases h : b i <;> simp only [mux_update,mux_other,h,Bool.false_eq_true,
      ite_false,ite_true,F.map_update_add,G.map_update_add,mul_add,add_mul]
  map_update_smul' x i c v := by
    cases h : b i <;> simp only [mux_update,mux_other,h,Bool.false_eq_true,
      ite_false,ite_true,F.map_update_smul,G.map_update_smul,smul_eq_mul,mul_assoc,mul_left_comm c]

end

omit [CharP K 2] in
theorem two (r : k →+* K) (card : Fintype.card k = 2^j)
    (b : Fin j → Bool) (F G : Tensor (Fin j) K M) (u v w z : Fin j → M) :
    ∑ y : k, ∑ x : k,
      F (mux b (input r u v x) (input r w z y)) *
      G (mux b (input r w z y) (input r u v x)) =
    F (mux b v z) * G (mux b z v) := by
  change ∑ y : k, ∑ x : k, cross b F G (input r w z y) (input r u v x) = _
  simp only [sum r card]
  have e (y : Fin j → M) : cross b F G y v = cross b G F v y := mul_comm _ _
  simp only [e,sum r card]
  exact mul_comm _ _

end Digits

namespace Columns

variable {J : Type} (q : List J) (nd : q.Nodup) (all : ∀ i, i ∈ q)
  (p : J → List (Col K)) (l : List (Col K))

include nd all in
theorem focus [DecidableEq J] (x : J → Col K) (j : J) :
    ∃ r : List (Col K), (∀ v ∈ p j, v ∈ r) ∧
      ∀ v, D (stack q (fun i => Function.update x j v i :: p i) l) = D (v::r) := by
  let r := (q.erase j).map x ++ q.flatMap p ++ l
  refine ⟨r,?_,?_⟩
  · intro v hv
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j,all j,hv⟩))
  intro v
  have a : (q.erase j).map (Function.update x j v) = (q.erase j).map x := by
    apply List.map_congr_left
    intro i hi
    exact Function.update_of_ne (by rintro rfl; exact (List.nodup_cons.mp ((List.perm_cons_erase (all i)).nodup_iff.mp nd)).1 hi) _ _
  have b : (q.map (Function.update x j v)).Perm (v::(q.erase j).map x) := by
    have e := (List.perm_cons_erase (all j)).map (Function.update x j v)
    rw [List.map_cons,Function.update_self,a] at e
    exact e
  apply perm
  exact ((List.map_append_flatMap_perm q (Function.update x j v) p).symm.append_right l).trans
    ((b.append_right _).append_right _)

def moving (nd : q.Nodup) (all : ∀ i, i ∈ q) : Digits.Tensor J K (Col K) where
  toFun x := D (stack q (fun i => x i :: p i) l)
  map_update_add' x i v w := by
    obtain ⟨r,_,e⟩ := focus q nd all p l x i
    rw [e,e,e,add]
  map_update_smul' x i c v := by
    obtain ⟨r,_,e⟩ := focus q nd all p l x i
    rw [e,e,scale,smul_eq_mul]

theorem adjusted (x : J → Col K) (v : J → Col K) (h : ∀ j, v j ∈ p j) (c : J → K) :
    D (stack q (fun i => (x i + c i • v i) :: p i) l) =
      D (stack q (fun i => x i :: p i) l) := by
  induction q generalizing l with
  | nil => rfl
  | cons j q ih =>
    rw [stack_cons,List.cons_append,add,scale,
      repeated _ (List.mem_append_left _ (h j)),mul_zero,add_zero]
    have u (f : J → List (Col K)) :
        D (x j::(p j ++ stack q f l)) = D (stack q f (x j::(p j ++ l))) := by
      change D ((x j::p j) ++ (q.flatMap f ++ l)) = D (q.flatMap f ++ ((x j::p j) ++ l))
      rw [← List.append_assoc,← List.append_assoc]
      exact perm (List.perm_append_comm.append_right _)
    rw [u,ih,stack_cons,List.cons_append,u]

end Columns

/-! One node set is used at both ends of the step. The bare columns
may depend on a walking configuration. Their scalar factors for the
two-row operation are fixed. -/

structure Nodes (K : Type) [Field K] (j : ℕ) where
  x : Fin j → K
  inj : Function.Injective x
  nz : ∀ i, x i ≠ 0
  walk : Fin j → K
  det : Fin j → K
  nonzero : ∀ i, walk i ≠ 0
  reg : ∀ i, det i ≠ 0

abbrev Series (K : Type) := ℕ → Col K
abbrev Frame (K : Type) (j : ℕ) := Fin j → Bool → Series K
abbrev Bundle (K : Type) (j : ℕ) := Fin j → Series K

def offset (b : Bool) : Col K →ₗ[K] Col K where
  toFun x := if b then tail x else x
  map_add' x y := by cases b <;> rfl
  map_smul' c x := by cases b <;> rfl

def turn (b : Bool) {j : ℕ} (p : Bundle K j) : Bundle K j :=
  fun i m => offset b (p i m)

def shifted (b : Bool) (l : List (Col K)) : List (Col K) := l.map (offset b)

variable {j : ℕ}

def flag (b : Bool) (n : ℕ) (p : Bundle K j) (l : List (Col K)) :=
  D (stack (List.finRange j) (fun i => block (turn b p i) n) (shifted b l))

def last (b : Bool) (n : ℕ) (p : Bundle K j) (l : List (Col K)) :=
  (Columns.moving (List.finRange j) (fun i => block (turn b p i) n)
    (shifted b l) (List.nodup_finRange _) (fun _ => List.mem_finRange _)).compLinearMap
      (fun _ => offset b)

theorem last_apply (b : Bool) (n : ℕ) (p : Bundle K j) (l : List (Col K))
    (v : Fin j → Col K) :
    last b n p l v = D (stack (List.finRange j)
      (fun i => offset b (v i) :: block (turn b p i) n) (shifted b l)) := rfl

theorem next (b : Bool) (n : ℕ) (p : Bundle K j) (l : List (Col K)) :
    flag b (n+1) p l = last b n p l (fun i => p i n) := rfl

omit [CharP K 2] [Field K] in
theorem block_eq {p q : Series K} (n : ℕ) (h : ∀ i < n, p i = q i) :
    block p n = block q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block,block,h _ (Nat.lt_succ_self _),ih fun i hi => h i (Nat.lt_succ_of_lt hi)]

omit [CharP K 2] in
theorem flag_eq {p q : Bundle K j} (l : List (Col K)) (b : Bool) (n : ℕ)
    (h : ∀ i r, r < n → p i r = q i r) :
    flag b n p l = flag b n q l := by
  have a : (fun i => block (turn b p i) n) = fun i => block (turn b q i) n :=
    funext fun i => block_eq n fun r hr => congrArg _ (h i r hr)
  rw [flag,a,flag]

theorem replace {p q : Bundle K j} (l : List (Col K)) (b : Bool) (n : ℕ)
    (h : ∀ i r, r < n → p i r = q i r) (v : Fin j → Col K) (c : Fin j → K)
    (hc : ∀ i, p i n = v i + c i • q i 0) (hn : 0 < n) :
    flag b (n+1) p l = last b n q l v := by
  have a : (fun i => block (turn b p i) n) = fun i => block (turn b q i) n :=
    funext fun i => block_eq n fun r hr => congrArg _ (h i r hr)
  have eq (i) := congrFun a i
  rw [next,last_apply,last_apply]
  simp only [eq,hc,map_add,map_smul]
  refine Columns.adjusted _ _ _ _ _ ?_ _
  intro i
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [split]
  exact List.mem_append_right _ (List.mem_singleton_self _)

namespace Nodes
variable (N : Nodes K j)

def Base (l : List (Col K)) := ∀ b i, Eigen (shifted b l) (N.x i) (N.walk i)
def Good (p : Bundle K j) := ∀ i, Strand (N.x i) (p i)
structure Valid (p : Frame K j) : Prop where
  good : ∀ i b, Strand (N.x i) (p i b)
  value : ∀ i, Wedge (p i false 0) (p i true 0) = N.det i

def factor (b : Bool) (n : ℕ) (u : Fin j → K) :=
  Cost (List.finRange j) N.x n N.walk (fun i => if b then N.x i * u i else u i)

omit [CharP K 2] in
theorem nonzero_factor (b : Bool) (n : ℕ) {u : Fin j → K} (h : ∀ i, u i ≠ 0) :
    N.factor b n u ≠ 0 :=
  cost_ne (List.nodup_finRange _) N.inj (fun i _ => N.nonzero i)
    (fun i _ => by cases b; exact h i; exact mul_ne_zero (N.nz i) (h i))

theorem lower (b : Bool) (n : ℕ) {p : Bundle K j} {v : Fin j → Col K}
    {u : Fin j → K} (hl : N.Base l) (gp : N.Good p) (hv : ∀ i, diff (N.x i) (v i) = 0)
    (hu : ∀ i, Wedge (p i 0) (v i) = u i) :
    last b (n+1) p l v = N.factor b n u * flag b n p l := by
  rw [last_apply,flag,factor]
  apply lowered _ N.x (turn b p) (fun i => offset b (v i)) n _ _ _ (hl b)
  · intro i
    cases b
    · exact gp i
    exact (gp i).tail
  · intro i
    cases b
    · exact hv i
    exact diff_tail (hv i)
  intro i
  cases b
  · exact hu i
  exact (wedge_tail (gp i).1 (hv i)).trans (congrArg (N.x i * ·) (hu i))

end Nodes

namespace Frame
variable {P Q : Frame K j} {N : Nodes K j} {m : ℕ}

def pick (P : Frame K j) (b : Fin j → Bool) : Bundle K j := fun i => P i (b i)

def slope (P : Frame K j) (c : Fin j → K) : Bundle K j :=
  fun i d => P i false d + c i • P i true d

def twin (P : Frame K j) (b : Fin j → Bool) (t : ℕ) (l : List (Col K)) :=
  flag false t (pick P b) l * flag true t (pick P fun i => !b i) l

def third (P : Frame K j) (b : Fin j → Bool) (c : Fin j → K) (t : ℕ) (l : List (Col K)) :=
  twin P b t l * flag false t (slope P c) l

def plain (P : Frame K j) (b : Bool) : Fin j → Col K := fun i => P i b 0

def Old (P Q : Frame K j) (m : ℕ) := ∀ i b r, r < m → P i b r = Q i b r

omit [CharP K 2] [Field K] in
theorem Old.weaken {n : ℕ} (h : Old P Q m) (le : n ≤ m) : Old P Q n :=
  fun i b r hr => h i b r (hr.trans_le le)

omit [CharP K 2] in
theorem Old.twin_eq (h : Old P Q m) (b) (l : List (Col K)) :
    twin P b m l = twin Q b m l := by
  rw [twin,twin]
  exact congrArg₂ (· * ·) (flag_eq _ _ _ (fun i => h i _)) (flag_eq _ _ _ (fun i => h i _))

omit [CharP K 2] in
theorem Old.slope_eq (h : Old P Q m) (c) (b) (l : List (Col K)) :
    flag b m (slope P c) l = flag b m (slope Q c) l := by
  apply flag_eq
  intro i r hr
  simp only [slope,h _ _ _ hr]

omit [CharP K 2] in
theorem Old.third_eq (h : Old P Q m) (b) (c) (l : List (Col K)) :
    third P b c m l = third Q b c m l := by rw [third,third,h.twin_eq,h.slope_eq]

omit [CharP K 2] in
theorem plus (a : K) (u v : Col K) (c : K) :
    diff a (u + c • v) = diff a u + c • diff a v := by
  funext i
  simp only [diff,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [CharP K 2] in
theorem good_slope (h : N.Valid P) (c) : N.Good (slope P c) := by
  intro i
  constructor
  · rw [slope,plus,(h.good i false).1,(h.good i true).1,smul_zero,add_zero]
  intro r
  rw [slope,plus,(h.good i false).2,(h.good i true).2]
  rfl

theorem slope_wedge (h : N.Valid P) (c : Fin j → K) (i : Fin j) :
    Wedge (slope P c i 0) (c i • plain P true i) = c i * N.det i := by
  rw [← h.value]
  have kill : c i * c i * P i true 0 0 * P i true 0 1 +
      c i * c i * P i true 0 0 * P i true 0 1 = 0 := CharTwo.add_self_eq_zero _
  simp only [Wedge,slope,plain,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination kill

variable {k : Type} [Field k] (r : k →+* K) (P Q : Frame K j)

def digit (x : k) (i : Fin j) := r (x^(2^i.val))

/-- At depth n+2, right multiplication by the normalized matrix with
upper digit x, lower digit y and diagonal digit z. -/
structure Change (n : ℕ) (x y z : k) : Prop where
  before : Old Q P (n+1)
  lo : ∀ i, Q i false (n+1) = digit r y i • P i true 0 + P i false (n+1)
  hi : ∀ i, Q i true (n+1) = digit r x i • P i false 0 + P i true (n+1) +
    digit r z i • P i true 0

variable {r P Q} {n : ℕ} {x y z : k}

def delta (r : k →+* K) (P : Frame K j) (n : ℕ) (b : Bool) (x : k) : Fin j → Col K :=
  Digits.input r (fun i => P i b (n+1)) (plain P (!b)) x

def out (P : Frame K j) (b : Fin j → Bool) := Digits.mux b (plain P false) (plain P true)

theorem changed (w : Change r P Q n x y z) (b : Fin j → Bool) (side : Bool)
    (l : List (Col K)) :
    flag side (n+2) (pick Q b) l = last side (n+1) (pick P b) l
      (Digits.mux b (delta r P n true x) (delta r P n false y)) := by
  apply replace _ _ _ (fun i => w.before i _) _
    (fun i => if b i then digit r z i else 0) _ (Nat.succ_pos _)
  intro i
  cases e : b i
  · simpa only [pick,Digits.mux,e,ite_false,Bool.false_eq_true,zero_smul,add_zero]
      using! w.lo i
  simpa only [pick,Digits.mux,e,ite_true] using! w.hi i

def base (r : k →+* K) (P : Frame K j) (n : ℕ) (c : Fin j → K) (x y : k)
    (i : Fin j) : Col K :=
  delta r P n false y i + c i • delta r P n true x i

def vertical (P : Frame K j) (c : Fin j → K) (i : Fin j) : Col K := c i • plain P true i

theorem changes_slope (w : Change r P Q n x y z) (c : Fin j → K) (l : List (Col K)) :
    flag false (n+2) (slope Q c) l = last false (n+1) (slope P c) l
      (Digits.input r (base r P n c x y) (vertical P c) z) := by
  apply replace _ _ _ (fun i m h => by simp only [slope,w.before _ _ _ h]) _
    (fun _ => 0) _ (Nat.succ_pos _)
  intro i
  rw [zero_smul,add_zero,slope,w.lo,w.hi,smul_add,← add_assoc]
  change _ = digit r z i • (c i • plain P true i) +
    (delta r P n false y i + c i • delta r P n true x i)
  rw [smul_comm (digit r z i),add_comm (c i • (digit r z i • plain P true i))]
  rfl

def both (P : Frame K j) (b : Fin j → Bool) (n : ℕ) (l : List (Col K))
    (a d : Fin j → Col K) :=
  last false (n+1) (pick P b) l (Digits.mux b a d) *
  last true (n+1) (pick P fun i => !b i) l (Digits.mux b d a)

theorem acted (w : Change r P Q n x y z) (b : Fin j → Bool) (l : List (Col K)) :
    twin Q b (n+2) l = both P b n l (delta r P n true x) (delta r P n false y) := by
  have h : Digits.mux (fun i => !b i) (delta r P n true x) (delta r P n false y) =
      Digits.mux b (delta r P n false y) (delta r P n true x) := by
    funext i
    cases e : b i <;> simp [Digits.mux,e]
  rw [twin,changed w,changed w,h]
  rfl

theorem single_lower (h : N.Valid P) (hl : N.Base l)
    (b : Fin j → Bool) (d : Bool) (n : ℕ) :
    last d (n+1) (pick P b) l (out P b) =
      N.factor d n N.det * flag d n (pick P b) l := by
  apply N.lower d n hl (fun i => h.good i _)
  · intro i
    cases e : b i
    · simpa only [out,Digits.mux,e,ite_false,Bool.false_eq_true] using! (h.good i true).1
    simpa only [out,Digits.mux,e,ite_true] using! (h.good i false).1
  intro i
  cases e : b i
  · simpa only [out,pick,Digits.mux,e,ite_false,Bool.false_eq_true] using! h.value i
  simp only [out,Digits.mux,e,ite_true,plain,← h.value,Wedge]
  ring

def cost (N : Nodes K j) (n : ℕ) := N.factor false n N.det * N.factor true n N.det

omit [CharP K 2] in
theorem cost_nonzero (N : Nodes K j) (n : ℕ) : cost N n ≠ 0 :=
  mul_ne_zero (N.nonzero_factor _ _ N.reg) (N.nonzero_factor _ _ N.reg)

theorem evaluated (h : N.Valid P) (hl : N.Base l) (b : Fin j → Bool) (n : ℕ) :
    both P b n l (plain P false) (plain P true) = cost N n * twin P b n l := by
  have t : Digits.mux b (plain P true) (plain P false) = out P (fun i => !b i) := by
    funext i
    cases e : b i <;> simp [out,Digits.mux,e]
  rw [both,t,show Digits.mux b (plain P false) (plain P true) = out P b from rfl,
    single_lower h hl,single_lower h hl,twin,cost]
  ring

variable [Fintype k] [CharP k 2]

theorem integrate (r : k →+* K) (card : Fintype.card k = 2^j)
    (h : N.Valid P) (hl : N.Base l) (b : Fin j → Bool) (n : ℕ) :
    ∑ y : k, ∑ x : k, both P b n l (delta r P n true x) (delta r P n false y) =
      cost N n * twin P b n l := by
  rw [← evaluated h hl]
  exact Digits.two r card b (last false (n+1) (pick P b) l)
    (last true (n+1) (pick P fun i => !b i) l)
    (fun i => P i true (n+1)) (plain P false) (fun i => P i false (n+1)) (plain P true)

def thirdCost (N : Nodes K j) (n : ℕ) (c : Fin j → K) :=
  cost N n * N.factor false n (fun i => c i * N.det i)

omit [CharP K 2] in
theorem third_nonzero (N : Nodes K j) (n : ℕ) {c : Fin j → K} (hc : ∀ i, c i ≠ 0) :
    thirdCost N n c ≠ 0 := mul_ne_zero (cost_nonzero _ _)
  (N.nonzero_factor _ _ (fun i => mul_ne_zero (hc i) (N.reg i)))

theorem three (r : k →+* K) (card : Fintype.card k = 2^j)
    (h : N.Valid P) (hl : N.Base l) (b : Fin j → Bool) (c : Fin j → K)
    (Q : k → k → k → Frame K j)
    (hq : ∀ y x z, Change r P (Q y x z) n x y z) :
    ∑ y : k, ∑ x : k, ∑ z : k, third (Q y x z) b c (n+2) l =
      thirdCost N n c * third P b c n l := by
  have hv (i) : diff (N.x i) (vertical P c i) = 0 := by
    have z : diff (N.x i) (0 + c i • plain P true i) = 0 := by
      rw [plus,plain,(h.good i true).1,smul_zero,add_zero]
      ext
      simp [diff]
    rwa [zero_add] at z
  have f := N.lower false n hl (good_slope h c) hv (slope_wedge h c)
  simp only [third,fun y x z => acted (hq y x z),fun y x z => changes_slope (hq y x z),
    ← Finset.mul_sum,Digits.sum r card,← Finset.sum_mul]
  rw [f,integrate r card h hl,thirdCost]
  ring

/-- Take three flags of each orientation. The first pair moves at
even depths. The second pair and the third unshifted flag move at
odd depths. The sixth flag is always at residue depth. -/
def letters (P : Frame K j) (l : List (Col K)) (b : Fin j → Bool) (c d : Fin j → K)
    (s : ℕ) :=
  twin P (fun _ => false) (2*(s/2)) l *
    third P b c (2*((s-1)/2)+1) l * flag true 1 (slope P d) l

omit [CharP K 2] in
theorem Old.same (h : Old P Q (n+1)) (l : List (Col K)) (b c d) :
    letters P l b c d (n+1) = letters Q l b c d (n+1) := by
  rw [letters,letters,(h.weaken (by omega : 2*((n+1)/2) ≤ n+1)).twin_eq,
    (h.weaken (by omega : 2*((n+1-1)/2)+1 ≤ n+1)).third_eq,
    (h.weaken (by omega : 1 ≤ n+1)).slope_eq]

abbrev Last (k : Type) [Field k] (n : ℕ) := {z : k // n % 2 = 0 → z = 0}

abbrev Step (k : Type) [Field k] (n : ℕ) := k × k × Last k n

def top (N : Nodes K j) (c : Fin j → K) (n : ℕ) : K :=
  if n%2 = 0 then cost N n else thirdCost N n c

omit [CharP K 2] in
theorem top_nz (N : Nodes K j) {c : Fin j → K} (h : ∀ i, c i ≠ 0) (n : ℕ) :
    top N c n ≠ 0 := by
  unfold top
  split
  · exact cost_nonzero _ _
  exact third_nonzero _ _ h

omit [CharP k 2] [CharP K 2] in
theorem even {n : ℕ} (e : n % 2 = 0) (f : Last k n → K) :
    ∑ z : Last k n, f z = f ⟨0,fun _ => rfl⟩ := by
  let : Unique (Last k n) := ⟨⟨⟨0,fun _ => rfl⟩⟩,fun z => Subtype.ext (z.property e)⟩
  exact Fintype.sum_unique f

omit [CharP k 2] [CharP K 2] in
theorem odd {n : ℕ} (e : n % 2 ≠ 0) (f : Last k n → K) :
    ∑ z : Last k n, f z = ∑ z : k, f ⟨z,fun h => False.elim (e h)⟩ :=
  (Equiv.sum_comp (show k ≃ Last k n from
    ⟨fun z => ⟨z,fun h => False.elim (e h)⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩) f).symm

theorem transfer (r : k →+* K) (card : Fintype.card k = 2^j)
    (h : N.Valid P) (hl : N.Base l) (b : Fin j → Bool) (c d : Fin j → K)
    (Q : Step k n → Frame K j)
    (hq : ∀ a, Change r P (Q a) n a.2.1 a.1 a.2.2.val) :
    ∑ a, letters (Q a) l b c d (n+2) = top N c n * letters P l b c d (n+1) := by
  have fixed a := ((hq a).before.weaken (by omega : 1 ≤ n+1)).slope_eq d true l
  by_cases he : n%2 = 0
  · have e (a) : letters (Q a) l b c d (n+2) =
        both P (fun _ => false) n l (delta r P n true a.2.1) (delta r P n false a.1) *
          third P b c (n+1) l * flag true 1 (slope P d) l := by
      rw [letters,show 2*((n+2)/2) = n+2 by omega,show 2*((n+2-1)/2)+1 = n+1 by omega,
        (hq a).before.third_eq,acted (hq a),fixed]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,even he,e,← Finset.sum_mul]
    rw [integrate r card h hl,top,ite_eq_left he,letters,show 2*((n+1)/2) = n by omega,
      show 2*((n+1-1)/2)+1 = n+1 by omega]
    ring
  have e (a) : letters (Q a) l b c d (n+2) =
      twin P (fun _ => false) (n+1) l * third (Q a) b c (n+2) l *
        flag true 1 (slope P d) l := by
    rw [letters,show 2*((n+2)/2) = n+1 by omega,show 2*((n+2-1)/2)+1 = n+2 by omega,
      (hq a).before.twin_eq,fixed]
  let w (y x z : k) : Step k n := (y,x,⟨z,fun a => False.elim (he a)⟩)
  have t := three r card h hl b c (fun y x z => Q (w y x z)) (fun y x z => hq _)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,odd he,e,← Finset.sum_mul,← Finset.mul_sum]
  dsimp only [w] at t
  rw [t,top,ite_eq_right he,letters,show 2*((n+1)/2) = n+1 by omega,
    show 2*((n+1-1)/2)+1 = n by omega]
  ring

def origin (k : Type) [Field k] (n : ℕ) : Step k n := (0,0,⟨0,fun _ => rfl⟩)

def mass (N : Nodes K j) (c : Fin j → K) : ℕ → K
  | 0 => 1
  | n+1 => top N c n * mass N c n

omit [CharP K 2] in
theorem mass_ne (N : Nodes K j) {c : Fin j → K} (h : ∀ i, c i ≠ 0) (n : ℕ) :
    mass N c n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact mul_ne_zero (top_nz _ h _) ih

variable {H : ℕ → Type} [∀ n, Fintype (H n)] [Unique (H 0)]
  (lift : ∀ n, H n × Step k n ≃ H (n+1)) (P : ∀ n, H n → Frame K j)

structure Compatible (r : k →+* K) (N : Nodes K j)
    (lift : ∀ n, H n × Step k n ≃ H (n+1)) (P : ∀ n, H n → Frame K j) : Prop where
  valid : ∀ n h, N.Valid (P n h)
  below : ∀ n h, Old (P (n+1) (lift n (h,origin k n))) (P n h) (n+1)
  tangent : ∀ n h (a : Step k n), Change r (P (n+1) (lift n (h,origin k n)))
    (P (n+1) (lift n (h,a))) n a.2.1 a.1 a.2.2.val

theorem trace (r : k →+* K) (card : Fintype.card k = 2^j)
    (hl : N.Base l) (h : Compatible r N lift P) (n : ℕ) (b c d) :
    ∑ a, letters (P n a) l b c d (n+1) =
      mass N c n * letters (P 0 default) l b c d 1 := by
  induction n with
  | zero => rw [Fintype.sum_unique,mass,one_mul]
  | succ n ih =>
    rw [← (lift n).sum_comp,Fintype.sum_prod_type,mass,mul_assoc,← ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← (h.below n a).same]
    exact transfer r card (h.valid _ _) hl b c d _ (h.tangent n a)

end Frame

omit [CharP K 2] in
theorem zero_flag (p : Bundle K j) (b : Bool) (l : List (Col K)) :
    flag b 0 p l = D (shifted b l) := by
  have e (r : List (Fin j)) : r.flatMap (fun _ => ([] : List (Col K))) = [] := by
    induction r <;> simp_all
  simp [flag,stack,block,e]

omit [CharP K 2] in
theorem shift_false (l : List (Col K)) : shifted false l = l := List.map_id _

omit [CharP K 2] in
theorem residue (p : Bundle K j) (b : Bool) (l : List (Col K)) :
    flag b 1 p l =
      D (shifted b (stack (List.finRange j) (fun i => [p i 0]) l)) := by
  simp [flag,stack,shifted,List.map_flatMap,block,turn]

namespace Frame

def second (P : Frame K j) (u : Fin j → Bool → K) (i : Fin j) (b : Bool) : Col K :=
  P i false 0 + u i b • P i true 0

def first (P : Frame K j) (i : Fin j) (b : Bool) : Col K := P i b 0

omit [CharP K 2] in
theorem initial (P : Frame K j) (l : List (Col K)) (b d : Fin j → Bool)
    (u : Fin j → Bool → K) :
    letters P l b (fun i => u i (d i)) (fun i => u i (!d i)) 1 =
      paired l * partner (List.finRange j) (first P) b l l *
        partner (List.finRange j) (second P u) d l l := by
  change twin P _ 0 l * third P _ _ 1 l * _ = _
  simp only [third,twin,zero_flag,residue,shift_false,partner,paired]
  simp only [mul_assoc]
  rfl

omit [CharP K 2] in
theorem first_pair {P : Frame K j} {N : Nodes K j} (h : N.Valid P) (i : Fin j) :
    Wedge (first P i false) (first P i true) = N.det i := h.value i

theorem second_pair {P : Frame K j} {N : Nodes K j} (h : N.Valid P)
    (u : Fin j → Bool → K) (i : Fin j) :
    Wedge (second P u i false) (second P u i true) =
      (u i false - u i true) * N.det i := by
  rw [← h.value,sub_eq_add_neg,CharTwo.neg_eq]
  simp only [second,Wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have twice : (2:K) = 0 := CharTwo.two_eq_zero
  linear_combination (P i false 0 0 * P i false 0 1 +
    u i false * u i true * P i true 0 0 * P i true 0 1) * twice

variable {Z : Type} {H : ℕ → Type} [∀ n, Fintype (H n)] [Unique (H 0)] {N : Nodes K j}

theorem combine (W : Submodule K (Z → K)) (l : Z → List (Col K))
    (P : Z → Frame K j) (u : Fin j → Bool → K)
    (he : ∀ z, N.Base (l z)) (hp : ∀ z, N.Valid (P z))
    (apart : ∀ i, u i false ≠ u i true)
    (h : ∀ b d : Fin j → Bool, (fun z => letters (P z) (l z) b
      (fun i => u i (d i)) (fun i => u i (!d i)) 1) ∈ W) :
    (fun z => paired (l z)^3) ∈ W := by
  let q := List.finRange j
  have left (z i) : Eigen (l z) (N.x i) (N.walk i) := by
    rw [← shift_false (l z)]
    exact he z false i
  have a (b : Fin j → Bool) :
      (fun z => paired (l z) * partner q (first (P z)) b (l z) (l z) * paired (l z)) ∈ W := by
    apply contract_mem W _ (fun z => second (P z) u) q (List.nodup_finRange _)
      N.x N.walk (fun i => (u i false - u i true) * N.det i) _ N.inj N.nonzero
      (fun i => mul_ne_zero (sub_ne_zero.mpr (apart i)) (N.reg i)) left _ _
    · intro d
      simpa only [initial] using! h b d
    · intro z i b
      exact (good_slope (hp z) (fun i => u i b) i).1
    exact fun z => second_pair (hp z) u
  have b : (fun z => paired (l z)^2 * paired (l z)) ∈ W := by
    apply contract_mem W (fun z => paired (l z)^2) (fun z => first (P z)) q
      (List.nodup_finRange _) N.x N.walk N.det _ N.inj N.nonzero N.reg left
      (fun z i b => ((hp z).good i b).1) (fun z => first_pair (hp z))
    intro b
    simpa only [sq,mul_right_comm (paired _) (partner _ _ _ _ _)] using a b
  simpa only [pow_succ _ 2] using b

variable {k : Type} [Field k] [Fintype k] [CharP k 2]

/-- Bare simultaneous residue-kernel transfer, with no nonsingularity
condition on the two walking determinants. The submodule can be the
trace image of actual sections. -/
theorem supply (r : k →+* K) (card : Fintype.card k = 2^j)
    (W : Submodule K (Z → K)) (l : Z → List (Col K))
    (lift : ∀ n, H n × Step k n ≃ H (n+1))
    (P : Z → ∀ n, H n → Frame K j) (n : ℕ)
    (u : Fin j → Bool → K) (nz : ∀ i b, u i b ≠ 0)
    (apart : ∀ i, u i false ≠ u i true)
    (he : ∀ z, N.Base (l z)) (hp : ∀ z, Compatible r N lift (P z))
    (h : ∀ b d : Fin j → Bool, (fun z => ∑ a, letters (P z n a) (l z) b
      (fun i => u i (d i)) (fun i => u i (!d i)) (n+1)) ∈ W) :
    (fun z => paired (l z)^3) ∈ W := by
  apply combine W l (fun z => P z 0 default) u he (fun z => (hp z).valid _ _) apart
  intro b d
  apply unscale W _ (mass_ne N (fun i => nz i (d i)) n)
  exact (show (fun z => ∑ a, letters (P z n a) (l z) b (fun i => u i (d i))
      (fun i => u i (!d i)) (n+1)) =
      (fun z => mass N (fun i => u i (d i)) n * letters (P z 0 default) (l z) b
        (fun i => u i (d i)) (fun i => u i (!d i)) 1) from
      funext fun z => trace lift (P z) r card (he z) (hp z) n b _ _) ▸ h b d

end Frame

namespace Tangent

open Polynomial
open Frame

abbrev Mat (K : Type) := Matrix (Fin 2) (Fin 2) K
abbrev Poly (K : Type) [Field K] := Mat (K[X])

def pos (b : Bool) : Fin 2 := if b then 1 else 0
def axis (i : ℕ) : Fin 2 := ⟨i%2,Nat.mod_lt _ (by decide)⟩

def seq (a : K) (M : Poly K) (b : Bool) (n : ℕ) : Col K :=
  fun i => ((X + C a)^(i/2)*M (axis i) (pos b)).coeff n

omit [CharP K 2] in
theorem read (a : K) (M : Poly K) (b : Bool) (i : ℕ) (n : ℕ) :
    seq a M b n (i+2) =
      (X * ((X + C a)^(i/2)*M (axis i) (pos b))).coeff n + a * seq a M b n i := by
  have h : axis (i+2) = axis i := Fin.ext (Nat.add_mod_right ..)
  rw [seq,seq,h,Nat.add_div_right _ (by decide : 0 < 2),pow_succ',mul_assoc,
    add_mul,coeff_add,coeff_C_mul]

omit [CharP K 2] in
theorem strand (a : K) (M : Poly K) (b : Bool) : Strand a (seq a M b) := by
  constructor
  · funext i
    rw [diff,read,coeff_X_mul_zero,zero_add,sub_self]
    rfl
  intro n
  funext i
  rw [diff,read,coeff_X_mul,add_sub_cancel_right]
  rfl

def node (M : Poly K) : Mat K := (evalRingHom 0).mapMatrix M

theorem value (a : K) (M : Poly K) :
    Wedge (seq a M false 0) (seq a M true 0) = (node M).det := by
  have h (i k : Fin 2) : node M i k = (M i k).coeff 0 := (coeff_zero_eq_eval_zero _).symm
  rw [Wedge,det_fin_two,h,h,h,h,sub_eq_add_neg,CharTwo.neg_eq,mul_comm ((M 0 1).coeff 0)]
  simp only [seq,show 0/2 = (0:ℕ) from rfl,pow_zero,one_mul]
  rfl

/-- A genuine polynomial matrix. The term at twice the new order is
invisible at the current truncation and makes the determinant a square. -/
def bump (n : ℕ) (x : K) := C x * X^(n+1)

def mat (n : ℕ) (x y z : K) : Poly K :=
  !![1,bump n x; bump n y,1 + bump n z + bump n x * bump n y]

omit [CharP K 2] in
theorem determinant (n : ℕ) (x y z : K) :
    (mat n x y z).det = 1 + bump n z := by
  rw [mat,det_fin_two_of,one_mul,add_sub_cancel_right]

omit [CharP K 2] in
theorem zero (n : ℕ) (x y z : K) : node (mat n x y z) = 1 := by
  ext i j
  change eval 0 (mat n x y z i j) = _
  fin_cases i <;> fin_cases j <;> simp [mat,bump]

omit [CharP K 2] in
theorem bump_read (P : K[X]) (n : ℕ) (x : K) (t : ℕ) (ht : t < n+1) :
    (P * bump n x).coeff t = 0 := by
  rw [bump,← mul_assoc,coeff_mul_X_pow',ite_eq_right (by omega)]

omit [CharP K 2] in
theorem bump_last (P : K[X]) (n : ℕ) (x : K) :
    (P * bump n x).coeff (n+1) = x * P.coeff 0 := by
  rw [bump,← mul_assoc,coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,coeff_mul_C,mul_comm]

def apply (p : Poly K) (i : ℕ) (a : K) (b : Bool) :=
  (X + C a)^(i/2)*p (axis i) (pos b)

omit [CharP K 2] in
theorem action (p : Poly K) (i : ℕ) (a x y z : K) (n : ℕ) :
    apply (p * mat n x y z) i a false =
      apply p i a false + apply p i a true * bump n y ∧
    apply (p * mat n x y z) i a true =
      apply p i a false * bump n x + apply p i a true +
        apply p i a true * bump n z + apply p i a true * bump n x * bump n y := by
  constructor <;> simp [apply,Matrix.mul_apply,Fin.sum_univ_two,pos,mat] <;> ring

omit [CharP K 2] in
theorem before (p : Poly K) (a x y z : K) (n : ℕ) (b : Bool) (t : ℕ) (ht : t < n+1) :
    seq a (p * mat n x y z) b t = seq a p b t := by
  funext i
  change (apply (p * mat n x y z) i a b).coeff t = (apply p i a b).coeff t
  cases b
  · rw [(action ..).1,coeff_add,bump_read _ _ _ _ ht,add_zero]
  simp only [(action ..).2,coeff_add,bump_read _ n _ t ht,add_zero,zero_add]

omit [CharP K 2] in
theorem lo (p : Poly K) (a x y z : K) (n : ℕ) :
    seq a (p * mat n x y z) false (n+1) = y • seq a p true 0 + seq a p false (n+1) := by
  funext i
  change (apply (p * mat n x y z) i a false).coeff (n+1) = _
  rw [(action ..).1,coeff_add,bump_last,add_comm]
  rfl

omit [CharP K 2] in
theorem hi (p : Poly K) (a x y z : K) (n : ℕ) :
    seq a (p * mat n x y z) true (n+1) =
      x • seq a p false 0 + seq a p true (n+1) + z • seq a p true 0 := by
  funext i
  change (apply (p * mat n x y z) i a true).coeff (n+1) = _
  rw [(action ..).2,coeff_add,coeff_add,coeff_add,bump_last,bump_last,bump_last,
    bump_read _ _ _ _ (Nat.succ_pos _),mul_zero,add_zero]
  rfl

variable {k : Type} [Field k] [Fintype k] [CharP k 2]

def Path (k : Type) [Field k] : ℕ → Type
  | 0 => Unit
  | n+1 => Path k n × Step k n

instance single : Unique (Path k 0) := inferInstanceAs (Unique Unit)

instance finite (n : ℕ) : Fintype (Path k n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    let := ih
    exact inferInstanceAs (Fintype (Path k n × Step k n))

def next (n : ℕ) : Path k n × Step k n ≃ Path k (n+1) := Equiv.refl _

def word : (n : ℕ) → Path k n → Poly k
  | 0, _ => 1
  | n+1, p => word n p.1 * mat n p.2.2.1 p.2.1 p.2.2.2.val

omit [Fintype k] [CharP k 2] in
theorem word_zero (n : ℕ) (p : Path k n) : node (word n p) = 1 := by
  induction n with
  | zero => exact (RingHom.mapMatrix (evalRingHom (0:k))).map_one
  | succ n ih =>
    rw [word,show node (word n p.1 * _) = node (word n p.1) *
      node (mat n p.2.2.1 p.2.1 p.2.2.2.val) from map_mul _ _ _,ih,zero,one_mul]

def root (x : k) := (Finite.surjective_of_injective (frobenius k 2).injective x).choose

theorem radical (x : k) : root x ^ 2 = x :=
  (Finite.surjective_of_injective (frobenius k 2).injective x).choose_spec

def half (n : ℕ) (z : Last k n) : k[X] := 1 + C (root z.val) * X^((n+1)/2)

theorem half_square (n : ℕ) (z : Last k n) : half n z ^ 2 = 1 + bump n z.val := by
  by_cases e : n%2 = 0
  · simp [half,bump,z.property e,show root (0:k) = 0 from eq_zero_of_pow_eq_zero (radical _)]
  rw [half,CharTwo.add_sq,one_pow,
    mul_pow,← map_pow,radical,← pow_mul,show (n+1)/2*2 = n+1 by omega]
  rfl

theorem square (n : ℕ) (p : Path k n) :
    ∃ a : k[X], a^2 = (word n p).det ∧ a.eval 0 = 1 := by
  induction n with
  | zero => exact ⟨1,by rw [word,det_one,one_pow],eval_one⟩
  | succ n ih =>
    obtain ⟨a,ha,ea⟩ := ih p.1
    refine ⟨a * half n p.2.2.2,by rw [mul_pow,ha,half_square,word,det_mul,determinant],?_⟩
    have t := congrArg (eval 0) (half_square n p.2.2.2)
    simp only [eval_pow,eval_add,eval_one,bump,eval_mul,eval_X,zero_pow (Nat.succ_ne_zero _),
      mul_zero,add_zero] at t
    rw [eval_mul,ea,one_mul]
    exact (sq_eq_one_iff.mp t).elim id (fun h => h.trans (CharTwo.neg_eq _))

def conjugate (r : k →+* K) (i : Fin j) : k[X] →+* K[X] :=
  mapRingHom (r.comp (iterateFrobenius k 2 i.val))

omit [Fintype k] [CharP K 2] in
theorem conjugate_mat (r : k →+* K) (i : Fin j) (n : ℕ) (x y z : k) :
    (conjugate r i).mapMatrix (mat n x y z) =
      mat n (digit r x i) (digit r y i) (digit r z i) := by
  refine Matrix.ext fun a b => ?_
  change conjugate r i (mat n x y z a b) = _
  have u (v) : conjugate r i (bump n v) = bump n (digit r v i) := by
    rw [bump,bump,conjugate,coe_mapRingHom,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X]
    rfl
  fin_cases a <;> fin_cases b <;> simp [mat,u]

def data (r : k →+* K) (M : Fin j → Poly K) (n : ℕ) (p : Path k n) (i : Fin j) :=
  M i * (conjugate r i).mapMatrix (word n p)

omit [Fintype k] [CharP K 2] in
theorem extend (r : k →+* K) (M : Fin j → Poly K) (n : ℕ) (p : Path k n)
    (a : Step k n) (i : Fin j) :
    data r M (n+1) (next n (p,a)) i = data r M n p i *
      mat n (digit r a.2.1 i) (digit r a.1 i) (digit r a.2.2.val i) := by
  change M i * (conjugate r i).mapMatrix (word n p * mat n a.2.1 a.1 a.2.2.val) = _
  rw [_root_.map_mul,conjugate_mat,← mul_assoc]
  rfl

omit [Fintype k] [CharP K 2] in
theorem residue (r : k →+* K) (M : Fin j → Poly K) (n : ℕ) (p : Path k n) (i : Fin j) :
    node (data r M n p i) = node (M i) := by
  induction n with
  | zero => rw [data,word,map_one,mul_one]
  | succ n ih =>
    obtain ⟨⟨p,a⟩,rfl⟩ := (next n).surjective p
    rw [extend,show node (data r M n p i * _) = node (data r M n p i) *
      node (mat n (digit r a.2.1 i) (digit r a.1 i) (digit r a.2.2.val i))
        from _root_.map_mul _ _ _,zero,mul_one,ih]

def frames (r : k →+* K) (N : Nodes K j) (M : Fin j → Poly K) (n : ℕ)
    (p : Path k n) : Frame K j :=
  fun i b => seq (N.x i) (data r M n p i) b

omit [Fintype k] in
theorem compatible (r : k →+* K) (N : Nodes K j) (M : Fin j → Poly K)
    (hm : ∀ i, (node (M i)).det = N.det i) :
    Compatible r N next (frames r N M) := by
  have flat (n) (p : Path k n) : frames r N M (n+1) (next n (p,origin k n)) =
      frames r N M n p := by
    funext i b
    rw [frames,extend]
    have e : mat n (0:K) 0 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mat,bump]
    have u : digit r 0 i = 0 := by rw [digit,zero_pow (by positivity),map_zero]
    simp only [origin,u,e,mul_one,frames]
  constructor
  · intro n p
    refine ⟨fun i b => strand _ _ _,fun i => ?_⟩
    rw [frames,frames,value,residue,hm]
  · intro n p
    rw [flat]
    exact fun _ _ _ _ => rfl
  intro n p a
  rw [flat]
  constructor
  · intro i b t ht
    rw [frames,extend,before _ _ _ _ _ _ _ _ ht]
    rfl
  · intro i
    rw [frames,extend,lo]
    rfl
  intro i
  rw [frames,extend,hi]
  rfl

end Tangent

structure Sheet (K Z : Type) [Field K] where
  space : ℕ → Submodule K (Z → K)
  mul : ∀ {m n} {f g : Z → K}, f ∈ space m → g ∈ space n → (fun z => f z * g z) ∈ space (m+n)

namespace Sheet
open Frame Tangent
variable {Z H : Type} [Fintype H] {k : Type} [Field k] [Fintype k] [CharP k 2]

def total (K Z H : Type) [Field K] [Fintype H] : (Z × H → K) →ₗ[K] (Z → K) where
  toFun f z := ∑ a, f (z,a)
  map_add' := by intro f g; ext; simp [Finset.sum_add_distrib]
  map_smul' := by intro c f; ext; simp [Finset.mul_sum]

def mark (P : Frame K j) (u : Fin j → Option K) : Bundle K j :=
  fun i => match u i with
    | none => P i true
    | some c => fun d => P i false d + c • P i true d

omit [CharP K 2] in
theorem pick_eq (P : Frame K j) (b : Fin j → Bool) :
    pick P b = mark P (fun i => if b i then none else some 0) := by
  funext i d
  cases e : b i <;> simp [pick,mark,e]

/-- Only ordinary pairs of raw flags have to be constructed as sections.
The two marks and the two depths do not have to agree. -/
def Admits (S : Sheet K (Z × H)) (l : Z → List (Col K))
    (P : Z → H → Frame K j) (n : ℕ) : Prop :=
  ∀ m ≤ n, ∀ t ≤ n, ∀ u v : Fin j → Option K,
    (fun w => flag false m (mark (P w.1 w.2) u) (l w.1) *
      flag true t (mark (P w.1 w.2) v) (l w.1)) ∈ S.space 1

omit [CharP K 2] [Fintype H] in
theorem bare {S : Sheet K (Z × H)} {l : Z → List (Col K)}
    {P : Z → H → Frame K j} {n : ℕ} (h : S.Admits l P n) :
    (fun w => paired (l w.1)) ∈ S.space 1 := by
  simpa only [zero_flag,paired,shift_false] using!
    h 0 (Nat.zero_le _) 0 (Nat.zero_le _) (fun _ => none) (fun _ => none)

omit [CharP K 2] [Fintype H] in
theorem three_pairs {S : Sheet K (Z × H)} {l : Z → List (Col K)}
    {P : Z → H → Frame K j} {n : ℕ} (h : S.Admits l P (n+1)) (b c d) :
    (fun w => letters (P w.1 w.2) (l w.1) b c d (n+1)) ∈ S.space 3 := by
  have pair (a : Fin j → Bool) (m : ℕ) (hm : m ≤ n+1) :
      (fun w => twin (P w.1 w.2) a m (l w.1)) ∈ S.space 1 := by
    simp only [twin,pick_eq]
    apply h _ hm _ hm
  have g := S.mul (S.mul (pair (fun _ => false) (2*((n+1)/2)) (by omega))
    (pair b (2*((n+1-1)/2)+1) (by omega))) (h (2*((n+1-1)/2)+1) (by omega) 1
      (by omega) (fun i => some (c i)) (fun i => some (d i)))
  simpa only [letters,third,mul_assoc] using! g

omit [CharP k 2] [CharP K 2] in
theorem slopes (r : k →+* K) (large : 2 < Fintype.card k) :
    ∃ u : Fin j → Bool → K, (∀ i b, u i b ≠ 0) ∧ ∀ i, u i false ≠ u i true := by
  have h : ∃ x : k, x ≠ 0 ∧ x ≠ 1 := by
    by_contra! no
    have e : (Finset.univ : Finset k) ⊆ {0,1} := by
      intro x _
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (no x)
    have c := Finset.card_le_card e
    simp at c
    omega
  obtain ⟨x,hx,h1⟩ := h
  refine ⟨fun _ b => if b then r x else 1,?_,?_⟩
  · intro i b
    cases b <;> simp [hx]
  intro i
  change (1:K) ≠ r x
  exact fun e => h1 (r.injective (e.symm.trans (map_one r).symm))

theorem four (r : k →+* K) (card : Fintype.card k = 2^j) (large : 2 < Fintype.card k)
    (S : Sheet K (Z × H)) (N : Nodes K j) (l : Z → List (Col K))
    (he : ∀ z, N.Base (l z)) (M : Z → Fin j → Poly K)
    (hm : ∀ z i, (node (M z i)).det = N.det i)
    (n : ℕ) (index : Z → H ≃ Path k n)
    (h : S.Admits l (fun z a => frames r N (M z) n (index z a)) (n+1)) :
    ∃ f ∈ S.space 4, ∀ z, ∑ a, f (z,a) = paired (l z)^4 := by
  obtain ⟨u,hu,hd⟩ := slopes (j := j) r large
  let W := (S.space 3).map (total K Z H)
  have cube : (fun z => paired (l z)^3) ∈ W := by
    apply supply r card W l Tangent.next (fun z => frames r N (M z)) n u hu hd he
      (fun z => compatible _ _ _ (hm z))
    intro b d
    refine ⟨_,three_pairs h b (fun i => u i (d i)) (fun i => u i (!d i)),?_⟩
    funext z
    exact (index z).sum_comp (fun p => letters (frames r N (M z) n p) (l z) b
      (fun i => u i (d i)) (fun i => u i (!d i)) (n+1))
  obtain ⟨f,hf,eq⟩ := cube
  refine ⟨_,S.mul hf (bare h),fun z => ?_⟩
  change ∑ a, f (z,a) * paired (l z) = _
  rw [← Finset.sum_mul,show ∑ a, f (z,a) = paired (l z)^3 from congrFun eq z,pow_succ _ 3]

end Sheet

namespace Nodes

variable {J : Type}

theorem walking (q : List J) (y : J → K) (v : J → Col K)
    (h : ∀ i, diff (y i) (v i) = 0) (b : Bool) (x : K) :
    Eigen (shifted b (q.map v)) x (weight q (fun a => y a - x)) := by
  induction q with
  | nil => intro r; simp [shifted,weight]
  | cons i q ih =>
    have f : diff (y i) (offset b (v i)) = 0 := by
      cases b
      · exact h i
      exact diff_tail (h i)
    simpa only [shifted,List.map_cons,weight,List.prod_cons,mul_comm (y i-x)]
      using ih.simple f

def build (q : List J) (y : J → K) (x d : Fin j → K) (inj : Function.Injective x)
    (nz : ∀ i, x i ≠ 0) (reg : ∀ i, d i ≠ 0)
    (away : ∀ i r, r ∈ q → y r ≠ x i) : Nodes K j where
  x := x
  inj := inj
  nz := nz
  walk i := weight q (fun r => y r - x i)
  det := d
  nonzero i := weight_ne fun r hr => sub_ne_zero.mpr (away i r hr)
  reg := reg

theorem base (q : List J) (y : J → K) (x d : Fin j → K) (inj nz reg away)
    (v : J → Col K) (h : ∀ i, diff (y i) (v i) = 0) :
    (build q y x d inj nz reg away).Base (q.map v) := fun b i => walking q y v h b (x i)

end Nodes

namespace Tangent
open Polynomial

omit [CharP K 2] [Field K] in
theorem member {n t : ℕ} (h : t < n) (p : Series K) : p t ∈ block p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [block,List.mem_cons]
    by_cases e : t = n
    · exact Or.inl (congrArg _ e)
    exact Or.inr (ih (by omega))

/-- A common scalar jet acts triangularly, including at a zero of the determinant. -/
def Tri (p q : Series K) (n : ℕ) (c : K[X]) :=
  ∀ t < n, p t = ∑ s ∈ Finset.range (t+1), c.coeff (t-s) • q s

theorem triangular {p q : Series K} {n : ℕ} {c : K[X]} (h : Tri p q n c)
    (l : List (Col K)) : D (block p n ++ l) = (c.eval 0)^n * D (block q n ++ l) := by
  induction n generalizing l with
  | zero => simp [block]
  | succ n ih =>
    have lower : Tri p q n c := fun t ht => h t (by omega)
    rw [block,List.cons_append,← cycle,ih lower,cycle]
    let f := functional (block q n ++ l)
    have eq : f (p n) = c.eval 0 * f (q n) := by
      rw [h n (Nat.lt_succ_self _),map_sum,Finset.sum_range_succ]
      have old (t) (ht : t ∈ Finset.range n) : f (c.coeff (n-t) • q t) = 0 := by
        have z : f (q t) = 0 := repeated _ (List.mem_append_left _ (member (Finset.mem_range.mp ht) q))
        rw [map_smul,z,smul_zero]
      rw [Finset.sum_eq_zero old,zero_add,Nat.sub_self,map_smul,smul_eq_mul,coeff_zero_eq_eval_zero]
    rw [block,List.cons_append,pow_succ,mul_assoc]
    exact congrArg (_ * ·) eq

omit [CharP K 2] in
theorem from_poly {p q : Series K} {n : ℕ} {c : K[X]} (a b : ℕ → K[X])
    (hp : ∀ t i, p t i = (a i).coeff t) (hq : ∀ t i, q t i = (b i).coeff t)
    (h : ∀ i, X^n ∣ a i - b i*c) : Tri p q n c := by
  intro t ht
  funext i
  have e := X_pow_dvd_iff.mp (h i) t ht
  rw [coeff_sub,sub_eq_zero] at e
  rw [hp,e,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [Pi.smul_apply,hq,smul_eq_mul,mul_comm]

omit [CharP K 2] in
theorem Tri.turns {p q : Series K} {n : ℕ} {c : K[X]} (h : Tri p q n c) (b : Bool) :
    Tri (fun i => offset b (p i)) (fun i => offset b (q i)) n c := by
  intro t ht
  simp only [h t ht,map_sum,map_smul]

theorem stacked {p q : Bundle K j} {n : ℕ} {c : Fin j → K[X]} (h : ∀ i, Tri (p i) (q i) n (c i))
    (l : List (Col K)) (r : List (Fin j)) :
    D (stack r (fun i => block (p i) n) l) =
      weight r (fun i => ((c i).eval 0)^n) * D (stack r (fun i => block (q i) n) l) := by
  induction r generalizing l with
  | nil => simp [stack,weight]
  | cons a r ih =>
    have move : D (block (q a) n ++ stack r (fun i => block (p i) n) l) =
        D (stack r (fun i => block (p i) n) (block (q a) n ++ l)) := by
      simp only [stack,← List.append_assoc]
      exact perm (List.perm_append_comm.append_right _)
    rw [stack_cons,triangular (h a),move,ih,← rotate,← mul_assoc]
    rfl

theorem scalar {p q : Bundle K j} {n : ℕ} {c : Fin j → K[X]} (h : ∀ i, Tri (p i) (q i) n (c i))
    (l : List (Col K)) (b : Bool) :
    flag b n p l = weight (List.finRange j) (fun i => ((c i).eval 0)^n) * flag b n q l :=
  stacked (p:=turn b p) (q:=turn b q) (fun i => (h i).turns b) _ _

theorem invisible {p q : Bundle K j} {n : ℕ} {c : Fin j → K[X]} (h : ∀ i, Tri (p i) (q i) n (c i))
    (hc : ∀ i, (c i).eval 0 = 1) (l : List (Col K)) (b : Bool) :
    flag b n p l = flag b n q l := by
  have unit (r : List (Fin j)) : weight r (fun i => ((c i).eval 0)^n) = 1 := by
    induction r with
    | nil => rfl
    | cons a r ih =>
      rw [weight,List.map_cons,List.prod_cons,hc,one_pow,one_mul]
      exact ih
  rw [scalar h,unit,one_mul]

end Tangent

namespace Tangent
open Polynomial

def columns (N : Nodes K j) (M : Fin j → Poly K) : Frame K j :=
  fun i => seq (N.x i) (M i)

def ray (a : K) (M : Poly K) (v : Option K) (i : ℕ) : K[X] :=
  match v with
  | none => apply M i a true
  | some c => apply M i a false + C c * apply M i a true

omit [CharP K 2] in
theorem read_ray (N : Nodes K j) (M : Fin j → Poly K) (v : Fin j → Option K)
    (i : Fin j) (t b : ℕ) :
    Sheet.mark (columns N M) v i t b = (ray (N.x i) (M i) (v i) b).coeff t := by
  cases e : v i <;> simp [Sheet.mark,columns,seq,ray,apply,e,coeff_C_mul]

def Related (n : ℕ) (P Q : Poly K) (c : K[X]) :=
  ∀ i b, X^n ∣ P i b - Q i b*c

omit [CharP K 2] in
theorem line {P Q : Poly K} {n : ℕ} {c : K[X]} (h : Related n P Q c) (a : K)
    (v : Option K) (i : ℕ) : X^n ∣ ray a P v i - ray a Q v i * c := by
  have e (b) : X^n ∣ apply P i a b - apply Q i a b*c := by
    rw [apply,apply,mul_assoc,← mul_sub]
    exact dvd_mul_of_dvd_right (h _ _) _
  cases v with
  | none => exact e _
  | some u =>
    rw [ray,ray,add_mul,add_sub_add_comm,mul_assoc,← mul_sub]
    exact dvd_add (e _) (dvd_mul_of_dvd_right (e _) _)

theorem allowed {M P : Fin j → Poly K} {n : ℕ} {c : Fin j → K[X]}
    (h : ∀ i, Related n (M i) (P i) (c i)) (hc : ∀ i, (c i).eval 0 = 1)
    (N : Nodes K j) (l : List (Col K)) (v : Fin j → Option K) (b : Bool)
    {m : ℕ} (hm : m ≤ n) :
    flag b m (Sheet.mark (columns N M) v) l = flag b m (Sheet.mark (columns N P) v) l := by
  apply invisible _ hc
  intro i
  exact from_poly _ _ (read_ray N M v i) (read_ray N P v i) fun t =>
    (pow_dvd_pow _ hm).trans (line (h i) _ _ t)

end Tangent
end FTQC.JetFlags
