module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
namespace FTQC.Instruments
open scoped Classical BigOperators
open Finset

variable {n q r g : ℕ} {H W R : Type}

/-- Every port either names a site or is vacant. The enlarged alphabet even
permits repetitions. Neither a clock nor an instrument label is a port. -/
abbrev Ports (n r : ℕ) := Fin r → Option (Fin n)
abbrev Board (n q : ℕ) := Fin n → Fin q
abbrev Ket (n q : ℕ) (H : Type) := Board n q → H → ℂ
abbrev Block (q r : ℕ) := Ports q r → Ports q r → ℂ
abbrev Coord (q r : ℕ) := (Ports q r × Ports q r) × Bool
abbrev Shape (n r g : ℕ) := Fin g → Ports n r

theorem supports (n r g : ℕ) : Fintype.card (Shape n r g) = ((n+1)^r)^g := by
  simp [Shape, Ports]

theorem coordinates (q r : ℕ) : Fintype.card (Coord q r) = ((q+1)^r)^2 * 2 := by
  simp [Coord, Ports, sq]

def pack (K : Block q r) : Coord q r → ℝ :=
  fun ((i,j),b) => if b then (K i j).im else (K i j).re

def unpack : (Coord q r → ℝ) →ₗ[ℝ] Block q r where
  toFun t i j := ⟨t ((i,j),false), t ((i,j),true)⟩
  map_add' _ _ := by rfl
  map_smul' c t := by
    funext i j
    apply Complex.ext <;> simp [Complex.real_smul]

theorem unpack_pack (K : Block q r) : unpack (pack K) = K := by rfl

def view (s : Ports n r) (x : Board n q) : Ports q r := fun i => (s i).map x
def sameOff (s : Ports n r) (y x : Board n q) :=
  ∀ j, (∀ i, s i ≠ some j) → y j = x j

/-- Matrix elements of the local operator tensored with identity off support.
The source purification index is carried through unchanged. -/
def act (s : Ports n r) : Block q r →ₗ[ℝ] Ket n q H →ₗ[ℝ] Ket n q H where
  toFun K :=
    { toFun := fun v y h => ∑ x, if sameOff s y x then
        K (view s y) (view s x) * v x h else 0
      map_add' := by
        intro v w
        funext y h
        simp [mul_add, ite_add_zero, sum_add_distrib]
      map_smul' := by
        intro c v
        funext y h
        simp [Finset.smul_sum, mul_left_comm, smul_ite] }
  map_add' := by
    intro K L
    apply LinearMap.ext
    intro v
    funext y h
    simp [add_mul, ite_add_zero, sum_add_distrib]
  map_smul' := by
    intro c K
    apply LinearMap.ext
    intro v
    funext y h
    simp [Finset.smul_sum, mul_assoc, smul_ite]

theorem idle (v : Ket n q H) :
    act (fun _ : Fin r => none) (fun _ _ => 1) v = v := by
  have h (y x : Board n q) : sameOff (fun _ : Fin r => none) y x ↔ y = x := by
    simp [sameOff, funext_iff]
  funext y i
  simp [act, h]


/-- One fine history in reverse chronological order. -/
abbrev Step (n q r : ℕ) := Ports n r × Block q r

def execute (v : Ket n q H) : List (Step n q r) → Ket n q H
  | [] => v
  | (s,K) :: l => act s K (execute v l)

def prepend (s : Ports n r)
    (f : MultilinearMap ℝ (fun _ : Fin g => Coord q r → ℝ) (Ket n q H)) :
    MultilinearMap ℝ (fun _ : Fin (g+1) => Coord q r → ℝ) (Ket n q H) :=
  MultilinearMap.mk' (fun t => act s (unpack (t 0)) (f (Fin.tail t)))
    (by
      intro t i a b
      cases i using Fin.cases with
      | zero => simp [Fin.tail_update_zero]
      | succ j => simp [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j)), Fin.tail_update_succ, f.map_update_add])
    (by
      intro t i c a
      cases i using Fin.cases with
      | zero => simp [Fin.tail_update_zero]
      | succ j => simp [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j)), Fin.tail_update_succ, f.map_update_smul])

def product (v : Ket n q H) : {g : ℕ} → Shape n r g →
    MultilinearMap ℝ (fun _ : Fin g => Coord q r → ℝ) (Ket n q H)
  | 0, _ => MultilinearMap.constOfIsEmpty ℝ _ v
  | _+1, s => prepend (s 0) (product v (Fin.tail s))

theorem product_cons (v : Ket n q H) (s : Ports n r) (K : Block q r)
    (l : Shape n r g) (t : Fin g → Coord q r → ℝ) :
    product v (Fin.cons s l) (Fin.cons (pack K) t) = act s K (product v l t) := by
  simp [product, prepend, MultilinearMap.mk', unpack_pack]

theorem pad (v : Ket n q H) (l : List (Step n q r)) (short : l.length ≤ g) :
    ∃ (s : Shape n r g) (t : Fin g → Coord q r → ℝ), product v s t = execute v l := by
  induction g generalizing l with
  | zero =>
    have h : l = [] := by simpa using short
    subst l
    exact ⟨Fin.elim0, Fin.elim0, rfl⟩
  | succ g ih =>
    cases l with
    | nil =>
      obtain ⟨s,t,h⟩ := ih [] (by simp)
      refine ⟨Fin.cons (fun _ => none) s, Fin.cons (pack (fun _ _ => 1)) t, ?_⟩
      rw [product_cons, idle, h]
    | cons a l =>
      obtain ⟨s,t,h⟩ := ih l (by simpa using short)
      refine ⟨Fin.cons a.1 s, Fin.cons (pack a.2) t, ?_⟩
      rw [product_cons, h]
      rfl

/-- Finite adaptive decision tree. A report can change the continuation.
A hidden Kraus label cannot. Free coins supply independent scalar amplitudes.
The bound will hold even without completeness or contractivity constraints. -/
inductive Plan (n q r : ℕ)
  | accept
  | reject
  | coin (m : ℕ) (c : Fin m → ℝ) (next : Fin m → Plan n q r)
  | op (s : Ports n r) (m : ℕ) (k : Fin m → ℕ)
      (K : (i : Fin m) → Fin (k i) → Block q r) (next : Fin m → Plan n q r)

namespace Plan

/-- Only accepting leaves are enumerated. Retain each hidden index, including
those yielding zero. There is no bound on the cost of a rejected run. -/
def Leaf : Plan n q r → Type
  | accept => Unit
  | reject => Empty
  | coin m _ t => (i : Fin m) × (t i).Leaf
  | op _ m k _ t => (i : Fin m) × Fin (k i) × (t i).Leaf

instance leafFinite : (P : Plan n q r) → Fintype P.Leaf
  | accept => inferInstanceAs (Fintype Unit)
  | reject => inferInstanceAs (Fintype Empty)
  | coin m _ t => by
    letI := fun i => leafFinite (t i)
    exact inferInstanceAs (Fintype ((i : Fin m) × (t i).Leaf))
  | op _ m k _ t => by
    letI := fun i => leafFinite (t i)
    exact inferInstanceAs (Fintype ((i : Fin m) × Fin (k i) × (t i).Leaf))

def path : (P : Plan n q r) → P.Leaf → List (Step n q r)
  | accept, _ => []
  | reject, b => isEmptyElim (α := Empty) b
  | coin _ _ t, b => (t b.1).path b.2
  | op s _ _ K t, b => (t b.1).path b.2.2 ++ [(s,K b.1 b.2.1)]

def scale : (P : Plan n q r) → P.Leaf → ℝ
  | accept, _ => 1
  | reject, b => isEmptyElim (α := Empty) b
  | coin _ c t, b => (t b.1).scale b.2 * c b.1
  | op _ _ _ _ t, b => (t b.1).scale b.2.2

def branch (P : Plan n q r) (v : Ket n q H) (b : P.Leaf) :=
  P.scale b • execute v (P.path b)

/-- Evaluation by the Kraus sum rule. For density entries take the
terminal function to be the corresponding Gram entry after readout. -/
def evaluate {M : Type} [AddCommMonoid M] (f : Ket n q H → M) :
    Plan n q r → Ket n q H → M
  | accept, v => f v
  | reject, _ => 0
  | coin _ c t, v => ∑ i, evaluate f (t i) (c i • v)
  | op s _ _ K t, v => ∑ i, ∑ j, evaluate f (t i) (act s (K i j) v)

theorem serial (v : Ket n q H) (l : List (Step n q r)) (s : Ports n r) (K : Block q r) :
    execute v (l ++ [(s,K)]) = execute (act s K v) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [execute, ih]

theorem scalar (v : Ket n q H) (l : List (Step n q r)) (c : ℝ) :
    execute (c • v) l = c • execute v l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [execute, ih]

theorem refine_sum {M : Type} [AddCommMonoid M] (f : Ket n q H → M)
    (P : Plan n q r) (v : Ket n q H) :
    evaluate f P v = ∑ b, f (P.branch v b) := by
  induction P generalizing v with
  | accept =>
    change _ = ∑ b : Unit, f ((accept (r:=r)).branch v b)
    simp [evaluate, branch, path, scale, execute]
  | reject =>
    change _ = ∑ b : Empty, f ((reject (r:=r)).branch v b)
    simp [evaluate]
  | coin m c t ih =>
    change _ = ∑ b : (i : Fin m) × (t i).Leaf, f ((coin m c t).branch v b)
    simp [evaluate, ih, Fintype.sum_sigma, branch, path, scale,
      scalar, mul_smul]
  | op s m k K t ih =>
    change _ = ∑ b : (i : Fin m) × Fin (k i) × (t i).Leaf, f ((op s m k K t).branch v b)
    simp [evaluate, ih, Fintype.sum_sigma, Fintype.sum_prod_type,
      branch, path, scale, serial]

end Plan

end FTQC.Instruments
end

