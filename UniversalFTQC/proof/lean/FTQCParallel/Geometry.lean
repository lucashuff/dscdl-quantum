module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Group

/-! # The finite model and its algebraic consumers

Matrix letters are never replaced by independent permutations. Their
products determine the transverse changes, edge labels and chart changes.
For rank-one matrices it is convenient to describe equality of image lines
by mutual right factorization.
-/

@[expose] public section
noncomputable section
namespace FTQC.Geometry

open Matrix
open scoped BigOperators

abbrev Two (R : Type) := Matrix (Fin 2) (Fin 2) R

def Same {M : Type} [Mul M] (A B : M) : Prop :=
  (∃ C, A = B * C) ∧ (∃ C, B = A * C)

namespace Same
variable {M : Type} [Monoid M] {A B C : M}

@[refl] theorem refl (A : M) : Same A A := ⟨⟨1,(mul_one A).symm⟩,⟨1,(mul_one A).symm⟩⟩

@[symm] theorem symm (h : Same A B) : Same B A := ⟨h.2,h.1⟩

theorem trans (h : Same A B) (k : Same B C) : Same A C := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := k
  exact ⟨⟨u*x,by rw [hx,hu,mul_assoc]⟩,⟨y*v,by rw [hv,hy,mul_assoc]⟩⟩

theorem left (h : Same A B) (C : M) : Same (C * A) (C * B) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  exact ⟨⟨x,by rw [hx,mul_assoc]⟩,⟨y,by rw [hy,mul_assoc]⟩⟩

theorem of_right (A : M) (h : B * C = 1) : Same (A * B) A :=
  ⟨⟨B,rfl⟩,⟨C,by rw [mul_assoc,h,mul_one]⟩⟩

theorem cancel (h : Same (C * A) (C * B)) {D : M} (hD : D * C = 1) : Same A B := by
  simpa only [← mul_assoc, hD, one_mul] using h.left D

end Same

variable {D R : Type} [CommRing R]

/-- The input lemmas of C1. The domain R is the polynomial ring. Good
means a matrix of the skew order with monic first polynomial. The last
two clauses are divisibility and the one-line theorem respectively. -/
structure Alphabet (D R : Type) [CommRing R] where
  k : D → Type
  field : ∀ i, Field (k i)
  red : ∀ i, R →+* k i
  p : D → R
  nz : ∀ i, p i ≠ 0
  root : ∀ i, red i (p i) = 0
  other : ∀ {i j}, i ≠ j → red i (p j) ≠ 0
  good : Two R → Prop
  adj : ∀ A, good A → good A.adjugate
  prod : ∀ A B, good A → good B → good (A * B)
  divide : ∀ i X, good X → (red i).mapMatrix X = 0 →
    ∃ Y, good Y ∧ X = p i • Y
  lines : ∀ i (V : Two (k i)), V ≠ 0 → V.det = 0 →
    ∃! a : {A // good A ∧ A.det = p i}, Same ((red i).mapMatrix a.1) V
  nonzero : ∀ i A, good A → A.det = p i → (red i).mapMatrix A ≠ 0

attribute [instance] Alphabet.field

namespace Alphabet

variable (P : Alphabet D R) {i j k : D}

abbrev Letter (i : D) := {A // P.good A ∧ A.det = P.p i}

def atPrime (i : D) : Two R →+* Two (P.k i) := (P.red i).mapMatrix

@[simp] theorem det_letter (a : P.Letter i) : a.val.det = P.p i := a.2.2

def back (a : P.Letter i) : P.Letter i :=
  ⟨a.val.adjugate, P.adj _ a.2.1, by rw [det_adjugate,det_letter]; simp⟩

@[simp] theorem back_left (a : P.Letter i) : (P.back a).val * a.val = P.p i • (1 : Two R) := by
  rw [back,adjugate_mul,det_letter]

@[simp] theorem back_right (a : P.Letter i) : a.val * (P.back a).val = P.p i • (1 : Two R) := by
  rw [back,mul_adjugate,det_letter]

@[simp] theorem back_back (a : P.Letter i) : P.back (P.back a) = a := by
  apply Subtype.ext
  change a.val.adjugate.adjugate = a.val
  rw [adjugate_adjugate']
  simp


@[simp] theorem det_at (i : D) (X : Two R) : (P.atPrime i X).det = P.red i X.det :=
  ((P.red i).map_det X).symm

theorem at_smul (i : D) (r : R) (X : Two R) :
    P.atPrime i (r • X) = P.red i r • P.atPrime i X := by
  ext u v
  exact map_mul (P.red i) r (X u v)

theorem invertible (h : i ≠ j) (a : P.Letter i) : IsUnit (P.atPrime j a.val).det := by
  rw [det_at,det_letter]
  exact isUnit_iff_ne_zero.mpr (P.other h.symm)

theorem line_unique (a b : P.Letter i)
    (h : Same (P.atPrime i a.val) (P.atPrime i b.val)) : a = b := by
  have ex := P.lines i (P.atPrime i b.val) (P.nonzero i _ b.2.1 b.2.2)
    (by rw [det_at,det_letter,P.root])
  exact ex.unique h (Same.refl _)

theorem move_exists (h : i ≠ j) (a : P.Letter i) (b : P.Letter j) :
    ∃ c : P.Letter j, Same (P.atPrime j (a.val * c.val)) (P.atPrime j b.val) := by
  let A := P.atPrime j a.val
  let B := P.atPrime j b.val
  have hu := P.invertible h a
  have ha : A * (A⁻¹ * B) = B := Matrix.mul_nonsing_inv_cancel_left _ _ hu
  have nz : A⁻¹ * B ≠ 0 := by
    intro e
    rw [e,mul_zero] at ha
    exact P.nonzero j _ b.2.1 b.2.2 ha.symm
  have hz : (A⁻¹ * B).det = 0 := by
    rw [Matrix.det_mul,show B.det = 0 by simp [B,P.root],mul_zero]
  obtain ⟨c,hc,_⟩ := P.lines j _ nz hz
  refine ⟨c,?_⟩
  rw [map_mul]
  have hc' := hc.left A
  rw [ha] at hc'
  exact hc'

/-- Use the same formula for a retained transverse slot. At the
moving slot itself the outgoing letter is replaced by its adjugate. -/
def move (a : P.Letter i) (b : P.Letter j) : P.Letter j := by
  classical
  exact if h : i ≠ j then (P.move_exists h a b).choose else P.back b

theorem moved (h : i ≠ j) (a : P.Letter i) (b : P.Letter j) :
    Same (P.atPrime j (a.val * (P.move a b).val)) (P.atPrime j b.val) := by
  classical
  rw [move,dite_eq_left h]
  exact (P.move_exists h a b).choose_spec

@[simp] theorem own (a b : P.Letter i) : P.move a b = P.back b := by
  classical
  simp [move]

theorem unique_move (h : i ≠ j) (a : P.Letter i) (b c : P.Letter j)
    (e : Same (P.atPrime j (a.val * c.val)) (P.atPrime j b.val)) : P.move a b = c := by
  have he := (P.moved h a b).trans e.symm
  rw [map_mul,map_mul] at he
  exact P.line_unique _ _ (he.cancel (Matrix.nonsing_inv_mul _ (P.invertible h a)))

variable [IsDomain R]

theorem central_cancel (i : D) {X Y : Two R} (e : P.p i • X = P.p i • Y) : X = Y := by
  ext u v
  exact mul_left_cancel₀ (P.nz i) (congrArg (fun A : Two R => A u v) e)

theorem letter_cancel (a : P.Letter i) {X Y : Two R} (e : a.val * X = a.val * Y) : X = Y := by
  have h := congrArg ((P.back a).val * ·) e
  simp only [← Matrix.mul_assoc,P.back_left,Matrix.smul_mul,Matrix.one_mul] at h
  exact P.central_cancel i h

/-- Polynomial two-letter refactorization. The exact divisor is supplied
by the zero reduction of the numerator. The second output letter is forced
by the determinant and the other residue line. -/
theorem square (h : i ≠ j) (a : P.Letter i) (b : P.Letter j) :
    a.val * (P.move a b).val = b.val * (P.move b a).val := by
  let c := P.move a b
  have div : P.atPrime j ((P.back b).val * (a.val * c.val)) = 0 := by
    obtain ⟨V,hV⟩ := (P.moved h a b).1
    rw [map_mul,show P.atPrime j (a.val * c.val) = P.atPrime j b.val * V from hV,
      ← Matrix.mul_assoc,← map_mul,back_left,at_smul,P.root,zero_smul,Matrix.zero_mul]
  obtain ⟨X,gX,hX⟩ := P.divide j _ (P.prod _ _ (P.back b).2.1
    (P.prod _ _ a.2.1 c.2.1)) div
  have he : a.val * c.val = b.val * X := by
    have he := congrArg (b.val * ·) hX
    simp only [← Matrix.mul_assoc,back_right,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul] at he
    exact P.central_cancel j he
  have hd := congrArg Matrix.det he
  rw [det_mul,det_mul,det_letter,det_letter,det_letter,mul_comm] at hd
  let d : P.Letter i := ⟨X,gX,(mul_left_cancel₀ (P.nz j) hd).symm⟩
  have hm : P.move b a = d := by
    apply P.unique_move h.symm
    change Same (P.atPrime i (b.val * X)) _
    rw [← he,map_mul]
    exact Same.of_right _ (Matrix.mul_nonsing_inv _ (P.invertible h.symm c))
  rw [hm]
  exact he

omit [IsDomain R] in
/-- Uniqueness of the moved letter also applies to a square given
with two arbitrary output letters. -/
theorem of_square (h : i ≠ j) (a : P.Letter i) (b c : P.Letter j) (d : P.Letter i)
    (eq : a.val * c.val = b.val * d.val) : P.move a b = c := by
  apply P.unique_move h
  rw [eq,map_mul]
  exact Same.of_right _ (Matrix.mul_nonsing_inv _ (P.invertible h d))

theorem reverse_square (h : i ≠ j) (a : P.Letter i) (b : P.Letter j) :
    (P.back a).val * b.val = (P.move a b).val * (P.back (P.move b a)).val := by
  apply P.letter_cancel a
  rw [← Matrix.mul_assoc,back_right,← Matrix.mul_assoc,P.square h,Matrix.mul_assoc,
    back_right,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]

theorem reverse (a : P.Letter i) (b : P.Letter j) :
    P.move (P.back a) (P.move a b) = b := by
  by_cases e : i = j
  · subst j
    simp
  exact P.of_square e _ _ _ _ (P.reverse_square e a b)

theorem back_corner (h : i ≠ j) (a : P.Letter i) (b : P.Letter j) :
    P.move (P.move a b) (P.back a) = P.back (P.move b a) :=
  P.of_square h.symm _ _ _ _ (P.reverse_square h a b).symm

omit [IsDomain R] in
theorem moved_twice (hi : i ≠ k) (hj : j ≠ k)
    (a : P.Letter i) (b : P.Letter j) (c : P.Letter k) :
    Same (P.atPrime k ((a.val * b.val) * (P.move b (P.move a c)).val))
      (P.atPrime k c.val) := by
  have e := P.moved hj b (P.move a c)
  have f := P.moved hi a c
  rw [map_mul] at f
  rw [Matrix.mul_assoc,map_mul]
  exact (e.left _).trans f

theorem transverse (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k)
    (a : P.Letter i) (b : P.Letter j) (c : P.Letter k) :
    P.move (P.move a b) (P.move a c) = P.move (P.move b a) (P.move b c) := by
  have t := (P.moved_twice hi hj a (P.move a b) c).trans
    (P.moved_twice hj hi b (P.move b a) c).symm
  rw [P.square h,Matrix.mul_assoc, Matrix.mul_assoc, map_mul, map_mul (P.atPrime k) b.val] at t
  have u := t.cancel (Matrix.nonsing_inv_mul _ (P.invertible hj b))
  rw [map_mul,map_mul] at u
  exact P.line_unique _ _ (u.cancel (Matrix.nonsing_inv_mul _ (P.invertible hi (P.move b a))))

end Alphabet

/-- One list of levels. Use S empty for the base. The same root scales
the stationary rows and the steps in the joint walk. -/
structure Levels (P : Alphabet D R) (S : Type) where
  K : S → Type
  field : ∀ l, Field (K l)
  res : ∀ l, R →+* K l
  root : ∀ (_ : D) l, K l
  nz : ∀ i l, root i l ≠ 0
  sq : ∀ i l, root i l ^ 2 = res l (P.p i)

attribute [instance] Levels.field

namespace Levels
variable {S : Type} {P : Alphabet D R} (T : Levels P S) {i j : D}

abbrev Group := ∀ l, Matrix.SpecialLinearGroup (Fin 2) (T.K l)

def tag (a : P.Letter i) : T.Group := fun l =>
  ⟨(T.root i l)⁻¹ • (T.res l).mapMatrix a.val, by
    rw [Matrix.det_smul,← RingHom.map_det,P.det_letter,← T.sq,Fintype.card_fin,inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero _ (T.nz i l))⟩

theorem tag_mul (a : P.Letter i) (b : P.Letter j) (l : S) :
    ((T.tag a * T.tag b) l).val =
      ((T.root i l)⁻¹ * (T.root j l)⁻¹) • (T.res l).mapMatrix (a.val * b.val) := by
  change ((T.root i l)⁻¹ • (T.res l).mapMatrix a.val) *
    ((T.root j l)⁻¹ • (T.res l).mapMatrix b.val) = _
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_mul]

theorem step_back (a : P.Letter i) : T.tag a * T.tag (P.back a) = 1 := by
  funext l
  apply Subtype.ext
  rw [tag_mul,P.back_right,← pow_two,inv_pow,T.sq]
  have h : (T.res l).mapMatrix (P.p i • (1 : Two R)) =
      T.res l (P.p i) • (1 : Two (T.K l)) := by
    conv_rhs => rw [← map_one (T.res l).mapMatrix]
    ext u v
    exact map_mul (T.res l) (P.p i) ((1 : Two R) u v)
  rw [h,smul_smul,← T.sq,inv_mul_cancel₀ (pow_ne_zero _ (T.nz i l)),one_smul]
  rfl

theorem step_square [IsDomain R] (h : i ≠ j) (a : P.Letter i) (b : P.Letter j) :
    T.tag a * T.tag (P.move a b) = T.tag b * T.tag (P.move b a) := by
  funext l
  apply Subtype.ext
  rw [T.tag_mul,T.tag_mul,P.square h,mul_comm (T.root i l)⁻¹]

end Levels

/-- A point of a face. Free choices are the entire vertex and exactly
one letter per active direction. -/
@[ext] structure Point {P : Alphabet D R} {S : Type} (T : Levels P S) (I : Set D) where
  bit : D → Bool
  level : T.Group
  letter : ∀ i : I, P.Letter i.val

namespace Point
variable {S : Type} {P : Alphabet D R} {T : Levels P S} {I J : Set D}

def toggle [DecidableEq D] (i : D) (t : D → Bool) : D → Bool :=
  fun j => if j = i then !(t j) else t j

def flip [DecidableEq D] (i : I) (x : Point T I) : Point T I where
  bit := toggle i.val x.bit
  level := x.level * T.tag (x.letter i)
  letter j := P.move (x.letter i) (x.letter j)

def forget (h : J ⊆ I) (x : Point T I) : Point T J where
  bit := x.bit
  level := x.level
  letter j := x.letter ⟨j.val,h j.property⟩

def deck (u : T.Group) (x : Point T I) : Point T I :=
  { x with level := u * x.level }

variable [DecidableEq D]

theorem forget_flip (h : J ⊆ I) (i : J) (x : Point T I) :
    forget h (flip ⟨i.val,h i.property⟩ x) = flip i (forget h x) := rfl

theorem deck_flip (u : T.Group) (i : I) (x : Point T I) :
    deck u (flip i x) = flip i (deck u x) := by
  exact Point.ext rfl (mul_assoc _ _ _).symm rfl

@[simp] theorem bit_self (i : I) (x : Point T I) : (flip i x).bit i.val = !x.bit i.val := by
  simp [flip,toggle]

theorem bit_ne (i : I) (x : Point T I) {j : D} (h : j ≠ i.val) :
    (flip i x).bit j = x.bit j := by
  simp [flip,toggle,h]

variable [IsDomain R]

@[simp] theorem flip_flip (i : I) (x : Point T I) : flip i (flip i x) = x := by
  apply Point.ext
  · funext j
    by_cases e : j = i.val <;> simp [flip,toggle,e]
  · simp only [flip,P.own,mul_assoc,T.step_back,mul_one]
  · funext j
    simp only [flip,P.own,P.reverse]

theorem flip_comm (i j : I) (x : Point T I) : flip j (flip i x) = flip i (flip j x) := by
  by_cases h : i = j
  · subst j
    rfl
  have h' : i.val ≠ j.val := fun e => h (Subtype.ext e)
  apply Point.ext
  · funext k
    by_cases e : k = i.val
    · subst k
      rw [bit_ne _ _ h',bit_self,bit_self,bit_ne _ _ h']
    by_cases f : k = j.val
    · subst k
      rw [bit_self,bit_ne _ _ h'.symm,bit_ne _ _ h'.symm,bit_self]
    rw [bit_ne _ _ f,bit_ne _ _ e,bit_ne _ _ e,bit_ne _ _ f]
  · simp only [flip,mul_assoc,T.step_square h']
  · funext k
    by_cases e : i = k
    · subst k
      simp only [flip,P.own,P.back_corner h']
    by_cases f : j = k
    · subst k
      simp only [flip,P.own,P.back_corner h'.symm]
    exact P.transverse h' (fun s => e (Subtype.ext s)) (fun s => f (Subtype.ext s)) _ _ (x.letter k)

/-! Canonical corner and restriction. A sweep can contain repetitions.
It is invariant under every direction it visited. Thus neither the
definition of a face nor its charts need a choice of ordering. -/

def aim (z : I → Bool) (i : I) (x : Point T I) : Point T I :=
  if x.bit i.val = z i then x else flip i x

def seek (z : I → Bool) (l : List I) (x : Point T I) : Point T I :=
  l.foldl (fun p i => aim z i p) x

omit [IsDomain R] in
theorem aim_bit (z : I → Bool) (i j : I) (x : Point T I) :
    (aim z i x).bit j.val = if j = i then z j else x.bit j.val := by
  by_cases h : j = i
  · subst j
    simp only [aim,ite_true]
    split
    · assumption
    rw [bit_self]
    cases a : x.bit i.val <;> cases b : z i <;> simp_all
  have e : j.val ≠ i.val := fun e => h (Subtype.ext e)
  rw [ite_eq_right h,aim]
  split
  · rfl
  exact bit_ne i _ e

omit [IsDomain R] in
theorem seek_bit (z : I → Bool) (l : List I) (x : Point T I) (i : I) :
    (seek z l x).bit i.val = if i ∈ l then z i else x.bit i.val := by
  induction l generalizing x with
  | nil => simp [seek]
  | cons j l ih =>
    change (seek z l (aim z j x)).bit i.val = _
    rw [ih,aim_bit]
    by_cases h : i ∈ l <;> simp [h]

omit [IsDomain R] in
theorem seek_off (z : I → Bool) (l : List I) (x : Point T I) {d : D} (hd : d ∉ I) :
    (seek z l x).bit d = x.bit d := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    change (seek z l (aim z j x)).bit d = _
    rw [ih,aim]
    split
    · rfl
    exact bit_ne j _ (by rintro rfl; exact hd j.property)

omit [IsDomain R] in
theorem seek_match (z : I → Bool) (l : List I) (x : Point T I)
    (h : ∀ i, x.bit i.val = z i) : seek z l x = x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change seek z l (aim z j x) = _
    rwa [aim,ite_eq_left (h j)]

theorem aim_flip (z : I → Bool) (i : I) (x : Point T I) :
    aim z i (flip i x) = aim z i x := by
  simp only [aim,bit_self,flip_flip]
  cases x.bit i.val <;> cases z i <;> rfl

theorem aim_other (z : I → Bool) {i j : I} (h : i ≠ j) (x : Point T I) :
    aim z j (flip i x) = flip i (aim z j x) := by
  have e : j.val ≠ i.val := fun e => h (Subtype.ext e.symm)
  simp only [aim,bit_ne i x e]
  split
  · rfl
  exact flip_comm i j x

theorem seek_flip (z : I → Bool) (l : List I) (i : I) (hi : i ∈ l) (x : Point T I) :
    seek z l (flip i x) = seek z l x := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    change seek z l (aim z j (flip i x)) = seek z l (aim z j x)
    by_cases h : i = j
    · subst j
      rw [aim_flip]
    rw [aim_other z h]
    exact ih ((List.mem_cons.mp hi).resolve_left h) _

theorem seek_again (z w : I → Bool) (l r : List I) (h : ∀ i, i ∈ l) (x : Point T I) :
    seek z l (seek w r x) = seek z l x := by
  induction r generalizing x with
  | nil => rfl
  | cons j r ih =>
    change seek z l (seek w r (aim w j x)) = _
    rw [ih,aim]
    split
    · rfl
    exact seek_flip z l j (h j) _

abbrev Face (T : Levels P S) (I : Set D) := {x : Point T I // ∀ i : I, x.bit i.val = false}

variable [Fintype I]

def setBits (z : I → Bool) (x : Point T I) : Point T I := seek z Finset.univ.toList x

omit [IsDomain R] in
@[simp] theorem set_bits (z : I → Bool) (x : Point T I) (i : I) :
    (setBits z x).bit i.val = z i := by simp [setBits,seek_bit]

def base (x : Point T I) : Face T I := ⟨setBits (fun _ => false) x,set_bits _ _⟩

@[simp] theorem base_flip (i : I) (x : Point T I) : base (flip i x) = base x := by
  apply Subtype.ext
  exact seek_flip _ _ _ (by simp) x

theorem set_again (z w : I → Bool) (x : Point T I) : setBits z (setBits w x) = setBits z x :=
  seek_again _ _ _ _ (by simp) _

theorem set_base (z : I → Bool) (x : Point T I) : setBits z (base x).val = setBits z x :=
  set_again z _ _

/-- Choice of an unpointed face and a parity on its active axes
is equivalent to a pointed face. No quotient identification remains. -/
def splitPoint : Point T I ≃ Face T I × (I → Bool) where
  toFun x := (base x, fun i => x.bit i.val)
  invFun p := setBits p.2 p.1.val
  left_inv x := (set_base _ x).trans (seek_match _ _ x (fun _ => rfl))
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) (funext (set_bits _ _))
    exact (set_again (fun _ => false) _ _).trans (seek_match _ _ _ p.1.property)

theorem unique_corner {x y : Point T I} (h : base x = base y)
    (e : ∀ i : I, x.bit i.val = y.bit i.val) : x = y :=
  splitPoint.injective (Prod.ext h (funext e))

end Point

namespace Point
variable {S : Type} {P : Alphabet D R} {T : Levels P S} {I J H : Set D}

/-- With a specified parity (zero on active bits for the unpointed
representative), the type has all group and independent letter choices. -/
abbrev Fibre (T : Levels P S) (I : Set D) (t : D → Bool) := {x : Point T I // x.bit = t}

def describe (t : D → Bool) : Fibre T I t ≃ T.Group × (∀ i : I, P.Letter i.val) where
  toFun p := (p.1.level,p.1.letter)
  invFun y := ⟨⟨t,y.1,y.2⟩,rfl⟩
  left_inv y := Subtype.ext (Point.ext y.property.symm rfl rfl)
  right_inv _ := rfl

/-- At a fixed corner the upper choices are exactly free missing letters. -/
def upper (h : J ⊆ I) (t : D → Bool) :
    Fibre T I t ≃ Fibre T J t × (∀ i : {i : I // i.val ∉ J}, P.Letter i.val.val) := by
  classical
  refine {
    toFun := fun x => (⟨forget h x.val,x.property⟩,fun i => x.val.letter i.val)
    invFun := fun y => ⟨⟨t,y.1.val.level,fun i => if hi : i.val ∈ J then
      y.1.val.letter ⟨i.val,hi⟩ else y.2 ⟨i,hi⟩⟩,rfl⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    apply Subtype.ext
    refine Point.ext x.property.symm rfl ?_
    funext i
    dsimp only [forget]
    split <;> rfl
  · intro y
    refine Prod.ext (Subtype.ext (Point.ext y.1.property.symm rfl ?_)) ?_
    · funext j
      dsimp only [forget]
      rw [dite_eq_left j.property]
    · funext i
      dsimp only
      rw [dite_eq_right i.property]

variable [DecidableEq D] [IsDomain R] [Fintype I] [Fintype J]

theorem base_seek (z : I → Bool) (l : List I) (x : Point T I) :
    base (seek z l x) = base x := Subtype.ext (seek_again _ _ _ _ (by simp) _)

omit [Fintype I] in
theorem base_forget_seek (h : J ⊆ I) (z : I → Bool) (l : List I) (x : Point T I)
    (hz : ∀ i : I, i.val ∉ J → z i = x.bit i.val) :
    base (forget h (seek z l x)) = base (forget h x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change base (forget h (seek z l (aim z i x))) = _
    rw [ih]
    · by_cases hi : i.val ∈ J
      · rw [aim]
        split
        · rfl
        exact base_flip (I := J) ⟨i.val,hi⟩ (forget h x)
      rw [aim,ite_eq_left (hz i hi).symm]
    intro j hj
    rw [aim_bit]
    split
    · rfl
    exact hz j hj

/-- Lower faces can be read at any of their corners. Equality of the
lower representatives is exactly equality of the newly inactive bits
on the same parent, including when the base has several intersections. -/
theorem lower_iff (h : J ⊆ I) (x y : Point T I) (hf : base x = base y) :
    base (forget h x) = base (forget h y) ↔
      ∀ i : I, i.val ∉ J → x.bit i.val = y.bit i.val := by
  constructor
  · intro e i hi
    have he := congrArg (fun f : Face T J => f.val.bit i.val) e
    simp only [base,setBits,seek_off _ _ _ hi] at he
    exact he
  intro he
  let z : I → Bool := fun i => y.bit i.val
  have hs : setBits z x = y := unique_corner (by rw [setBits,base_seek,hf]) (set_bits z x)
  exact (base_forget_seek h z _ x (fun i hi => (he i hi).symm)).symm.trans
    (congrArg (fun q => base (forget h q)) hs)

variable [Fintype H]

omit [Fintype I] in
/-- Restriction in two steps must select the original intermediate
corner, including the bits in J outside H. -/
theorem lower_chain (h : J ⊆ I) (k : H ⊆ J) (x : Point T I) :
    base (forget k (setBits (fun i : J => x.bit i.val) (base (forget h x)).val)) =
      base (forget (k.trans h) x) := by
  rw [set_base,show setBits (fun i : J => x.bit i.val) (forget h x) = forget h x from
    seek_match _ _ _ (fun _ => rfl)]
  rfl

end Point

/-! Projective coordinates. No choice of a generator of the
multiplicative group is needed for the counts. -/
section Projective
variable {F : Type} [Field F]

def column : Option F → Two F
  | none => !![0,0;1,0]
  | some x => !![1,0;x,0]

theorem column_ne (x : Option F) : column x ≠ 0 := by
  cases x with
  | none => exact fun h => one_ne_zero (congrArg (fun A : Two F => A 1 0) h)
  | some x => exact fun h => one_ne_zero (congrArg (fun A : Two F => A 0 0) h)

theorem column_det (x : Option F) : (column x).det = 0 := by
  cases x <;> simp [column,Matrix.det_fin_two]

theorem column_unique {x y : Option F} (e : Same (column x) (column y)) : x = y := by
  obtain ⟨⟨A,hA⟩,⟨B,hB⟩⟩ := e
  have h₁ := congrArg (fun C : Two F => C 0 0) hA
  have h₂ := congrArg (fun C : Two F => C 1 0) hA
  have h₃ := congrArg (fun C : Two F => C 0 0) hB
  cases x <;> cases y <;>
    simp [column,Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂ h₃ ⊢
  rwa [← h₁,mul_one] at h₂

theorem column_exists (A : Two F) (hn : A ≠ 0) (hd : A.det = 0) :
    ∃ x : Option F, Same A (column x) := by
  rw [Matrix.det_fin_two,sub_eq_zero] at hd
  by_cases e : A 0 0 = 0
  · by_cases f : A 0 1 = 0
    · refine ⟨none,⟨!![A 1 0,A 1 1;0,0],?_⟩,?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [column,Matrix.mul_apply,Fin.sum_univ_two,e,f]
      by_cases g : A 1 0 = 0
      · have u : A 1 1 ≠ 0 := by
          intro hu
          apply hn
          ext i j
          fin_cases i <;> fin_cases j <;> simp [e,f,g,hu]
        refine ⟨!![0,0;(A 1 1)⁻¹,0],?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [column,Matrix.mul_apply,Fin.sum_univ_two,e,f,u]
      refine ⟨!![(A 1 0)⁻¹,0;0,0],?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [column,Matrix.mul_apply,Fin.sum_univ_two,e,f,g]
    have he : A 1 0 = 0 := by
      rw [e,zero_mul,eq_comm] at hd
      exact (mul_eq_zero.mp hd).resolve_left f
    refine ⟨some (A 1 1 / A 0 1),⟨A,?_⟩,⟨!![0,0;(A 0 1)⁻¹,0],?_⟩⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [column,Matrix.mul_apply,Fin.sum_univ_two,e,f,he]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [column,Matrix.mul_apply,Fin.sum_univ_two,e,f,div_eq_mul_inv]
  refine ⟨some (A 1 0 / A 0 0),⟨A,?_⟩,⟨!![(A 0 0)⁻¹,0;0,0],?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [column,Matrix.mul_apply,Fin.sum_univ_two,e]
    field_simp
    rw [mul_comm,hd,mul_comm]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [column,Matrix.mul_apply,Fin.sum_univ_two,e,div_eq_mul_inv]

end Projective

namespace Alphabet
variable (P : Alphabet D R) (i : D)

def letter (x : Option (P.k i)) : P.Letter i :=
  (P.lines i _ (column_ne x) (column_det x)).choose

theorem line (x : Option (P.k i)) :
    Same (P.atPrime i (P.letter i x).val) (column x) :=
  (P.lines i _ (column_ne x) (column_det x)).choose_spec.1

def directions : Option (P.k i) ≃ P.Letter i := Equiv.ofBijective (P.letter i) (by
  constructor
  · intro x y h
    have e := P.line i x
    rw [h] at e
    exact column_unique (e.symm.trans (P.line i y))
  intro a
  obtain ⟨x,hx⟩ := column_exists (P.atPrime i a.val) (P.nonzero i _ a.2.1 a.2.2)
    (by simp [P.root])
  exact ⟨x,P.line_unique _ _ ((P.line i x).trans hx.symm)⟩)

theorem directions_card [Finite (P.k i)] :
    Nat.card (P.Letter i) = Nat.card (P.k i) + 1 := by
  let := Fintype.ofFinite (P.k i)
  rw [← Nat.card_congr (P.directions i)]
  simp [Nat.card_eq_fintype_card]

end Alphabet

theorem faces {S : Type} {P : Alphabet D R} (T : Levels P S) (I : Set D)
    [Fintype I] [∀ i, Finite (P.k i)] (t : D → Bool) :
    Nat.card (Point.Fibre T I t) = Nat.card T.Group * ∏ i : I, (Nat.card (P.k i.val) + 1) := by
  rw [Nat.card_congr (Point.describe t),Nat.card_prod,Nat.card_pi (α := I) (β := fun i => P.Letter i.val)]
  simp only [P.directions_card]

namespace Frame
variable {F : Type} [Field F]

/-- One determinant-one frame above each point. Its first column is
exactly the vector in the first column of the projective representative. -/
def basis : Option F → Matrix.SpecialLinearGroup (Fin 2) F
  | none => ⟨!![0,-1;1,0],by simp [Matrix.det_fin_two]⟩
  | some x => ⟨!![1,0;x,1],by simp [Matrix.det_fin_two]⟩

def upper (u : Fˣ) (t : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![(u : F),t;0,↑u⁻¹],by simp [Matrix.det_fin_two]⟩

def assemble (p : Option F × Fˣ × F) := basis p.1 * upper p.2.1 p.2.2

theorem infinity (u : Fˣ) (t : F) :
    (assemble (none,u,t)).val = !![0,-(↑u⁻¹ : F);↑u,t] := by
  change !![(0:F),-1;1,0] * !![(u:F),t;0,↑u⁻¹] = _
  simp

theorem affine (x : F) (u : Fˣ) (t : F) :
    (assemble (some x,u,t)).val = !![(u:F),t;x*(u:F),x*t+↑u⁻¹] := by
  change !![(1:F),0;x,1] * !![(u:F),t;0,↑u⁻¹] = _
  simp

theorem injective : Function.Injective (assemble (F := F)) := by
  rintro ⟨x,u,s⟩ ⟨y,v,t⟩ h
  have e := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) F => g.val) h
  cases x <;> cases y <;> simp only [infinity,affine] at e
  · have hu : (u:F) = v := congrArg (fun C : Two F => C 1 0) e
    have ht : s = t := congrArg (fun C : Two F => C 1 1) e
    rw [Units.ext hu,ht]
  · exact ((Units.ne_zero v) (congrArg (fun C : Two F => C 0 0) e.symm)).elim
  · exact ((Units.ne_zero u) (congrArg (fun C : Two F => C 0 0) e)).elim
  · rename_i x y
    have hu : (u:F) = v := congrArg (fun C : Two F => C 0 0) e
    have ht : s = t := congrArg (fun C : Two F => C 0 1) e
    have hx : x * (u:F) = y * (v:F) := congrArg (fun C : Two F => C 1 0) e
    rw [hu] at hx
    rw [Units.ext hu,ht,mul_right_cancel₀ (Units.ne_zero v) hx]

theorem surjective : Function.Surjective (assemble (F := F)) := by
  intro g
  let A : Two F := g.val
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := (Matrix.det_fin_two A).symm.trans g.2
  by_cases h : A 0 0 = 0
  · have ht : A 1 0 ≠ 0 := by
      intro ht
      simp [h,ht] at hd
    refine ⟨(none,Units.mk0 _ ht,A 1 1),Subtype.ext ?_⟩
    change (assemble _).val = A
    rw [infinity]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
    apply mul_right_cancel₀ ht
    simpa [h,ht] using (congrArg Neg.neg hd).symm
  refine ⟨(some (A 1 0 / A 0 0),Units.mk0 _ h,A 0 1),Subtype.ext ?_⟩
  change (assemble _).val = A
  rw [affine]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h]
  field_simp
  linear_combination -hd

def split : (Option F × Fˣ × F) ≃ Matrix.SpecialLinearGroup (Fin 2) F :=
  Equiv.ofBijective assemble ⟨injective,surjective⟩

theorem card (F : Type) [Field F] [Finite F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = Nat.card F * (Nat.card F ^ 2 - 1) := by
  let := Fintype.ofFinite F
  rw [← Nat.card_congr split,Nat.card_prod,Nat.card_prod,Nat.card_units]
  have h : Nat.card (Option F) = Nat.card F + 1 := by simp [Nat.card_eq_fintype_card]
  rw [h]
  have u : 0 < Nat.card F := Nat.card_pos
  have v : (Nat.card F + 1) * (Nat.card F - 1) = Nat.card F ^ 2 - 1 := by
    rw [Nat.mul_sub, Nat.add_mul,one_mul,mul_one,pow_two]
    omega
  rw [← v]
  ring

end Frame

theorem cover_card {S : Type} {P : Alphabet D R} (T : Levels P S) [Fintype S]
    [∀ l, Finite (T.K l)] :
    Nat.card T.Group = ∏ l, Nat.card (T.K l) * (Nat.card (T.K l) ^ 2 - 1) := by
  unfold Levels.Group
  rw [Nat.card_pi]
  simp only [Frame.card]

section Rank
variable {F : Type} [Field F]

theorem Same.killed {A B : Two F} (h : Same A B) {C : Two F} (e : C * A = 0) :
    C * B = 0 := by
  obtain ⟨M,hM⟩ := h.2
  rw [hM,← Matrix.mul_assoc,e,Matrix.zero_mul]

/-- A nonzero left annihilator specifies at most one image line. -/
theorem kernel_column {A : Two F} (hn : A ≠ 0) {x y : Option F}
    (hx : A * column x = 0) (hy : A * column y = 0) : x = y := by
  by_contra e
  apply hn
  ext i j
  have u := congrArg (fun C : Two F => C i 0) hx
  have v := congrArg (fun C : Two F => C i 0) hy
  cases x <;> cases y <;>
    simp [column,Matrix.mul_apply,Fin.sum_univ_two] at u v e
  · fin_cases j <;> simp_all
  · fin_cases j <;> simp_all
  · rename_i x y
    have h : A i 1 * (x - y) = 0 := by linear_combination u - v
    have hv := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr e)
    fin_cases j <;> simp_all

theorem common_kernel {A B C : Two F} (hn : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (db : B.det = 0) (dc : C.det = 0) (eb : A * B = 0) (ec : A * C = 0) :
    Same B C := by
  obtain ⟨x,hx⟩ := column_exists B hb db
  obtain ⟨y,hy⟩ := column_exists C hc dc
  have e := kernel_column hn (hx.killed eb) (hy.killed ec)
  subst y
  exact hx.trans hy.symm

end Rank

namespace Alphabet
variable (P : Alphabet D R) {i : D}

theorem prime_ne (a : P.Letter i) : P.atPrime i a.val ≠ 0 :=
  P.nonzero i _ a.2.1 a.2.2

theorem starts (a : P.Letter i) (X : Two R) (hn : P.atPrime i (a.val * X) ≠ 0) :
    Same (P.atPrime i (a.val * X)) (P.atPrime i a.val) := by
  have hf : P.atPrime i (P.back a).val * P.atPrime i a.val = 0 := by
    rw [← map_mul,P.back_left,at_smul,P.root,zero_smul]
  apply common_kernel (P.prime_ne (P.back a)) hn
    (P.prime_ne a)
  · simp [det_mul,P.root]
  · simp [P.root]
  · rw [map_mul,← Matrix.mul_assoc,hf,Matrix.zero_mul]
  · exact hf

theorem inverse_iff (a b : P.Letter i) :
    P.atPrime i (a.val * b.val) = 0 ↔ b = P.back a := by
  constructor
  · intro e
    rw [map_mul] at e
    apply P.line_unique
    apply common_kernel (P.prime_ne a) (P.prime_ne b)
      (P.prime_ne (P.back a))
    · simp [P.root]
    · simp [P.root]
    · exact e
    · rw [← map_mul,P.back_right,at_smul,P.root,zero_smul]
  rintro rfl
  rw [P.back_right,at_smul,P.root,zero_smul]

def word (l : List (P.Letter i)) : Two R := (l.map Subtype.val).prod

@[simp] theorem word_nil : P.word ([] : List (P.Letter i)) = 1 := rfl

@[simp] theorem word_cons (a : P.Letter i) (l : List (P.Letter i)) :
    P.word (a::l) = a.val * P.word l := rfl

def Reduced (l : List (P.Letter i)) : Prop := l.IsChain (fun a b => b ≠ P.back a)

/-- Involutive letters use the very same adjacent cancellation rule. -/
theorem reduced_rank (l : List (P.Letter i)) (hr : P.Reduced l) :
    P.atPrime i (P.word l) ≠ 0 := by
  induction l with
  | nil => rw [word_nil,map_one]; exact one_ne_zero
  | cons a l ih =>
    cases l with
    | nil =>
      rw [word_cons,word_nil,Matrix.mul_one]
      exact P.prime_ne a
    | cons b l =>
      have h := List.isChain_cons_cons.mp hr
      have hs := P.starts b (P.word l) (ih h.2)
      intro e
      rw [word_cons,map_mul] at e
      apply h.1
      apply (P.inverse_iff a b).mp
      rw [map_mul]
      exact hs.killed e

theorem reduced_inj [IsDomain R] {l r : List (P.Letter i)}
    (hl : P.Reduced l) (hr : P.Reduced r) (hn : l.length = r.length)
    (he : P.word l = P.word r) : l = r := by
  induction l generalizing r with
  | nil => exact (List.length_eq_zero_iff.mp hn.symm).symm
  | cons a l ih =>
    cases r with
    | nil => simp at hn
    | cons b r =>
      have ha := P.starts a (P.word l) (P.reduced_rank (a::l) hl)
      have hb := P.starts b (P.word r) (P.reduced_rank (b::r) hr)
      rw [word_cons,word_cons] at he
      rw [he] at ha
      have hab := P.line_unique a b (ha.symm.trans hb)
      subst b
      exact congrArg (a :: ·) (ih (List.IsChain.tail hl) (List.IsChain.tail hr)
        (Nat.succ.inj hn) (P.letter_cancel a he))

end Alphabet

namespace Point
variable {S : Type} {P : Alphabet D R} {T : Levels P S} {I J : Set D} [DecidableEq D]

/-- A path records the starting and ending charts, the ordered list of
axes, and the one polynomial product. Each additional crossing takes
its letter in the chart just reached. -/
inductive Path : Point T I → List D → Point T I → Two R → Prop where
  | nil (x) : Path x [] x 1
  | cons {x y : Point T I} (i : I) {l W} : Path (flip i x) l y W →
      Path x (i.val :: l) y ((x.letter i).val * W)

namespace Path
variable {x y : Point T I} {l : List D} {W : Two R}

theorem det (h : Path x l y W) : W.det = (l.map P.p).prod := by
  induction h with
  | nil => simp
  | cons i h ih => simp [Matrix.det_mul,ih]

theorem good (h : Path x l y W) (h₁ : P.good 1) : P.good W := by
  induction h with
  | nil => exact h₁
  | @cons x _ i _ _ _ ih => exact P.prod _ _ (x.letter i).2.1 ih

theorem tail {d : D} (hd : d ∈ I) (h : Path x (d::l) y W) :
    ∃ V, Path (flip ⟨d,hd⟩ x) l y V := by
  cases h with
  | cons i h => exact ⟨_,h⟩

theorem active {d : D} (h : Path x (d::l) y W) : d ∈ I := by
  cases h with
  | cons i _ => exact i.property

theorem first {d : D} (hd : d ∈ I) (h : Path x (d::l) y W) (hn : d ∉ l) :
    Same (P.atPrime d W) (P.atPrime d (x.letter ⟨d,hd⟩).val) := by
  cases h with
  | @cons _ _ i r V h =>
    rw [map_mul]
    have hu : IsUnit (P.atPrime i.val V).det := by
      rw [Alphabet.det_at,h.det,map_list_prod]
      apply isUnit_iff_ne_zero.mpr
      apply List.prod_ne_zero
      intro hz
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      exact P.other (show i.val ≠ j from fun e => hn (e.symm ▸ hj)) he
    exact Same.of_right _ (Matrix.mul_nonsing_inv _ hu)

theorem label (h : Path x l y W) (s : S) :
    ((x.level⁻¹ * y.level) s).val =
      (l.map fun i => (T.root i s)⁻¹).prod • (T.res s).mapMatrix W := by
  induction h with
  | nil => simp
  | @cons x y i l V h ih =>
    have e : x.level⁻¹ * y.level =
        T.tag (x.letter i) * ((flip i x).level⁻¹ * y.level) := by
      simp only [flip,_root_.mul_inv_rev]
      group
    rw [e]
    change ((T.root i.val s)⁻¹ • (T.res s).mapMatrix (x.letter i).val) *
       (((flip i x).level⁻¹ * y.level) s).val = _
    rw [ih,List.map_cons,List.prod_cons,Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_mul]

variable [IsDomain R] [Fintype I]

/-- Start at any specified changed direction by choosing the order of l.
No transitivity of a level group is used. -/
theorem exists_of_bits (hf : base x = base y) (hn : l.Nodup) (hI : ∀ i ∈ l, i ∈ I)
    (hb : ∀ d, d ∈ l ↔ x.bit d ≠ y.bit d) : ∃ W, Path x l y W := by
  induction l generalizing x with
  | nil =>
    have e : x = y := unique_corner hf (fun i => by simpa using (hb i.val).symm)
    subst y
    exact ⟨_,Path.nil _⟩
  | cons d l ih =>
    let i : I := ⟨d,hI d List.mem_cons_self⟩
    obtain ⟨hd,hn⟩ := List.nodup_cons.mp hn
    have hi : base (flip i x) = base y := by rw [base_flip,hf]
    have hh : ∀ u, u ∈ l ↔ (flip i x).bit u ≠ y.bit u := by
      intro u
      by_cases e : u = d
      · subst u
        change d ∈ l ↔ (flip i x).bit i.val ≠ y.bit d
        rw [bit_self]
        have he := (hb d).mp List.mem_cons_self
        change d ∈ l ↔ (!x.bit d) ≠ y.bit d
        cases a : x.bit d <;> cases b : y.bit d <;> simp_all
      rw [bit_ne i x e]
      simpa [e] using hb u
    obtain ⟨W,hW⟩ := ih hi hn (fun j hj => hI j (List.mem_cons_of_mem _ hj)) hh
    exact ⟨_,Path.cons i hW⟩

end Path

/-- This is the arithmetic short-product condition at one new place.
It is needed only upstairs. The empty list is allowed. -/
def Separates (T : Levels P S) (s : S) : Prop :=
  ∀ (l : List D), l.Nodup → ∀ A B : Two R, P.good A → P.good B →
    A.det = (l.map P.p).prod → B.det = (l.map P.p).prod →
    (T.res s).mapMatrix A = (T.res s).mapMatrix B → A = B

variable [Fintype I] [Fintype J]

theorem inactive {x y : Point T I} (h : base x = base y) {i : D} (hi : i ∉ I) :
    x.bit i = y.bit i := by
  have he := congrArg (fun f : Face T I => f.val.bit i) h
  simp only [base,setBits,seek_off _ _ _ hi] at he
  exact he

theorem active_of_change {x y : Point T I} (h : base x = base y) {i : D}
    (hi : x.bit i ≠ y.bit i) : i ∈ I := by
  by_contra e
  exact hi (inactive h e)

omit [Fintype I] [Fintype J] in
/-- If both paths use the same axes in the same order, equal initial
letters on these axes suffice for equality of their final vertices.
The condition is imposed only on these axes. -/
theorem meeting_path {x y : Point T I} {u v : Point T J} {l : List D} {A B : Two R}
    (hx : Path x l y A) (hu : Path u l v B) (e : x.level = u.level)
    (hm : ∀ d ∈ l, ∀ (hd : d ∈ I) (hd' : d ∈ J),
        x.letter ⟨d,hd⟩ = u.letter ⟨d,hd'⟩) : y.level = v.level := by
  induction hx generalizing u B with
  | nil => cases hu; exact e
  | @cons x y i l W _ ih =>
    let j : J := ⟨i.val,hu.active⟩
    obtain ⟨V,hV⟩ := hu.tail j.property
    have hi : x.letter i = u.letter j := hm _ List.mem_cons_self _ _
    apply ih hV
    · simp only [flip,e,hi]
    intro d hd hd₁ hd₂
    simp only [flip,hi,hm d (List.mem_cons_of_mem _ hd) hd₁ hd₂]

variable [IsDomain R]

/-- Two cubes based at the same vertex. Among all pairs of their
corners with the same parity the common ones form exactly the subcube
on the matching starting lines. -/
theorem common [Fintype D] {s : S} (sep : Separates T s) (h₁ : P.good 1)
    {x y : Point T I} {u v : Point T J} (hx : base x = base y) (hu : base u = base v)
    (hbit : x.bit = u.bit) (he : x.level = u.level) (hend : y.bit = v.bit) :
    y.level = v.level ↔ ∀ d, x.bit d ≠ y.bit d → ∀ (hi : d ∈ I) (hj : d ∈ J),
      x.letter ⟨d,hi⟩ = u.letter ⟨d,hj⟩ := by
  let c := Finset.univ.filter (fun d => x.bit d ≠ y.bit d)
  have hc : ∀ d, d ∈ c ↔ x.bit d ≠ y.bit d := by simp [c]
  have hp : ∀ l : List D, l.Nodup → (∀ d, d ∈ l ↔ d ∈ c) →
      ∃ A B : Two R, Path x l y A ∧ Path u l v B := by
    intro l hn hl
    have h : ∀ d, d ∈ l ↔ x.bit d ≠ y.bit d := fun d => (hl d).trans (hc d)
    obtain ⟨A,hA⟩ := Path.exists_of_bits hx hn
      (fun d hd => active_of_change hx ((h d).mp hd)) h
    rw [hbit,hend] at h
    obtain ⟨B,hB⟩ := Path.exists_of_bits hu hn
      (fun d hd => active_of_change hu ((h d).mp hd)) h
    exact ⟨A,B,hA,hB⟩
  constructor
  · intro ev d hd hi hj
    let r := (c.erase d).toList
    have hdn : d ∉ r := by simp [r]
    have hn : (d::r).Nodup := List.nodup_cons.mpr ⟨hdn,Finset.nodup_toList _⟩
    have hr : ∀ j, j ∈ d::r ↔ j ∈ c := by
      intro j
      by_cases e : j = d
      · subst j
        simp [hc,hd]
      simp [r,e]
    obtain ⟨A,B,hA,hB⟩ := hp _ hn hr
    have e : A = B := by
      apply sep _ hn _ _ (hA.good h₁) (hB.good h₁) hA.det hB.det
      have a := hA.label s
      rw [he,ev,hB.label] at a
      have nz : ((d::r).map fun i => (T.root i s)⁻¹).prod ≠ 0 := by
        apply List.prod_ne_zero
        simp [T.nz, Ne.symm (T.nz d s)]
      ext i j
      exact mul_left_cancel₀ nz (congrArg (fun M : Two (T.K s) => M i j) a.symm)
    have h := hA.first hi hdn
    rw [e] at h
    exact P.line_unique _ _ (h.symm.trans (hB.first hj hdn))
  intro hm
  obtain ⟨A,B,hA,hB⟩ := hp c.toList c.nodup_toList (by simp)
  exact meeting_path hA hB he (fun d h => hm d ((hc d).mp (Finset.mem_toList.mp h)))

end Point

/-! ## C4. Coordinate changes on the same squares

Write the inverse of B directly as diag(d,1), where d is the
product of the selected primes other than i. This expression introduces
no division by the local uniformizer. -/
namespace Chart
variable {F : Type} [Field F] {P : Alphabet D R} {i j k : D}
  [DecidableEq D] [Fintype D]

section Diagonal
variable {F : Type} [CommRing F]

def diag (u : F) : Two F := !![u,0;0,1]

@[simp] theorem diag_one : diag (1 : F) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

@[simp] theorem diag_mul (u v : F) : diag u * diag v = diag (u*v) := by
  simp [diag]

@[simp] theorem diag_det (u : F) : (diag u).det = u := by simp [diag,Matrix.det_fin_two]

end Diagonal

structure Place (P : Alphabet D R) (F : Type) [Field F] where
  f : R →+* F
  nz : ∀ j, f (P.p j) ≠ 0

namespace Place
variable (c : Place P F)

def s (t : D → Bool) (j : D) := if t j then c.f (P.p j) else 1

def den (i : D) (t : D → Bool) := ∏ j ∈ Finset.univ.erase i, c.s t j

omit [DecidableEq D] [Fintype D] in
theorem s_ne (t : D → Bool) (j : D) : c.s t j ≠ 0 := by
  unfold s
  split
  · exact c.nz j
  · exact one_ne_zero

theorem den_ne (i : D) (t : D → Bool) : c.den i t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => c.s_ne t j)

omit [Fintype D] in
theorem opposite (j : D) (t : D → Bool) :
    c.s t j * c.s (Point.toggle j t) j = c.f (P.p j) := by
  cases h : t j <;> simp [s,Point.toggle,h]

omit [Fintype D] in
theorem unchanged (h : i ≠ j) (t : D → Bool) :
    c.s (Point.toggle i t) j = c.s t j := by simp [s,Point.toggle,h.symm]

theorem den_same (i : D) (t : D → Bool) : c.den i (Point.toggle i t) = c.den i t := by
  apply Finset.prod_congr rfl
  intro j hj
  exact c.unchanged (Finset.mem_erase.mp hj).1.symm _

theorem den_other (h : i ≠ j) (t : D → Bool) :
    c.s t j * c.den i (Point.toggle j t) = c.s (Point.toggle j t) j * c.den i t := by
  let l := (Finset.univ : Finset D).erase i
  have hj : j ∈ l := Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
  have he : ∏ k ∈ l.erase j, c.s (Point.toggle j t) k = ∏ k ∈ l.erase j, c.s t k := by
    apply Finset.prod_congr rfl
    intro k hk
    exact c.unchanged (Finset.mem_erase.mp hk).1.symm _
  unfold den
  rw [← Finset.mul_prod_erase l (c.s _ ) hj,← Finset.mul_prod_erase l (c.s t) hj,he,mul_left_comm]

/-- From the far endpoint back to the starting chart. -/
def U (i : D) (t : D → Bool) (a : P.Letter j) : Two F :=
  diag (c.den i t) * ((c.s t j)⁻¹ • c.f.mapMatrix a.val) *
    diag (c.den i (Point.toggle j t))⁻¹

theorem two (i : D) (t : D → Bool) (a : P.Letter j) (b : P.Letter k) :
    c.U i t a * c.U i (Point.toggle j t) b =
      diag (c.den i t) * ((c.s t j * c.s (Point.toggle j t) k)⁻¹ •
        c.f.mapMatrix (a.val * b.val)) * diag (c.den i (Point.toggle k (Point.toggle j t)))⁻¹ := by
  unfold U
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (diag (c.den i (Point.toggle j t))⁻¹) (diag _),diag_mul,
    inv_mul_cancel₀ (c.den_ne _ _),diag_one,Matrix.mul_one]
  simp only [Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv,map_mul]
  rw [mul_comm (c.s t j)⁻¹]

omit [Fintype D] in
@[simp] theorem toggle_twice (j : D) (t : D → Bool) : Point.toggle j (Point.toggle j t) = t := by
  funext u
  by_cases h : u = j <;> simp [Point.toggle,h]

omit [Fintype D] in
theorem toggle_comm (j k : D) (t : D → Bool) :
    Point.toggle k (Point.toggle j t) = Point.toggle j (Point.toggle k t) := by
  funext u
  by_cases h : u = j <;> by_cases g : u = k <;> simp [Point.toggle,h,g] <;> simp_all

theorem reverse (i : D) (t : D → Bool) (a : P.Letter j) :
    c.U i t a * c.U i (Point.toggle j t) (P.back a) = 1 := by
  rw [two,opposite,P.back_right,toggle_twice]
  have e : c.f.mapMatrix (P.p j • (1 : Two R)) = c.f (P.p j) • (1 : Two F) := by
    conv_rhs => rw [← map_one c.f.mapMatrix]
    ext u v
    exact map_mul c.f _ ((1 : Two R) u v)
  rw [e,smul_smul,inv_mul_cancel₀ (c.nz _),one_smul,Matrix.mul_one,
    diag_mul,mul_inv_cancel₀ (c.den_ne _ _),diag_one]

theorem square [IsDomain R] (i : D) (t : D → Bool) (h : j ≠ k)
    (a : P.Letter j) (b : P.Letter k) :
    c.U i t a * c.U i (Point.toggle j t) (P.move a b) =
      c.U i t b * c.U i (Point.toggle k t) (P.move b a) := by
  rw [two,two,P.square h,c.unchanged h,c.unchanged h.symm,
    mul_comm (c.s t j),toggle_comm j k]

theorem det_U (i : D) (t : D → Bool) (a : P.Letter j) :
    (c.U i t a).det = c.den i t * ((c.s t j)⁻¹ ^ 2 * c.f (P.p j)) *
      (c.den i (Point.toggle j t))⁻¹ := by
  rw [U,Matrix.det_mul,Matrix.det_mul,diag_det,diag_det,det_smul,Fintype.card_fin,
    ← RingHom.map_det,P.det_letter]

theorem det_other (h : i ≠ j) (t : D → Bool) (a : P.Letter j) : (c.U i t a).det = 1 := by
  rw [det_U,← c.opposite j t]
  have h₁ := c.s_ne t j
  have h₂ := c.den_ne i (Point.toggle j t)
  field_simp
  exact (mul_comm _ _).trans (c.den_other h t).symm

theorem det_here (t : D → Bool) (a : P.Letter i) (h : t i = false) :
    (c.U i t a).det = c.f (P.p i) := by
  rw [det_U,den_same,show c.s t i = 1 by simp [s,h]]
  have h₀ := c.den_ne i t
  field_simp

end Place
end Chart

namespace Chart

variable {F O k : Type} [Field F] [CommRing O] [Field k] {P : Alphabet D R}

theorem map_diag (f : O →+* F) (r : O) :
    f.mapMatrix (diag r) = diag (f r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem map_scale (f : O →+* F) (r : O) (X : Two O) :
    f.mapMatrix (r • X) = f r • f.mapMatrix X := by
  ext i j
  exact map_mul f r (X i j)

/-- The local ring maps into the common rational function field and
onto the chosen walking residue. Only the kernel condition will be
used for division in the opposite slot. -/
structure Local (c : Place P F) (i : D) (O : Type) [CommRing O] where
  f : R →+* O
  emb : O →+* F
  inj : Function.Injective emb
  res : O →+* P.k i
  rational : ∀ r, emb (f r) = c.f r
  reduce : ∀ r, res (f r) = P.red i r
  other : ∀ j, i ≠ j → IsUnit (f (P.p j))
  ker : ∀ a, res a = 0 → f (P.p i) ∣ a

namespace Local
variable {c : Place P F} {i j : D} (o : Local c i O) [DecidableEq D] [Fintype D]

def scale (t : D → Bool) (j : D) : Oˣ :=
  if h : i ≠ j ∧ t j = true then (o.other j h.1).unit else 1

def d (t : D → Bool) : Oˣ := ∏ j ∈ Finset.univ.erase i, o.scale t j

def integral (t : D → Bool) (a : P.Letter j) : Two O :=
  diag (o.d t : O) * ((↑(o.scale t j)⁻¹ : O) • o.f.mapMatrix a.val) *
    diag (↑(o.d (Point.toggle j t))⁻¹ : O)

omit [Fintype D] in
theorem scale_eq (t : D → Bool) (hj : i ≠ j ∨ t j = false) :
    o.emb (o.scale t j) = c.s t j := by
  by_cases e : i = j
  · have he := hj.resolve_left (not_not.mpr e)
    simp [scale,Place.s,e,he]
  cases h : t j <;> simp [scale,Place.s,e,h,o.rational]

theorem d_eq (t : D → Bool) : o.emb (o.d t) = c.den i t := by
  rw [d,Units.coe_prod,map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  exact o.scale_eq t (Or.inl (Finset.mem_erase.mp hj).1.symm)

omit [Fintype D] [DecidableEq D] in
theorem map_f (X : Two R) : o.emb.mapMatrix (o.f.mapMatrix X) = c.f.mapMatrix X := by
  ext u v
  exact o.rational _

omit [Fintype D] [DecidableEq D] in
theorem res_f (X : Two R) : o.res.mapMatrix (o.f.mapMatrix X) = P.atPrime i X := by
  ext u v
  exact o.reduce _

/-- The field expression (4A.3) is regular both ways along transverse
edges and in the positive orientation in the distinguished direction. -/
theorem regular (t : D → Bool) (a : P.Letter j) (hj : i ≠ j ∨ t j = false) :
    o.emb.mapMatrix (o.integral t a) = c.U i t a := by
  have hv : ∀ u : Oˣ, o.emb (↑u⁻¹ : O) = (o.emb u)⁻¹ := by
    intro u
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,Units.inv_mul,map_one]
  rw [integral,Place.U,map_mul,map_mul,map_diag,map_diag,map_scale,hv,hv,
    d_eq,d_eq,scale_eq _ _ hj,map_f]

theorem det_transverse (t : D → Bool) (a : P.Letter j) (h : i ≠ j) :
    (o.integral t a).det = 1 := by
  apply o.inj
  rw [RingHom.map_det,regular _ _ _ (Or.inl h),Place.det_other _ h,map_one]

theorem det_edge (t : D → Bool) (a : P.Letter i) (h : t i = false) :
    (o.integral t a).det = o.f (P.p i) := by
  apply o.inj
  rw [RingHom.map_det,regular _ _ _ (Or.inr h),Place.det_here _ _ _ h,rational]

/-- Incident line in the row basis of this vertex. -/
def incident (t : D → Bool) (a : P.Letter i) : Two (P.k i) :=
  diag (o.res (o.d t)) * P.atPrime i a.val

theorem reduce_edge (t : D → Bool) (a : P.Letter i) :
    Same (o.res.mapMatrix (o.integral t a)) (o.incident t a) := by
  simp only [integral,map_mul,map_diag,res_f,incident,
    show o.scale t i = 1 by simp [scale],inv_one,Units.val_one,one_smul]
  apply Same.of_right _ (C := diag (o.res (o.d (Point.toggle i t))))
  rw [diag_mul,← map_mul,Units.inv_mul,map_one,diag_one]

theorem carry_line (t : D → Bool) (a : P.Letter j) (b : P.Letter i) (h : i ≠ j) :
    Same (o.res.mapMatrix (o.integral t a) *
      o.incident (Point.toggle j t) (P.move a b)) (o.incident t b) := by
  simp only [integral,map_mul,map_diag,map_scale,res_f,incident]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (diag _) (diag _), diag_mul,
    ← map_mul,Units.inv_mul,map_one,diag_one,Matrix.mul_one,
    Matrix.mul_assoc,Matrix.smul_mul,← map_mul]
  have e := P.moved h.symm a b
  apply Same.left
  apply Same.trans _ e
  let X := P.atPrime i (a.val * (P.move a b).val)
  let u := o.scale t j
  exact ⟨⟨o.res (↑u⁻¹ : O) • 1,by rw [Matrix.mul_smul,Matrix.mul_one]⟩,
    ⟨o.res u • 1,by rw [Matrix.mul_smul,Matrix.mul_one,smul_smul,← map_mul,
      Units.mul_inv,map_one,one_smul]⟩⟩

end Local
end Chart

namespace Chart

variable {F O : Type} [Field F] [CommRing O] {P : Alphabet D R}

def exchange (p : O) : Two O := !![0,1;p,0]

@[simp] theorem exchange_square (p : O) : exchange p * exchange p = p • (1 : Two O) := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [exchange]

@[simp] theorem exchange_det [CharP O 2] (p : O) : (exchange p).det = p := by
  simp [exchange,Matrix.det_fin_two,CharTwo.neg_eq]

theorem cross_first (p : O) (A : Two O) (u : Fin 2) :
    (A * exchange p) u 0 = p * A u 1 := by
  simp [exchange,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

theorem cross_second (p : O) (A : Two O) (u : Fin 2) :
    (A * exchange p) u 1 = A u 0 := by simp [exchange,Matrix.mul_apply,Fin.sum_univ_two]

namespace Local
variable {c : Place P F} {i : D} (o : Local c i O)

def pi := o.f (P.p i)

theorem pi_ne : o.pi ≠ 0 := by
  intro h
  have e : o.emb (o.f (P.p i)) = 0 := by rw [show o.f (P.p i) = 0 from h,map_zero]
  rw [rational] at e
  exact c.nz i e

theorem pi_root : o.res o.pi = 0 := by rw [pi,reduce,P.root]

theorem divide {X : Two O} (h : o.res.mapMatrix X = 0) : ∃ Y : Two O, X = o.pi • Y := by
  have e : ∀ u v, ∃ y, X u v = o.pi * y :=
    fun u v => o.ker _ (congrArg (fun A : Two (P.k i) => A u v) h)
  choose Y hY using e
  exact ⟨Matrix.of Y,Matrix.ext hY⟩

variable [IsDomain O]

theorem cancel {X Y : Two O} (e : o.pi • X = o.pi • Y) : X = Y := by
  ext u v
  exact mul_left_cancel₀ o.pi_ne (congrArg (fun M : Two O => M u v) e)

theorem undo {A X Y : Two O} (hd : A.det = o.pi) (hXY : A * X = A * Y) : X = Y := by
  have h := congrArg (A.adjugate * ·) hXY
  simp only [← Matrix.mul_assoc,adjugate_mul,hd,Matrix.smul_mul,Matrix.one_mul] at h
  exact o.cancel h

/-- The polar column of an adapted pair after reduction must belong
to the actual edge line. This convention puts the first column in
the second slot and discards the uniformizer multiple. -/
def Adapted (A : Two O) (B : Matrix.SpecialLinearGroup (Fin 2) O) : Prop :=
  Same (o.res.mapMatrix (B.val * exchange o.pi)) (o.res.mapMatrix A)

/-- Formula (4A.4) over the local ring. The output is uniquely
determined at full precision. Multiplication by the reverse polynomial
interchanges exactly the same frames. -/
theorem opposite [CharP O 2] {A : Two O} (ha : A.det = o.pi)
    (B : Matrix.SpecialLinearGroup (Fin 2) O) (hb : o.Adapted A B) :
    ∃! C : Matrix.SpecialLinearGroup (Fin 2) O,
      A * C.val = B.val * exchange o.pi ∧
      A.adjugate * B.val = C.val * exchange o.pi ∧ o.Adapted A.adjugate C := by
  have he : o.res.mapMatrix A.adjugate * o.res.mapMatrix A = 0 := by
    rw [← map_mul,adjugate_mul,ha,map_scale,pi_root,zero_smul]
  have hd : o.res.mapMatrix (A.adjugate * (B.val * exchange o.pi)) = 0 := by
    rw [map_mul]
    exact Same.killed (Same.symm hb) he
  obtain ⟨X,hX⟩ := o.divide hd
  have hf : A * X = B.val * exchange o.pi := by
    have e := congrArg (A * ·) hX
    rw [← Matrix.mul_assoc,mul_adjugate,ha,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul] at e
    exact o.cancel e.symm
  have hx : X.det = 1 := by
    have h := congrArg Matrix.det hf
    rw [Matrix.det_mul,Matrix.det_mul,ha,B.property,exchange_det,one_mul] at h
    exact mul_left_cancel₀ o.pi_ne (h.trans (mul_one _).symm)
  have hr : A.adjugate * B.val = X * exchange o.pi := by
    have h := congrArg (· * exchange o.pi) hX
    simp only [Matrix.mul_assoc,exchange_square,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at h
    exact o.cancel h
  refine ⟨⟨X,hx⟩,⟨hf,hr,?_⟩,?_⟩
  · change Same (o.res.mapMatrix (X * exchange o.pi)) _
    rw [← hr,map_mul]
    apply Same.of_right _ (C := o.res.mapMatrix B.val.adjugate)
    rw [← map_mul,mul_adjugate,B.property,one_smul,map_one]
  intro C hC
  exact Subtype.ext (o.undo ha (hC.1.trans hf.symm))

end Local
end Chart

namespace Chart
variable {F O : Type} [Field F] [CommRing O] {P : Alphabet D R} {i : D}

namespace Place
variable [DecidableEq D] [Fintype D] (c : Place P F)

theorem den_zero (i : D) : c.den i (fun _ => false) = 1 := by simp [den,s]

theorem zero_edge (a : P.Letter i) :
    c.U i (fun _ => false) a = c.f.mapMatrix a.val := by
  rw [U,den_same,den_zero]
  simp [s]

/-- After multiplication by the reverse letter the other walking
charts are fixed across the star. The case j = i also holds. -/
theorem fixed (j : D) (a : P.Letter i) :
    c.f.mapMatrix (P.back a).val * c.U j (fun _ => false) a =
      c.f (P.p i) • diag (c.den j (Point.toggle i (fun _ => false)))⁻¹ := by
  rw [U,den_zero,diag_one,Matrix.one_mul,show c.s (fun _ => false) i = 1 by simp [s],
    inv_one,one_smul,← Matrix.mul_assoc,← map_mul,P.back_left,map_scale,map_one,
    Matrix.smul_mul,Matrix.one_mul]

end Place

namespace Local
variable {c : Place P F} (o : Local c i O)

theorem zero_edge [DecidableEq D] [Fintype D] (a : P.Letter i) :
    o.integral (fun _ => false) a = o.f.mapMatrix a.val := by
  have h := o.regular (fun _ => false) a (Or.inr rfl)
  rw [Place.zero_edge,← o.map_f] at h
  ext u v
  exact o.inj (congrArg (fun M : Two F => M u v) h)

/-- Given the adapted pair at eᵢ, solve for the original pair.
These are the two column identities of Y3 before truncation. -/
theorem original [IsDomain O] [CharP O 2] (a : P.Letter i)
    (B' : Matrix.SpecialLinearGroup (Fin 2) O)
    (hb : o.Adapted (o.f.mapMatrix (P.back a).val) B') :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) O, o.Adapted (o.f.mapMatrix a.val) B ∧
      o.f.mapMatrix a.val * B'.val = B.val * exchange o.pi ∧
      o.f.mapMatrix (P.back a).val * B.val = B'.val * exchange o.pi ∧
      ∀ u, (o.f.mapMatrix (P.back a).val * B.val) u 0 = o.pi * B' u 1 ∧
        (o.f.mapMatrix (P.back a).val * B.val) u 1 = B' u 0 := by
  have hd : (o.f.mapMatrix (P.back a).val).det = o.pi := by
    rw [← RingHom.map_det,P.det_letter]; rfl
  obtain ⟨B,⟨h1,h2,h3⟩,_⟩ := o.opposite hd B' hb
  have he : (o.f.mapMatrix (P.back a).val).adjugate = o.f.mapMatrix a.val := by
    rw [← RingHom.map_adjugate]
    exact congrArg (fun b : P.Letter i => o.f.mapMatrix b.val) (P.back_back a)
  rw [he] at h2 h3
  refine ⟨B,h3,h2,h1,?_⟩
  intro u
  rw [h1,cross_first,cross_second]
  exact ⟨rfl,rfl⟩

end Local
end Chart

namespace Levels
variable {S : Type} {P : Alphabet D R} (T : Levels P S) {i : D}

/-- Each stationary input, including any predetermined S(z) change,
uses the very label that the walk updates. This holds for a block of
several columns at once. -/
theorem stationary (a : P.Letter i) (g : T.Group) (l : S)
    {B : Type} (X : Matrix (Fin 2) B (T.K l)) :
    (T.res l).mapMatrix (P.back a).val * ((g⁻¹ l).val * X) =
      T.root i l • (((g * T.tag a)⁻¹ l).val * X) := by
  have h : (T.tag a)⁻¹ = T.tag (P.back a) := inv_eq_of_mul_eq_one_right (T.step_back a)
  rw [_root_.mul_inv_rev,h]
  change _ = T.root i l • ((((T.root i l)⁻¹ • (T.res l).mapMatrix (P.back a).val) *
    (g⁻¹ l).val) * X)
  rw [Matrix.smul_mul,Matrix.smul_mul,smul_smul,mul_inv_cancel₀ (T.nz _ _),
    one_smul,Matrix.mul_assoc]

end Levels

/-! ## Comparison of two pole flags

The raw square presentations may both be singular. All determinant
changes below are multiplications. Cancellation is confined to explicit
units in the adapted frames or the missing-coordinate minor.
-/
namespace Volume

variable {F A B H : Type} [Field F]

def par (n : ℕ) : Fin 2 := ⟨n%2,by omega⟩

/-- The first 2d columns supply the missing basis. The following n
columns are the products by the matrix polynomial with coefficients c.
Use the order which stops at the first vector for odd n. -/
def flag (d n : ℕ) (c : ℕ → Two F) : Matrix (Fin (2*d+n)) (Fin (2*d+n)) F :=
  Matrix.of fun i j =>
    if j.val < 2*d then (if i = j then 1 else 0)
    else if (j.val-2*d)/2 ≤ i.val/2 then
      c (i.val/2-(j.val-2*d)/2) (par i.val) (par (j.val-2*d))
    else 0

theorem flag_det (d n : ℕ) (c : ℕ → Two F)
    (hi : ∀ k, d < k → c k = 0) (hdiag : ∀ i, c d i i = 1) (hoff : c d 1 0 = 0) :
    (flag d n c).det = 1 := by
  have h : (flag d n c).IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    simp only [flag,of_apply]
    split
    · rw [ite_eq_right (show i ≠ j from by omega)]
    rename_i hj
    rw [ite_eq_left (show (j.val-2*d)/2 ≤ i.val/2 by omega)]
    by_cases e : d < i.val/2-(j.val-2*d)/2
    · rw [hi _ e]; rfl
    have h₁ : par i.val = 1 := Fin.ext (by simp [par]; omega)
    have h₀ : par (j.val-2*d) = 0 := Fin.ext (by simp [par]; omega)
    rw [show i.val/2-(j.val-2*d)/2 = d by omega,h₁,h₀,hoff]
  rw [Matrix.det_of_isUpperTriangular h]
  apply Finset.prod_eq_one
  intro i _
  simp only [flag,of_apply,ite_true]
  split
  · rfl
  rw [ite_eq_left (show (i.val-2*d)/2 ≤ i.val/2 by omega),
    show i.val/2-(i.val-2*d)/2 = d by omega,
    show par (i.val-2*d) = par i.val from Fin.ext (by simp [par]; omega),hdiag]

section Change
variable [Fintype A] [Fintype B] [Fintype H] [DecidableEq A] [DecidableEq B] [DecidableEq H]

abbrev Big (A B H F : Type) := Matrix (A ⊕ B ⊕ H) (A ⊕ B ⊕ H) F

def three (C : Matrix A A F) (S : Matrix B B F)
    (L : Matrix (B ⊕ H) A F) (E : Matrix H B F) : Big A B H F :=
  Matrix.fromBlocks C 0 L (Matrix.fromBlocks S 0 E 1)

/-- C2 in the common order. L and E allow every discarded Laurent
coefficient and every choice of lift of an old column in the new rows. -/
theorem change (C : Matrix A A F) (S : Matrix B B F)
    (T U M : Big A B H F) (L : Matrix (B ⊕ H) A F) (E : Matrix H B F)
    (hU : U.det = 1) (h : T * U = M * three C S L E) :
    T.det = M.det * C.det * S.det := by
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_mul,hU,mul_one,three,det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₁₂,det_one,mul_one,← mul_assoc] at e
  exact e

end Change

variable [CharP F 2]

theorem perm (σ : Equiv.Perm A) (M : Matrix A A F) [Fintype A] [DecidableEq A] :
    (M.submatrix σ id).det = M.det := by
  rw [Matrix.det_permute]
  rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h | h <;>
    simp [h,CharTwo.neg_eq]

omit [CharP F 2] in
/-- Pairing the two comparisons uses only the cubic norm of the
missing minor. The source determinants may vanish independently. -/
theorem paired {s₀ s₁ t₀ t₁ γ₀ γ₁ b₀ b₁ δ : F}
    (h₀ : t₀ = b₀ * γ₀ * s₀) (h₁ : t₁ = b₁ * γ₁ * s₁)
    (hn : γ₀ ≠ 0) (hc : γ₀ ^ 4 = γ₀) (hs : γ₁ = δ * γ₀ ^ 2) :
    t₀ * t₁ = δ * b₀ * b₁ * (s₀ * s₁) := by
  have hu : γ₀ ^ 3 = 1 := mul_left_cancel₀ hn (by rw [← pow_succ',hc,mul_one])
  rw [h₀,h₁,hs]
  calc
    _ = δ * b₀ * b₁ * (s₀ * s₁) * γ₀ ^ 3 := by ring
    _ = _ := by rw [hu,mul_one]


abbrev Nodes (d : ℕ) := Fin d ⊕ Fin d

/-- The components u,v already include division by fᵢ. Use one orbit
of simple roots and one transported direction in both orders. -/
structure Orbit (F : Type) [Field F] (d : ℕ) where
  σ : Equiv.Perm (Nodes d)
  y : Nodes d → F
  u : Nodes d → F
  v : Nodes d → F
  r : Nodes d → F
  inj : Function.Injective y
  nz : ∀ i, y i ≠ 0
  line : ∀ i, u i ≠ 0 ∨ v i ≠ 0
  unit : ∀ i, r i ≠ 0
  root : ∀ i, y (σ i) = y i ^ 2
  first : ∀ i, u (σ i) * r i = v i ^ 2
  second : ∀ i, v (σ i) * r i = y (σ i) * u i ^ 2
  alternate : ∀ i, r (σ i) * r i ^ 2 = y (σ (σ i))

namespace Orbit
variable {d : ℕ} (p : Orbit F d)

/-- First column in each pair is the one permitted at an odd stop.
The two summands remember parity, independently of their index order. -/
def C₀ : Matrix (Nodes d) (Nodes d) F :=
  Matrix.of fun i j => Sum.elim (fun n : Fin d => p.u i * p.y i ^ n.val)
    (fun n : Fin d => p.v i * p.y i ^ n.val) j

def C₁ : Matrix (Nodes d) (Nodes d) F :=
  Matrix.of fun i j => Sum.elim (fun n : Fin d => p.v i * p.y i ^ n.val)
    (fun n : Fin d => p.u i * p.y i ^ (n.val+1)) j

def ratio (i : Nodes d) := p.y (p.σ i) / p.r i

omit [CharP F 2] in
theorem fourth (i : Nodes d) :
    p.u (p.σ (p.σ i)) = p.u i ^ 4 ∧ p.v (p.σ (p.σ i)) = p.v i ^ 4 := by
  have e := p.alternate i
  constructor
  · apply mul_right_cancel₀ (p.nz (p.σ (p.σ i)))
    calc
      _ = p.u (p.σ (p.σ i)) * (p.r (p.σ i) * p.r i ^ 2) := by rw [e]
      _ = (p.v (p.σ i) * p.r i)^2 := by rw [← mul_assoc,p.first,mul_pow]
      _ = _ := by rw [p.second,p.root (p.σ i)]; ring
  apply mul_right_cancel₀ (p.nz (p.σ (p.σ i)))
  calc
    _ = p.v (p.σ (p.σ i)) * (p.r (p.σ i) * p.r i ^ 2) := by rw [e]
    _ = p.y (p.σ (p.σ i)) * (p.u (p.σ i) * p.r i)^2 := by
      rw [← mul_assoc,p.second,mul_pow,mul_assoc]
    _ = _ := by rw [p.first]; ring

theorem shift :
    p.C₁.submatrix p.σ id = Matrix.diagonal p.ratio * (frobenius F 2).mapMatrix p.C₀ := by
  ext i j
  rw [Matrix.submatrix_apply,Matrix.diagonal_mul,RingHom.mapMatrix_apply,Matrix.map_apply,
    frobenius_def,id_eq]
  cases j with
  | inl n =>
    change p.v (p.σ i) * p.y (p.σ i) ^ n.val =
      p.y (p.σ i) / p.r i * (p.u i * p.y i ^ n.val)^2
    have h := p.unit i
    field_simp
    rw [mul_right_comm,p.second,p.root]
    ring
  | inr n =>
    change p.u (p.σ i) * p.y (p.σ i) ^ (n.val+1) =
      p.y (p.σ i) / p.r i * (p.v i * p.y i ^ n.val)^2
    have h := p.unit i
    field_simp
    rw [mul_right_comm,p.first,p.root]
    ring

theorem norm :
    p.C₀.det ^ 4 = p.C₀.det ∧ p.C₁.det = (∏ i, p.ratio i) * p.C₀.det ^ 2 := by
  constructor
  · let g := (frobenius F 2).comp (frobenius F 2)
    have h : g.mapMatrix p.C₀ = p.C₀.submatrix (p.σ.trans p.σ) id := by
      ext i j
      have hy : p.y (p.σ (p.σ i)) = p.y i ^ 4 := by rw [p.root,p.root]; ring
      simp only [g,RingHom.mapMatrix_apply,Matrix.map_apply,RingHom.comp_apply,frobenius_def,
        Matrix.submatrix_apply,Equiv.trans_apply,id_eq]
      cases j <;> simp only [C₀,of_apply,Sum.elim_inl,Sum.elim_inr,(p.fourth i).1,
        (p.fourth i).2,hy] <;> ring
    rw [show p.C₀.det ^ 4 = g p.C₀.det by change _ = (p.C₀.det^2)^2; ring,
      RingHom.map_det,h,perm]
  have h := congrArg Matrix.det p.shift
  rw [perm,Matrix.det_mul,det_diagonal,← RingHom.map_det,frobenius_def] at h
  exact h

end Orbit

open Polynomial

section Evaluation
variable {d : ℕ}

def poly (v : Fin d → F) : F[X] := ∑ n : Fin d, monomial n.val (v n)

omit [CharP F 2] in
theorem coeff_poly (v : Fin d → F) (n : Fin d) : (poly v).coeff n.val = v n := by
  rw [poly,finsetSum_coeff,Finset.sum_eq_single n]
  · simp
  · intro j _ h
    simp [coeff_monomial,show j.val ≠ n.val from fun e => h (Fin.ext e)]
  · simp

omit [CharP F 2] in
theorem deg_poly (hd : 0 < d) (v : Fin d → F) : (poly v).natDegree < d := by
  have e : (poly v).natDegree ≤ d-1 := by
    apply natDegree_sum_le_of_forall_le
    exact fun i _ => (natDegree_monomial_le _).trans (by omega)
  omega

theorem solve_row (a b u v x y : F) (hl : u ≠ 0 ∨ v ≠ 0)
    (hz : a*u + b*v = 0) (he : u*y + v*x = 0) : a*x + b*y = 0 := by
  have h : u*y = v*x := by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left he
  rcases hl with hu|hv
  · apply mul_left_cancel₀ hu
    linear_combination x*hz + b*h
  apply mul_left_cancel₀ hv
  linear_combination y*hz - a*h

namespace Orbit
variable (p : Orbit F d)

omit [CharP F 2] in
theorem kernel (z : Nodes d → F) (hz : p.C₀ *ᵥ z = 0) (i : Nodes d) :
    p.u i * (poly (z ∘ Sum.inl)).eval (p.y i) + p.v i * (poly (z ∘ Sum.inr)).eval (p.y i) = 0 := by
  have h := congrFun hz i
  change (∑ j, p.C₀ i j * z j) = 0 at h
  rw [Fintype.sum_sum_type] at h
  simp only [poly,eval_finsetSum,eval_monomial,Function.comp_apply,Finset.mul_sum]
  refine Eq.trans ?_ h
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;>
    simp only [C₀,of_apply,Sum.elim_inl,Sum.elim_inr] <;> ring

/-- For each adjugate row its polynomial product with the candidate
kernel vector vanishes at all 2d roots, and its degree is below 2d. -/
theorem vanishing (hd : 0 < d) (z : Nodes d → F) (hz : p.C₀ *ᵥ z = 0)
    (a b : F[X]) (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d)
    (he : ∀ i, a.eval (p.y i) * p.u i + b.eval (p.y i) * p.v i = 0) :
    a * poly (z ∘ Sum.inr) + b * poly (z ∘ Sum.inl) = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ p.inj
  · intro i
    rw [eval_add,eval_mul,eval_mul]
    exact solve_row _ _ _ _ _ _ (p.line i) (he i) (p.kernel z hz i)
  rw [show Fintype.card (Nodes d) = d+d by simp [Nodes]]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  exact max_lt (lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add_of_le_of_lt ha (deg_poly hd _)))
    (lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add_of_le_of_lt hb (deg_poly hd _)))

/-- No density argument for a generic finite line. The polynomial Z
is the actual reverse letter in the chosen flag. -/
theorem nonzero (hd : 0 < d) (Z : Two F[X]) (hn : Z.det ≠ 0)
    (hg : ∀ i j, (Z.adjugate i j).natDegree ≤ d)
    (he : ∀ k i, (Z.adjugate k 0).eval (p.y i) * p.u i +
      (Z.adjugate k 1).eval (p.y i) * p.v i = 0) : p.C₀.det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  let z := x-y
  have hz : p.C₀ *ᵥ z = 0 := by rw [show z = x-y from rfl,Matrix.mulVec_sub,hxy,sub_self]
  let X₁ := poly (z ∘ Sum.inr)
  let X₂ := poly (z ∘ Sum.inl)
  have h : ∀ k, Z.adjugate k 0 * X₁ + Z.adjugate k 1 * X₂ = 0 :=
    fun k => p.vanishing hd z hz _ _ (hg _ _) (hg _ _) (he k)
  have h₀ := h 0
  have h₁ := h 1
  simp [Matrix.adjugate_fin_two] at h₀ h₁
  have a : X₁ = 0 := by
    apply mul_left_cancel₀ hn
    rw [Matrix.det_fin_two]
    linear_combination (Z 0 0)*h₀ + (Z 0 1)*h₁
  have b : X₂ = 0 := by
    apply mul_left_cancel₀ hn
    rw [Matrix.det_fin_two]
    linear_combination (Z 1 0)*h₀ + (Z 1 1)*h₁
  suffices z = 0 from sub_eq_zero.mp this
  funext i
  cases i with
  | inl n =>
    have hn := coeff_poly (z ∘ Sum.inl) n
    exact hn.symm.trans (by rw [show poly (z ∘ Sum.inl) = 0 from b]; simp)
  | inr n =>
    have hn := coeff_poly (z ∘ Sum.inr) n
    exact hn.symm.trans (by rw [show poly (z ∘ Sum.inr) = 0 from a]; simp)

end Orbit
end Evaluation

/-! Local blocks in the comparison. A first linear term in the chosen
frame is allowed, as are arbitrary discarded terms in the last level. -/

abbrev Four := Fin 2 ⊕ Fin 2
abbrev Six := Fin 2 ⊕ Four

def jet₂ (a b : Two F) : Matrix Four Four F := Matrix.fromBlocks a 0 b a

def jet₃ (a b c : Two F) : Matrix Six Six F :=
  Matrix.fromBlocks a 0 (Matrix.of (fun r j => Sum.elim (fun i => b i j) (fun i => c i j) r)) (jet₂ a b)

omit [CharP F 2] in
theorem det₂ (a b : Two F) : (jet₂ a b).det = a.det ^ 2 := by
  rw [jet₂,det_fromBlocks_zero₁₂,pow_two]

omit [CharP F 2] in
theorem det₃ (a b c : Two F) : (jet₃ a b c).det = a.det ^ 3 := by
  rw [jet₃,det_fromBlocks_zero₁₂,det₂,pow_succ' _ 2]

/-- Input order m, b, then s/π, t/π, s, t. The target order consists
of the three pairs, starting at the pole. The last four images are
t', s'/π, πt', s', by ZP = πT' and ZT = P'. -/
def order : Equiv.Perm Six where
  toFun
    | .inl i => if i = 0 then .inl 1 else .inr (.inr 0)
    | .inr (.inl i) => if i = 0 then .inr (.inl 1) else .inl 0
    | .inr (.inr i) => if i = 0 then .inr (.inr 1) else .inr (.inl 0)
  invFun
    | .inl i => if i = 0 then .inr (.inl 1) else .inl 0
    | .inr (.inl i) => if i = 0 then .inr (.inr 1) else .inr (.inl 0)
    | .inr (.inr i) => if i = 0 then .inl 1 else .inr (.inr 0)
  left_inv x := by rcases x with i|i|i <;> fin_cases i <;> rfl
  right_inv x := by rcases x with i|i|i <;> fin_cases i <;> rfl

/-- Actual row transformation, using the two frames in the displayed
coordinates. e allows the freedom in lifting the old columns. -/
def affected (a b u v w : Two F) (e : Matrix (Fin 2) Four F) : Matrix Six Six F :=
  (jet₃ u v w).submatrix id order * Matrix.fromBlocks (Chart.diag a.det⁻¹) e 0 1 *
    (Matrix.fromBlocks (1 : Two F) 0 0 (jet₂ a b))⁻¹

theorem affected_det (a b u v w : Two F) (e : Matrix (Fin 2) Four F)
    (hu : u.det = a.det) (ha : a.det ≠ 0) :
    (affected a b u v w e).det = 1 := by
  have hp : (↑(↑(Equiv.Perm.sign order) : ℤ) : F) = 1 := by
    rcases Int.isUnit_eq_one_or (Equiv.Perm.sign order).isUnit with h|h <;> simp [h,CharTwo.neg_eq]
  rw [affected,Matrix.det_mul,Matrix.det_mul,Matrix.det_permute',hp,one_mul,det₃,hu,
    Matrix.det_fromBlocks_zero₂₁,Chart.diag_det,det_one,mul_one,
    Matrix.det_nonsing_inv,Matrix.det_fromBlocks_zero₁₂,det_one,one_mul,det₂,
    Ring.inverse_eq_inv]
  field_simp

/-- Simultaneous column normalization, allowing both different
stationary lists and the empty list. The two permutations need not
use the same ordering of the presented rows and columns. -/
theorem reindex_det [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e f : A ≃ B) (M : Matrix A A F) :
    (Matrix.reindex e f M).det = M.det := by
  rw [Matrix.det_reindex]
  rcases Int.isUnit_eq_one_or (Equiv.Perm.sign (f.trans e.symm)).isUnit with h|h <;>
    simp [h,CharTwo.neg_eq]

structure Block (F : Type) [Field F] where
  a : Two F
  b : Two F
  u : Two F
  v : Two F
  w : Two F
  e : Matrix (Fin 2) Four F
  det_eq : u.det = a.det
  nz : a.det ≠ 0

abbrev Row (A B H : Type) := (Six × A) ⊕ (Four × B) ⊕ H

def rows [DecidableEq A] [DecidableEq B] [DecidableEq H]
    (x : A → Block F) (z z' : B → Two F) (s : H → F) : Matrix (Row A B H) (Row A B H) F :=
  Matrix.fromBlocks
    (Matrix.blockDiagonal (fun i => affected (x i).a (x i).b (x i).u (x i).v (x i).w (x i).e))
    0 0 (Matrix.fromBlocks (Matrix.blockDiagonal (fun i => jet₂ (z i) (z' i)))
           0 0 (Matrix.diagonal s))

theorem rows_det [Fintype A] [Fintype B] [Fintype H]
    [DecidableEq A] [DecidableEq B] [DecidableEq H]
    (x : A → Block F) (z z' : B → Two F) (s : H → F) :
    (rows x z z' s).det = (∏ j, (z j).det ^ 2) * ∏ l, s l := by
  rw [rows,det_fromBlocks_zero₁₂,det_fromBlocks_zero₁₂,det_blockDiagonal,det_blockDiagonal,
    det_diagonal,Finset.prod_eq_one (fun i _ => affected_det _ _ _ _ _ _ (x i).det_eq (x i).nz),
    one_mul]
  simp only [det₂]

end Volume

namespace Volume
open Polynomial

variable {F C A B H E : Type} [Field F] {d : ℕ}

/-- Actual ordered polynomial flags. E indexes all columns unchanged
by multiplication on the rational list, including the last columns. -/
structure Flag (F : Type) [Field F] (d : ℕ) where
  n : ℕ
  coeff : ℕ → Two F
  hi : ∀ k, d < k → coeff k = 0
  diag : ∀ i, coeff d i i = 1
  off : coeff d 1 0 = 0

abbrev Full (d : ℕ) (C : Type) := Nodes d ⊕ C ⊕ Nodes d

structure Presentation (F : Type) [Field F] (d : ℕ) (C A H E : Type) where
  small : Matrix C C F
  large : Matrix (Full d C) (Full d C) F
  list : Flag F d
  columns : (Fin (2*d+list.n) ⊕ E) ≃ Full d C
  block : Nodes d → Block F
  firstJet : A → Two F
  rowsIn : Row (Nodes d) A H ≃ Full d C
  rowsOut : Row (Nodes d) A H ≃ Full d C
  missing : Matrix (C ⊕ Nodes d) (Nodes d) F
  lift : Matrix (Nodes d) C F

namespace Presentation
variable [DecidableEq C] [DecidableEq E] [DecidableEq A] [DecidableEq H]
  (q : Presentation F d C A H E)

def U : Matrix (Full d C) (Full d C) F :=
  Matrix.reindex q.columns q.columns
    (Matrix.fromBlocks (flag d q.list.n q.list.coeff) 0 0 (1 : Matrix E E F))

def M (z : A → Two F) (s : H → F) : Matrix (Full d C) (Full d C) F :=
  Matrix.reindex q.rowsIn q.rowsOut (rows q.block z q.firstJet s)

/-- These are equalities of columns, before determinants. The middle
coordinates are *the original matrix*, including its stationary rows. -/
def Columns [Fintype C] (z : A → Two F) (s : H → F) (g : Matrix (Nodes d) (Nodes d) F) :=
  q.large * q.U = q.M z s * three g q.small q.missing q.lift

variable [Fintype C] [Fintype E] [Fintype A] [Fintype H] [CharP F 2]

theorem compare (z : A → Two F) (s : H → F) (g : Matrix (Nodes d) (Nodes d) F)
    (hc : q.Columns z s g) :
    q.large.det = ((∏ j, (z j).det ^ 2) * ∏ l, s l) * g.det * q.small.det := by
  have hu : q.U.det = 1 := by
    rw [U,Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₁₂,det_one,
      flag_det _ _ _ q.list.hi q.list.diag q.list.off,mul_one]
  have he := Volume.change g q.small q.large q.U (q.M z s) _ _ hu hc
  rw [M,reindex_det,rows_det] at he
  exact he
end Presentation

variable [CharP F 2] {C' H' E' : Type}
  [Fintype C] [Fintype C'] [Fintype A] [Fintype H] [Fintype H'] [Fintype E] [Fintype E']
  [DecidableEq C] [DecidableEq C'] [DecidableEq A] [DecidableEq H] [DecidableEq H']
  [DecidableEq E] [DecidableEq E']

/-- Paired Y4. No hypotheses on either walking determinant. The ordered
lists may have unrelated lengths. Only the orbit and the other walking
multipliers are shared. -/
theorem compare_pair (p : Orbit F d) (hd : 0 < d) (Z : Two F[X]) (hn : Z.det ≠ 0)
    (hg : ∀ i j, (Z.adjugate i j).natDegree ≤ d)
    (he : ∀ k i, (Z.adjugate k 0).eval (p.y i) * p.u i +
      (Z.adjugate k 1).eval (p.y i) * p.v i = 0)
    (q : Presentation F d C A H E) (q' : Presentation F d C' A H' E')
    (z : A → Two F) (s : H → F) (s' : H' → F)
    (h₀ : q.Columns z s p.C₀) (h₁ : q'.Columns z s' p.C₁) :
    q.large.det * q'.large.det =
      (∏ i, p.ratio i) * (∏ j, (z j).det ^ 4) * (∏ l, s l) * (∏ l, s' l) *
        (q.small.det * q'.small.det) := by
  rw [paired (q.compare z s _ h₀) (q'.compare z s' _ h₁)
      (p.nonzero hd Z hn hg he) p.norm.1 p.norm.2]
  simp only [Finset.prod_pow]
  ring

omit [CharP F 2] [DecidableEq A] [DecidableEq H] [DecidableEq H'] in
theorem scale_ne (p : Orbit F d) (z : A → Two F) (s : H → F) (s' : H' → F)
    (hz : ∀ j, (z j).det ≠ 0) (hs : ∀ l, s l ≠ 0) (hs' : ∀ l, s' l ≠ 0) :
    (∏ i, p.ratio i) * (∏ j, (z j).det ^ 4) * (∏ l, s l) * (∏ l, s' l) ≠ 0 := by
  simp only [mul_ne_zero_iff,Finset.prod_ne_zero_iff]
  exact ⟨⟨⟨fun i _ => div_ne_zero (p.nz _) (p.unit _),fun j _ => pow_ne_zero _ (hz j)⟩,
    fun l _ => hs l⟩,fun l _ => hs' l⟩

end Volume


/-! ## D5. The finite projective sum over the coefficient ring

The recurrence below replaces integer binomial coefficients with
negative upper index. There is no interpolation in the projective point,
and no division by a nonunit of the coefficient ring.
-/
namespace Density
variable {O : Type} [CommRing O]

/-- The first j binomial coefficients are periodic in the upper index
with any shift divisible by B. -/
def Period (O : Type) [CommRing O] (B j : ℕ) : Prop :=
  ∀ (N a m : ℕ), B ∣ N → m ≤ j → ((N+a).choose m : O) = (a.choose m : O)

theorem drop_factor {m x : ℕ} (ℓ k : ℕ) (hm : 0 < m) (hl : m < 2^(k+1))
    (h : 2^(ℓ+k) ∣ m*x) : 2^ℓ ∣ x := by
  induction k generalizing m with
  | zero =>
    have he : m = 1 := by norm_num at hl; omega
    simpa [he] using h
  | succ k ih =>
    by_cases e : 2 ∣ m
    · obtain ⟨u,rfl⟩ := e
      rw [pow_succ' _ (k+1)] at hl
      rw [show ℓ + k.succ = (ℓ+k)+1 by omega,pow_succ',mul_assoc] at h
      exact ih (m := u) (by omega) (by omega) (Nat.dvd_of_mul_dvd_mul_left (by decide) h)
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr e).pow_left (ℓ+k.succ)
    exact dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ _)) (hc.dvd_of_dvd_mul_left h)

/-- L3 directly in any ring killed by 2^ℓ. In particular the ring
can retain all the other jet and deformation variables. -/
theorem period_pow (ℓ k j : ℕ) (hz : (2:O)^ℓ = 0) (hj : j < 2^(k+1)) :
    Period O (2^(ℓ+k)) j := by
  intro N a m hN hm
  have kill : ∀ u, 0 < u → u ≤ j → (N.choose u : O) = 0 := by
    intro u hu hj'
    have hdiv : 2^(ℓ+k) ∣ u * N.choose u := by
      cases N with
      | zero => simp [Nat.choose_eq_zero_of_lt hu]
      | succ N =>
        cases u with
        | zero => omega
        | succ u =>
          rw [mul_comm,← Nat.add_one_mul_choose_eq]
          exact dvd_mul_of_dvd_left hN _
    obtain ⟨v,hv⟩ := drop_factor ℓ k hu (lt_of_le_of_lt hj' hj) hdiv
    rw [hv,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hz,zero_mul]
  induction a generalizing m with
  | zero =>
    rw [add_zero]
    by_cases e : m = 0
    · simp [e]
    rw [kill _ (by omega) hm,Nat.choose_eq_zero_of_lt (by omega : 0 < m),Nat.cast_zero]
  | succ a ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [← add_assoc,Nat.choose_succ_succ,Nat.choose_succ_succ a,Nat.cast_add,Nat.cast_add,
        ih _ (by omega),ih _ hm]

/-- L4 by Pascal induction. When m exceeds n the same identity gives
zero, including for m greater than the length of a sector. -/
theorem period_negative {B j N m n : ℕ} (hp : Period O B j)
    (hN : B ∣ N) (hn : n < N) (hm : m ≤ j) :
    ((N + m - (n+1)).choose m : O) = (-1:O)^m * n.choose m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      rw [show N + m.succ - (0+1) = N+m by omega, hp N m _ hN hm,
        Nat.choose_eq_zero_of_lt (by omega : m < m.succ),
        Nat.choose_eq_zero_of_lt (by omega : 0 < m.succ)]
      simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hs := ih (m := m+1) (by omega) hm
      have hl := ih (m := m) (by omega) (by omega)
      rw [show N+(m+1)-(n+1) = (N+m-(n+1))+1 by omega,
        Nat.choose_succ_succ,Nat.cast_add,hl] at hs
      rw [show N + m.succ - (n.succ + 1) = N+m-(n+1) by omega,
        Nat.choose_succ_succ n,Nat.cast_add,pow_succ]
      rw [pow_succ] at hs
      linear_combination hs

open Polynomial

/-- The outer variable is v and the inner one is u/v. The target
[u^H v^(S-H+r)] is [X^H][Y^(S+r)] after u=XY, v=Y. The clear factor
Y^r is removed before extraction. -/
def extract (S H : ℕ) (W : Polynomial (Polynomial O)) : O := (W.coeff S).coeff H

def affine (S H r a c t : ℕ) (z : O) : O :=
  z^t * extract S H
    (C ((1-X)^r) * (C (C z) + C X * X)^a * (C (C z)+X)^c)

def infinity (S H r k l : ℕ) : O :=
  extract S H (C ((1-X)^r) * (-(C X * X : O[X][X]))^k * (-X)^l : Polynomial (Polynomial O))


theorem signs (n : ℕ) : (-1:O)^n * (-1:O)^n = 1 := by rw [← mul_pow]; simp

theorem minus_coeff (n k : ℕ) :
    ((1-X)^n : O[X]).coeff k = (-1:O)^k * n.choose k := by
  have he : (1 - X : O[X])^n = C ((-1:O)^n) * (X+C (-1:O))^n := by
    rw [map_pow,← mul_pow]
    simp [sub_eq_add_neg]
  rw [he,coeff_C_mul,coeff_X_add_C_pow,← mul_assoc]
  by_cases h : k ≤ n
  · conv_lhs => lhs; lhs; rw [← Nat.add_sub_of_le h, pow_add]
    rw [mul_assoc ((-1:O)^k) ((-1:O)^(n-k)) ((-1:O)^(n-k)),signs,mul_one]
  rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
  simp

/-- The genuine contribution at infinity, including ordinary minus
signs, with the value zero outside the attainable exponents. -/
theorem infinity_eval (S H r k l : ℕ) :
    infinity (O := O) S H r k l =
      if k+l = S ∧ k ≤ H then (-1:O)^S * (-1:O)^(H-k) * r.choose (H-k) else 0 := by
  have he : (C ((1-X)^r) * (-(C X * X : O[X][X]))^k * (-X)^l : O[X][X]) =
      C (C ((-1:O)^(k+l)) * ((1-X)^r * X^k)) * X^(k+l) := by
    rw [neg_pow (C X * X : O[X][X]) k,neg_pow (X : O[X][X]) l,mul_pow,pow_add,pow_add]
    simp only [map_mul,map_pow,map_neg,map_one]
    ring
  rw [infinity,extract,he,coeff_C_mul,coeff_X_pow]
  by_cases h : k+l = S
  · rw [ite_eq_left h.symm,mul_one,coeff_C_mul,coeff_mul_X_pow',h]
    by_cases u : k ≤ H
    · rw [ite_eq_left u,minus_coeff,ite_eq_left (And.intro rfl u),mul_assoc]
    simp [u]
  simp [h, Ne.symm h]

def part (O : Type) [CommRing O] (S H r a c j : ℕ) : O :=
  (-1:O)^j * a.choose j * (a-j+c).choose (S-j) * (-1:O)^H * (r+j).choose H

def term (r a c j : ℕ) (z : O) : O[X][X] :=
  C ((1-X)^r) * ((C (X-1) * X)^j * (X+C (C z))^(a-j) * (a.choose j : O[X][X])) *
    (X+C (C z))^c

theorem term_eq (S H r a c j : ℕ) (z : O) :
    extract S H (term r a c j z) =
      if j ≤ S then z^(a+c-S) * part O S H r a c j else 0 := by
  by_cases ha : j ≤ a
  · have he : term r a c j z =
        C (C ((-1:O)^j * a.choose j) * (1-X)^(r+j)) *
          ((X+C (C z))^(a-j+c) * X^j) := by
      rw [term,pow_add,pow_add,show (X-1 : O[X]) = -(1-X) by ring,mul_pow,neg_pow]
      simp only [map_mul,map_pow,map_neg,map_one,map_natCast]
      ring
    rw [extract,he,coeff_C_mul,coeff_mul_X_pow']
    by_cases h : j ≤ S
    · rw [ite_eq_left h,ite_eq_left h,coeff_X_add_C_pow,← map_pow,
        show (a-j+c)-(S-j) = a+c-S by omega,
        show (↑((a-j+c).choose (S-j)) : O[X]) = C (↑((a-j+c).choose (S-j)) : O) by simp,
        ← map_mul,coeff_mul_C,coeff_C_mul,minus_coeff,part]
      ring
    simp [h]
  have hz := Nat.choose_eq_zero_of_lt (show a < j by omega)
  simp [extract,term,part,hz]

theorem recenter (r a c : ℕ) (z : O) :
    C ((1-X)^r) * (C (C z) + C X * X)^a * (C (C z)+X)^c =
      ∑ j ∈ Finset.range (a+1), term r a c j z := by
  have he : (C (C z) + C X * X : O[X][X]) = (C (X-1) * X) + (X+C (C z)) := by
    rw [map_sub,map_one]; ring
  rw [he,add_pow,add_comm (C (C z)),Finset.mul_sum,Finset.sum_mul]
  rfl

theorem affine_eval (S H r a c t : ℕ) (z : O) :
    affine S H r a c t z = z^(a+c-S+t) * ∑ j ∈ Finset.range (S+1), part O S H r a c j := by
  have hsum : extract S H (∑ j ∈ Finset.range (a+1), term r a c j z) =
      ∑ j ∈ Finset.range (S+1), z^(a+c-S) * part O S H r a c j := by
    have h : extract S H (∑ j ∈ Finset.range (a+1), term r a c j z) =
        ∑ j ∈ Finset.range (a+1), extract S H (term r a c j z) := by
      simp only [extract,finsetSum_coeff]
    rw [h]
    let s := Finset.range (min a S + 1)
    have hs : s ⊆ Finset.range (a+1) := Finset.range_mono (by omega)
    have ht : s ⊆ Finset.range (S+1) := Finset.range_mono (by omega)
    refine Eq.trans (Finset.sum_subset hs ?_).symm ?_
    · intro j hj hj'
      simp only [s,Finset.mem_range] at hj hj'
      rw [term_eq,ite_eq_right (show ¬ j ≤ S by omega)]
    refine Eq.trans ?_ (Finset.sum_subset ht ?_)
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [s,Finset.mem_range] at hj
      rw [term_eq,ite_eq_left (show j ≤ S by omega)]
    intro j hj hj'
    simp only [s,Finset.mem_range] at hj hj'
    simp [part,Nat.choose_eq_zero_of_lt (show a < j by omega)]
  rw [affine,recenter,hsum,← Finset.mul_sum,pow_add]
  ring

/-- Equalities in the two degree hypotheses are (6B.8) with
k = A-a, l = C-c and the compensation r = R+d-2. -/
structure Sector (O : Type) [CommRing O] where
  d : ℕ
  R : ℕ
  r : ℕ
  S : ℕ
  H : ℕ
  B : ℕ
  Q : ℕ
  a : ℕ
  c : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  hd : 2 ≤ d
  compensation : r + 2 = R + d
  lower : r < H
  upper : H < S
  short : S < Q-1
  large : B ∣ Q
  hp : Period O S H
  hB : Period O B S
  frozen : t ≤ R
  first : a+k+B+r+1 = d*Q+S+H
  second : c+l+H+1 = S+B

namespace Sector
variable (p : Sector O)

def E : O := ∑ j ∈ Finset.range (p.S+1), part O p.S p.H p.r p.a p.c j

def pole : O := if p.t = p.R then infinity p.S p.H p.r p.k p.l else 0

def total : ℕ := p.a+p.c-p.S+p.t

theorem small (h : p.a+p.c < p.S) : p.E = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases he : j ≤ p.a
  · simp [part,Nat.choose_eq_zero_of_lt (by omega : p.a-j+p.c < p.S-j)]
  simp [part,Nat.choose_eq_zero_of_lt (by omega : p.a < j)]

theorem all_degrees : p.a+p.c+p.k+p.l+p.R = p.d*(p.Q-1) + 2*p.S := by
  have he := p.first
  have hf := p.second
  have hc := p.compensation
  rw [Nat.mul_sub,mul_one]
  have hm : p.d ≤ p.d*p.Q := Nat.le_mul_of_pos_right _ (by have := p.short; omega)
  omega

theorem special (h : p.t = p.R) (k : p.k+p.l = p.S) :
    p.S ≤ p.a+p.c ∧ p.total = p.d*(p.Q-1) := by
  have e := p.all_degrees
  have hu : p.R ≤ p.d*(p.Q-1) := by
    have hc := p.compensation
    have hd := p.hd
    have hr := p.lower
    have hs := p.short
    have hh := p.upper
    exact le_trans (by omega : p.R ≤ p.Q-1) (Nat.le_mul_of_pos_left _ (by omega))
  unfold total
  omega

theorem pole_support (h : p.pole ≠ 0) :
    p.S ≤ p.a+p.c ∧ p.total = p.d*(p.Q-1) := by
  rw [pole,infinity_eval] at h
  split at h
  · rename_i ht
    split at h
    · rename_i hk
      exact p.special ht hk.1
    contradiction
  contradiction

theorem bound {w : ℕ} (hw : 0 < w) (e : p.total = w*(p.Q-1)) : w ≤ p.d := by
  have ha := p.all_degrees
  have hh := p.short
  have ht := p.frozen
  have hr := p.lower
  have hl := p.upper
  have hd := p.hd
  have hc := p.compensation
  unfold total at e
  by_contra! h
  have he := Nat.mul_le_mul_right (p.Q-1) (show p.d+1 ≤ w by omega)
  rw [add_mul,one_mul] at he
  have hn := Nat.le_mul_of_pos_left (p.Q-1) hw
  omega

theorem exponent {w : ℕ} (hw : 0 < w) (e : p.total = w*(p.Q-1))
    (ha : p.S ≤ p.a+p.c) {m : ℕ} (hm : m ≤ p.S) (hj : p.S-m ≤ p.a) :
    ((p.a-(p.S-m)+p.c).choose m : O) =
      (-1:O)^m * (w+p.t-1).choose m := by
  have hb := p.bound hw e
  have ht := p.frozen
  have hc := p.compensation
  have hr := p.lower
  have h₁ := p.upper
  have h₂ := p.short
  have hn : w+p.t-1 < w*p.Q := by
    have hq := Nat.le_mul_of_pos_left p.Q hw
    omega
  unfold total at e
  rw [Nat.mul_sub,mul_one] at e
  have he : p.a-(p.S-m)+p.c = w*p.Q+m-(w+p.t-1+1) := by omega
  rw [he]
  exact period_negative p.hB (dvd_mul_of_dvd_right p.large w) hn hm

/-- Both zero tests are on this very summand. For m ≤ r the degree
test is modulo the sector length, for m > r+1 it is the projective
exponent that kills the term. -/
theorem vanish {w : ℕ} (hw : 0 < w) (e : p.total = w*(p.Q-1))
    (ha : p.S ≤ p.a+p.c) {m : ℕ} (hm : m ≤ p.S)
    (htop : ¬(m = p.r+1 ∧ w = p.d ∧ p.t = p.R)) :
    part O p.S p.H p.r p.a p.c (p.S-m) = 0 := by
  by_cases hj : p.S-m ≤ p.a
  case neg => simp [part,Nat.choose_eq_zero_of_lt (by omega : p.a < p.S-m)]
  have hb := p.bound hw e
  have ht := p.frozen
  have hc := p.compensation
  have hr := p.lower
  by_cases h : m ≤ p.r
  · have eq : p.r+(p.S-m) = p.S + (p.r-m) := by omega
    rw [part,eq,p.hp p.S _ _ (dvd_refl _) le_rfl,
      Nat.choose_eq_zero_of_lt (by omega : p.r-m < p.H),Nat.cast_zero,mul_zero]
  unfold part
  rw [show p.S-(p.S-m) = m by omega,p.exponent hw e ha hm hj,
    Nat.choose_eq_zero_of_lt (by omega : w+p.t-1 < m)]
  simp

theorem residue (w : ℕ) (hw : 0 < w) (e : p.total = w*(p.Q-1))
    (ha : p.S ≤ p.a+p.c) :
    p.E = if w = p.d ∧ p.t = p.R then part O p.S p.H p.r p.a p.c (p.S-(p.r+1)) else 0 := by
  have hr := p.lower
  have hu := p.upper
  rw [E,← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  split
  · apply Finset.sum_eq_single_of_mem (p.r+1) (Finset.mem_range.mpr (by omega))
    intro m hm h
    exact p.vanish hw e ha (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (fun f => h f.1)
  rename_i h
  apply Finset.sum_eq_zero
  intro m hm
  exact p.vanish hw e ha (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (fun f => h f.2)

theorem top_coeff (h : p.k + p.l = p.S) :
    (p.a.choose (p.S-(p.r+1)) : O) =
      if p.k ≤ p.H then (-1:O)^(p.H-p.k) * p.r.choose (p.H-p.k) else 0 := by
  have h₁ := p.lower
  have h₂ := p.upper
  have h₃ := p.first
  have h₄ := p.hd
  have h₅ := p.short
  have hd : p.B ∣ p.d*p.Q := dvd_mul_of_dvd_right p.large _
  have hb : p.B ≤ p.d*p.Q := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hd
  let j := p.S-(p.r+1)
  have hj : j ≤ p.S := Nat.sub_le _ _
  have e : p.a = (p.d*p.Q-p.B) + (j+p.H-p.k) := by dsimp [j]; omega
  rw [e,p.hB _ _ _ (Nat.dvd_sub hd (dvd_refl _)) hj]
  split
  · rename_i h₆
    have he : j+p.H-p.k = j + (p.H-p.k) := by omega
    rw [he,← Nat.choose_symm (Nat.le_add_right j (p.H-p.k)),Nat.add_sub_cancel_left,
      show j+(p.H-p.k) = p.S+(p.H-p.k)-(p.r+1) by dsimp [j]; omega]
    exact period_negative p.hp (dvd_refl _) (by omega) (Nat.sub_le _ _)
  rename_i h₆
  rw [Nat.choose_eq_zero_of_lt (show j+p.H-p.k < p.S-(p.r+1) by dsimp [j]; omega)]
  simp

theorem top_term (ht : p.t = p.R) (hk : p.k+p.l = p.S) :
    part O p.S p.H p.r p.a p.c (p.S-(p.r+1)) =
      (-1:O)^p.S * p.a.choose (p.S-(p.r+1)) := by
  have hl := p.lower
  have hu := p.upper
  have hc := p.compensation
  have hd := p.hd
  have hm : p.r+1 ≤ p.S := by omega
  have hs := p.special ht hk
  by_cases h : p.S-(p.r+1) ≤ p.a
  case neg =>
    simp [part,Nat.choose_eq_zero_of_lt (by omega : p.a < p.S-(p.r+1))]
  have hex := p.exponent (by omega : 0 < p.d) hs.2 hs.1 hm h
  rw [show p.d + p.t - 1 = p.r+1 by omega,Nat.choose_self,Nat.cast_one,mul_one] at hex
  have hh := period_negative p.hp (N := p.S) (n := p.H) (m := p.H) (dvd_refl _) hu le_rfl
  rw [Nat.choose_self,Nat.cast_one,mul_one] at hh
  rw [part,show p.S-(p.S-(p.r+1)) = p.r+1 by omega,hex,
    show p.r+(p.S-(p.r+1)) = p.S+p.H-(p.H+1) by omega,hh,mul_assoc _ ((-1:O)^p.H),signs,mul_one]
  rw [mul_right_comm,← pow_add, Nat.sub_add_cancel hm]

theorem top (ht : p.t = p.R) (hk : p.k+p.l = p.S) : p.E = p.pole := by
  have h := p.special ht hk
  rw [p.residue _ (by have := p.hd; omega) h.2 h.1,ite_eq_left ⟨rfl,ht⟩,
    p.top_term ht hk,p.top_coeff hk,pole,ite_eq_left ht,infinity_eval]
  split <;> simp_all only [true_and,ite_true,ite_false,mul_assoc,mul_zero]

/-- On every positive multiple of Q-1 the affine coefficient equals
the pole coefficient, including all the cases where both vanish. -/
theorem collide {w : ℕ} (hw : 0 < w) (e : p.total = w*(p.Q-1)) : p.E = p.pole := by
  by_cases ht : p.t = p.R ∧ p.k+p.l = p.S
  · exact p.top ht.1 ht.2
  have hp : p.pole = 0 := by
    rw [pole,infinity_eval]
    split
    · split
      · exfalso; exact ht ⟨by assumption,(by assumption : p.k+p.l = p.S ∧ p.k ≤ p.H).1⟩
      · rfl
    · rfl
  rw [hp]
  by_cases h : p.S ≤ p.a+p.c
  · rw [p.residue w hw e h]
    apply ite_eq_right
    rintro ⟨rfl,hr⟩
    have he := p.all_degrees
    unfold total at e
    exact ht ⟨hr,by omega⟩
  exact p.small (by omega)

end Sector


/-! Lift in a free coefficient ring, or any quotient with the same
residue and kernel conditions. No Witt vector operations are required. -/
theorem square_gain {A : Type} [CommRing A] {x y : A} {s : ℕ}
    (he : (2:A)^(s+1) ∣ x-y) : (2:A)^(s+2) ∣ x^2 - y^2 := by
  have h : (2:A) ∣ x-y := dvd_trans (dvd_pow_self _ (by omega : s+1 ≠ 0)) he
  have h' : (2:A) ∣ x+y := by
    rw [show x+y = (x-y) + 2*y by ring]
    exact dvd_add h (dvd_mul_right _ _)
  rw [sq_sub_sq,pow_succ']
  exact mul_dvd_mul h' he

theorem lift_gain {A : Type} [CommRing A] (s : ℕ) {x y : A} (h : (2:A) ∣ x-y) :
    (2:A)^(s+1) ∣ x^(2^s) - y^(2^s) := by
  induction s with
  | zero => simpa
  | succ s ih =>
    rw [pow_succ 2 s,pow_mul,pow_mul]
    exact square_gain ih

structure Digits (O F : Type) [CommRing O] [Field F] (ℓ : ℕ) where
  red : O →+* F
  onto : Function.Surjective red
  even : ∀ x, red x = 0 → (2:O) ∣ x
  killed : (2:O)^ℓ = 0

namespace Digits
variable {F K : Type} [Field F] [Field K] {ℓ : ℕ} (u : Digits O F ℓ)

theorem unit_aux (x : O) (hx : u.red x ≠ 0) (v : O) (h : x * v = 0) : v = 0 := by
  obtain ⟨y,hy⟩ := u.onto (u.red x)⁻¹
  have hp : IsNilpotent (y*x-1) := by
    obtain ⟨z,hz⟩ := u.even (y*x-1) (by rw [map_sub,map_mul,hy,inv_mul_cancel₀ hx,map_one,sub_self])
    exact ⟨ℓ,by rw [hz,mul_pow,u.killed,zero_mul]⟩
  have hu : IsUnit (y*x) := by simpa using hp.isUnit_one_add
  exact hu.mul_right_eq_zero.mp (by rw [mul_assoc,h,mul_zero])

variable [Fintype F] [CharP F 2]

def lift (x : F) : O := (u.onto x).choose

omit [Fintype F] [CharP F 2] in
@[simp] theorem lift_red (x : F) : u.red (u.lift x) = x := (u.onto x).choose_spec

def hat (x : F) : O := (u.lift x)^(Fintype.card F ^ ℓ)

theorem lift_eq {x y : O} (h : u.red x = u.red y) :
    x^(Fintype.card F ^ ℓ) = y^(Fintype.card F ^ ℓ) := by
  have hd : 2 ∣ Fintype.card F := by
    obtain ⟨n,_,hn⟩ := FiniteField.card F 2
    rw [hn]
    exact dvd_pow_self _ n.ne_zero
  obtain ⟨q,hq⟩ := pow_dvd_pow_of_dvd hd ℓ
  have he := lift_gain ℓ (u.even (x-y) (by rw [map_sub,h,sub_self]))
  rw [pow_succ (2:O),u.killed,zero_mul,zero_dvd_iff,sub_eq_zero] at he
  rw [hq,pow_mul,pow_mul,he]

omit [CharP F 2] in
theorem hat_red (x : F) : u.red (u.hat x) = x := by
  rw [hat,map_pow,lift_red]
  suffices ∀ n : ℕ, x^(Fintype.card F ^ n) = x from this _
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_mul,ih,FiniteField.pow_card]

@[simp] theorem hat_zero : u.hat 0 = 0 := by
  rw [hat,u.lift_eq (show u.red (u.lift 0) = u.red 0 by simp),
    zero_pow (pow_ne_zero _ (Fintype.card_pos_iff.mpr inferInstance).ne')]

@[simp] theorem hat_one : u.hat 1 = 1 := by
  rw [hat,u.lift_eq (show u.red (u.lift 1) = u.red 1 by simp),one_pow]

theorem hat_mul (x y : F) : u.hat (x*y) = u.hat x * u.hat y := by
  rw [hat,hat,hat,← mul_pow]
  exact u.lift_eq (by simp)

theorem hat_pow (x : F) (n : ℕ) : u.hat (x^n) = (u.hat x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,hat_mul,ih,pow_succ]

omit [CharP F 2] in
theorem hat_separates (f : K →+* F) (x : K) (n : ℕ) (h : x^n ≠ 1) (v : O)
    (e : (u.hat (f x))^n * v = v) : v = 0 := by
  apply u.unit_aux ((u.hat (f x))^n-1)
  · rw [map_sub,map_pow,u.hat_red,map_one,← map_pow,sub_ne_zero]
    exact fun he => h (f.injective (he.trans (map_one f).symm))
  rw [sub_mul,one_mul,e,sub_self]

variable [Fintype K]

/-- M3 power sum over an embedded walking field. The zero point is
retained for the constant power. Positive resonances give minus one. -/
theorem power_sum (f : K →+* F) (hQ : (Fintype.card K : O) = 0) (n : ℕ) :
    (∑ z : K, (u.hat (f z))^n) =
      if 0 < n ∧ Fintype.card K - 1 ∣ n then (-1:O) else 0 := by
  classical
  by_cases hz : n = 0
  · subst n
    simp [hQ]
  have hn : 0 < n := Nat.pos_of_ne_zero hz
  by_cases hd : Fintype.card K - 1 ∣ n
  · have he : ∀ z : K, (u.hat (f z))^n = 1 - (if z = 0 then 1 else 0) := by
      intro z
      by_cases e : z = 0
      · simp [e,hz]
      rw [ite_eq_right e,sub_zero,← hat_pow,← map_pow]
      obtain ⟨k,hk⟩ := hd
      rw [hk,pow_mul,FiniteField.pow_card_sub_one_eq_one _ e,one_pow,map_one,u.hat_one]
    simp_rw [he]
    simp [Finset.sum_sub_distrib,hQ,hd,hn]
  rw [ite_eq_right (by simp [hd])]
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_units,Nat.card_eq_fintype_card] at hg
  have hne : (g:K)^n ≠ 1 := by
    intro e
    apply hd
    rw [← hg,orderOf_dvd_iff_pow_eq_one]
    exact Units.ext (by simpa using e)
  apply u.hat_separates f g n hne
  rw [Finset.mul_sum]
  have he := Equiv.sum_comp (Equiv.mulLeft₀ (g:K) (Units.ne_zero g)) (fun z => (u.hat (f z))^n)
  simpa only [Equiv.mulLeft₀_apply,map_mul,hat_mul,mul_pow] using he

end Digits

namespace Sector
variable {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F]
  [CharP F 2] {ℓ : ℕ}

/-- Projective cancellation of (6B.9), with the finite and infinite
charts evaluated before the sum. Nothing about the other, frozen
variables is used in the equality. -/
theorem projective (p : Sector O) (u : Digits O F ℓ) (f : K →+* F)
    (hq : p.Q = Fintype.card K) (hzero : (p.Q : O) = 0) :
    (∑ z : K, affine p.S p.H p.r p.a p.c p.t (u.hat (f z))) +
      (if p.t = p.R then infinity p.S p.H p.r p.k p.l else 0) = 0 := by
  have he : ∀ z : K, affine p.S p.H p.r p.a p.c p.t (u.hat (f z)) =
      (u.hat (f z))^p.total * p.E := fun z => affine_eval _ _ _ _ _ _ _
  rw [hq] at hzero
  simp_rw [he]
  rw [← Finset.sum_mul,u.power_sum f hzero,← hq]
  change (if 0 < p.total ∧ p.Q-1 ∣ p.total then (-1:O) else 0) * p.E + p.pole = 0
  split
  · rename_i h
    obtain ⟨w,hw⟩ := h.2
    rw [mul_comm] at hw
    have hn : 0 < w := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at hw; exact h.1.ne' hw)
    rw [p.collide hn hw,neg_one_mul,neg_add_cancel]
  rename_i h
  rw [zero_mul,zero_add]
  by_contra hp
  have hh := (p.pole_support hp).2
  have hd := p.hd
  have hs := p.short
  exact h ⟨by rw [hh]; exact Nat.mul_pos (by omega) (by omega),hh ▸ dvd_mul_left _ _⟩

end Sector

theorem Period.multiple {M N j : ℕ} (p : Period O M j) (h : M ∣ N) : Period O N j :=
  fun _ _ _ hx hm => p _ _ _ (dvd_trans h hx) hm

/-- All sixty-four sectors at once, without enumerating roots, levels
or degrees. The equations are the two degrees of the monomial after
the opposite endpoint's compensation. -/
def lengthFour (O : Type) [CommRing O] (hz : (2:O)^4 = 0)
    (s Q a c k l t : ℕ) (hs : 1 ≤ s) (hu : s ≤ 64)
    (hl : 2^33 ∣ Q) (hQ : 2^33 ≤ Q) (ht : t ≤ 226)
    (ha : a+k+2^33+241 = 16*Q + s*2^21 + s*512)
    (hc : c+l+s*512+1 = s*2^21 + 2^33) : Sector O where
  d := 16
  R := 226
  r := 240
  S := s*2^21
  H := s*512
  B := 2^33
  Q := Q
  a := a
  c := c
  k := k
  l := l
  t := t
  hd := by decide
  compensation := by decide
  lower := by omega
  upper := by omega
  short := by omega
  large := hl
  hp := (period_pow 4 17 _ hz (by omega)).multiple (dvd_mul_left _ _)
  hB := period_pow 4 29 _ hz (by omega)
  frozen := ht
  first := by omega
  second := hc

theorem lengthFour_projective {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [CharP F 2] (u : Digits O F 4) (f : K →+* F)
    (s Q a c k l t : ℕ) (hs : 1 ≤ s) (hu : s ≤ 64)
    (hq : Q = Fintype.card K) (hl : 2^33 ∣ Q) (ht : t ≤ 226)
    (ha : a+k+2^33+241 = 16*Q + s*2^21 + s*512)
    (hc : c+l+s*512+1 = s*2^21 + 2^33) :
    (∑ z : K, affine (s*2^21) (s*512) 240 a c t (u.hat (f z))) +
      (if t = 226 then infinity (s*2^21) (s*512) 240 k l else 0) = 0 := by
  have hp : 0 < Q := by rw [hq]; exact Fintype.card_pos
  have hz : (Q : O) = 0 := by
    obtain ⟨b,hb⟩ := dvd_trans (pow_dvd_pow _ (by decide : 4 ≤ 33)) hl
    rw [hb,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,u.killed,zero_mul]
  exact (lengthFour O u.killed s Q a c k l t hs hu hl (Nat.le_of_dvd hp hl)
    ht ha hc).projective u f hq hz


/-- The exact marked-slot divisor, valid even at a zero residue.
The odd part of n acts by a unit because 2 is nilpotent. -/
theorem power_difference (h₂ : IsNilpotent (2:O)) {x y : O} (h : (2:O) ∣ x-y)
    (n : ℕ) : ∃ z : O, x^n - y^n = 2 * n * z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases en : n = 0
    · exact ⟨0,by simp [en]⟩
    rcases Nat.even_or_odd n with he|ho
    · obtain ⟨m,rfl⟩ := he
      obtain ⟨a,ha⟩ := ih m (by omega)
      have hd : (2:O) ∣ x^m+y^m := by
        rw [show x^m+y^m = x^m-y^m + 2*y^m by ring,ha]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_right _ _)
      obtain ⟨b,hb⟩ := hd
      refine ⟨a*b,?_⟩
      rw [pow_add,pow_add,← sq,← sq,sq_sub_sq,ha,hb,Nat.cast_add]
      ring
    obtain ⟨m,hm⟩ := ho
    have hu : IsUnit (n:O) := by
      rw [hm,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,add_comm]
      have hn : IsNilpotent ((2:O) * m) := by
        obtain ⟨k,hk⟩ := h₂
        exact ⟨k,by rw [mul_pow,hk,zero_mul]⟩
      exact hn.isUnit_one_add
    obtain ⟨a,ha⟩ := dvd_trans h (sub_dvd_pow_sub_pow x y n)
    obtain ⟨b,hb⟩ := (hu.dvd : (n:O) ∣ a)
    exact ⟨b,by rw [ha,hb,mul_assoc]⟩

section Euler
variable {V : Type} [DecidableEq V]
open MvPolynomial
local notation "MV" => MvPolynomial V O

/-- Euler derivation on the finite polynomials before discarding
coefficients outside the box. It preserves every monomial ideal. -/
def euler (i : V) (p : MV) : MV :=
  ∑ m ∈ p.support, MvPolynomial.monomial m ((m i:O)*p.coeff m)

theorem coeff_D (i : V) (p : MV) (m : V →₀ ℕ) :
    (euler i p).coeff m = (m i:O) * p.coeff m := by
  rw [euler,MvPolynomial.coeff_sum,Finset.sum_eq_single m]
  · simp [MvPolynomial.coeff_monomial]
  · intro n _ e
    simp [MvPolynomial.coeff_monomial,e]
  · intro h
    simp [MvPolynomial.notMem_support_iff.mp h]

theorem D_add (i : V) (p q : MV) : euler i (p+q) = euler i p + euler i q := by
  ext m
  simp only [coeff_D,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mul_add]

theorem D_neg (i : V) (p : MV) : euler i (-p) = -euler i p := by
  ext m
  simp only [coeff_D,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,mul_neg]

theorem D_mul (i : V) (p q : MV) : euler i (p*q) = euler i p*q + p*euler i q := by
  ext m
  simp only [coeff_D,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have he : m i = t.1 i + t.2 i := by rw [← Finset.mem_antidiagonal.mp ht]; rfl
  rw [he,Nat.cast_add]
  ring

@[simp] theorem D_one (i : V) : euler i (1 : MV) = 0 := by
  have h := D_mul i (1:MV) 1
  simpa using h

@[simp] theorem D_zero (i : V) : euler i (0 : MV) = 0 := by
  have h := D_mul i (0:MV) 0
  simpa using h

@[simp] theorem D_X (i j : V) : euler i (MvPolynomial.X j : MV) =
    if i = j then MvPolynomial.X i else 0 := by
  ext m
  rw [coeff_D,MvPolynomial.coeff_X]
  by_cases h : i = j
  · subst j
    by_cases hm : Finsupp.single i 1 = m
    · subst m
      simp [MvPolynomial.coeff_X]
    simp [MvPolynomial.coeff_X,hm]
  by_cases hm : Finsupp.single j 1 = m
  · subst m
    simp [h]
  simp [h,hm]

theorem D_power (i : V) (n : ℕ) :
    euler i ((MvPolynomial.X i : MV)^n) = n * (MvPolynomial.X i : MV)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,D_mul,ih,D_X,ite_eq_left rfl,Nat.cast_succ]
    ring

/-- A single predicate covers both Euler bounds. At precision 2q they
are the kernel of euler and the kernel of 2D respectively. -/
def quiet (i : V) (b : MV) : Subring MV where
  carrier := {p | b * euler i p = 0}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change b * euler i x = 0 at hx
    change b * euler i y = 0 at hy
    change b * euler i (x+y) = 0
    rw [D_add,mul_add,hx,hy,zero_add]
  neg_mem' := by
    intro x hx
    change b * euler i x = 0 at hx
    change b * euler i (-x) = 0
    rw [D_neg,mul_neg,hx,neg_zero]
  mul_mem' := by
    intro x y hx hy
    change b * euler i x = 0 at hx
    change b * euler i y = 0 at hy
    change b * euler i (x*y) = 0
    rw [D_mul,mul_add,← mul_assoc,hx,mul_left_comm b x,hy,zero_mul,mul_zero,zero_add]

def slow (i : V) : Subring MV := quiet i 2
def flat (i : V) : Subring MV := quiet i 1

theorem mem_flat (i : V) (p : MV) : p ∈ flat i ↔ euler i p = 0 := by
  change 1 * euler i p = 0 ↔ _
  rw [one_mul]

theorem flat_le (i : V) : (flat i : Subring MV) ≤ slow i := by
  intro x hx
  change 2 * euler i x = 0
  rw [(mem_flat i x).mp hx,mul_zero]

/-- Retain the Euler bound when factoring out 2. Even if the
coefficient ring has 2-torsion, every possible half works here. -/
theorem flat_power {i : V} {x y : MV} (h₂ : IsNilpotent (2:MV)) (hx : x ∈ flat i)
    (hy : y ∈ flat i) (h : (2:MV) ∣ x-y) (n : ℕ) :
    ∃ z : MV, z ∈ slow i ∧ x^n-y^n = (2:MV)*n*z := by
  obtain ⟨u,hu⟩ := h
  have hd : euler i (x-y) = 0 := (mem_flat i _).mp ((flat i).sub_mem hx hy)
  have hu' : u ∈ slow i := by
    rw [hu,D_mul,(mem_flat i _).mp (by
      rw [show (2:MV) = 1+1 by norm_num]
      exact (flat i).add_mem (flat i).one_mem (flat i).one_mem),zero_mul,zero_add] at hd
    exact hd
  let X' : slow (O := O) i := ⟨x,flat_le i hx⟩
  let Y' : slow (O := O) i := ⟨y,flat_le i hy⟩
  have hc : ((2:slow (O := O) i) : MV) = 2 := by
    rw [show (2:slow (O := O) i) = 1+1 by norm_num,Subring.coe_add,Subring.coe_one]
    norm_num
  have hnil : IsNilpotent (2:slow (O := O) i) := by
    obtain ⟨k,hk⟩ := h₂
    exact ⟨k,Subtype.ext (by simpa [hc] using hk)⟩
  have hv : (2:slow (O := O) i) ∣ X'-Y' := ⟨⟨u,hu'⟩,Subtype.ext (by simpa [X',Y',hc] using hu)⟩
  obtain ⟨z,hz⟩ := power_difference hnil hv n
  exact ⟨z,z.property,by simpa [X',Y',hc] using congrArg ((slow (O := O) i).subtype) hz⟩

/-- k is the retained multi-index. A multiple of q in each coordinate
suffices at precision 2q. -/
def Target (O : Type) [CommRing O] (k : V →₀ ℕ) : Prop := ∀ i, (2:O) * k i = 0

theorem pay {k : V →₀ ℕ} (hk : Target O k) {i : V} {x : MV} (hx : x ∈ slow i) (j : ℕ) :
    ((2:MV)*(j:MV)*((MvPolynomial.X i : MV)^j * x)).coeff k = 0 := by
  have h : (2:MV) * euler i x = 0 := hx
  have e : (2:MV) * euler i ((MvPolynomial.X i)^j * x) = (2:MV)*(j:MV)*((MvPolynomial.X i : MV)^j*x) := by
    rw [D_mul,D_power,mul_add,mul_left_comm (2:MV) _ (euler i x),h,mul_zero,add_zero]
    ring
  rw [← e,two_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_D,← two_mul,← mul_assoc,hk i,zero_mul]

def Split (i : V) (p : MV) : Prop :=
  ∃ u v : MV, u ∈ flat i ∧ v ∈ flat i ∧ p = u + MvPolynomial.X i*v

theorem split_add {i : V} {p q : MV} (hp : Split i p) (hq : Split i q) : Split i (p+q) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hp
  obtain ⟨w,x,hw,hx,rfl⟩ := hq
  exact ⟨u+w,v+x,(flat i).add_mem hu hw,(flat i).add_mem hv hx,by ring⟩

theorem flat_split {i : V} {p : MV} (hp : p ∈ flat i) : Split i p :=
  ⟨p,0,hp,(flat i).zero_mem,by simp⟩

def mark (s : Finset V) (x : MV) : MV := x * ∏ i ∈ s, MvPolynomial.X i

theorem disjoint {i : V} {s : Finset V} (h : i ∉ s) :
    (∏ j ∈ s, (MvPolynomial.X j : MV)) ∈ flat i := by
  apply Subring.prod_mem
  intro j hj
  exact (mem_flat _ _).mpr (by rw [D_X,ite_eq_right (by rintro rfl; contradiction)])

theorem remove {i : V} {s : Finset V} (h : i ∈ s) {x : MV} (hx : x ∈ flat i) :
    mark s x = MvPolynomial.X i * mark (s.erase i) x ∧ mark (s.erase i) x ∈ flat i := by
  rw [mark,← Finset.mul_prod_erase _ _ h,mul_left_comm]
  exact ⟨rfl,(flat i).mul_mem hx (disjoint (Finset.notMem_erase _ _))⟩

theorem mark_split (i : V) (s : Finset V) (x : MV) (hx : x ∈ flat i) :
    Split i (mark s x) := by
  by_cases h : i ∈ s
  · obtain ⟨e,hf⟩ := remove h hx
    exact ⟨0,_,(flat i).zero_mem,hf,by rw [zero_add,e]⟩
  exact flat_split ((flat i).mul_mem hx (disjoint h))

/-- Pay for one specifically marked factor in L^(n+1). No division by
a multiplicity is performed in the coefficient ring. -/
theorem chosen {k : V →₀ ℕ} (hk : Target O k) {i : V} {f L : MV}
    (hf : f ∈ slow i) (hL : Split i L) (n : ℕ) :
    ((2:MV)*((n:MV)+1)*(f * MvPolynomial.X i * L^n)).coeff k = 0 := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hL
  rw [add_comm x,add_pow,Finset.mul_sum,Finset.mul_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro j _
  let a : MV := f * y^j * x^(n-j) * ((n+1).choose (j+1) : MV)
  have ha : a ∈ slow i := (slow i).mul_mem ((slow i).mul_mem
    ((slow i).mul_mem hf ((slow i).pow_mem (flat_le i hy) _))
    ((slow i).pow_mem (flat_le i hx) _)) (natCast_mem _ _)
  have he := congrArg (fun b : ℕ => (b:MV)) (Nat.add_one_mul_choose_eq n j)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at he
  refine Eq.trans (congrArg (fun p : MV => p.coeff k) ?_) (pay hk ha (j+1))
  rw [mul_pow,pow_succ,Nat.cast_add,Nat.cast_one]
  dsimp only [a]
  linear_combination 2 * f * (MvPolynomial.X i : MV) ^ j * MvPolynomial.X i * y^j * x^(n-j) * he

/-- Changing a single nonempty slot. Splitting in its own coordinate
preserves all other indeterminates. -/
theorem positive_change {k : V →₀ ℕ} (hk : Target O k) (h₂ : IsNilpotent (2:MV))
    {i : V} {f U H H' : MV} (hf : f ∈ slow i) (hu : U ∈ flat i)
    (hh : H ∈ flat i) (hh' : H' ∈ flat i) (h : (2:MV) ∣ H-H') (n : ℕ) :
    (f * (U + MvPolynomial.X i * H)^n).coeff k =
      (f * (U + MvPolynomial.X i * H')^n).coeff k := by
  rw [add_comm U,add_comm U,add_pow,add_pow,Finset.mul_sum,Finset.mul_sum,
    MvPolynomial.coeff_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨z,hz,he⟩ := flat_power h₂ hh hh' h j
  let a : MV := f * z * U^(n-j) * (n.choose j : MV)
  have ha : a ∈ slow i := (slow i).mul_mem ((slow i).mul_mem
    ((slow i).mul_mem hf hz) ((slow i).pow_mem (flat_le i hu) _)) (natCast_mem _ _)
  rw [← sub_eq_zero]
  have hs : ∀ p q : MV, p.coeff k - q.coeff k = (p-q).coeff k := fun p q =>
    (map_sub (MvPolynomial.coeffAddMonoidHom k) p q).symm
  rw [hs]
  refine Eq.trans (congrArg (fun p : MV => p.coeff k) ?_) (pay hk ha j)
  rw [mul_pow,mul_pow (MvPolynomial.X i)]
  dsimp only [a]
  linear_combination f * (MvPolynomial.X i : MV)^j * U^(n-j) * (n.choose j : MV) * he

def marked (s : Finset (Finset V)) (c : Finset V → MV) : MV := ∑ t ∈ s, mark t (c t)

theorem marked_split (s : Finset (Finset V)) (c : Finset V → MV) (i : V)
    (h : ∀ t ∈ s, c t ∈ flat i) : Split i (marked s c) := by
  induction s using Finset.induction_on with
  | empty => rw [marked,Finset.sum_empty]; exact flat_split (flat i).zero_mem
  | @insert t s ht ih =>
    rw [marked,Finset.sum_insert ht]
    exact split_add (mark_split _ _ _ (h t (Finset.mem_insert_self _ _)))
      (ih (fun u hu => h _ (Finset.mem_insert_of_mem hu)))

theorem all_positive {k : V →₀ ℕ} (hk : Target O k) (h₂ : IsNilpotent (2:MV))
    (s : Finset (Finset V)) (hs : ∀ t ∈ s, t.Nonempty)
    (c c' : Finset V → MV) (hc : ∀ t ∈ s, ∀ i, c t ∈ flat i)
    (hc' : ∀ t ∈ s, ∀ i, c' t ∈ flat i)
    (hcc : ∀ t ∈ s, (2:MV) ∣ c t - c' t)
    (f B : MV) (hf : ∀ i, f ∈ slow i) (hb : ∀ i, Split i B) (n : ℕ) :
    (f * (B+marked s c)^n).coeff k = (f * (B+marked s c')^n).coeff k := by
  induction s using Finset.induction_on generalizing B with
  | empty => simp [marked]
  | @insert t s ht ih =>
    have h₀ := Finset.mem_insert_self t s
    have h₁ : ∀ u ∈ s, u ∈ insert t s := fun _ hu => Finset.mem_insert_of_mem hu
    have hr := ih (fun u hu => hs _ (h₁ u hu)) (fun u hu => hc _ (h₁ u hu))
      (fun u hu => hc' _ (h₁ u hu)) (fun u hu => hcc _ (h₁ u hu))
      (B+mark t (c t)) (fun i => split_add (hb i) (mark_split i t _ (hc _ h₀ i)))
    rw [show marked (insert t s) c = mark t (c t)+marked s c from Finset.sum_insert ht,
      show marked (insert t s) c' = mark t (c' t)+marked s c' from Finset.sum_insert ht,
      ← add_assoc,hr,add_right_comm B,← add_assoc B,add_right_comm B (mark t (c' t))]
    obtain ⟨i,hi⟩ := hs t h₀
    obtain ⟨u,v,hu,hv,he⟩ := split_add (hb i)
      (marked_split s c' i (fun j hj => hc' _ (h₁ j hj) i))
    obtain ⟨e,hp⟩ := remove hi (hc t h₀ i)
    obtain ⟨e',hp'⟩ := remove hi (hc' t h₀ i)
    rw [he,e,e',add_assoc,add_assoc,← mul_add,← mul_add]
    apply positive_change hk h₂ (hf i) hu ((flat i).add_mem hv hp) ((flat i).add_mem hv hp')
    rw [add_sub_add_left_eq_sub,mark,mark,← sub_mul]
    exact dvd_mul_of_dvd_left (hcc _ h₀) _

/-- The empty-slot step. Expand exactly one of the n nonempty
factors, choose one of its marked coordinates and use 'chosen'.
This works without an inverse even when the constant is zero. -/
theorem empty_part {k : V →₀ ℕ} (hk : Target O k) (h₂ : IsNilpotent (2:MV))
    (s : Finset (Finset V)) (hs : ∀ t ∈ s, t.Nonempty)
    (c : Finset V → MV) (hc : ∀ t ∈ s, ∀ i, c t ∈ flat i)
    {f z z' : MV} (hf : ∀ i, f ∈ slow i) (hz : ∀ i, z ∈ flat i) (hz' : ∀ i, z' ∈ flat i)
    (h : (2:MV) ∣ z-z') (m n : ℕ) (hm : (2:MV)*(m+n : ℕ) = 0) :
    (f * (marked s c)^n * (z^m-z'^m)).coeff k = 0 := by
  cases n with
  | zero =>
    obtain ⟨a,ha⟩ := power_difference h₂ h m
    rw [add_zero] at hm
    rw [ha,hm,zero_mul,mul_zero]
    rfl
  | succ n =>
    have e : (2:MV) * (m:MV) = -(2*((n:MV)+1)) := by
      rw [Nat.cast_add,Nat.cast_succ,mul_add] at hm
      exact eq_neg_of_add_eq_zero_left hm
    let L := marked s c
    rw [pow_succ',show marked s c * (marked s c)^n =
      (∑ t ∈ s, mark t (c t)) * L^n by rfl,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,
      MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨i,hi⟩ := hs t ht
    obtain ⟨r,hr,he⟩ := flat_power h₂ (hz i) (hz' i) h m
    obtain ⟨hu,hv⟩ := remove hi (hc t ht i)
    have hf' := (slow i).neg_mem ((slow i).mul_mem
      ((slow i).mul_mem (hf i) hr) (flat_le i hv))
    have hL : Split i L := marked_split _ _ _ (fun u h => hc _ h i)
    refine Eq.trans (congrArg (fun p : MV => p.coeff k) ?_) (chosen hk hf' hL n)
    rw [hu,he,e]
    ring

theorem empty_change {k : V →₀ ℕ} (hk : Target O k) (h₂ : IsNilpotent (2:MV))
    (s : Finset (Finset V)) (hs : ∀ t ∈ s, t.Nonempty)
    (c : Finset V → MV) (hc : ∀ t ∈ s, ∀ i, c t ∈ flat i)
    {f z z' : MV} (hf : ∀ i, f ∈ slow i) (hz : ∀ i, z ∈ flat i) (hz' : ∀ i, z' ∈ flat i)
    (h : (2:MV) ∣ z-z') (n : ℕ) (hn : (2:MV)*((n:MV)+1) = 0) :
    (f*z*(z+marked s c)^n).coeff k = (f*z'*(z'+marked s c)^n).coeff k := by
  rw [add_comm z,add_comm z',add_pow,add_pow,Finset.mul_sum,Finset.mul_sum,
    MvPolynomial.coeff_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← sub_eq_zero,← show ∀ u v : MV, (u-v).coeff k = u.coeff k - v.coeff k from
    fun u v => map_sub (MvPolynomial.coeffAddMonoidHom k) u v]
  have hp : ∀ i, f * (n.choose j : MV) ∈ slow i :=
    fun i => (slow i).mul_mem (hf i) (natCast_mem _ _)
  have hmn : (2:MV)*((n-j+1+j : ℕ) : MV) = 0 := by
    have hle := Finset.mem_range.mp hj
    rw [show n-j+1+j = n+1 by omega,Nat.cast_add,Nat.cast_one,hn]
  refine Eq.trans (congrArg (fun p : MV => p.coeff k) ?_)
    (empty_part hk h₂ s hs c hc hp hz hz' h (n-j+1) j hmn)
  rw [pow_succ z,pow_succ z']
  ring

/-- D3 in the finite coefficient box. The list need not contain all
subsets, but does not include the distinguished empty slot. The one
extra factor at that slot accounts for the index n+1. -/
theorem stable {k : V →₀ ℕ} (hk : Target O k) (h₂ : IsNilpotent (2:MV))
    (s : Finset (Finset V)) (hs : ∀ t ∈ s, t.Nonempty)
    (c c' : Finset V → MV) (hc : ∀ t ∈ s, ∀ i, c t ∈ flat i)
    (hc' : ∀ t ∈ s, ∀ i, c' t ∈ flat i) (hcc : ∀ t ∈ s, (2:MV) ∣ c t - c' t)
    {f z z' : MV} (hf : ∀ i, f ∈ slow i) (hz : ∀ i, z ∈ flat i) (hz' : ∀ i, z' ∈ flat i)
    (h : (2:MV) ∣ z-z') (n : ℕ) (hn : (2:MV)*((n:MV)+1) = 0) :
    (f*(z+marked s c)^n*z).coeff k = (f*(z'+marked s c')^n*z').coeff k := by
  rw [mul_right_comm,mul_right_comm f _ z',
    all_positive hk h₂ s hs c c' hc hc' hcc (f*z) z
      (fun i => (slow i).mul_mem (hf i) (flat_le i (hz i))) (fun i => flat_split (hz i)) n]
  exact empty_change hk h₂ s hs c' hc' hf hz hz' h n hn

theorem D_pow (i : V) (x : MV) (n : ℕ) :
    euler i (x^n) = n * x^(n-1) * euler i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ x n.succ,D_mul,ih,Nat.succ_sub_one,Nat.succ_sub_one,
        pow_succ x n]
      simp only [Nat.cast_succ]
      ring

theorem power_mem (i : V) (b x : MV) (n : ℕ) (h : b*n = 0) :
    x^n ∈ quiet i b := by
  change b * euler i (x^n) = 0
  rw [D_pow,← mul_assoc,← mul_assoc,h,zero_mul,zero_mul]

theorem flat_shape (i : V) (p : MV) :
    p ∈ flat i ↔ ∀ m, (m i:O)*p.coeff m = 0 := by
  rw [mem_flat]
  constructor
  · intro h m
    rw [← coeff_D,h]
    rfl
  intro h
  exact MvPolynomial.ext _ _ fun m => (coeff_D i p m).trans (h m)

theorem slow_shape (i : V) (p : MV) :
    p ∈ slow i ↔ ∀ m, (2:O)*(m i:O)*p.coeff m = 0 := by
  change (2:MV) * euler i p = 0 ↔ _
  rw [two_mul]
  constructor
  · intro h m
    rw [mul_assoc,← coeff_D,two_mul,← Finsupp.add_apply,← AddMonoidAlgebra.coeff_add,h]
    rfl
  intro h
  apply MvPolynomial.ext
  intro m
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_D,← two_mul,← mul_assoc,h]
  rfl

omit [DecidableEq V] in
theorem congruent_power {p q : MV} (hz : (2:MV)^4 = 0) (h : (2:MV) ∣ p-q)
    {n : ℕ} (hn : 8 ∣ n) : p^n = q^n := by
  have e := lift_gain 3 h
  rw [show 3+1 = 4 from rfl,hz,zero_dvd_iff,sub_eq_zero] at e
  obtain ⟨r,rfl⟩ := hn
  rw [pow_mul,pow_mul,show p^8 = q^8 from e]

/-- D3 at (6B.6). P₂, P₃, the cleared collision product and the other
eighth powers may all be changed at the same time. Neither residue
determinant is required to be a unit. -/
theorem density_four {k : V →₀ ℕ} (hk : ∀ i, k i = 64*512 ∨ k i = 64*(2^21-512)+240)
    (hz : (2:O)^4 = 0) (s : Finset (Finset V)) (hs : ∀ t ∈ s, t.Nonempty)
    (c c' : Finset V → MV) (hc : ∀ t ∈ s, ∀ i, c t ∈ flat i)
    (hc' : ∀ t ∈ s, ∀ i, c' t ∈ flat i) (hcc : ∀ t ∈ s, (2:MV) ∣ c t - c' t)
    {z z' p₂ p₂' p₃ p₃' w w' g g' : MV} (h₀ : ∀ i, z ∈ flat i) (h₀' : ∀ i, z' ∈ flat i)
    (he : (2:MV) ∣ z-z') (h₂ : (2:MV) ∣ p₂-p₂') (h₃ : (2:MV) ∣ p₃-p₃')
    (hw : (2:MV) ∣ w-w') (hg : (2:MV) ∣ g-g')
    (L : ℕ) (hL : 8 ∣ L) :
    (g^8 * p₂^(2^33-8) * p₃^(L-2^33) * w^240 * (z+marked s c)^7 * z).coeff k =
    (g'^8 * p₂'^(2^33-8) * p₃'^(L-2^33) * w'^240 * (z'+marked s c')^7 * z').coeff k := by
  have hs₁ : (2:MV)^4 = 0 := by
    have h := congrArg (MvPolynomial.C (σ := V)) hz
    simp only [map_pow,map_zero,show MvPolynomial.C (σ := V) (2:O) = 2 by
      rw [show (2:O) = 1+1 by norm_num,map_add,map_one]; norm_num] at h
    exact h
  have hs₂ : (2:MV) * ((7:MV)+1) = 0 := by
    convert hs₁ using 1
    ring
  have hN : 8 ∣ L-2^33 := Nat.dvd_sub hL (by decide)
  have ht : Target O k := by
    intro i
    have e : 8 ∣ k i := by rcases hk i with h|h <;> rw [h] <;> decide
    obtain ⟨r,hr⟩ := e
    rw [hr,Nat.cast_mul,← mul_assoc,show (2:O) * (↑(8:ℕ):O) = (2:O)^4 by norm_num,hz,zero_mul]
  have hpow : ∀ i (x : MV) n, 8 ∣ n → x^n ∈ slow i := by
    intro i x n hn
    apply power_mem
    obtain ⟨r,hr⟩ := hn
    rw [hr,Nat.cast_mul,← mul_assoc,show (2:MV) * (↑(8:ℕ):MV) = (2:MV)^4 by norm_num,hs₁,zero_mul]
  rw [congruent_power hs₁ h₂ (by decide : 8 ∣ 2^33-8),congruent_power hs₁ h₃ hN,
    congruent_power hs₁ hw (by decide : 8 ∣ 240),congruent_power hs₁ hg (dvd_refl _)]
  apply stable ht ⟨4,hs₁⟩ s hs c c' hc hc' hcc _ h₀ h₀' he 7 hs₂
  intro i
  exact (slow i).mul_mem ((slow i).mul_mem ((slow i).mul_mem
    (hpow _ _ _ (dvd_refl _)) (hpow _ _ _ (by decide))) (hpow _ _ _ hN)) (hpow _ _ _ (by decide))

end Euler

/-! An actual coefficient ring. Use a monic lift of the chosen
irreducible polynomial, with no assumptions about Hensel lifts. -/
namespace Radix
variable {ℓ : ℕ} (h : 0 < ℓ)

def rho (h : 0 < ℓ) : ZMod (2^ℓ) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 h.ne') _

theorem even {a : ZMod (2^ℓ)} (ha : rho h a = 0) : (2:ZMod (2^ℓ)) ∣ a := by
  have he : (a.val : ZMod 2) = 0 := by rw [← map_natCast (rho h),ZMod.natCast_zmod_val,ha]
  obtain ⟨b,hb⟩ := (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mp he
  exact ⟨(b:ZMod (2^ℓ)), by simpa using (congrArg (fun m : ℕ => (m:ZMod (2^ℓ))) hb)⟩

variable {p : (ZMod 2)[X]} {g : (ZMod (2^ℓ))[X]} (hg : g.map (rho h) = p)

def reduce (hg : g.map (rho h) = p) : AdjoinRoot g →+* AdjoinRoot p :=
  AdjoinRoot.map (rho h) g p (dvd_of_eq hg.symm)

theorem reduce_mk (u : (ZMod (2^ℓ))[X]) :
    reduce h hg (AdjoinRoot.mk g u) = AdjoinRoot.mk p (u.map (rho h)) := by
  rw [reduce,AdjoinRoot.map,AdjoinRoot.lift_mk,← Polynomial.eval₂_map,
    ← AdjoinRoot.algebraMap_eq,← Polynomial.aeval_def,AdjoinRoot.aeval_eq]

theorem onto : Function.Surjective (reduce h hg) := by
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih f =>
    obtain ⟨u,rfl⟩ := Polynomial.map_surjective (rho h) (ZMod.castHom_surjective _) f
    exact ⟨_,reduce_mk h hg u⟩

theorem even_red (x : AdjoinRoot g) (hx : reduce h hg x = 0) : (2:AdjoinRoot g) ∣ x := by
  induction x using AdjoinRoot.induction_on with
  | ih f =>
    rw [reduce_mk,AdjoinRoot.mk_eq_zero] at hx
    obtain ⟨w,hw⟩ := hx
    obtain ⟨v,hv⟩ := Polynomial.map_surjective (rho h) (ZMod.castHom_surjective _) w
    have hd : C (2:ZMod (2^ℓ)) ∣ f-g*v := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      apply even h
      rw [← coeff_map,Polynomial.map_sub,Polynomial.map_mul,hg,hv,hw,sub_self,coeff_zero]
    obtain ⟨u,hu⟩ := hd
    have he := congrArg (AdjoinRoot.mk g) hu
    rw [map_sub,map_mul,AdjoinRoot.mk_self,zero_mul,sub_zero,map_mul] at he
    refine ⟨AdjoinRoot.mk g u,?_⟩
    rw [he,show AdjoinRoot.mk g (C (2:ZMod (2^ℓ))) = 2 by
      rw [show (2:ZMod (2^ℓ)) = 1+1 by norm_num,map_add,map_one,map_add,map_one]
      norm_num]

def digits [Fact (Irreducible p)] : Digits (AdjoinRoot g) (AdjoinRoot p) ℓ where
  red := reduce h hg
  onto := onto h hg
  even := even_red h hg
  killed := by
    have hz : (2:ZMod (2^ℓ))^ℓ = 0 := by
      have he := CharP.cast_eq_zero (ZMod (2^ℓ)) (2^ℓ)
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using he
    have e := congrArg (AdjoinRoot.of g) hz
    rw [map_pow,map_zero,show AdjoinRoot.of g (2:ZMod (2^ℓ)) = 2 by
      rw [show (2:ZMod (2^ℓ)) = 1+1 by norm_num,map_add,map_one]
      norm_num] at e
    exact e

theorem exists_ring [Fact (Irreducible p)] (hp : p.Monic) :
    ∃ g : (ZMod (2^ℓ))[X], g.Monic ∧ g.map (rho h) = p ∧ g.natDegree = p.natDegree ∧
      Nonempty (Digits (AdjoinRoot g) (AdjoinRoot p) ℓ) := by
  obtain ⟨g,he,hd,hm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (f := rho h) (ZMod.castHom_surjective _) p) hp
  exact ⟨g,hm,he,hd,⟨digits h he⟩⟩

end Radix

theorem scaled_coeff (β : O) (n j : ℕ) :
    ((1 + C β * X)^n).coeff j = β^j * n.choose j := by
  rw [add_comm,add_pow,finsetSum_coeff]
  by_cases h : j ≤ n
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
    · rw [mul_pow,one_pow,mul_one,← C_pow,show (↑(n.choose j) : O[X]) = C (↑(n.choose j) : O) by simp,
        coeff_mul_C,coeff_C_mul_X_pow,ite_eq_left rfl]
    intro k _ e
    rw [mul_pow,one_pow,mul_one,← C_pow,show (↑(n.choose k) : O[X]) = C (↑(n.choose k) : O) by simp,
      coeff_mul_C,coeff_C_mul_X_pow,ite_eq_right (Ne.symm e),zero_mul]
  rw [Nat.choose_eq_zero_of_lt (by omega : n < j),Nat.cast_zero,mul_zero]
  apply Finset.sum_eq_zero
  intro k hk
  have he := Finset.mem_range.mp hk
  rw [mul_pow,one_pow,mul_one,← C_pow,show (↑(n.choose k) : O[X]) = C (↑(n.choose k) : O) by simp,
    coeff_mul_C,coeff_C_mul_X_pow,ite_eq_right (by omega),zero_mul]

/-- Coefficient after the cleared frame substitution, one coordinate.
The off-target exponent is a positive multiple of B minus one away
from the diagonal. No bound is imposed on the degree of the input. -/
theorem frame_coeff {B k N : ℕ} (hp : Period O B k) (hN : B ∣ N) (hn : 0 < N)
    (β : O) (a : ℕ) :
    (((1+C β * X)^(N+k-1-a))* X^a).coeff k = if a = k then 1 else 0 := by
  rw [coeff_mul_X_pow']
  by_cases h : a ≤ k
  · rw [ite_eq_left h,scaled_coeff,show N+k-1-a = N+(k-a)-(0+1) by omega,
      period_negative hp hN hn (Nat.sub_le k a)]
    by_cases e : a = k
    · simp [e]
    simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k-a),e]
  simp [h,show a ≠ k by omega]

/-- Diagonal extraction on every monomial of a finite expansion. -/
theorem frame_pair {B B' k k' N N' : ℕ}
    (hp : Period O B k) (hp' : Period O B' k') (hN : B ∣ N) (hn : 0 < N)
    (hN' : B' ∣ N') (hn' : 0 < N') (β : O) (a c : ℕ) :
    (((1+C β * X)^(N+k-1-a))* X^a).coeff k *
      (((1+C β * X)^(N'+k'-1-c))* X^c).coeff k' =
    if a = k ∧ c = k' then 1 else 0 := by
  rw [frame_coeff hp hN hn,frame_coeff hp' hN' hn']
  split_ifs <;> simp_all

theorem frame_four (hz : (2:O)^4 = 0) (β : O) (a c N : ℕ) (hN : 2^21 ∣ N) (hn : 0 < N) :
    (((1+C β * X)^(N+64*512-1-a))* X^a).coeff (64*512) *
    (((1+C β * X)^(2^33+(64*(2^21-512)+240)-1-c))* X^c).coeff (64*(2^21-512)+240) =
      if a = 64*512 ∧ c = 64*(2^21-512)+240 then 1 else 0 := by
  exact frame_pair (period_pow 4 17 _ hz (by decide)) (period_pow 4 29 _ hz (by decide))
    hN hn (dvd_refl _) (by decide) β a c

end Density

/-! ## The two quadratic presentations in the finite return

A monomial reduction may introduce new forbidden pairs. We compare the
two first reductions on the *original* disjoint pairs before recurring.
This applies over the full coefficient algebra, including its zero divisors.
-/

namespace Return
open MvPolynomial
variable {I V K : Type} [CommRing K]

structure Rules (I V K : Type) [CommRing K] where
  head : I → V →₀ ℕ
  rhs : I → MvPolynomial V K
  weight : (V →₀ ℕ) →+ ℕ
  lt : ∀ i a, a ∈ (rhs i).support → weight a < weight (head i)
  disjoint : ∀ i j, i ≠ j → ∀ m, head i ≤ m → head j ≤ m → head i + head j ≤ m

namespace Rules
variable (r : Rules I V K)

def Free (m : V →₀ ℕ) := ¬∃ i, r.head i ≤ m

theorem down (i : I) (x a : V →₀ ℕ) (ha : a ∈ (r.rhs i).support) :
    r.weight (a + x) < r.weight (r.head i + x) := by
  rw [map_add,map_add]
  exact Nat.add_lt_add_right (r.lt i a ha) _

def reduce (m : V →₀ ℕ) : MvPolynomial V K := by
  classical
  exact if h : ∃ i, r.head i ≤ m then
    ∑ a : (r.rhs h.choose).support, C ((r.rhs h.choose).coeff a.val) *
      reduce (a.val + (m - r.head h.choose))
  else monomial m 1
termination_by r.weight m
decreasing_by
  have hlt := r.down h.choose (m - r.head h.choose) a.val a.property
  rwa [add_tsub_cancel_of_le h.choose_spec] at hlt

theorem reduce_free {m : V →₀ ℕ} (hm : r.Free m) : r.reduce m = monomial m 1 := by
  rw [reduce,dite_eq_right hm]

theorem reduce_step (m : V →₀ ℕ) (h : ∃ i, r.head i ≤ m) :
    r.reduce m = ∑ a : (r.rhs h.choose).support, C ((r.rhs h.choose).coeff a.val) *
      r.reduce (a.val + (m - r.head h.choose)) := by
  rw [reduce,dite_eq_left h]


def replace (i : I) (x : V →₀ ℕ) :=
  ∑ a : (r.rhs i).support, C ((r.rhs i).coeff a.val) * r.reduce (a.val + x)

/-- A prescribed first pair gives the same normal form as the chosen one. -/
theorem first (i : I) (x : V →₀ ℕ) :
    r.reduce (r.head i + x) = r.replace i x := by
  classical
  generalize hn : r.weight (r.head i + x) = n
  induction n using Nat.strong_induction_on generalizing i x with
  | h n ih =>
    have diamond (k l : I) (y : V →₀ ℕ) (hw : r.weight (r.head k + (r.head l + y)) = n) :
        r.replace k (r.head l + y) =
          ∑ a : (r.rhs k).support, ∑ b : (r.rhs l).support,
          C ((r.rhs k).coeff a.val) * C ((r.rhs l).coeff b.val) *
            r.reduce (a.val + b.val + y) := by
      unfold replace
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha := r.down k (r.head l + y) a.val a.property
      rw [hw,add_left_comm] at ha
      rw [add_left_comm a.val,ih _ ha l (a.val + y) rfl,replace,Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_assoc,add_left_comm b.val,add_assoc]
    have he : ∃ j, r.head j ≤ r.head i + x := ⟨i,le_self_add⟩
    rw [r.reduce_step _ he]
    let j := he.choose
    change r.replace j (r.head i + x - r.head j) = _
    by_cases e : i = j
    · rw [← e,add_tsub_cancel_left]
    obtain ⟨y,hy⟩ := exists_add_of_le (r.disjoint i j e _ le_self_add he.choose_spec)
    rw [add_assoc] at hy
    have hx := add_left_cancel hy
    rw [hy,add_left_comm (r.head i),add_tsub_cancel_left,hx]
    rw [hx] at hn
    rw [diamond i j y hn,diamond j i y (by rw [add_left_comm]; exact hn),Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm (C ((r.rhs j).coeff b.val)),add_comm b.val]

def normal : MvPolynomial V K →ₗ[K] MvPolynomial V K :=
  (basisMonomials V K).constr K r.reduce

@[simp] theorem normal_mono (m : V →₀ ℕ) (a : K) :
    r.normal (monomial m a) = C a * r.reduce m := by
  have h := (basisMonomials V K).constr_basis K r.reduce m
  rw [coe_basisMonomials] at h
  have he : monomial m a = a • (monomial m (1:K)) := by
    rw [smul_eq_C_mul,C_mul_monomial,mul_one]
  rw [he, map_smul,normal,h,smul_eq_C_mul]

theorem normal_sum (p : MvPolynomial V K) :
    r.normal p = ∑ a : p.support, C (p.coeff a.val) * r.reduce a.val := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum,← Finset.sum_attach]
  simp only [normal_mono,Finset.univ_eq_attach]


def ideal : Ideal (MvPolynomial V K) :=
  Ideal.span (Set.range fun i => monomial (r.head i) 1 - r.rhs i)

abbrev Algebra := MvPolynomial V K ⧸ r.ideal

abbrev π : MvPolynomial V K →+* r.Algebra := Ideal.Quotient.mk r.ideal

theorem rel (i : I) : r.π (monomial (r.head i) 1) = r.π (r.rhs i) :=
  Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))

theorem expand_mul (p : MvPolynomial V K) (m : V →₀ ℕ) (a : K) :
    p * monomial m a = ∑ b : p.support, monomial (b.val+m) (p.coeff b.val * a) := by
  conv_lhs => rw [p.as_sum]
  rw [Finset.sum_mul,← Finset.sum_attach]
  simp only [monomial_mul_monomial,Finset.univ_eq_attach]

theorem kill (i : I) (p : MvPolynomial V K) :
    r.normal ((monomial (r.head i) 1 - r.rhs i) * p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add,map_add,hp,hq,add_zero]
  | monomial m a =>
    rw [sub_mul,monomial_mul_monomial,one_mul,expand_mul,map_sub,sub_eq_zero,
      normal_mono,r.first,replace,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [normal_mono,map_mul,← mul_assoc,mul_comm (C a)]

theorem unique {p q : MvPolynomial V K} (h : r.π p = r.π q) : r.normal p = r.normal q := by
  have he : p-q ∈ Submodule.span (MvPolynomial V K)
      (Set.range fun i => monomial (r.head i) 1 - r.rhs i) := Ideal.Quotient.eq.mp h
  have hz : ∀ y, r.normal ((p-q) * y) = 0 := by
    revert he
    generalize p-q = z
    intro he
    induction he using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact r.kill i
    | zero => simp
    | add x y _ _ hx hy => intro z; rw [add_mul,map_add,hx,hy,add_zero]
    | smul a x _ hx => intro z; rw [smul_eq_mul,mul_comm a,mul_assoc,hx]
  simpa [sub_eq_zero] using hz 1

theorem sound (m : V →₀ ℕ) : r.π (r.reduce m) = r.π (monomial m 1) := by
  by_cases h : r.Free m
  · rw [r.reduce_free h]
  obtain ⟨i,hi⟩ := not_not.mp h
  obtain ⟨x,hx⟩ := exists_add_of_le hi
  rw [hx,r.first,replace,map_sum]
  have hm : monomial (r.head i + x) (1:K) =
      monomial (r.head i) 1 * monomial x 1 := by rw [monomial_mul_monomial,one_mul]
  rw [hm,map_mul,r.rel,← map_mul,expand_mul,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul,sound (a.val+x),← map_mul,C_mul_monomial]
termination_by r.weight m
decreasing_by rw [hx]; exact r.down _ _ _ a.property

@[simp] theorem rep (p : MvPolynomial V K) : r.π (r.normal p) = r.π p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | monomial m a => rw [normal_mono,map_mul,r.sound,← map_mul,C_mul_monomial,mul_one]

def repr (p : r.Algebra) := r.normal (Ideal.Quotient.mk_surjective p).choose

@[simp] theorem repr_π (p : MvPolynomial V K) : r.repr (r.π p) = r.normal p :=
  r.unique (Ideal.Quotient.mk_surjective _).choose_spec

@[simp] theorem π_repr (p : r.Algebra) : r.π (r.repr p) = p := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective p
  exact (congrArg r.π (r.repr_π p)).trans (r.rep p)

def deg (p : r.Algebra) := (r.repr p).totalDegree

def Filtered := ∀ i, (r.rhs i).totalDegree ≤ Finsupp.degree (r.head i)

theorem reduce_degree (hf : r.Filtered) (m : V →₀ ℕ) :
    (r.reduce m).totalDegree ≤ Finsupp.degree m := by
  by_cases h : r.Free m
  · rw [r.reduce_free h]
    exact totalDegree_monomial_le _ _
  obtain ⟨i,hi⟩ := not_not.mp h
  obtain ⟨x,hx⟩ := exists_add_of_le hi
  rw [hx,r.first,replace,map_add]
  apply totalDegree_finsetSum_le
  intro a _
  have ha : Finsupp.degree a.val ≤ Finsupp.degree (r.head i) :=
    (le_totalDegree a.property).trans (hf i)
  have hd := reduce_degree hf (a.val+x)
  rw [map_add] at hd
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact hd.trans (Nat.add_le_add_right ha _)
termination_by r.weight m
decreasing_by rw [hx]; exact r.down _ _ _ a.property

theorem minimal (hf : r.Filtered) (p : MvPolynomial V K) : r.deg (r.π p) ≤ p.totalDegree := by
  rw [deg,repr_π,normal_sum]
  apply totalDegree_finsetSum_le
  intro a _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact (r.reduce_degree hf a.val).trans (le_totalDegree a.property)

theorem coeff_nonfree {a : V →₀ ℕ} (ha : ¬r.Free a) (m : V →₀ ℕ) :
    (r.reduce m).coeff a = 0 := by
  by_cases h : r.Free m
  · rw [r.reduce_free h]
    exact not_ne_iff.mp fun hn => ha ((Finset.mem_singleton.mp
      (support_monomial_subset (mem_support_iff.mpr hn))) ▸ h)
  obtain ⟨i,hi⟩ := not_not.mp h
  obtain ⟨x,hx⟩ := exists_add_of_le hi
  rw [hx,r.first,replace,MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro b _
  rw [coeff_C_mul,coeff_nonfree ha (b.val+x),mul_zero]
termination_by r.weight m
decreasing_by rw [hx]; exact r.down _ _ _ b.property

theorem free_support (p : r.Algebra) {a : V →₀ ℕ} (ha : a ∈ (r.repr p).support) : r.Free a := by
  by_contra h
  apply mem_support_iff.mp ha
  rw [repr,normal_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro b _
  rw [coeff_C_mul,r.coeff_nonfree h,mul_zero]

theorem normal_free {m : V →₀ ℕ} (hm : r.Free m) (a : K) :
    r.normal (monomial m a) = monomial m a := by
  rw [normal_mono,r.reduce_free hm,C_mul_monomial,mul_one]

theorem deg_add (hf : r.Filtered) (p q : r.Algebra) :
    r.deg (p+q) ≤ max (r.deg p) (r.deg q) := by
  have h := r.minimal hf (r.repr p + r.repr q)
  rw [map_add,π_repr,π_repr] at h
  exact h.trans (totalDegree_add _ _)

theorem deg_mul (hf : r.Filtered) (p q : r.Algebra) :
    r.deg (p*q) ≤ r.deg p + r.deg q := by
  have h := r.minimal hf (r.repr p * r.repr q)
  rw [map_mul,π_repr,π_repr] at h
  exact h.trans (totalDegree_mul _ _)

@[simp] theorem deg_zero : r.deg 0 = 0 := by
  have h := r.repr_π 0
  rw [map_zero,map_zero] at h
  rw [deg,h,totalDegree_zero]

section Doubling
variable [CharP K 2]

theorem sq_sum (p : MvPolynomial V K) :
    p^2 = ∑ m ∈ p.support, monomial (2 • m) (p.coeff m ^ 2) := by
  conv_lhs => rw [p.as_sum,← frobenius_def,map_sum]
  simp only [frobenius_def,monomial_pow]

/-- Doubling cannot create a forbidden pair in the coefficient algebra. -/
def SquarefreeHead (r : Rules I V K) := ∀ i v, r.head i v ≤ 1

omit [CharP K 2] in
theorem free_two (hs : r.SquarefreeHead) {m : V →₀ ℕ} (hm : r.Free m) :
    r.Free (2 • m) := by
  rintro ⟨i,hi⟩
  apply hm
  refine ⟨i,fun v => ?_⟩
  have hv := hi v
  rw [two_nsmul,Finsupp.add_apply] at hv
  have := hs i v
  omega

theorem repr_sq (hs : r.SquarefreeHead) (p : r.Algebra) :
    r.repr (p^2) = r.repr p ^ 2 := by
  have h := r.repr_π (r.repr p ^ 2)
  rw [map_pow,π_repr] at h
  rw [h,sq_sum,map_sum]
  exact Finset.sum_congr rfl fun _ ha =>
    r.normal_free (r.free_two hs (r.free_support p ha)) _

theorem sq_degree [IsReduced K] (p : MvPolynomial V K) :
    (p^2).totalDegree = 2 * p.totalDegree := by
  classical
  refine le_antisymm (by rw [sq,two_mul]; exact totalDegree_mul _ _) ?_
  have hd : ∀ a ∈ p.support, Finsupp.degree a ≤ (p^2).totalDegree / 2 := by
    intro a ha
    have he : (p^2).coeff (2 • a) = (p.coeff a)^2 := by
      rw [sq_sum,MvPolynomial.coeff_sum,Finset.sum_eq_single_of_mem a ha,coeff_monomial,
        ite_eq_left rfl]
      intro b _ hb
      rw [coeff_monomial,ite_eq_right]
      intro h
      apply hb
      ext i
      have hi := DFunLike.congr_fun h i
      simp only [two_nsmul,Finsupp.add_apply] at hi
      omega
    have hs : 2 • a ∈ (p^2).support := by
      rw [mem_support_iff,he]
      intro hz
      exact mem_support_iff.mp ha (isNilpotent_iff_eq_zero.mp ⟨2,hz⟩)
    have ht : Finsupp.degree (2 • a) ≤ (p^2).totalDegree := le_totalDegree hs
    rw [two_nsmul,map_add] at ht
    omega
  have : p.totalDegree ≤ (p^2).totalDegree / 2 := Finset.sup_le hd
  omega

theorem exact_double [IsReduced K] (hs : r.SquarefreeHead) (p : r.Algebra) :
    r.deg (p^2) = 2 * r.deg p := by
  rw [deg,r.repr_sq hs,sq_degree,deg]

end Doubling
end Rules

/- The free entries of the monic numerator alternate between diagonal
and off-diagonal according to label parity. Both lists use this index. -/
namespace Middle
variable {p : ℕ}
abbrev Label (p : ℕ) := Bool × Fin p

def pair (a b : Fin p) : Label p →₀ ℕ :=
  Finsupp.single (false,a) 1 + Finsupp.single (true,b) 1

def off (i : Fin p) := Finset.univ.filter fun t : Fin p × Fin p =>
  t.1.val + t.2.val = 2*i.val ∧ t.1 ≠ t.2

def wt (v : Label p) := 2*p^2+1 - v.2.val^2

theorem apart (i j : Fin p) (h : i ≠ j) (m : Label p →₀ ℕ)
    (hi : pair i i ≤ m) (hj : pair j j ≤ m) : pair i i + pair j j ≤ m := by
  rintro ⟨b,k⟩
  rw [Finsupp.add_apply]
  by_cases hk : i = k
  · have h' : j ≠ k := by exact hk ▸ h.symm
    rw [show pair j j (b,k) = 0 by cases b <;> simp [pair,h'],add_zero]
    exact hi _
  rw [show pair i i (b,k) = 0 by cases b <;> simp [pair,hk],zero_add]
  exact hj _

theorem drop_pair {i a b : Fin p} (hs : a.val+b.val = 2*i.val) (hn : a ≠ b) :
    Finsupp.weight wt (pair a b) < Finsupp.weight wt (pair i i) := by
  have ha : a.val^2 ≤ p^2 := Nat.pow_le_pow_left a.isLt.le _
  have hb : b.val^2 ≤ p^2 := Nat.pow_le_pow_left b.isLt.le _
  have hi : i.val^2 ≤ p^2 := Nat.pow_le_pow_left i.isLt.le _
  have hne : a.val ≠ b.val := fun e => hn (Fin.ext e)
  have hsq : 2*i.val^2 < a.val^2 + b.val^2 := by
    have h := congrArg (fun n : ℕ => n^2) hs
    rcases lt_or_gt_of_ne hne with e|e
    · nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt e) (Nat.succ_le_of_lt e),
        Nat.mul_le_mul_left a.val (Nat.succ_le_of_lt e),
        Nat.mul_le_mul_right b.val (Nat.succ_le_of_lt e)]
    · nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt e) (Nat.succ_le_of_lt e),
        Nat.mul_le_mul_left b.val (Nat.succ_le_of_lt e),
        Nat.mul_le_mul_right a.val (Nat.succ_le_of_lt e)]
  simp only [pair,map_add,Finsupp.weight_single,one_smul,wt]
  omega

theorem drop_linear (i : Fin p) (m : Label p →₀ ℕ) (hm : Finsupp.degree m ≤ 1) :
    Finsupp.weight wt m < Finsupp.weight wt (pair i i) := by
  have hl : Finsupp.weight wt m ≤ (2*p^2+1) := by
    calc
      _ ≤ Finsupp.degree m * (2*p^2+1) := by
        rw [Finsupp.weight_eq_sum,Finsupp.degree_eq_sum,Finset.sum_mul]
        exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ _ := (Nat.mul_le_mul_right _ hm).trans_eq (one_mul _)
  have hi : i.val^2 ≤ p^2 := Nat.pow_le_pow_left i.isLt.le _
  simp only [pair,map_add,Finsupp.weight_single,one_smul,wt]
  omega

structure Equations (p : ℕ) (K : Type) [CommRing K] where
  lower : Fin p → MvPolynomial (Label p) K
  linear : ∀ i, (lower i).totalDegree ≤ 1

namespace Equations
variable (E : Equations p K)

def rules : Rules (Fin p) (Label p) K where
  head i := pair i i
  rhs i := E.lower i + ∑ t ∈ off i, monomial (pair t.1 t.2) 1
  weight := Finsupp.weight wt
  disjoint := apart
  lt i a ha := by
    rcases Finset.mem_union.mp (support_add ha) with h|h
    · exact drop_linear i a ((le_totalDegree h).trans (E.linear i))
    obtain ⟨t,ht,ha⟩ := Finset.mem_biUnion.mp (support_sum h)
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]
    exact drop_pair (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2

theorem filtered : E.rules.Filtered := by
  intro i
  change (E.lower i + _).totalDegree ≤ Finsupp.degree (pair i i)
  simp only [pair,map_add,Finsupp.degree_single]
  refine (totalDegree_add _ _).trans (max_le ((E.linear i).trans (by decide)) ?_)
  apply totalDegree_finsetSum_le
  intro t _
  refine (totalDegree_monomial_le _ _).trans ?_
  change Finsupp.degree (pair t.1 t.2) ≤ _
  rw [pair,map_add,Finsupp.degree_single,Finsupp.degree_single]

theorem simple : E.rules.SquarefreeHead := by
  rintro i ⟨b,j⟩
  change pair i i (b,j) ≤ 1
  cases b <;> simp [pair,Finsupp.single_apply] <;> split <;> decide

theorem degree [CharP K 2] [IsReduced K] (x : E.rules.Algebra) (k : ℕ) :
    E.rules.deg (x^(2^k)) = 2^k * E.rules.deg x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_mul,E.rules.exact_double E.simple,ih]
    ring

end Equations
end Middle

namespace Fibre
variable [DecidableEq V] [Fintype V]

def lin (L : Matrix V V K) (i : V) : MvPolynomial V K :=
  ∑ j, monomial (Finsupp.single j 1) (L i j)

omit [DecidableEq V] in
theorem lin_deg (L : Matrix V V K) (i : V) : (lin L i).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_monomial_le _ _).trans ?_
  exact (Finsupp.degree_single j 1).le

def system (L : Matrix V V K) : Rules V V K where
  head i := Finsupp.single i 2
  rhs := lin L
  weight := Finsupp.degree
  lt i a ha := by
    rw [Finsupp.degree_single]
    exact Nat.lt_succ_of_le ((le_totalDegree ha).trans (lin_deg L i))
  disjoint i j hij m hi hj := by
    intro k
    rw [Finsupp.add_apply]
    by_cases h : i = k
    · rw [Finsupp.single_eq_of_ne (show k ≠ j by exact h ▸ hij),add_zero]
      exact hi _
    rw [Finsupp.single_eq_of_ne (Ne.symm h),zero_add]
    exact hj _

def full (V : Type) [Fintype V] := ∑ v : V, Finsupp.single v 1

@[simp] theorem full_apply (i : V) : full V i = 1 := by
  simp [full,Finsupp.finsetSum_apply,Finsupp.single_apply]

@[simp] theorem full_degree : Finsupp.degree (full V) = Fintype.card V := by
  simp [Finsupp.degree_eq_sum]

theorem filtered (L : Matrix V V K) : (system L).Filtered := by
  intro i
  change (lin L i).totalDegree ≤ Finsupp.degree (Finsupp.single i 2)
  rw [Finsupp.degree_single]
  exact (lin_deg L i).trans (by decide)

theorem free_iff (L : Matrix V V K) (m : V →₀ ℕ) :
    (system L).Free m ↔ m ≤ full V := by
  constructor
  · intro h v
    rw [full_apply]
    by_contra! hv
    apply h
    refine ⟨v,?_⟩
    change Finsupp.single v 2 ≤ m
    exact Finsupp.single_le_iff.mpr hv
  · rintro h ⟨v,hv⟩
    have h' := (hv.trans h) v
    change Finsupp.single v 2 v ≤ full V v at h'
    simp at h'

theorem strict (L : Matrix V V K) {m : V →₀ ℕ} (h : ¬(system L).Free m) :
    ((system L).reduce m).totalDegree < Finsupp.degree m := by
  obtain ⟨i,hi⟩ := not_not.mp h
  obtain ⟨x,hx⟩ := exists_add_of_le hi
  rw [hx,Rules.first,Rules.replace,map_add]
  change _ < Finsupp.degree (Finsupp.single i 2) + _
  rw [Finsupp.degree_single,show 2 + Finsupp.degree x = (1 + Finsupp.degree x)+1 by omega]
  apply Nat.lt_succ_of_le
  apply totalDegree_finsetSum_le
  intro a _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine ((system L).reduce_degree (filtered L) _).trans ?_
  rw [map_add]
  exact Nat.add_le_add_right ((le_totalDegree a.property).trans (lin_deg L i)) _

def H (L : Matrix V V K) (x : (system L).Algebra) := ((system L).repr x).coeff (full V)

theorem top_mono (L : Matrix V V K) (m : V →₀ ℕ) (a : K)
    (hm : Finsupp.degree m ≤ Fintype.card V) :
    H L ((system L).π (monomial m a)) = (monomial m a).coeff (full V) := by
  rw [H,Rules.repr_π]
  by_cases h : (system L).Free m
  · rw [Rules.normal_free _ h]
  have hn : m ≠ full V := by rintro rfl; exact h ((free_iff _ _).mpr le_rfl)
  rw [Rules.normal_mono,coeff_C_mul,coeff_monomial,ite_eq_right hn]
  suffices ((system L).reduce m).coeff (full V) = 0 by rw [this,mul_zero]
  by_contra h'
  have he : Finsupp.degree (full V) ≤ ((system L).reduce m).totalDegree :=
    le_totalDegree (mem_support_iff.mpr h')
  rw [full_degree] at he
  exact Nat.lt_irrefl _ ((strict L h).trans_le (hm.trans he))

theorem top (L : Matrix V V K) (p : MvPolynomial V K) (hp : p.totalDegree ≤ Fintype.card V) :
    H L ((system L).π p) = p.coeff (full V) := by
  rw [H,Rules.repr_π]
  conv_lhs => rw [p.as_sum,map_sum,MvPolynomial.coeff_sum]
  conv_rhs => rw [p.as_sum,MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simpa only [H,Rules.repr_π] using top_mono L a (p.coeff a) ((le_totalDegree ha).trans hp)

theorem full_iff (f : V → V) :
    (∑ i, Finsupp.single (f i) 1) = full V ↔ Function.Bijective f := by
  constructor
  · intro h
    apply Finite.surjective_iff_bijective.mp
    intro v
    by_contra! hn
    have e := DFunLike.congr_fun h v
    simp [Finsupp.finsetSum_apply,hn] at e
  · exact fun h => (Equiv.ofBijective f h).sum_comp (fun i => Finsupp.single i 1)

theorem determinant [CharP K 2] (L : Matrix V V K) :
    (∏ i, lin L i).coeff (full V) = L.det := by
  classical
  unfold lin
  rw [Fintype.prod_sum,MvPolynomial.coeff_sum]
  simp only [← monomial_sum_prod,coeff_monomial,full_iff,← Finset.sum_filter]
  rw [← Matrix.det_transpose L,Matrix.det_apply']
  refine Finset.sum_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by injection h)
    (fun e _ => ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.bijective⟩,
      Equiv.coe_fn_injective rfl⟩) ?_
  intro f hf
  rcases Int.isUnit_eq_one_or (Equiv.Perm.sign
    (Equiv.ofBijective f (Finset.mem_filter.mp hf).2)).isUnit with h|h <;>
    simp [h,CharTwo.neg_eq]


variable (L : Matrix V V K)

theorem support_full {m : V →₀ ℕ} (hm : m ≤ full V) :
    m.support = Finset.univ ↔ m = full V := by
  constructor
  · intro h
    ext i
    have hle := hm i
    have hne := Finsupp.mem_support_iff.mp (h ▸ Finset.mem_univ i : i ∈ m.support)
    rw [full_apply] at hle ⊢
    omega
  · rintro rfl
    ext i
    simp

theorem mono_form {m : V →₀ ℕ} (hm : m ≤ full V) (c : K) :
    monomial m c = C c * ∏ i ∈ m.support, X i := by
  rw [monomial_eq]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hle := hm i
  have hne := Finsupp.mem_support_iff.mp hi
  rw [full_apply] at hle
  simp only [show m i = 1 by omega,pow_one]

omit [DecidableEq V] in
theorem word_deg (s : Finset V) (c : K) :
    (C c * ∏ i ∈ s, lin L i).totalDegree ≤ s.card := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ => lin_deg L i).trans_eq (by simp))

theorem word_coeff [CharP K 2] (hL : L.det = 1) {m : V →₀ ℕ} (hm : m ≤ full V) (c : K) :
    (C c * ∏ i ∈ m.support, lin L i).coeff (full V) = (monomial m c).coeff (full V) := by
  rw [coeff_monomial]
  by_cases h : m = full V
  · rw [(support_full hm).mpr h,coeff_C_mul,determinant,hL,mul_one,ite_eq_left h]
  rw [ite_eq_right h]
  by_contra h'
  have he : Finsupp.degree (full V) ≤ m.support.card :=
    (le_totalDegree (mem_support_iff.mpr h')).trans (word_deg L _ _)
  rw [full_degree] at he
  exact h ((support_full hm).mp (Finset.eq_univ_of_card _ (le_antisymm
    (Finset.card_le_univ _) he)))

theorem relation (i : V) : (system L).π (X i)^2 = (system L).π (lin L i) := by
  rw [← map_pow,X_pow_eq_monomial]
  exact (system L).rel i

theorem H_sq_mono [CharP K 2] (hL : L.det = 1) {m : V →₀ ℕ} (hm : m ≤ full V) (c : K) :
    H L ((system L).π (monomial m c ^ 2)) = ((monomial m c).coeff (full V))^2 := by
  rw [mono_form hm c,mul_pow,← Finset.prod_pow,← map_pow,map_mul,map_prod]
  have h : ∀ i, (system L).π ((X i)^2) = (system L).π (lin L i) :=
    fun i => by rw [map_pow,relation]
  simp_rw [h]
  rw [← map_prod,← map_mul,top L _ ((word_deg L _ _).trans (Finset.card_le_univ _)),
    word_coeff L hL hm,← mono_form hm,coeff_monomial,coeff_monomial]
  split <;> simp

/-- Coefficient trace for a simultaneous system of all solution coordinates. -/
theorem H_sq [CharP K 2] (hL : L.det = 1) (x : (system L).Algebra) :
    H L (x^2) = (H L x)^2 := by
  let p := (system L).repr x
  have h : (system L).π p = x := Rules.π_repr _ _
  have he : p^2 = ∑ m ∈ p.support, (monomial m (p.coeff m))^2 := by
    rw [Rules.sq_sum]
    simp only [monomial_pow]
  change ((system L).repr (x^2)).coeff (full V) = (p.coeff (full V))^2
  conv_lhs => rw [← h,← map_pow,Rules.repr_π,he,map_sum,MvPolynomial.coeff_sum]
  conv_rhs => rw [p.as_sum,MvPolynomial.coeff_sum,← frobenius_def,map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hm := (free_iff L a).mp ((system L).free_support x ha)
  simpa only [H,Rules.repr_π,frobenius_def] using H_sq_mono L hL hm (p.coeff a)


section Specialize
variable {F : Type} [CommRing F] [CharP F 2]

def bit (y : V → Bool) : V → F := fun i => if y i then 1 else 0

theorem cube_mono (m : V →₀ ℕ) (hm : Finsupp.degree m ≤ Fintype.card V) (c : F) :
    ∑ y : V → Bool, eval (bit y) (monomial m c) = (monomial m c).coeff (full V) := by
  classical
  rw [coeff_monomial]
  by_cases h : m = full V
  · rw [ite_eq_left h,h,Finset.sum_eq_single (fun _ => true)]
    · simp [eval_monomial,bit,Finsupp.prod]
    · intro y _ hy
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
      rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
      have hz : bit y i = (0:F) := by simp [bit,hi]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [full_apply,pow_one,hz]),mul_zero]
    simp
  rw [ite_eq_right h]
  have hex : ∃ i, m i = 0 := by
    by_contra! hh
    apply h
    have hle : ∀ i ∈ (Finset.univ : Finset V), full V i ≤ m i :=
      fun i _ => by rw [full_apply]; exact Nat.one_le_iff_ne_zero.mpr (hh i)
    ext i
    refine le_antisymm ?_ (hle i (Finset.mem_univ i))
    by_contra! hi
    have hs := Finset.sum_lt_sum hle ⟨i,Finset.mem_univ i,hi⟩
    rw [← Finsupp.degree_eq_sum,← Finsupp.degree_eq_sum,full_degree] at hs
    omega
  obtain ⟨i,hi⟩ := hex
  let flip (y : V → Bool) := Function.update y i (!y i)
  refine Finset.sum_involution (fun y _ => flip y) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro y _
    have he : eval (bit (flip y)) (monomial m c) = eval (bit y) (monomial m c) := by
      rw [eval_monomial,eval_monomial,Finsupp.prod,Finsupp.prod]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hn : j ≠ i := by rintro rfl; exact Finsupp.mem_support_iff.mp hj hi
      simp [bit,flip,hn]
    rw [he,CharTwo.add_self_eq_zero]
  · intro y _ _ he
    have hi' := congrFun he i
    simp [flip] at hi'
  · intro y _
    simp [flip]

theorem cube (p : MvPolynomial V F) (hp : p.totalDegree ≤ Fintype.card V) :
    ∑ y : V → Bool, eval (bit y) p = p.coeff (full V) := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum,MvPolynomial.coeff_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m hm => cube_mono m ((le_totalDegree hm).trans hp) _

def position (W : Matrix V V F) (y : V → Bool) : V → F :=
  fun i => ∑ j, W i j * bit y j

omit [DecidableEq V] [CharP F 2] in
theorem eval_lin (W : Matrix V V F) (y : V → Bool) (i : V) :
    eval (bit y) (lin W i) = position W y i := by
  simp [lin,← C_mul_X_eq_monomial,position]

theorem sum_word (W : Matrix V V F) (hW : W.det = 1) (φ : K →+* F)
    {m : V →₀ ℕ} (hm : m ≤ full V) (c : K) :
    ∑ y, eval₂Hom φ (position W y) (monomial m c) = φ ((monomial m c).coeff (full V)) := by
  calc
    _ = ∑ y, eval (bit y) (C (φ c) * ∏ i ∈ m.support, lin W i) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mono_form hm c]
      simp only [map_mul,map_prod,eval₂Hom_C,eval₂Hom_X',eval_C,eval_lin]
    _ = _ := by
      rw [cube _ ((word_deg W _ _).trans (Finset.card_le_univ _)),word_coeff W hW hm,
        coeff_monomial,coeff_monomial]
      split <;> simp

/-- A squarefree coefficient specializes to the full binary sum. -/
theorem sum_repr (W : Matrix V V F) (hW : W.det = 1) (φ : K →+* F)
    (x : (system L).Algebra) :
    ∑ y, eval₂Hom φ (position W y) ((system L).repr x) = φ (H L x) := by
  rw [H]
  conv_lhs => rw [((system L).repr x).as_sum]
  conv_rhs => rw [((system L).repr x).as_sum]
  simp only [map_sum,MvPolynomial.coeff_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a ha =>
    sum_word W hW φ ((free_iff L a).mp ((system L).free_support x ha)) _

/-- The entries in a solution matrix give all solutions, after extension
to any field where the matrix is invertible. -/
def Solves (φ : K →+* F) (w : V → F) :=
  ∀ i, (w i)^2 = ∑ j, φ (L i j) * w j

def specialize (φ : K →+* F) (w : V → F) (hw : Solves L φ w) :
    (system L).Algebra →+* F :=
  Ideal.Quotient.lift (system L).ideal (eval₂Hom φ w) (by
    suffices (system L).ideal ≤ RingHom.ker (eval₂Hom φ w) from fun _ h => this h
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker]
    change eval₂Hom φ w (monomial (Finsupp.single i 2) 1 - lin L i) = 0
    rw [map_sub,← X_pow_eq_monomial,map_pow,eval₂Hom_X',hw,sub_eq_zero]
    simp [lin,← C_mul_X_eq_monomial])

omit [CharP F 2] in
theorem spec (φ : K →+* F) (w : V → F) (hw : Solves L φ w) (p : MvPolynomial V K) :
    specialize L φ w hw ((system L).π p) = eval₂Hom φ w p := rfl

theorem position_solves (φ : K →+* F) (W : Matrix V V F)
    (hw : (frobenius F 2).mapMatrix W = φ.mapMatrix L * W) (y : V → Bool) :
    Solves L φ (position W y) := by
  intro i
  unfold position
  rw [← frobenius_def,map_sum]
  have hs (j : V) : frobenius F 2 (W i j) = ∑ k, φ (L i k) * W k j :=
    congrArg (fun m => m i j) hw
  have hb (j : V) : frobenius F 2 (bit y j) = (bit y j : F) := by
    unfold bit
    split <;> simp
  simp_rw [map_mul,hs,hb,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem sum_solution (φ : K →+* F) (W : Matrix V V F) (hW : W.det = 1)
    (hw : (frobenius F 2).mapMatrix W = φ.mapMatrix L * W) (x : (system L).Algebra) :
    φ (H L x) = ∑ y, specialize L φ (position W y) (position_solves L φ W hw y) x := by
  rw [← sum_repr L W hW]
  apply Finset.sum_congr rfl
  intro y _
  rw [← spec L φ _ (position_solves L φ W hw y),Rules.π_repr]

end Specialize

section Split
variable {F : Type} [Field F] [CharP F 2]

/- The determinant on independent generic columns is squarefree. Its
class is a nonzero idempotent. The radical theorem then gives a point
where the determinant is one, with no root count or separability test. -/
def copies (M : Matrix V V F) : Matrix (V × V) (V × V) F :=
  Matrix.of fun u v => if u.2 = v.2 then M u.1 v.1 else 0

def generic (V F : Type) [Field F] : Matrix V V (MvPolynomial (V × V) F) :=
  Matrix.of fun i j => X (i,j)

omit [CharP F 2] in
theorem generic_normal (M : Matrix V V F) :
    (system (copies M)).normal (generic V F).det = (generic V F).det := by
  rw [Matrix.det_apply',map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he : (∏ i, generic V F (σ i) i) =
      monomial (∑ i, Finsupp.single (σ i,i) 1) (1:F) := by
    rw [monomial_sum_one]
    rfl
  have hs : (system (copies M)).Free (∑ i, Finsupp.single (σ i,i) 1) := by
    rw [free_iff]
    rintro ⟨i,j⟩
    rw [full_apply,Finsupp.finsetSum_apply,Finset.sum_eq_single j]
    · simp [Finsupp.single_apply]; split <;> decide
    · intro k _ hk
      exact Finsupp.single_eq_of_ne (fun h => hk ((congrArg Prod.snd h).symm))
    simp
  rw [he]
  rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h|h <;>
    simp [h,Rules.normal_free _ hs]


omit [CharP F 2] in
theorem generic_ne (M : Matrix V V F) :
    (system (copies M)).π (generic V F).det ≠ 0 := by
  intro h
  have he := (system (copies M)).unique (q := 0) (h.trans (map_zero _).symm)
  rw [generic_normal,map_zero] at he
  let f := eval (fun ij : V × V => (1 : Matrix V V F) ij.1 ij.2)
  have hi : f.mapMatrix (generic V F) = 1 := by
    ext i j
    change f (X (i,j)) = _
    rw [show f (X (i,j)) = (1 : Matrix V V F) i j from eval_X _]
  apply one_ne_zero (α := F)
  rw [← Matrix.det_one (n := V),← hi,← RingHom.map_det,he,map_zero]

omit [CharP F 2] in
theorem repeated (M : Matrix V V F) (i j : V) :
    lin (copies M) (i,j) = ∑ k, C (M i k) * generic V F k j := by
  simp [lin,Fintype.sum_prod_type,copies,generic,← C_mul_X_eq_monomial,
    apply_ite]

theorem generic_idem (M : Matrix V V F) (hM : M.det = 1) :
    IsIdempotentElem ((system (copies M)).π (generic V F).det) := by
  let r := system (copies M)
  let f := r.π.comp MvPolynomial.C
  have he : r.π.mapMatrix ((frobenius _ 2).mapMatrix (generic V F)) =
      f.mapMatrix M * r.π.mapMatrix (generic V F) := by
    ext i j
    change r.π ((X (i,j))^2) = ∑ k, r.π (C (M i k)) * r.π (generic V F k j)
    rw [map_pow,relation,repeated,map_sum]
    simp only [map_mul,r]
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul,← RingHom.map_det,← RingHom.map_det,← RingHom.map_det,
    ← RingHom.map_det,hM,map_one,one_mul,frobenius_def,map_pow,sq] at h
  exact h

theorem split [IsAlgClosed F] (M : Matrix V V F) (hM : M.det = 1) :
    ∃ W : Matrix V V F, W.det = 1 ∧ (frobenius F 2).mapMatrix W = M * W := by
  let r := system (copies M)
  have hn : (generic V F).det ∉ r.ideal.radical := by
    rintro ⟨n,hn⟩
    have hz : r.π ((generic V F).det ^ n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hn
    apply generic_ne M
    have he := generic_idem M hM
    change r.π _ = 0
    rw [← he.pow_succ_eq n,pow_succ,← map_pow,hz,zero_mul]
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := F),
    MvPolynomial.mem_vanishingIdeal_iff] at hn
  push Not at hn
  obtain ⟨x,hx,hD⟩ := hn
  let f := (aeval (R := F) x).toRingHom
  let W := f.mapMatrix (generic V F)
  have he : (frobenius F 2).mapMatrix W = M * W := by
    ext i j
    have h := hx _ (Ideal.Quotient.eq.mp (r.rel (i,j)))
    change f (monomial (Finsupp.single (i,j) 2) 1 - lin (copies M) (i,j)) = 0 at h
    rw [map_sub,sub_eq_zero,← X_pow_eq_monomial,repeated,map_sum,map_pow] at h
    have hc (a : F) : f (C a) = a := by simp [f]
    simp_rw [map_mul,hc] at h
    exact h
  refine ⟨W,?_,he⟩
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul,hM,one_mul,← RingHom.map_det,frobenius_def,sq] at h
  have hw : W.det ≠ 0 := by unfold W; rw [← RingHom.map_det]; exact hD
  exact mul_left_cancel₀ hw (h.trans (mul_one _).symm)


end Split

section All
variable {F : Type} [Field F] [CharP F 2] (φ : K →+* F)

abbrev Solutions := {w : V → F // Solves L φ w}

def param (W : Matrix V V F) (hw : (frobenius F 2).mapMatrix W = φ.mapMatrix L * W)
    (y : V → Bool) : Solutions L φ :=
  ⟨position W y,position_solves L φ W hw y⟩

theorem exactly (W : Matrix V V F) (hW : W.det = 1)
    (hw : (frobenius F 2).mapMatrix W = φ.mapMatrix L * W) :
    Function.Bijective (param L φ W hw) := by
  classical
  have hu : IsUnit W := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hW]; exact isUnit_one)
  constructor
  · intro y z h
    have he : W *ᵥ bit y = W *ᵥ bit z := congrArg Subtype.val h
    have hb := Matrix.mulVec_injective_of_isUnit hu he
    ext i
    have h' := congrFun hb i
    cases e : y i <;> cases g : z i <;> simp [bit,e,g] at h' ⊢
  · rintro ⟨w,hw'⟩
    obtain ⟨u,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu w
    have he : (frobenius F 2).mapMatrix W *ᵥ ((frobenius F 2) ∘ u) =
        (frobenius F 2).mapMatrix W *ᵥ u := by
      ext i
      rw [show ((frobenius F 2).mapMatrix W *ᵥ (⇑(frobenius F 2) ∘ u)) i =
          frobenius F 2 ((W *ᵥ u) i) from (RingHom.map_mulVec _ W u i).symm,
        hw,← Matrix.mulVec_mulVec]
      exact hw' i
    have hf : IsUnit ((frobenius F 2).mapMatrix W) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [← RingHom.map_det,hW,map_one]; exact isUnit_one)
    have hfix := Matrix.mulVec_injective_of_isUnit hf he
    let y : V → Bool := fun i => decide (u i ≠ 0)
    have hb : (bit y : V → F) = u := by
      funext i
      have hs : u i * u i = u i := by rw [← sq]; exact congrFun hfix i
      by_cases h : u i = 0
      · simp [bit,y,h]
      have hone := mul_left_cancel₀ h (hs.trans (mul_one _).symm)
      simp [bit,y,hone]
    refine ⟨y,Subtype.ext ?_⟩
    change W *ᵥ bit y = W *ᵥ u
    rw [hb]

theorem split_solution [IsAlgClosed F] (hL : L.det = 1) :
    ∃ W : Matrix V V F, W.det = 1 ∧ (frobenius F 2).mapMatrix W = φ.mapMatrix L * W :=
  split _ (by rw [← RingHom.map_det,hL,map_one])

theorem finite_solutions [IsAlgClosed F] (hL : L.det = 1) :
    Nonempty ((V → Bool) ≃ Solutions L φ) := by
  obtain ⟨W,hW,hw⟩ := split_solution L φ hL
  exact ⟨Equiv.ofBijective _ (exactly L φ W hW hw)⟩

def atPoint (w : Solutions L φ) := specialize L φ w.val w.property

theorem H_sum [IsAlgClosed F] (hL : L.det = 1) [Fintype (Solutions L φ)]
    (x : (system L).Algebra) :
    φ (H L x) = ∑ w : Solutions L φ, atPoint L φ w x := by
  obtain ⟨W,hW,hw⟩ := split_solution L φ hL
  rw [sum_solution L φ W hW hw]
  exact Fintype.sum_bijective _ (exactly L φ W hW hw) _ _ fun _ => rfl

end All

end Fibre

namespace Rules

def base (r : Rules I V K) : K →+* r.Algebra := r.π.comp MvPolynomial.C

theorem base_inj (r : Rules I V K) (h : r.Free 0) : Function.Injective r.base := by
  intro a b hab
  have he := r.unique (p := monomial 0 a) (q := monomial 0 b) hab
  rw [r.normal_free h,r.normal_free h] at he
  exact MvPolynomial.C_injective V K he

theorem two (r : Rules I V K) [CharP K 2] (h : r.Free 0) : CharP r.Algebra 2 :=
  charP_of_injective_ringHom (r.base_inj h) 2

end Rules

namespace Cyclic
open Fibre
variable {J : Type} [DecidableEq J] [Fintype J]
abbrev Coord (J : Type) := Fin 2 × J × Fin 2

structure Connection (J K : Type) [CommRing K] where
  step : Equiv.Perm J
  mat : J → Two K
  unit : ∀ i, (mat i).det = 1
  cycle : ∀ i j, ∃ n : ℕ, step^[n] i = j

namespace Connection
variable (P : Connection J K)

def shift : Equiv.Perm (Coord J) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr P.step (Equiv.refl _))

def linear : Matrix (Coord J) (Coord J) K :=
  (Matrix.blockDiagonal (fun t : J × Fin 2 => P.mat t.1)).submatrix P.shift id

theorem linear_det [CharP K 2] : P.linear.det = 1 := by
  rw [linear,Matrix.det_permute,Matrix.det_blockDiagonal]
  rcases Int.isUnit_eq_one_or (Equiv.Perm.sign P.shift).isUnit with h | h <;>
    simp [h,P.unit,CharTwo.neg_eq]

abbrev alg := (system P.linear).Algebra

def entry (j : J) : Two P.alg :=
  Matrix.of fun a b => (system P.linear).π (X (a,j,b))

theorem rows (a b : Fin 2) (i : J) :
    lin P.linear (a,i,b) = ∑ k, C (P.mat (P.step i) a k) * X (k,P.step i,b) := by
  rw [lin,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (P.step i,b)]
  · simp [linear,shift,← C_mul_X_eq_monomial]
  · intro j _ hj
    change monomial _ ((Matrix.blockDiagonal fun t : J × Fin 2 => P.mat t.1)
      (a,P.step i,b) (k,j)) = _
    rw [Matrix.blockDiagonal_apply_ne _ _ _ (Ne.symm hj),monomial_zero]
  simp

theorem two [CharP K 2] : CharP P.alg 2 :=
  (system P.linear).two ((free_iff _ _).mpr zero_le)

theorem transport [CharP K 2] (i : J) :
    let _ := P.two
    (frobenius P.alg 2).mapMatrix (P.entry i) =
      (system P.linear).base.mapMatrix (P.mat (P.step i)) * P.entry (P.step i) := by
  let _ := P.two
  ext a b
  change ((system P.linear).π (X (a,i,b)))^2 = _
  rw [relation,P.rows,map_sum,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => map_mul _ _ _

def δ (i : J) := (P.entry i).det

theorem delta_sq [CharP K 2] (i : J) : P.δ i ^ 2 = P.δ (P.step i) := by
  let _ := P.two
  have he := congrArg Matrix.det (P.transport i)
  rw [Matrix.det_mul,← RingHom.map_det,← RingHom.map_det,P.unit,map_one,one_mul,frobenius_def] at he
  exact he

def select : P.alg := 1 + ∏ i, (1 + P.δ i)

theorem idem [CharP K 2] : P.select ^ 2 = P.select := by
  let _ := P.two
  have hs (a : P.alg) : (1+a)^2 = 1 + a^2 := by
    rw [← frobenius_def,map_add,map_one,frobenius_def]
  rw [select,hs,← Finset.prod_pow]
  simp_rw [hs,P.delta_sq]
  exact congrArg (1 + ·) (Equiv.prod_comp P.step fun i => 1 + P.δ i)

def trace (x : P.alg) := H P.linear (P.select * x)

theorem trace_sq [CharP K 2] (x : P.alg) : P.trace (x^2) = P.trace x ^ 2 := by
  rw [trace,trace,← H_sq P.linear P.linear_det,mul_pow,P.idem]


section Specialized
variable {F : Type} [Field F] [CharP F 2] (φ : K →+* F)
abbrev Pair := Solutions P.linear φ

def value (w : P.Pair φ) (i : J) : Two F := Matrix.of fun a b => w.val (a,i,b)

omit [CharP F 2] in
theorem eval_entry (w : P.Pair φ) (i : J) :
    (atPoint P.linear φ w).mapMatrix (P.entry i) = P.value φ w i := by
  ext a b
  change eval₂Hom φ w.val (X (a,i,b)) = _
  rw [eval₂Hom_X']
  rfl

omit [CharP F 2] in
theorem eval_delta (w : P.Pair φ) (i : J) :
    atPoint P.linear φ w (P.δ i) = (P.value φ w i).det := by
  rw [δ,RingHom.map_det,P.eval_entry]

theorem eval_step [CharP K 2] (w : P.Pair φ) (i : J) :
    (frobenius F 2).mapMatrix (P.value φ w i) =
      φ.mapMatrix (P.mat (P.step i)) * P.value φ w (P.step i) := by
  let _ := P.two
  ext a b
  have h := congrArg (atPoint P.linear φ w)
    (congrArg (fun m => m a b) (P.transport i))
  change atPoint P.linear φ w ((P.entry i a b)^2) = _ at h
  rw [map_pow,Matrix.mul_apply,map_sum] at h
  simp only [map_mul] at h
  rw [← P.eval_entry,← P.eval_entry]
  change atPoint P.linear φ w (P.entry i a b) ^ 2 = _
  rw [h,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change eval₂Hom φ w.val (C _) * _ = _
  rw [eval₂Hom_C]
  rfl

abbrev Frames (o : J) := {w : P.Pair φ // (P.value φ w o).det = 1}

variable [CharP K 2]

omit [CharP F 2] in
theorem same_frame (w : P.Pair φ) {i : J} (hi : (P.value φ w i).det = 1) (j : J) :
    (P.value φ w j).det = 1 := by
  obtain ⟨n,rfl⟩ := P.cycle i j
  induction n with
  | zero => exact hi
  | succ n ih =>
    rw [Function.iterate_succ_apply',← P.eval_delta,← P.delta_sq,map_pow,P.eval_delta,
      ih,one_pow]

theorem selector (o : J) (w : P.Pair φ) [Decidable ((P.value φ w o).det = 1)] :
    atPoint P.linear φ w P.select = if (P.value φ w o).det = 1 then 1 else 0 := by
  have he : atPoint P.linear φ w P.select = 1 + ∏ i, (1+(P.value φ w i).det) := by
    simp only [select,map_add,map_one,map_prod,P.eval_delta]
  rw [he]
  split
  next h =>
    rw [Finset.prod_eq_zero (Finset.mem_univ o) (by rw [h,CharTwo.add_self_eq_zero]),add_zero]
  next h =>
    have hn : ∏ i, (1+(P.value φ w i).det) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _ hi
      apply h
      exact P.same_frame φ w (i := i) (by
        simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hi) o
    have hs := congrArg (atPoint P.linear φ w) P.idem
    rw [map_pow,he,sq,add_mul,one_mul] at hs
    have hz := add_left_cancel (hs.trans (add_zero _).symm)
    exact (mul_eq_zero.mp hz).resolve_left hn

theorem frames_finite [IsAlgClosed F] (o : J) : Finite (P.Frames φ o) := by
  let _ := Fintype.ofEquiv _ (Fibre.finite_solutions P.linear φ P.linear_det).some
  exact inferInstanceAs (Finite {w : P.Pair φ // (P.value φ w o).det = 1})

/-- The same coefficient works at a formal point and on every open
realization. No choices of a first solution column are made in the sum. -/
theorem frames [IsAlgClosed F] (o : J) [Fintype (P.Frames φ o)] (x : P.alg) :
    φ (P.trace x) = ∑ w : P.Frames φ o, atPoint P.linear φ w.val x := by
  classical
  let _ := Fintype.ofEquiv _ (Fibre.finite_solutions P.linear φ P.linear_det).some
  rw [trace,Fibre.H_sum P.linear φ P.linear_det]
  simp only [map_mul,P.selector φ o,ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

end Specialized

/-! ### Opposite full flags have trace one

Use the binary cube functional before passing to the system. Each
node contributes its two-by-two contraction, so determinant expansions
never need a cofactor estimate. -/

abbrev Cell := Fin 2 → Fin 2 → Bool

def cells : (Coord J → Bool) ≃ (J → Cell) where
  toFun y i a b := y (a,i,b)
  invFun z u := z u.2.1 u.1 u.2.2
  left_inv _ := rfl
  right_inv _ := rfl

def parts : Cell ≃ (Bool × Bool) × (Bool × Bool) where
  toFun z := ((z 0 0,z 0 1),(z 1 0,z 1 1))
  invFun t := ![![t.1.1,t.1.2],![t.2.1,t.2.2]]
  left_inv z := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv _ := rfl

def asTwo (K : Type) [CommRing K] (z : Cell) : Two K :=
  Matrix.of fun a b => if z a b then 1 else 0

def contraction (M : Two K) (a b : Fin 2) := (1 + M.det) * M a 0 * M b 1

theorem local_sum (K : Type) [CommRing K] [CharP K 2] (a b : Fin 2) :
    ∑ z : Cell, contraction (asTwo K z) a (1-b) = if a = b then (1:K) else 0 := by
  have hp (t : (Bool × Bool) × (Bool × Bool)) :
      parts.symm t = ![![t.1.1,t.1.2],![t.2.1,t.2.2]] := rfl
  rw [← Equiv.sum_comp parts.symm]
  fin_cases a <;> fin_cases b <;>
    simp [Fintype.sum_prod_type,contraction,asTwo,hp,Matrix.det_fin_two,
      CharTwo.neg_eq,CharTwo.add_self_eq_zero,sub_eq_add_neg]

def column (a : J → Fin 2) (b : Fin 2) : MvPolynomial (Coord J) K :=
  ∏ i, X (a i,i,b)

def vars (i : J) : Two (MvPolynomial (Coord J) K) :=
  Matrix.of fun a b => X (a,i,b)

def sieve (J K : Type) [Fintype J] [CommRing K] : MvPolynomial (Coord J) K :=
  ∏ i : J, (1 + (vars i).det)

omit [DecidableEq J] in
theorem col_bound (a : J → Fin 2) (b : Fin 2) :
    (column (K := K) a b).totalDegree ≤ Fintype.card J := by
  refine (totalDegree_finsetProd _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ => (totalDegree_monomial_le (Finsupp.single (a i,i,b) 1) (1:K)).trans (Finsupp.degree_single _ _).le).trans_eq (by simp)

omit [DecidableEq J] in
theorem sieve_bound :
    (sieve J K).totalDegree ≤ 2 * Fintype.card J := by
  have hx (i : J) (a b : Fin 2) : ((vars i : Two (MvPolynomial (Coord J) K)) a b).totalDegree ≤ 1 := by
    change (X _ : MvPolynomial (Coord J) K).totalDegree ≤ 1
    change (monomial (Finsupp.single (a,i,b) 1) (1:K)).totalDegree ≤ 1
    exact (totalDegree_monomial_le _ _).trans (Finsupp.degree_single _ _).le
  have hd (i : J) : (1 + (vars i : Two (MvPolynomial (Coord J) K)).det).totalDegree ≤ 2 := by
    rw [Matrix.det_fin_two]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (Nat.add_le_add (hx i _ _) (hx i _ _)))
      ((totalDegree_mul _ _).trans (Nat.add_le_add (hx i _ _) (hx i _ _))))
  exact (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ => hd i).trans_eq (by simp [mul_comm]))

theorem realize_sieve : (system P.linear).π (1 + sieve J K) = P.select := by
  rw [map_add,map_one,sieve,map_prod,select]
  congr 1

def opposite (b : J → Fin 2) := fun i => 1 - b i

theorem contract [CharP K 2] (a b : J → Fin 2) :
    (sieve J K * column a 0 * column (opposite b) 1).coeff (full (Coord J)) =
      if a = b then 1 else 0 := by
  have hd : (sieve J K * column a 0 * column (opposite b) 1).totalDegree ≤
      Fintype.card (Coord J) := by
    refine (totalDegree_mul _ _).trans ((Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add sieve_bound (col_bound _ _))) (col_bound _ _)).trans ?_)
    simp [Coord]; omega
  rw [← cube _ hd]
  calc
    _ = ∑ z : J → Cell, ∏ i, contraction (asTwo K (z i)) (a i) (1 - b i) := by
      refine Fintype.sum_equiv cells _ _ fun y => ?_
      simp only [map_mul,sieve,column,map_prod,map_add,map_one,eval_X,← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [RingHom.map_det]
      have he : (eval (bit y : Coord J → K)).mapMatrix (vars i) = asTwo K (cells y i) := by
        ext j k
        change eval _ (X _) = _
        rw [eval_X]
        rfl
      rw [he]
      rfl
    _ = _ := by
      rw [← Fintype.prod_sum (fun i z => contraction (asTwo K z) (a i) (1-b i))]
      simp_rw [local_sum]
      split
      next e => simp [e]
      next e =>
        obtain ⟨i,hi⟩ := Function.ne_iff.mp e
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)


variable [Nonempty J] [CharP K 2]

theorem trace_column (a b : J → Fin 2) :
    P.trace ((system P.linear).π (column a 0 * column (opposite b) 1)) =
      if a = b then 1 else 0 := by
  let t : MvPolynomial (Coord J) K := column a 0 * column (opposite b) 1
  have ht : t.totalDegree ≤ Fintype.card J + Fintype.card J :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (col_bound _ _) (col_bound _ _))
  have hl : t.totalDegree < Fintype.card (Coord J) := by
    have : 0 < Fintype.card J := Fintype.card_pos
    simp [Coord]; omega
  have hd : (t + sieve J K * t).totalDegree ≤ Fintype.card (Coord J) := by
    refine (totalDegree_add _ _).trans (max_le hl.le
      ((totalDegree_mul _ _).trans ((Nat.add_le_add sieve_bound ht).trans ?_)))
    simp [Coord]; omega
  have hz : t.coeff (full (Coord J)) = 0 := by
    by_contra hn
    have h : Finsupp.degree (full (Coord J)) ≤ t.totalDegree := le_totalDegree (mem_support_iff.mpr hn)
    rw [full_degree] at h
    omega
  rw [trace,← P.realize_sieve,← map_mul,add_mul,one_mul,top _ _ hd]
  change (t + sieve J K * t).coeff _ = _
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hz,zero_add]
  unfold t
  rw [← mul_assoc,contract]

def read : MvPolynomial (Coord J) K →ₗ[K] K :=
  (MvPolynomial.lcoeff K (full (Coord J))).comp
    ((system P.linear).normal.comp (LinearMap.mul K _ (1 + sieve J K)))

omit [Nonempty J] [CharP K 2] in
theorem read_apply (p : MvPolynomial (Coord J) K) :
    P.read p = P.trace ((system P.linear).π p) := by
  rw [trace,← P.realize_sieve,← map_mul,H,Rules.repr_π]
  rfl

omit [Nonempty J] [CharP K 2] in
theorem read_mul (c : K) (p : MvPolynomial (Coord J) K) :
    P.read (C c * p) = c * P.read p := by rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

theorem matched (c : (J → Fin 2) → K) :
    P.read ((∑ a, C (c a) * column a 0) * (∑ b, C (c b) * column (opposite b) 1)) =
      (∑ a, c a)^2 := by
  rw [Finset.sum_mul,map_sum,← frobenius_def,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum,map_sum]
  have ht (b : J → Fin 2) :
      P.read (C (c a) * column a 0 * (C (c b) * column (opposite b) 1)) =
        c a * (c b * if a = b then 1 else 0) := by
    rw [mul_assoc,mul_left_comm (column a 0),P.read_mul,P.read_mul,P.read_apply,P.trace_column]
  simp only [ht]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl,mul_one,frobenius_def,sq]
  · intro b _ h; simp [Ne.symm h]
  simp

/-- The base matrix is the evaluation matrix, with rows already
reindexed by the node set. Its determinant need not be a unit here. -/
def flag (A : Matrix J J K) (r : J → Fin 2) (c : Fin 2) : MvPolynomial (Coord J) K :=
  (Matrix.of fun i j => C (A i j) * X (r i,j,c)).det

def weights (A : Matrix J J K) (r : J → Fin 2) (a : J → Fin 2) :=
  ∑ σ : Equiv.Perm J with (fun i => r (σ i)) = a, ∏ i, A (σ i) i

omit [Nonempty J] in
theorem unsigned (M : Matrix J J K) :
    M.det = ∑ σ : Equiv.Perm J, ∏ i, M (σ i) i := by
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h|h <;> simp [h,CharTwo.neg_eq]

omit [Nonempty J] in
theorem weights_sum (A : Matrix J J K) (r : J → Fin 2) : ∑ a, weights A r a = A.det := by
  rw [unsigned]
  exact Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm J => fun i => r (σ i))
    (fun σ => ∏ i, A (σ i) i)

omit [Nonempty J] in
theorem flag_expand (A : Matrix J J K) (r : J → Fin 2) (c : Fin 2) (f : Fin 2 → Fin 2) :
    flag A (f ∘ r) c = ∑ a, C (weights A r a) * column (f ∘ a) c := by
  rw [flag,unsigned]
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm J => fun i => r (σ i))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [weights,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have he := (Finset.mem_filter.mp hσ).2
  rw [← he,column,map_prod,← Finset.prod_mul_distrib]
  rfl

/-- In particular the opposite Vandermonde flags, divided by the two
reference Vandermondes, have trace one in the coefficient algebra. -/
theorem full_flags (A : Matrix J J K) (r : J → Fin 2) :
    P.trace ((system P.linear).π (flag A r 0 * flag A (opposite r) 1)) = A.det^2 := by
  have h₀ : flag A r 0 = ∑ a, C (weights A r a) * column a 0 := flag_expand A r 0 id
  have h₁ : flag A (opposite r) 1 =
      ∑ a, C (weights A r a) * column (opposite a) 1 :=
    flag_expand A r 1 (fun i => 1-i)
  rw [← P.read_apply,h₀,h₁,P.matched,weights_sum]

def both (A : Matrix J J K) (r : J → Fin 2) (c : K) : P.alg :=
  (system P.linear).π (C (c^2) * (flag A r 0 * flag A (opposite r) 1))

theorem trace_one (A : Matrix J J K) (r : J → Fin 2) (c : K) (hc : c * A.det = 1) :
    P.trace (P.both A r c) = 1 := by
  rw [both,← P.read_apply,P.read_mul,P.read_apply,P.full_flags,← mul_pow,hc,one_pow]

theorem frame_exists {F : Type} [Field F] [CharP F 2] [IsAlgClosed F] (φ : K →+* F)
    (o : J) : Nonempty (P.Frames φ o) := by
  classical
  have h := P.trace_one 1 (fun _ => 0) 1 (by simp)
  let _ := P.frames_finite φ o
  let _ := Fintype.ofFinite (P.Frames φ o)
  by_contra! hn
  have he := congrArg φ h
  rw [P.frames φ o,map_one,Finset.sum_of_isEmpty] at he
  exact zero_ne_one he

end Connection
end Cyclic

/-! ### Cost of the simultaneous trace

We count coefficient degree plus solution degree until the final
contraction. The second, uniform estimate will keep the moving columns
fixed and allow arbitrary omitted rows of the two alternating flags.
-/

structure Filtration (K : Type) [CommRing K] where
  deg : K → ℕ
  zero : deg 0 = 0
  one : deg 1 = 0
  add : ∀ x y, deg (x+y) ≤ max (deg x) (deg y)
  mul : ∀ x y, deg (x*y) ≤ deg x + deg y

namespace Filtration
variable (d : Filtration K)

theorem sum {s : Finset I} {f : I → K} {n : ℕ} (h : ∀ i ∈ s, d.deg (f i) ≤ n) :
    d.deg (∑ i ∈ s, f i) ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (d.add _ _).trans (max_le (h a (Finset.mem_insert_self ..))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

theorem prod (s : Finset I) (f : I → K) :
    d.deg (∏ i ∈ s, f i) ≤ ∑ i ∈ s, d.deg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d.one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    exact (d.mul _ _).trans (Nat.add_le_add_left ih _)

end Filtration

namespace Rules
variable (r : Rules I V K) (hf : r.Filtered)

def filtration (hf : r.Filtered) : Filtration r.Algebra where
  deg := r.deg
  zero := r.deg_zero
  one := Nat.eq_zero_of_le_zero (by
    have h := r.minimal hf 1
    rwa [map_one,totalDegree_one] at h)
  add := r.deg_add hf
  mul := r.deg_mul hf

theorem repr_add (x y : r.Algebra) : r.repr (x+y) = r.repr x + r.repr y := by
  have h := r.repr_π (r.repr x + r.repr y)
  rw [map_add,π_repr,π_repr,map_add] at h
  rw [h,← repr_π,← repr_π,π_repr,π_repr]

theorem repr_base (a : K) (x : r.Algebra) : r.repr (r.base a * x) = C a * r.repr x := by
  have h := r.repr_π (C a * r.repr x)
  rw [map_mul,π_repr,← smul_eq_C_mul,map_smul,smul_eq_C_mul,← repr_π,π_repr] at h
  exact h

end Rules

namespace Fibre
variable [Fintype V] [DecidableEq V] (L : Matrix V V K) (d : Filtration K)

/-- Additive span with a joint budget. The representation only
charges the scalar coefficient once, regardless of the word length. -/
inductive Light : ℕ → (system L).Algebra → Prop
  | term {n : ℕ} (a : K) (m : V →₀ ℕ) (h : d.deg a + Finsupp.degree m ≤ n) :
      Light n ((system L).π (monomial m a))
  | add {n : ℕ} {x y : (system L).Algebra} :
      Light n x → Light n y → Light n (x+y)

namespace Light
variable {L d} {n k : ℕ} {x y : (system L).Algebra}

theorem mono (hx : Light L d n x) (h : n ≤ k) : Light L d k x := by
  induction hx with
  | term a m ha => exact term a m (ha.trans h)
  | add _ _ ih ik => exact ih.add ik

theorem mul (hx : Light L d n x) (hy : Light L d k y) : Light L d (n+k) (x*y) := by
  induction hx with
  | add _ _ ih ik => rw [add_mul]; exact ih.add ik
  | term a m ha =>
    induction hy with
    | add _ _ ih ik => rw [mul_add]; exact ih.add ik
    | term b u hb =>
      rw [← map_mul,monomial_mul_monomial]
      apply term
      rw [map_add]
      have := d.mul a b
      omega

theorem base (a : K) (h : d.deg a ≤ n) : Light L d n ((system L).base a) :=
  term a 0 (by simpa)

theorem zero : Light L d n 0 := by
  rw [← map_zero (system L).base]
  exact base 0 (by simp [d.zero])

theorem one : Light L d n 1 := by
  rw [← map_one (system L).base]
  exact base 1 (by simp [d.one])

theorem variable' (i : V) : Light L d 1 ((system L).π (X i)) :=
  term 1 (Finsupp.single i 1) (by rw [d.one,Finsupp.degree_single,zero_add])

theorem sum {s : Finset I} {f : I → (system L).Algebra}
    (h : ∀ i ∈ s, Light L d n (f i)) : Light L d n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem prod {s : Finset I} {f : I → (system L).Algebra} {b : I → ℕ}
    (h : ∀ i ∈ s, Light L d (b i) (f i)) : Light L d (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

end Light

theorem H_add (x y : (system L).Algebra) : H L (x+y) = H L x + H L y := by
  rw [H,Rules.repr_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,H,H]

theorem H_base (a : K) (x : (system L).Algebra) :
    H L ((system L).base a * x) = a * H L x := by
  rw [H,Rules.repr_base,coeff_C_mul,H]

def functional : (system L).Algebra →+ K where
  toFun := H L
  map_add' := H_add L
  map_zero' := by simpa using (H_base L 0 0)

theorem H_term (hL : ∀ i j, d.deg (L i j) ≤ 1) (a : K) (m : V →₀ ℕ) :
    d.deg (H L ((system L).π (monomial m a))) ≤ d.deg a + Finsupp.degree m := by
  by_cases hm : (system L).Free m
  · rw [H,Rules.repr_π,Rules.normal_free _ hm,coeff_monomial]
    split
    · exact Nat.le_add_right _ _
    · rw [d.zero]; exact Nat.zero_le _
  obtain ⟨i,hi⟩ := not_not.mp hm
  change Finsupp.single i 2 ≤ m at hi
  obtain ⟨u,hu⟩ := exists_add_of_le hi
  have he : (system L).π (monomial m a) =
      ∑ j, (system L).π (monomial (Finsupp.single j 1 + u) (L i j * a)) := by
    have he' : monomial m a = X i ^ 2 * monomial u a := by
      rw [hu,X_pow_eq_monomial,monomial_mul_monomial,one_mul]
    rw [he',map_mul,map_pow,relation,lin,map_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [← map_mul,monomial_mul_monomial]
  rw [he]
  change d.deg (functional L _) ≤ _
  rw [map_sum]
  refine d.sum fun j _ => (H_term hL (L i j * a) (Finsupp.single j 1 + u)).trans ?_
  rw [hu,map_add,map_add,Finsupp.degree_single,Finsupp.degree_single]
  have h := d.mul (L i j) a
  have := hL i j
  omega
termination_by Finsupp.degree m
decreasing_by rw [hu,map_add,map_add,Finsupp.degree_single,Finsupp.degree_single]; omega

theorem H_bound (hL : ∀ i j, d.deg (L i j) ≤ 1) {x : (system L).Algebra} {n : ℕ}
    (hx : Light L d n x) : d.deg (H L x) ≤ n := by
  induction hx with
  | term a m h => exact (H_term L d hL a m).trans h
  | add _ _ ih ik => rw [H_add]; exact (d.add _ _).trans (max_le ih ik)

theorem light_det [CharP K 2] [Fintype I] [DecidableEq I]
    (A : Matrix I I (system L).Algebra) (b : I → ℕ)
    (h : ∀ i j, Light L d (b j) (A i j)) : Light L d (∑ j, b j) A.det := by
  let _ := (system L).two ((free_iff _ _).mpr zero_le)
  rw [Cyclic.Connection.unsigned]
  exact Light.sum fun σ _ => Light.prod fun j _ => h (σ j) j

end Fibre

namespace Cyclic.Connection
open Fibre
variable {J : Type} [Fintype J] [DecidableEq J] (P : Connection J K) (d : Filtration K)

theorem light_select [CharP K 2] : Light P.linear d (2 * Fintype.card J) P.select := by
  have he (i : J) : Light P.linear d 2 (P.δ i) := by
    have h := light_det P.linear d (P.entry i) (fun _ => 1)
      (fun a b => Light.variable' (a,i,b))
    simpa [δ] using h
  apply Light.add Light.one
  have hp : Light P.linear d (∑ _i : J, 2) (∏ i, (1 + P.δ i)) :=
    Light.prod (b := fun _ => 2) fun i _ => Light.add Light.one (he i)
  simpa [mul_comm] using hp

def affine := ∀ i a b, d.deg (P.mat i a b) ≤ 1

theorem cost [CharP K 2] (ha : P.affine d) {n : ℕ} {x : P.alg} (hx : Light P.linear d n x) :
    d.deg (P.trace x) ≤ 2 * Fintype.card J + n := by
  refine H_bound _ _ ?_ ((P.light_select d).mul hx)
  intro i j
  rw [linear,Matrix.submatrix_apply,Matrix.blockDiagonal_apply]
  split
  · exact ha _ _ _
  · simp [d.zero]

def functional : P.alg →+ K where
  toFun := P.trace
  map_add' := by intro x y; rw [trace,mul_add,H_add]; rfl
  map_zero' := by rw [trace,mul_zero]; exact map_zero (Fibre.functional _)

theorem trace_base (c : K) (x : P.alg) :
    P.trace ((system P.linear).base c * x) = c * P.trace x := by
  rw [trace,mul_left_comm,H_base,trace]

end Cyclic.Connection

namespace Cyclic.Connection
open Fibre
variable {J : Type} [Fintype J] [DecidableEq J] {P : Connection J K} {d : Filtration K}

/-- A determinant family with m moving columns and at most h new
omitted rows per squaring. Only a scalar multiplier is charged. -/
structure Series (P : Connection J K) (d : Filtration K) (m h : ℕ) where
  contains : ℕ → P.alg → Prop
  bound : ∀ {a x}, contains a x → Light P.linear d m x
  expand : ∀ {a x}, contains a x → ∃ (T : Type) (_ : Fintype T) (c : T → K) (y : T → P.alg),
    x^2 = ∑ i, (system P.linear).base (c i) * y i ∧
      ∀ i, d.deg (c i) ≤ a+h ∧ contains (a+h) (y i)

namespace Series
variable {m n h k : ℕ}

def unit (P : Connection J K) (d : Filtration K) : P.Series d 0 0 where
  contains a x := a = 0 ∧ x = 1
  bound := by rintro _ _ ⟨_,rfl⟩; exact Light.one
  expand := by
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,by simp [d.one]⟩

def join (F : P.Series d m h) (G : P.Series d n k) : P.Series d (m+n) (h+k) where
  contains a x := ∃ b u c v, F.contains b u ∧ G.contains c v ∧ b+c = a ∧ u*v = x
  bound := by
    rintro _ _ ⟨b,u,c,v,hu,hv,rfl,rfl⟩
    exact (F.bound hu).mul (G.bound hv)
  expand := by
    rintro _ _ ⟨b,u,c,v,hu,hv,rfl,rfl⟩
    obtain ⟨A,hA,f,x,he,hx⟩ := F.expand hu
    obtain ⟨B,hB,g,y,he',hy⟩ := G.expand hv
    refine ⟨A × B,inferInstance,fun i => f i.1 * g i.2,fun i => x i.1 * y i.2,?_,?_⟩
    · rw [mul_pow,he,he',Fintype.sum_prod_type,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul,mul_mul_mul_comm]
    · rintro ⟨i,j⟩
      exact ⟨(d.mul _ _).trans ((Nat.add_le_add (hx i).1 (hy j).1).trans_eq (by omega)),
        b+h,x i,c+k,y j,(hx i).2,(hy j).2,by omega,rfl⟩

/-- The least slack must already be at most twice the pole cost.
The crude bound can depend on the moving degree, the result does not. -/
theorem uniform [CharP K 2] (F : P.Series d m h) (hP : P.affine d)
    (hd : ∀ x, d.deg (x^2) = 2 * d.deg x) :
    ∀ {a x}, F.contains a x → d.deg (P.trace x) ≤ a + 2*h := by
  classical
  let ok (c : ℕ) := ∀ {a x}, F.contains a x → d.deg (P.trace x) ≤ a + c
  have hex : ∃ c, ok c := ⟨2 * Fintype.card J + m,
    fun {_ _} hx => (P.cost d hP (F.bound hx)).trans (Nat.le_add_left ..)⟩
  let c := Nat.find hex
  have hc : ok c := Nat.find_spec hex
  suffices hle : c ≤ 2*h from fun {_ _} hx => (hc hx).trans (Nat.add_le_add_left hle _)
  by_contra! hgt
  have hsm : ok (c-1) := by
    intro a x hx
    obtain ⟨T,hT,f,y,he,hy⟩ := F.expand hx
    have hsq : 2 * d.deg (P.trace x) ≤ (a+h) + ((a+h)+c) := by
      rw [← hd,← P.trace_sq,he]
      change d.deg (P.functional _) ≤ _
      rw [map_sum]
      refine d.sum fun i _ => ?_
      change d.deg (P.trace _) ≤ _
      rw [P.trace_base]
      exact (d.mul _ _).trans (Nat.add_le_add (hy i).1 (hc (hy i).2))
    omega
  have : c ≤ c-1 := Nat.find_min' hex hsm
  omega

end Series

def Packed (P : Connection J K) (d : Filtration K) (h : ℕ) (x : P.alg) :=
  ∃ m, ∃ F : P.Series d m h, F.contains 0 x

namespace Packed
variable {h k : ℕ} {x y : P.alg}

theorem mul (hx : P.Packed d h x) (hy : P.Packed d k y) : P.Packed d (h+k) (x*y) := by
  obtain ⟨m,F,hf⟩ := hx
  obtain ⟨n,G,hg⟩ := hy
  exact ⟨_,F.join G,0,x,0,y,hf,hg,rfl,rfl⟩

theorem one : P.Packed d 0 1 := ⟨_,Series.unit P d,rfl,rfl⟩

theorem prod {s : Finset I} {f : I → P.alg}
    (hf : ∀ i ∈ s, P.Packed d h (f i)) : P.Packed d (s.card*h) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.card_empty,zero_mul,Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    exact (hf i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem bound [CharP K 2] (hP : P.affine d) (hd : ∀ a, d.deg (a^2) = 2 * d.deg a)
    (hx : P.Packed d h x) : d.deg (P.trace x) ≤ 2*h := by
  obtain ⟨m,F,hf⟩ := hx
  simpa using F.uniform hP hd hf

end Packed
end Cyclic.Connection

/-! ### Propagating an alternating determinant

Keep m moving columns and d arbitrary unit columns. A square adds p
unit columns. Re-expanding the d+p columns of the reversed inverse costs
at most d+p. This also works when a chosen unit column is repeated.
-/

namespace Pad
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def fill (A : Matrix (X ⊕ Y) X K) (B : Matrix (X ⊕ Y) Y K) : Matrix (X ⊕ Y) (X ⊕ Y) K :=
  Matrix.of fun i => Sum.elim (A i) (B i)

def units (K : Type) [CommRing K] (f : Y → X ⊕ Y) : Matrix (X ⊕ Y) Y K :=
  Matrix.of fun i j => if i = f j then 1 else 0

def minor (A : Matrix (X ⊕ Y) X K) (f : Y → X ⊕ Y) := (fill A (units K f)).det

omit [CommRing K] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
@[simp] theorem left (A : Matrix (X ⊕ Y) X K) (B : Matrix (X ⊕ Y) Y K) (i) (j : X) :
    fill A B i (.inl j) = A i j := rfl

omit [CommRing K] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
@[simp] theorem right (A : Matrix (X ⊕ Y) X K) (B : Matrix (X ⊕ Y) Y K) (i) (j : Y) :
    fill A B i (.inr j) = B i j := rfl

theorem split [CharP K 2] (A : Matrix (X ⊕ Y) X K) (B : Matrix (X ⊕ Y) Y K) :
    (fill A B).det = ∑ σ : Equiv.Perm (X ⊕ Y),
      (∏ i, A (σ (.inl i)) i) * (∏ j, B (σ (.inr j)) j) := by
  rw [Cyclic.Connection.unsigned]
  simp only [Fintype.prod_sum_type,left,right]

omit [Fintype X] in
theorem chosen (σ : Equiv.Perm (X ⊕ Y)) (f : Y → X ⊕ Y) :
    ∏ j, units K f (σ (.inr j)) j =
      if (fun j => σ (.inr j)) = f then 1 else 0 := by
  split
  next h => simp [units,← h]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem expand [CharP K 2] (A : Matrix (X ⊕ Y) X K) (B : Matrix (X ⊕ Y) Y K) :
    (fill A B).det = ∑ f : Y → X ⊕ Y, (∏ j, B (f j) j) * minor A f := by
  rw [split]
  simp only [minor,split,chosen,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (fun j => σ (.inr j))]
  · simp [mul_comm]
  · intro f _ hf; simp [Ne.symm hf]
  simp

def old : (X ⊕ Y) → X ⊕ Y ⊕ Z := (Equiv.sumAssoc X Y Z) ∘ Sum.inl

def reserve (f : Y → X ⊕ Y) : Y ⊕ Z → X ⊕ Y ⊕ Z :=
  Sum.elim (old ∘ f) (fun z => .inr (.inr z))

theorem enlarged (A : Matrix (X ⊕ Y ⊕ Z) X K) (f : Y → X ⊕ Y) :
    minor A (reserve (Z := Z) f) = minor (A.submatrix old id) f := by
  rw [minor,← Matrix.det_submatrix_equiv_self (Equiv.sumAssoc X Y Z)]
  let B := fill (A.submatrix old id) (units K f)
  let C : Matrix Z (X ⊕ Y) K := Matrix.of fun z =>
    Sum.elim (A (.inr (.inr z))) (fun _ => 0)
  have he : (fill A (units K (reserve f))).submatrix (Equiv.sumAssoc X Y Z)
      (Equiv.sumAssoc X Y Z) = Matrix.fromBlocks B 0 C 1 := by
    ext i j
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
      simp [B,C,old,fill,units,reserve,Matrix.fromBlocks,Matrix.one_apply]
    · have e (u : X ⊕ Y) : Sum.inl i = (Equiv.sumAssoc X Y Z) (.inl u) ↔ Sum.inl i = u := by
        cases u <;> simp
      simp [e]
    · have e (u : X ⊕ Y) : Sum.inr (Sum.inl i) = (Equiv.sumAssoc X Y Z) (.inl u) ↔ Sum.inr i = u := by
        cases u <;> simp
      simp [e]
    · have e (u : X ⊕ Y) : Sum.inr (Sum.inr i) ≠ (Equiv.sumAssoc X Y Z) (.inl u) := by
        cases u <;> simp
      simp [e]
  rw [he,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem transform (T : Matrix (X ⊕ Y) (X ⊕ Y) K) (A : Matrix (X ⊕ Y) X K)
    (B : Matrix (X ⊕ Y) Y K) : T * fill A B = fill (T*A) (T*B) := by
  ext i j
  cases j <;> rfl

theorem choose_cols (T U : Matrix (X ⊕ Y) (X ⊕ Y) K) (h : T * U = 1) (f : Y → X ⊕ Y) :
    T * U.submatrix id f = units K f := by
  ext i j
  change (T*U) i (f j) = _
  rw [h,Matrix.one_apply]
  rfl


theorem scaled [CharP K 2] (A B : Matrix (X ⊕ Y) X K) (f : Y → X ⊕ Y)
    (b : X → K) (h : ∀ i j, A i j ^ 2 = b j * B i j) :
    minor A f ^ 2 = (∏ j, b j) * minor B f := by
  let c : X ⊕ Y → K := Sum.elim b (fun _ => 1)
  have he : (frobenius K 2).mapMatrix (fill A (units K f)) =
      Matrix.of fun i j => c j * fill B (units K f) i j := by
    ext i j
    cases j with
    | inl j => exact h i j
    | inr j => by_cases he : i = f j <;> simp [c,units,he]
  rw [minor,← frobenius_def,RingHom.map_det,he,Matrix.det_mul_row,Fintype.prod_sum_type]
  simp [c,minor]

variable {S : Type} [CommRing S]

/-- Determinant transport through any circuit of old and omitted
columns. Coefficients of U live in the connection ring. -/
theorem propagate [CharP S 2] (κ : K →+* S) (A : Matrix (X ⊕ Y) X S)
    (H : Matrix (X ⊕ Y ⊕ Z) X S) (f : Y → X ⊕ Y)
    (T : Matrix (X ⊕ Y ⊕ Z) (X ⊕ Y ⊕ Z) S)
    (U : Matrix (X ⊕ Y ⊕ Z) (X ⊕ Y ⊕ Z) K)
    (hT : T.det = 1) (hu : T * κ.mapMatrix U = 1)
    (b : X → K) (step : ∀ i j, A i j ^ 2 = κ (b j) * (T * H) (old i) j) :
    minor A f ^ 2 = ∑ g : Y ⊕ Z → X ⊕ Y ⊕ Z,
      κ ((∏ j, b j) * ∏ j, U (g j) (reserve f j)) * minor H g := by
  have ht := congrArg Matrix.det (transform T H ((κ.mapMatrix U).submatrix id (reserve f)))
  rw [Matrix.det_mul,hT,one_mul,choose_cols _ _ hu,← minor,enlarged] at ht
  rw [scaled A ((T*H).submatrix old id) f (κ ∘ b) step,← ht,expand,Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul,map_prod,map_prod,mul_assoc]
  rfl

theorem light {V : Type} [DecidableEq V] [Fintype V]
    (L : Matrix V V K) (d : Filtration K) [CharP K 2]
    (A : Matrix (X ⊕ Y) X (Fibre.system L).Algebra) (f : Y → X ⊕ Y)
    (ha : ∀ i j, Fibre.Light L d 1 (A i j)) :
    Fibre.Light L d (Fintype.card X) (minor A f) := by
  let b : X ⊕ Y → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
  have h : ∑ j, b j = Fintype.card X := by simp [Fintype.sum_sum_type,b]
  rw [← h]
  refine Fibre.light_det _ _ _ _ fun i j => ?_
  cases j with
  | inl j => exact ha _ _
  | inr j =>
    change Fibre.Light L d 0 (if i = f j then 1 else 0)
    split
    · exact Fibre.Light.one
    · exact Fibre.Light.zero

end Pad


namespace Band
variable {n : ℕ}

/-- Multiplication on a reversed finite coefficient list. -/
def tap (f : Polynomial K) (i j : Fin n) : K :=
  if j.val ≤ i.val then f.coeff (i.val-j.val) else 0

theorem tap_mul (f g : Polynomial K) (i j : Fin n) :
    tap (f*g) i j = ∑ u, tap f i u * tap g u j := by
  by_cases h : j.val ≤ i.val
  · rw [tap,ite_eq_left h,Polynomial.coeff_mul]
    symm
    let s := Finset.univ.filter (fun u : Fin n => j.val ≤ u.val ∧ u.val ≤ i.val)
    have hs : (∑ u, tap f i u * tap g u j) = ∑ u ∈ s, tap f i u * tap g u j := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro u _ hu
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hu
      unfold tap
      split_ifs <;> first | simp | omega
    rw [hs]
    refine Finset.sum_bij (fun u _ => (i.val-u.val,u.val-j.val)) ?_ ?_ ?_ ?_
    · intro u hu
      have h' := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_antidiagonal]
      dsimp; omega
    · intro u hu v hv he
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      simp only [Prod.mk.injEq] at he
      exact Fin.ext (by omega)
    · rintro ⟨a,b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      dsimp at hab
      refine ⟨⟨j.val+b,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,?_⟩ <;>
        simp only [Prod.mk.injEq] <;> omega
    · intro u hu
      obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hu).2
      rw [tap,tap,ite_eq_left hr,ite_eq_left hl]
  · rw [tap,ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro u _
    unfold tap
    split_ifs <;> first | simp | omega

def band (M : Two (Polynomial K)) (a b : Fin n → Fin 2) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => tap (M (a i) (b j)) i j

def fits (M : Two (Polynomial K)) (a b : Fin n → Fin 2) :=
  ∀ i j u, u ≠ b j → tap (M (a i) u) i j = 0

theorem band_mul (M N : Two (Polynomial K)) (a b c : Fin n → Fin 2) (hm : fits M a b) :
    band M a b * band N b c = band (M*N) a c := by
  ext i j
  rw [Matrix.mul_apply]
  change _ = tap ((M*N) (a i) (c j)) i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  have ha (f g : Polynomial K) : tap (f+g) i j = tap f i j + tap g i j := by
    unfold tap; split <;> simp
  rw [ha,tap_mul,tap_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change tap (M (a i) (b k)) i k * tap (N (b k) (c j)) k j = _
  generalize he : b k = t
  fin_cases t
  · rw [hm i k 1 (by rw [he]; decide),zero_mul,add_zero]; rfl
  · rw [hm i k 0 (by rw [he]; decide),zero_mul,zero_add]; rfl

theorem det (M : Two (Polynomial K)) (a b : Fin n → Fin 2)
    (h : ∀ i, (M (a i) (b i)).coeff 0 = 1) :
    (band M a b).det = 1 := by
  have ht : (band M a b).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    exact ite_eq_right (Nat.not_le_of_lt hij)
  rw [Matrix.det_of_isLowerTriangular _ ht]
  exact Finset.prod_eq_one fun i _ => by simp [band,tap,h]

variable {F : Type} [Field F]

def scalar (A : Polynomial F) (a : Fin n → Fin 2) :=
  Matrix.of fun i j => if a i = a j then tap A i j else 0

theorem scalar_det (A : Polynomial F) (a : Fin n → Fin 2) (ha : A.coeff 0 = 1) :
    (scalar A a).det = 1 := by
  have ht : (scalar A a).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    simp [scalar,tap,show ¬ j ≤ i from Nat.not_le_of_lt hij]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  exact Finset.prod_eq_one fun i _ => by simp [scalar,tap,ha]

theorem inverse (d : Filtration K) (φ : F →+* K) (hφ : ∀ x, d.deg (φ x) = 0)
    (M : Two (Polynomial K)) (a b : Fin n → Fin 2) (hm : fits M a b)
    (A : Polynomial F) (ha : A.coeff 0 = 1) (hd : M.det = A.map φ)
    (hc : ∀ i j k, d.deg ((M.adjugate i j).coeff k) ≤ 1) :
    ∃ U, band M a b * U = 1 ∧ ∀ i j, d.deg (U i j) ≤ 1 := by
  let N := band M.adjugate b a
  have he : band M a b * N = φ.mapMatrix (scalar A a) := by
    unfold N
    rw [band_mul M M.adjugate a b a hm,Matrix.mul_adjugate,hd]
    ext i j
    by_cases h : a i = a j <;> by_cases hj : j ≤ i <;>
      simp [band,scalar,tap,Matrix.one_apply,h,hj,Polynomial.coeff_map]
  refine ⟨N * φ.mapMatrix (scalar A a)⁻¹,?_,?_⟩
  · rw [← Matrix.mul_assoc,he,← map_mul,Matrix.mul_nonsing_inv _ (by
      rw [scalar_det A a ha]; exact isUnit_one),map_one]
  intro i j
  rw [Matrix.mul_apply]
  apply d.sum
  intro k _
  refine (d.mul _ _).trans ?_
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,hφ,add_zero]
  unfold N band
  simp only [Matrix.of_apply,tap]
  split
  · exact hc _ _ _
  · rw [d.zero]; decide


def side (r : Fin 2) (i : ℕ) : Fin 2 := ⟨(i+r.val)%2,by omega⟩

def phase (r : Fin 2) (i : Fin n) := side r i.val

def reverseValue (M : Two (Polynomial K)) (p : ℕ) (z : K) : Two K :=
  Matrix.of fun a b => ∑ t ∈ Finset.range (p+1), (M a b).coeff t * z^(p-t)

/-- A reversed connection, with its determinant over the ground field.
A polynomial identity is required, including the coefficients not seen
at a particular moving place. -/
structure Form (K F : Type) [CommRing K] [Field F] (d : Filtration K) (p : ℕ) where
  φ : F →+* K
  low : ∀ x, d.deg (φ x) = 0
  even : p % 2 = 0
  M : Two (Polynomial K)
  stop : ∀ a b t, p < t → (M a b).coeff t = 0
  leading : ∀ a b, a ≠ b → (M a b).coeff 0 = 1
  parity : ∀ (a b : Fin 2) t, (a.val + b.val + t) % 2 ≠ 1 → (M a b).coeff t = 0
  linear : ∀ a b t, d.deg ((M a b).coeff t) ≤ 1
  D : Polynomial F
  constant : D.coeff 0 = 1
  determinant : M.det = D.map φ

namespace Form
variable {p : ℕ} {d : Filtration K} (G : Form K F d p)

theorem forced (r : Fin 2) {i j : ℕ} (h : j ≤ i) (b : Fin 2)
    (hb : b ≠ side (1-r) j) : (G.M (side r i) b).coeff (i-j) = 0 := by
  apply G.parity
  fin_cases r <;> fin_cases b <;> simp [side,Fin.ext_iff] at hb ⊢ <;> omega

theorem fits_phase (r : Fin 2) : fits G.M (phase (n:=n) r) (phase (1-r)) := by
  intro i j u hu
  rw [tap]
  split
  next h => exact G.forced r h u hu
  rfl

def T (r : Fin 2) : Matrix (Fin n) (Fin n) K := band G.M (phase r) (phase (1-r))

theorem det_T (r : Fin 2) : (G.T (n := n) r).det = 1 := by
  apply det
  intro i
  apply G.leading
  fin_cases r <;> simp [phase,side,Fin.ext_iff] <;> omega

theorem inverse_T [CharP K 2] (r : Fin 2) :
    ∃ U, G.T (n := n) r * U = 1 ∧ ∀ i j, d.deg (U i j) ≤ 1 := by
  refine inverse d G.φ G.low _ _ _ (G.fits_phase r) G.D G.constant G.determinant ?_
  intro i j k
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two,CharTwo.neg_eq] <;>
    exact G.linear _ _ _

variable {S : Type} [CommRing S]

/-- A whole alternating column is propagated at once, including the
extra rows below its previous last power. -/
theorem act (κ : K →+* S) (r : Fin 2) (z : K) (v : Fin 2 → S)
    (i : Fin n) (hi : p ≤ i.val) :
    ∑ j : Fin n, κ (G.T r i j) * (κ z ^ j.val * v (side (1-r) j.val)) =
      κ z ^ (i.val-p) * ∑ b, κ (reverseValue G.M p z (side r (i.val-p)) b) * v b := by
  let s := Finset.univ.filter (fun j : Fin n => j.val ≤ i.val ∧ i.val-j.val ≤ p)
  have hp := G.even
  have he : side r (i.val-p) = side r i.val := by
    ext
    simp only [side]
    omega
  rw [he]
  calc
    _ = ∑ j ∈ s, κ (G.T r i j) * (κ z ^ j.val * v (side (1-r) j.val)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro j _ hj
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj
      change κ (tap (G.M _ _) i j) * _ = _
      rw [tap]
      split
      next h => rw [G.stop _ _ _ (by omega),map_zero,zero_mul]
      rw [map_zero,zero_mul]
    _ = ∑ t ∈ Finset.range (p+1), ∑ b,
        κ ((G.M (side r i.val) b).coeff t) * (κ z ^ (i.val-t) * v b) := by
      refine Finset.sum_bij (fun j _ => i.val-j.val) ?_ ?_ ?_ ?_
      · intro j hj
        have h := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le h.2)
      · intro j hj k hk e
        have h := (Finset.mem_filter.mp hj).2.1
        have h' := (Finset.mem_filter.mp hk).2.1
        exact Fin.ext (by omega)
      · intro t ht
        have := Finset.mem_range.mp ht
        exact ⟨⟨i.val-t,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp; omega⟩,
          by dsimp; omega⟩
      intro j hj
      have h := (Finset.mem_filter.mp hj).2.1
      rw [Finset.sum_eq_single (side (1-r) j.val)]
      · change κ (tap (G.M (side r i.val) (side (1-r) j.val)) i j) * _ = _
        rw [tap,ite_eq_left h,show i.val-(i.val-j.val)=j.val by omega]
      · intro b _ hb
        rw [G.forced r h b hb,map_zero,zero_mul]
      simp
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [reverseValue,Matrix.of_apply,map_sum,Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      rw [map_mul,map_pow,show i.val-t = (i.val-p)+(p-t) by omega,pow_add]
      ring

theorem eval_degree (z : F) (a b : Fin 2) :
    d.deg (reverseValue G.M p (G.φ z) a b) ≤ 1 := by
  rw [reverseValue,Matrix.of_apply]
  refine d.sum fun t _ => (d.mul _ _).trans ?_
  rw [← map_pow,G.low,add_zero]
  exact G.linear _ _ _

end Form
end Band

namespace Cyclic.Connection
open Fibre Band

variable {J F : Type} [DecidableEq J] [Fintype J] [Field F]
variable {P : Connection J K} {p : ℕ} {d : Filtration K} {G : Form K F d p}

/-- At each node the *same* coefficient matrix gives the transfer,
up to the prescribed scalar denominator. The shift preserves the two
parameter labels. -/
structure Moving (P : Connection J K) (G : Form K F d p) where
  node : J → F
  scalar : J → F
  shift : ∀ i, node (P.step i) = node i ^ 2
  at_node : ∀ i a b, P.mat i a b =
    G.φ (scalar i) * reverseValue G.M p (G.φ (node i)) a b

namespace Moving
variable (W : P.Moving G)

omit [DecidableEq J] [Fintype J] in
include W in
theorem affine : P.affine d := by
  intro i a b
  rw [W.at_node]
  refine (d.mul _ _).trans ?_
  rw [G.low,zero_add]
  exact G.eval_degree _ _ _

abbrev κ (P : Connection J K) := (system P.linear).base

def sample (r : Fin 2) (k : ℕ) (j : J) (c : Fin 2) : P.alg :=
  (κ P (G.φ (W.node j)))^k * P.entry j (side r k) c

theorem cheap (r : Fin 2) (k : ℕ) (j : J) (c : Fin 2) :
    Light P.linear d 1 (W.sample r k j c) := by
  rw [sample,← map_pow,← map_pow]
  exact (Light.base _ (n := 0) (G.low _).le).mul (Light.variable' _)

variable [CharP K 2]

theorem square {n : ℕ} (i : Fin n) (hi : p ≤ i.val) (r : Fin 2) (j : J) (c : Fin 2) :
    W.sample r (i.val-p) j c ^ 2 = κ P (G.φ (W.scalar (P.step j))) *
      ∑ l : Fin n, κ P (G.T r i l) * W.sample (1-r) l.val (P.step j) c := by
  let _ := P.two
  let u := side r (i.val-p)
  have hs : (P.entry j u c)^2 = κ P (G.φ (W.scalar (P.step j))) *
      ∑ b, κ P (reverseValue G.M p (G.φ (W.node (P.step j))) u b) * P.entry (P.step j) b c := by
    have he := congrArg (fun T => T u c) (P.transport j)
    change (P.entry j u c) ^ 2 = ∑ b, κ P (P.mat (P.step j) u b) * P.entry (P.step j) b c at he
    rw [he,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [W.at_node,map_mul,mul_assoc]
  have hu := G.act (κ P) r (G.φ (W.node (P.step j))) (fun b => P.entry (P.step j) b c) i hi
  simp only [sample]
  rw [hu,mul_pow,show side r (i.val-p) = u from rfl,hs]
  rw [W.shift,map_pow,map_pow,pow_right_comm,mul_left_comm]

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {n : ℕ}

def matrix (e : A ⊕ B ≃ Fin n) (r : Fin 2) (j : A → J) (c : A → Fin 2) :
    Matrix (A ⊕ B) A P.alg :=
  Matrix.of fun i a => W.sample r (e i).val (j a) (c a)

def extra (p : ℕ) (e : A ⊕ B ≃ Fin n) : A ⊕ B ⊕ Fin p ≃ Fin (p+n) :=
  (Equiv.sumAssoc A B (Fin p)).symm.trans
    ((Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.refl _) e).trans finSumFinEquiv))

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [CharP K 2] in
theorem extra_old (p : ℕ) (e : A ⊕ B ≃ Fin n) (i : A ⊕ B) :
    (extra p e (Pad.old i)).val = p + (e i).val := by
  simp [extra,Pad.old,Fin.natAdd]

theorem matrix_light (e : A ⊕ B ≃ Fin n) (r : Fin 2) (j : A → J) (c : A → Fin 2)
    (f : B → A ⊕ B) :
    Light P.linear d (Fintype.card A) (Pad.minor (W.matrix e r j c) f) :=
  Pad.light _ _ _ _ fun _ _ => W.cheap _ _ _ _

theorem step (e : A ⊕ B ≃ Fin n) (r : Fin 2) (j : A → J) (c : A → Fin 2) (f : B → A ⊕ B) :
    let Z := B ⊕ Fin p
    ∃ b : (Z → A ⊕ Z) → K,
      Pad.minor (W.matrix e r j c) f ^ 2 =
        ∑ g, κ P (b g) * Pad.minor (W.matrix (extra p e) (1-r) (P.step ∘ j) c) g ∧
      ∀ g, d.deg (b g) ≤ Fintype.card B + p := by
  let _ := P.two
  let w := extra p e
  let b := fun a => G.φ (W.scalar (P.step (j a)))
  obtain ⟨U,hU,hdeg⟩ := G.inverse_T (n := p+n) r
  let T := ((κ P).mapMatrix (G.T r)).submatrix w w
  let V := U.submatrix w w
  have ht : T.det = 1 := by
    unfold T
    rw [Matrix.det_submatrix_equiv_self,← RingHom.map_det,G.det_T,map_one]
  have hv : T * (κ P).mapMatrix V = 1 := by
    change ((κ P).mapMatrix (G.T r)).submatrix w w * ((κ P).mapMatrix U).submatrix w w = _
    rw [Matrix.submatrix_mul_equiv,← map_mul,hU,map_one,Matrix.submatrix_one_equiv]
  let H := W.matrix w (1-r) (P.step ∘ j) c
  have he : ∀ i a, W.matrix e r j c i a ^ 2 = κ P (b a) * (T * H) (Pad.old i) a := by
    intro i a
    have hw := extra_old p e i
    change (w (Pad.old i)).val = _ at hw
    have hs := W.square (w (Pad.old i)) (by omega) r (j a) (c a)
    rw [hw,Nat.add_sub_cancel_left] at hs
    rw [matrix,Matrix.of_apply,hs,Matrix.mul_apply]
    congr 1
    exact (Equiv.sum_comp w (fun l => κ P (G.T r (w (Pad.old i)) l) *
      W.sample (1-r) l.val (P.step (j a)) (c a))).symm
  refine ⟨_,Pad.propagate (κ P) _ H f T V ht hv b he,?_⟩
  intro g
  refine (d.mul _ _).trans ((Nat.add_le_add (d.prod _ b) (d.prod _ _)).trans ?_)
  simp only [b,G.low,Finset.sum_const_zero,zero_add]
  exact (Finset.sum_le_sum fun i _ => hdeg (w (g i)) (w (Pad.reserve f i))).trans_eq (by simp)

include W in
def series (A : Type) [Fintype A] [DecidableEq A] : P.Series d (Fintype.card A) p where
  contains a x := ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
      (n : ℕ) (e : A ⊕ B ≃ Fin n) (r : Fin 2) (j : A → J) (c : A → Fin 2)
      (f : B → A ⊕ B), Fintype.card B = a ∧ Pad.minor (W.matrix e r j c) f = x
  bound := by
    rintro a x ⟨B,hB,dB,n,e,r,j,c,f,rfl,rfl⟩
    exact W.matrix_light e r j c f
  expand := by
    rintro a x ⟨B,hB,dB,n,e,r,j,c,f,rfl,rfl⟩
    obtain ⟨b,he,hb⟩ := W.step e r j c f
    refine ⟨_,inferInstance,b,_,he,fun i => ⟨hb i,?_⟩⟩
    exact ⟨B ⊕ Fin p,inferInstance,inferInstance,p+n,extra p e,1-r,P.step ∘ j,c,i,by simp,rfl⟩

def ordinary (e : A ≃ Fin n) (r : Fin 2) (j : A → J) (c : A → Fin 2) :=
  (Matrix.of fun i a => W.sample r (e i).val (j a) (c a)).det

/-- Passing to the enlarged family needs no injectivity, lower bound on
the number of moving nodes or division by a frame value. -/
theorem packed (e : A ≃ Fin n) (r : Fin 2) (j : A → J) (c : A → Fin 2) :
    P.Packed d p (W.ordinary e r j c) := by
  let w := Equiv.sumEmpty A Empty
  refine ⟨_,W.series A,Empty,inferInstance,inferInstance,n,w.trans e,r,j,c,Empty.elim,by simp,?_⟩
  rw [Pad.minor,← Matrix.det_submatrix_equiv_self w.symm]
  rfl

end Moving

namespace Packed
variable {h : ℕ} {x y : P.alg}

theorem scalar (a : K) (ha : d.deg a = 0) :
    P.Packed d 0 ((system P.linear).base a) := by
  let F : P.Series d 0 0 := {
    contains := fun t x => t = 0 ∧ ∃ b, d.deg b = 0 ∧ x = (system P.linear).base b
    bound := by
      rintro _ _ ⟨_,b,hb,rfl⟩
      exact Light.base b hb.le
    expand := by
      rintro _ _ ⟨rfl,b,hb,rfl⟩
      refine ⟨Unit,inferInstance,fun _ => b^2,fun _ => 1,by simp,fun _ => ⟨?_,rfl,1,d.one,by simp⟩⟩
      rw [sq]
      exact (d.mul b b).trans (by rw [hb])
  }
  exact ⟨_,F,rfl,a,ha,rfl⟩

theorem smul (hx : P.Packed d h x) {a : K} (ha : d.deg a = 0) :
    P.Packed d h ((system P.linear).base a * x) := by
  simpa using (scalar a ha).mul hx

theorem add [CharP K 2] (hx : P.Packed d h x) (hy : P.Packed d h y) :
    P.Packed d h (x+y) := by
  let _ := P.two
  obtain ⟨m,F,hf⟩ := hx
  obtain ⟨n,G,hg⟩ := hy
  let FG : P.Series d (max m n) h := {
    contains := fun a z => ∃ u v, F.contains a u ∧ G.contains a v ∧ u+v = z ∨
      F.contains a z ∨ G.contains a z
    bound := by
      rintro a z ⟨u,v,(⟨hu,hv,rfl⟩|hu|hv)⟩
      · exact Light.add ((F.bound hu).mono (le_max_left ..)) ((G.bound hv).mono (le_max_right ..))
      · exact (F.bound hu).mono (le_max_left ..)
      · exact (G.bound hv).mono (le_max_right ..)
    expand := by
      rintro a z ⟨u,v,(⟨hu,hv,rfl⟩|hu|hv)⟩
      · obtain ⟨A,hA,f,g,he,ha⟩ := F.expand hu
        obtain ⟨B,hB,i,j,he',hb⟩ := G.expand hv
        refine ⟨A ⊕ B,inferInstance,Sum.elim f i,Sum.elim g j,?_,?_⟩
        · rw [← frobenius_def,map_add,frobenius_def,frobenius_def,he,he',Fintype.sum_sum_type]
          rfl
        rintro (k|k)
        · exact ⟨(ha k).1,0,0,Or.inr (Or.inl (ha k).2)⟩
        · exact ⟨(hb k).1,0,0,Or.inr (Or.inr (hb k).2)⟩
      · obtain ⟨A,hA,f,g,he,ha⟩ := F.expand hu
        exact ⟨A,hA,f,g,he,fun i => ⟨(ha i).1,0,0,Or.inr (Or.inl (ha i).2)⟩⟩
      · obtain ⟨A,hA,f,g,he,ha⟩ := G.expand hv
        exact ⟨A,hA,f,g,he,fun i => ⟨(ha i).1,0,0,Or.inr (Or.inr (ha i).2)⟩⟩
  }
  exact ⟨_,FG,x,y,Or.inl ⟨hf,hg,rfl⟩⟩

end Packed
end Cyclic.Connection

namespace Middle
variable {p : ℕ}

/-- Labels 0,...,p-1 here enumerate the free powers 1,...,p of
the reversed polynomial. Power zero is the fixed interchange. -/
def digit (v : Label p → K) (b : Bool) : ℕ → K
  | 0 => 1
  | n+1 => if h : n < p then v (b,⟨n,h⟩) else 0

def row (a : Fin 2) : Bool := decide (a = 1)

def shape (v : Label p → K) : Two (Polynomial K) :=
  Matrix.of fun a b => ∑ t ∈ Finset.range (p+1), Polynomial.monomial t
    (if (a.val+b.val+t)%2 = 1 then digit v (row a) t else 0)

theorem stop (v : Label p → K) (a : Bool) {t : ℕ} (ht : p < t) : digit v a t = 0 := by
  cases t with
  | zero => omega
  | succ t => rw [digit,dite_eq_right (by omega)]

theorem shape_coeff (v : Label p → K) (a b : Fin 2) (t : ℕ) :
    (shape v a b).coeff t = if (a.val+b.val+t)%2 = 1 then digit v (row a) t else 0 := by
  rw [shape,Matrix.of_apply,Polynomial.finsetSum_coeff,Finset.sum_eq_single t]
  · rw [Polynomial.coeff_monomial_same]
  · intro k _ e; rw [Polynomial.coeff_monomial,ite_eq_right e]
  · intro h
    rw [Finset.mem_range] at h
    rw [Polynomial.coeff_monomial_same,stop _ _ (by omega),ite_self]

theorem shape_det [CharP K 2] (v : Label p → K) (n : ℕ) :
    (shape v).det.coeff n =
    if n % 2 = 0 then ∑ t ∈ Finset.antidiagonal n, digit v false t.1 * digit v true t.2
    else 0 := by
  rw [Matrix.det_fin_two,sub_eq_add_neg,CharTwo.neg_eq,Polynomial.coeff_add,
    Polynomial.coeff_mul,Polynomial.coeff_mul,← Finset.sum_add_distrib]
  have h (t : ℕ × ℕ) (ht : t ∈ Finset.antidiagonal n) :
      (shape v 0 0).coeff t.1 * (shape v 1 1).coeff t.2 +
        (shape v 0 1).coeff t.1 * (shape v 1 0).coeff t.2 =
        if n%2 = 0 then digit v false t.1 * digit v true t.2 else 0 := by
    have hn := Finset.mem_antidiagonal.mp ht
    simp only [shape_coeff,row,Fin.val_zero,Fin.val_one,zero_add,one_add_one_eq_two,
      Fin.zero_ne_one,decide_false,decide_true,add_zero]
    split_ifs <;> first | omega | simp
  split
  next he => exact Finset.sum_congr rfl fun t ht => (h t ht).trans (ite_eq_left he)
  next he => exact Finset.sum_eq_zero fun t ht => (h t ht).trans (ite_eq_right he)

theorem middle (v : Label p → K) (n : ℕ) :
    (∑ t ∈ Finset.antidiagonal n, digit v false (t.1+1) * digit v true (t.2+1)) =
      ∑ u : Fin p × Fin p with u.1.val + u.2.val = n, v (false,u.1) * v (true,u.2) := by
  let s := (Finset.antidiagonal n).filter (fun x => x.1 < p ∧ x.2 < p)
  have hs : (∑ t ∈ Finset.antidiagonal n, digit v false (t.1+1) * digit v true (t.2+1)) =
      ∑ t ∈ s, digit v false (t.1+1) * digit v true (t.2+1) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro t ht hn
    simp only [Finset.mem_filter,ht,true_and] at hn
    rw [digit,digit]
    split_ifs <;> first | simp | omega
  rw [hs]
  symm
  refine Finset.sum_bij (fun u _ => (u.1.val,u.2.val)) ?_ ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hu).2,
      u.1.isLt,u.2.isLt⟩
  · intro u _ v _ e
    exact Prod.ext (Fin.ext (Prod.mk.inj e).1) (Fin.ext (Prod.mk.inj e).2)
  · intro t ht
    obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp ht
    exact ⟨(⟨t.1,h₁⟩,⟨t.2,h₂⟩),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_antidiagonal.mp h⟩,rfl⟩
  intro u _
  simp [digit]

theorem det_index [CharP K 2] (v : Label p → K) (k : Fin p) :
    (shape v).det.coeff (2*k.val+2) =
      digit v true (2*k.val+2) + digit v false (2*k.val+2) +
      (v (false,k) * v (true,k) + ∑ t ∈ off k, v (false,t.1) * v (true,t.2)) := by
  let s := Finset.univ.filter (fun t : Fin p × Fin p => t.1.val + t.2.val = 2*k.val)
  have hs : s = insert (k,k) (off k) := by
    ext ⟨i,j⟩
    simp only [s,off,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq,
      Ne,Fin.ext_iff]
    omega
  unfold s at hs
  rw [shape_det,ite_eq_left (by omega),Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ',middle,hs,Finset.sum_insert (by simp [off])]
  simp [digit,add_assoc]

theorem odd_square [CharP K 2] (A : Polynomial K) (t : ℕ) (h : t % 2 ≠ 0) :
    (A^2).coeff t = 0 := by
  rw [sq,Polynomial.coeff_mul]
  refine Finset.sum_involution (fun u _ => u.swap) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    rw [Prod.fst_swap,Prod.snd_swap,mul_comm,CharTwo.add_self_eq_zero]
  · rintro ⟨i,j⟩ hij _ he
    have := Finset.mem_antidiagonal.mp hij
    have h' := congrArg Prod.fst he
    dsimp at this h'
    omega
  · intro u hu
    exact Finset.mem_antidiagonal.mpr ((add_comm _ _).trans (Finset.mem_antidiagonal.mp hu))

variable {F : Type} [Field F]

structure Denominator (p : ℕ) (F : Type) [Field F] where
  B : Polynomial F
  even : p % 2 = 0
  constant : B.coeff 0 = 1
  degree : B.natDegree ≤ p

namespace Denominator
variable (D : Denominator p F)

def eqs : Equations p F where
  lower i := C ((D.B^2).coeff (2*i.val+2)) +
    digit X true (2*i.val+2) + digit X false (2*i.val+2)
  linear i := by
    have h (b : Bool) : (digit (p:=p) X b (2*i.val+2) :
        MvPolynomial (Label p) F).totalDegree ≤ 1 := by
      rw [digit]
      split <;> simp
    exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (by simp) (h true))) (h false))

abbrev Ring := D.eqs.rules.Algebra

def grade := D.eqs.rules.filtration D.eqs.filtered

theorem no_pair : D.eqs.rules.Free 0 := by
  rintro ⟨i,hi⟩
  have h := hi (false,i)
  change pair i i (false,i) ≤ (0 : ℕ) at h
  simp [pair] at h

theorem two [CharP F 2] : CharP D.Ring 2 := D.eqs.rules.two D.no_pair

abbrev ground : F →+* D.Ring := D.eqs.rules.base

def letters : Label p → D.Ring := fun i => D.eqs.rules.π (X i)

theorem low (x : F) : D.grade.deg (D.ground x) = 0 :=
  Nat.eq_zero_of_le_zero ((D.eqs.rules.minimal D.eqs.filtered (C x)).trans_eq (totalDegree_C _))

theorem linear (b : Bool) (t : ℕ) : D.grade.deg (digit D.letters b t) ≤ 1 := by
  cases t with
  | zero => rw [digit,D.grade.one]; decide
  | succ n =>
    rw [digit]
    split
    next h => exact (D.eqs.rules.minimal D.eqs.filtered (X (b,⟨n,h⟩))).trans_eq (totalDegree_X _)
    rw [D.grade.zero]; decide

theorem double [CharP F 2] (x : D.Ring) : D.grade.deg (x^2) = 2 * D.grade.deg x :=
  D.eqs.rules.exact_double D.eqs.simple x

def relations (φ : F →+* K) (v : Label p → K) :=
  ∀ k : Fin p, v (false,k) * v (true,k) =
    φ ((D.B^2).coeff (2*k.val+2)) + digit v true (2*k.val+2) +
      digit v false (2*k.val+2) + ∑ t ∈ off k, v (false,t.1) * v (true,t.2)

theorem characterizes [CharP K 2] [CharP F 2] (φ : F →+* K) (v : Label p → K) :
    D.relations φ v ↔ (shape v).det = (D.B^2).map φ := by
  have rule (k : Fin p) :
      (shape v).det.coeff (2*k.val+2) = ((D.B^2).map φ).coeff (2*k.val+2) ↔
      v (false,k) * v (true,k) = φ ((D.B^2).coeff (2*k.val+2)) +
      digit v true (2*k.val+2) + digit v false (2*k.val+2) +
        ∑ t ∈ off k, v (false,t.1) * v (true,t.2) := by
    rw [det_index,Polynomial.coeff_map]
    rw [add_comm (v _ * v _),← add_assoc,add_comm _ (v _ * v _),← eq_sub_iff_add_eq,
      sub_eq_add_neg,CharTwo.neg_eq]
    simp only [add_assoc]
  constructor
  · intro h
    ext n
    by_cases hn : n % 2 = 0
    · by_cases hz : n = 0
      · subst n
        rw [shape_det,Polynomial.coeff_map]
        simp [digit,sq,Polynomial.coeff_mul,D.constant]
      by_cases hp : n ≤ 2*p
      · let k : Fin p := ⟨(n-2)/2,by omega⟩
        have he : n = 2*k.val+2 := by dsimp [k]; omega
        rw [he]
        exact (rule k).mpr (h k)
      have hh : (D.B^2).natDegree < n := by rw [Polynomial.natDegree_pow]; have := D.degree; omega
      rw [shape_det,ite_eq_left hn,Polynomial.coeff_map,Polynomial.coeff_eq_zero_of_natDegree_lt hh,
        map_zero]
      apply Finset.sum_eq_zero
      intro t ht
      have hsum := Finset.mem_antidiagonal.mp ht
      by_cases hi : p < t.1
      · rw [stop v false hi,zero_mul]
      rw [stop v true (show p < t.2 by omega),mul_zero]
    rw [shape_det,ite_eq_right hn,Polynomial.coeff_map,odd_square _ _ hn,map_zero]
  · intro h k
    apply (rule k).mp
    rw [h]

theorem factors (φ : F →+* K) (v : Label p → K)
    (f : MvPolynomial (Label p) F →+* K) (hc : ∀ a, f (C a) = φ a)
    (hx : ∀ i, f (X i) = v i) :
    D.relations φ v ↔ ∀ i,
      f (monomial (D.eqs.rules.head i) 1) = f (D.eqs.rules.rhs i) := by
  have he (i j : Fin p) : f (monomial (pair i j) 1) = v (false,i) * v (true,j) := by
    rw [← hx,← hx,← map_mul]
    change f _ = f (monomial _ 1 * monomial _ 1)
    rw [monomial_mul_monomial,one_mul]
    rfl
  have hw (b : Bool) (t : ℕ) :
      f (digit X b t) = digit v b t := by
    cases t with
    | zero => simp [digit]
    | succ t =>
      rw [digit,digit]
      split
      · exact hx _
      exact map_zero _
  unfold relations
  apply forall_congr'
  intro i
  change _ ↔ f (monomial (pair i i) 1) =
    f ((C ((D.B^2).coeff (2*i.val+2)) + digit X true (2*i.val+2) + digit X false (2*i.val+2)) +
      ∑ t ∈ off i, monomial (pair t.1 t.2) 1)
  simp only [he,map_add,map_sum,hc,hw]

theorem model [CharP F 2] :
    (shape D.letters).det = (D.B^2).map D.ground := by
  let _ := D.two
  exact (D.characterizes D.ground D.letters).mp
    ((D.factors D.ground D.letters D.eqs.rules.π (fun _ => rfl)
      (fun _ => rfl)).mpr D.eqs.rules.rel)

def point [CharP F 2] [CharP K 2] (φ : F →+* K) (v : Label p → K)
    (hv : (shape v).det = (D.B^2).map φ) : D.Ring →+* K :=
  Ideal.Quotient.lift _ (eval₂Hom φ v) (by
    have he := (D.factors φ v (eval₂Hom φ v) (eval₂Hom_C _ _) (eval₂Hom_X' _ _)).mp
      ((D.characterizes φ v).mpr hv)
    suffices D.eqs.rules.ideal ≤ RingHom.ker (eval₂Hom φ v) from fun _ h => this h
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,map_sub,he,sub_self])

theorem at_point [CharP F 2] [CharP K 2] (φ : F →+* K) (v : Label p → K)
    (hv : (shape v).det = (D.B^2).map φ) (x : D.Ring) :
    D.point φ v hv x = eval₂Hom φ v (D.eqs.rules.repr x) := by
  conv_lhs => rw [← D.eqs.rules.π_repr x]
  rfl

theorem point_letters [CharP F 2] [CharP K 2] (φ : F →+* K) (v : Label p → K)
    (hv : (shape v).det = (D.B^2).map φ) (i : Label p) :
    D.point φ v hv (D.letters i) = v i := eval₂Hom_X' φ v i

def form [CharP F 2] : Band.Form D.Ring F D.grade p where
  φ := D.ground
  low := D.low
  even := D.even
  M := shape D.letters
  stop a b t ht := by rw [shape_coeff,stop _ _ ht,ite_self]
  leading a b h := by
    rw [shape_coeff]
    fin_cases a <;> fin_cases b <;> simp [digit] at h ⊢
  parity a b t ht := by rw [shape_coeff,ite_eq_right ht]
  linear a b t := by
    rw [shape_coeff]
    split
    · exact D.linear _ _
    rw [D.grade.zero]
    decide
  D := D.B^2
  constant := by simp [sq,Polynomial.coeff_mul,D.constant]
  determinant := D.model

end Denominator
end Middle

namespace Middle.Denominator
variable {p : ℕ} {F J : Type} [Field F] [CharP F 2] (D : Denominator p F)

theorem rev_eval (z : F) (hz : z ≠ 0) (a b : Fin 2) :
    Band.reverseValue (shape D.letters) p (D.ground z) a b =
      D.ground (z^p) * (shape D.letters a b).eval (D.ground z⁻¹) := by
  have he : (shape D.letters a b).natDegree < p+1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (D.form.stop a b))
  rw [Polynomial.eval_eq_sum_range' he,Finset.mul_sum,Band.reverseValue,Matrix.of_apply]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h := Finset.mem_range.mp ht
  rw [mul_left_comm,← map_pow,← map_pow,← map_mul,inv_pow,
    ← pow_sub₀ z hz (Nat.le_of_lt_succ h)]

def matrix (z : F) : Two D.Ring :=
  D.ground ((D.B.eval z⁻¹)⁻¹) •
    (Polynomial.evalRingHom (D.ground z⁻¹)).mapMatrix (shape D.letters)

theorem matrix_det (z : F) (h : D.B.eval z⁻¹ ≠ 0) : (D.matrix z).det = 1 := by
  rw [matrix,Matrix.det_smul,Fintype.card_fin]
  have he := RingHom.map_det (Polynomial.evalRingHom (D.ground z⁻¹)) (shape D.letters)
  erw [← he,D.model]
  change _ * Polynomial.eval _ _ = _
  rw [Polynomial.eval_map,Polynomial.eval₂_at_apply,Polynomial.eval_pow,← map_pow,
    ← map_mul,← mul_pow,inv_mul_cancel₀ h,one_pow,map_one]

structure Orbit (D : Denominator p F) (J : Type) where
  step : Equiv.Perm J
  cyclic : ∀ i j, ∃ n : ℕ, step^[n] i = j
  z : J → F
  shift : ∀ i, z (step i) = z i ^ 2
  nonzero : ∀ i, z i ≠ 0
  pole : ∀ i, D.B.eval (z i)⁻¹ ≠ 0

namespace Orbit
variable {D} (w : D.Orbit J)

def link : Cyclic.Connection J D.Ring where
  step := w.step
  cycle := w.cyclic
  mat i := D.matrix (w.z i)
  unit i := D.matrix_det _ (w.pole i)

def moving : w.link.Moving D.form where
  node := w.z
  scalar i := (D.B.eval (w.z i)⁻¹)⁻¹ * ((w.z i)^p)⁻¹
  shift := w.shift
  at_node i a b := by
    change D.ground ((D.B.eval (w.z i)⁻¹)⁻¹) *
      (shape D.letters a b).eval (D.ground (w.z i)⁻¹) =
      D.ground _ * Band.reverseValue (shape D.letters) p (D.ground (w.z i)) _ _
    rw [D.rev_eval _ (w.nonzero i),← mul_assoc,← map_mul,mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (w.nonzero i)),mul_one]

theorem low : w.link.affine D.grade := w.moving.affine

variable [Fintype J] [DecidableEq J]

theorem flag {A : Type} [DecidableEq A] [Fintype A] {n : ℕ} (e : A ≃ Fin n)
    (r : Fin 2) (j : A → J) (c : A → Fin 2) (α : F) :
    w.link.Packed D.grade p ((Fibre.system w.link.linear).base (D.ground α) *
      w.moving.ordinary e r j c) := by
  let _ := D.two
  exact (w.moving.packed e r j c).smul (D.low α)

theorem product {I : Type} (s : Finset I) (f : I → w.link.alg) (k : ℕ)
    (h : ∀ i ∈ s, w.link.Packed D.grade k (f i)) :
    (D.eqs.rules.repr (w.link.trace (∏ i ∈ s, f i))).totalDegree ≤ 2 * (s.card*k) := by
  let _ := D.two
  exact Cyclic.Connection.Packed.bound w.low D.double (Cyclic.Connection.Packed.prod h)

end Orbit
end Middle.Denominator


namespace Clearing
variable {F : Type} [Field F]

def weight : Option V → ℕ := fun i => i.elim 1 (fun _ => 3)

def poly (n : ℕ) (f : MvPolynomial V F) : MvPolynomial (Option V) F :=
  ∑ m ∈ f.support, C (f.coeff m) *
    (X none ^ (n-3*Finsupp.degree m) * ∏ i ∈ m.support, X (some i) ^ m i)

theorem homogeneous (n : ℕ) (f : MvPolynomial V F) (h : 3*f.totalDegree ≤ n) :
    IsWeightedHomogeneous weight (poly n f) n := by
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm => IsWeightedHomogeneous.C_mul ?_ _
  have hh : 3*Finsupp.degree m ≤ n := (Nat.mul_le_mul_left 3 (le_totalDegree hm)).trans h
  have ht := (isWeightedHomogeneous_X F (weight (V:=V)) none).pow (n-3*Finsupp.degree m)
  have hp := IsWeightedHomogeneous.prod m.support
    (fun i => X (some i) ^ m i : V → MvPolynomial (Option V) F)
    (fun i => m i • weight (some i))
    (fun i _ => (isWeightedHomogeneous_X F weight (some i)).pow (m i))
  have he := ht.mul hp
  have hz : (n-3*Finsupp.degree m) • weight (V:=V) none +
      ∑ i ∈ m.support, m i • weight (some i) = n := by
    change (n-3*Finsupp.degree m) • (1:ℕ) + ∑ i ∈ m.support, m i • (3:ℕ) = n
    simp only [smul_eq_mul,mul_one,← Finset.sum_mul,← Finsupp.degree_apply]
    omega
  rw [hz] at he
  exact he

def evalAt (φ : F →+* K) (a : K) (z : V → K) : MvPolynomial (Option V) F →+* K :=
  eval₂Hom φ (fun i => i.elim a z)

theorem opened (φ : F →+* K) (a : K) (v : V → K) (n : ℕ) (f : MvPolynomial V F)
    (h : 3*f.totalDegree ≤ n) :
    evalAt φ a (fun i => a^3 * v i) (poly n f) = a^n * eval₂Hom φ v f := by
  conv_rhs => rw [f.as_sum,map_sum,Finset.mul_sum]
  rw [poly,map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hh : 3*Finsupp.degree m ≤ n := (Nat.mul_le_mul_left 3 (le_totalDegree hm)).trans h
  simp only [evalAt,map_mul,map_pow,map_prod,eval₂Hom_C,eval₂Hom_X',Option.elim_none,
    Option.elim_some,eval₂Hom_monomial,Finsupp.prod,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,← Finsupp.degree_apply]
  rw [← pow_mul,← mul_assoc (a ^ (n-3*Finsupp.degree m)),← pow_add,Nat.sub_add_cancel hh,
    mul_left_comm]

theorem formal (φ : F →+* K) (v : V → K) (n : ℕ) (f : MvPolynomial V F)
    (h : 3*f.totalDegree ≤ n) :
    evalAt φ 1 v (poly n f) = eval₂Hom φ v f := by
  simpa using opened φ 1 v n f h

theorem excluded (φ : F →+* K) (z : V → K) (n : ℕ) (f : MvPolynomial V F)
    (h : 3*f.totalDegree < n) :
    evalAt φ 0 z (poly n f) = 0 := by
  rw [poly,map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hh : 3*Finsupp.degree m < n := lt_of_le_of_lt (Nat.mul_le_mul_left 3 (le_totalDegree hm)) h
  rw [evalAt,map_mul,map_mul,map_pow,eval₂Hom_X',Option.elim_none,
    zero_pow (by omega),zero_mul,mul_zero]

end Clearing


namespace Middle.Denominator.Orbit
open Cyclic.Connection Fibre Clearing
variable {p : ℕ} {F L J I : Type} [Field F] [CharP F 2] [Field L] [CharP L 2]
  [Fintype J] [DecidableEq J] {D : Denominator p F} (w : D.Orbit J)

abbrev Signature (F : Type) [Field F] (p : ℕ) := MvPolynomial (Option (Label p)) F

/-- r is the actual product weight. h bounds the sum of pole costs,
for example h = (2 b₀) (32 i) on i padded 16-letter words. -/
def cleared (r h : ℕ) (x : w.link.alg) : Signature F p :=
  poly (r+(3*(2*h)+1)) (D.eqs.rules.repr (w.link.trace x))

theorem degree {h : ℕ} {x : w.link.alg} (hx : w.link.Packed D.grade h x) :
    (D.eqs.rules.repr (w.link.trace x)).totalDegree ≤ 2*h := by
  let _ := D.two
  exact hx.bound w.low D.double

theorem weight_exact (r : ℕ) {h : ℕ} {x : w.link.alg} (hx : w.link.Packed D.grade h x) :
    IsWeightedHomogeneous weight (w.cleared r h x) (r+(3*(2*h)+1)) := by
  exact homogeneous _ _ (by have := w.degree hx; omega)

abbrev framesAt (φ : F →+* L) (v : Label p → L)
    (hv : (shape v).det = (D.B^2).map φ) (o : J) := w.link.Frames (D.point φ v hv) o

def onFrame (φ : F →+* L) (v : Label p → L)
    (hv : (shape v).det = (D.B^2).map φ) (o : J)
    (x : w.link.alg) (y : w.framesAt φ v hv o) :=
  atPoint w.link.linear (D.point φ v hv) y.val x

variable [IsAlgClosed L]

theorem normalized_sum (φ : F →+* L) (v : Label p → L)
    (hv : (shape v).det = (D.B^2).map φ) (o : J) [Fintype (w.framesAt φ v hv o)]
    (r : ℕ) {h : ℕ} {x : w.link.alg} (hx : w.link.Packed D.grade h x) (a : L) :
    evalAt φ a (fun i => a^3 * v i) (w.cleared r h x) =
      a^(r+(3*(2*h)+1)) * ∑ y, w.onFrame φ v hv o x y := by
  let _ := D.two
  rw [cleared,opened _ _ _ _ _ (by have := w.degree hx; omega),← D.at_point φ v hv,
    w.link.frames _ o]
  rfl

/-- Formal evaluation in the reduced coefficient presentation. -/
theorem formal_point (φ : F →+* L) (v : Label p → L)
    (hv : (shape v).det = (D.B^2).map φ) (o : J) [Fintype (w.framesAt φ v hv o)]
    (r : ℕ) {h : ℕ} {x : w.link.alg} (hx : w.link.Packed D.grade h x) :
    evalAt φ 1 v (w.cleared r h x) = ∑ y, w.onFrame φ v hv o x y := by
  simpa using w.normalized_sum φ v hv o r hx 1

/-- The open-chart datum is an equivalence on the actual labelled
fibre, and an equality at each label. It contains no trace assumption. -/
def Chart (φ : F →+* L) (o : J) (r : ℕ) (x : w.link.alg) (a : L)
    (z : Label p → L) (value : I → L) :=
  a ≠ 0 → ∃ (v : Label p → L) (hv : (shape v).det = (D.B^2).map φ)
    (e : I ≃ w.framesAt φ v hv o), z = (fun i => a^3 * v i) ∧
      ∀ i, value i = a^r * w.onFrame φ v hv o x (e i)

/-- Evaluation of the very same homogeneous polynomial on an actual
cube, without dividing by a section on the singular locus. -/
theorem realization [Fintype I] (φ : F →+* L) (o : J) (r : ℕ) {h : ℕ} {x : w.link.alg}
    (hx : w.link.Packed D.grade h x) (a : L) (z : Label p → L) (value : I → L)
    (hc : w.Chart φ o r x a z value) :
    evalAt φ a z (w.cleared r h x) = a^(3*(2*h)+1) * ∑ i, value i := by
  by_cases ha : a = 0
  · rw [ha,cleared,excluded _ _ _ _ (by have := w.degree hx; omega),zero_pow (by omega),zero_mul]
  obtain ⟨v,hv,e,rfl,he⟩ := hc ha
  let _ := Fintype.ofEquiv _ e
  rw [w.normalized_sum φ v hv o r hx a,← Equiv.sum_comp e (w.onFrame φ v hv o x),
    pow_add,mul_comm (a^r),mul_assoc]
  simp only [he,Finset.mul_sum]

end Middle.Denominator.Orbit

namespace Cyclic.Connection
open Fibre
variable {J E L : Type} [DecidableEq J] [Fintype J] [Field E] [Fintype E]
  [Field L] [CharP L 2] {P : Connection J K}

omit [CharP L 2] in
theorem fixed (ρ : E →+* L) {x : L} (hx : x^(Fintype.card E) = x) : ∃ y, ρ y = x := by
  let q := Fintype.card E
  let f : Polynomial E := Polynomial.X ^ q - Polynomial.X
  have hn : (f.map ρ) ≠ 0 := by
    rw [show f = Polynomial.X ^ q - Polynomial.X from rfl,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_X]
    exact FiniteField.X_pow_card_sub_X_ne_zero L Fintype.one_lt_card
  have hr : f.roots.card = f.natDegree := by
    unfold f q
    rw [FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq E Fintype.one_lt_card,Finset.card_val,Finset.card_univ]
  have he : x ∈ (f.map ρ).roots := by
    rw [Polynomial.mem_roots hn,Polynomial.IsRoot.def,Polynomial.eval_map]
    simp [f,q,hx]
  rw [← Polynomial.roots_map_of_injective_of_card_eq_natDegree ρ.injective hr,
    Multiset.mem_map] at he
  obtain ⟨y,_,hy⟩ := he
  exact ⟨y,hy⟩

/-- Uniformization at one origin. The physical deck coordinate can be
composed with inversion if the chosen chart uses the inverse action. -/
structure Trivialization (P : Connection J K) (φ : K →+* L) (E : Type) [Field E] [Fintype E]
    (o : J) where
  basis : J → Two L
  det : ∀ i, (basis i).det = 1
  move : ∀ i, (frobenius L 2).mapMatrix (basis i) =
    φ.mapMatrix (P.mat (P.step i)) * basis (P.step i)
  embed : J → E →+* L
  next : ∀ i x, embed (P.step i) x = (embed i x)^2
  period : ∃ n : ℕ, Fintype.card E = 2^n ∧ P.step^[n] o = o

namespace Trivialization
variable {φ : K →+* L} {o : J} (B : P.Trivialization φ E o)
abbrev Labels (E : Type) [Field E] := Matrix.SpecialLinearGroup (Fin 2) E

def translated (u : Labels E) (i : J) := B.basis i * (B.embed i).mapMatrix u.val

omit [DecidableEq J] [Fintype J] in
theorem translated_det (u : Labels E) (i : J) : (B.translated u i).det = 1 := by
  rw [translated,Matrix.det_mul,B.det,← RingHom.map_det,u.property,map_one,one_mul]

omit [DecidableEq J] [Fintype J] in
theorem translated_step (u : Labels E) (i : J) :
    (frobenius L 2).mapMatrix (B.translated u i) =
      φ.mapMatrix (P.mat (P.step i)) * B.translated u (P.step i) := by
  have he : (frobenius L 2).mapMatrix ((B.embed i).mapMatrix u.val) =
      (B.embed (P.step i)).mapMatrix u.val := by
    ext a b
    exact (B.next i (u.val a b)).symm
  rw [translated,translated,map_mul,he,B.move,Matrix.mul_assoc]

def pack (u : Labels E) : P.Frames φ o :=
  ⟨⟨fun t => B.translated u t.2.1 t.1 t.2.2,by
    rintro ⟨a,i,b⟩
    have he := congrArg (fun M => M a b) (B.translated_step u i)
    change (B.translated u i a b)^2 =
      ∑ k, φ (P.mat (P.step i) a k) * B.translated u (P.step i) k b at he
    rw [he,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (P.step i,b)]
    · simp [linear,shift]
    · intro t _ ht
      change φ ((Matrix.blockDiagonal fun t : J × Fin 2 => P.mat t.1)
        (a,P.step i,b) (k,t)) * _ = _
      rw [Matrix.blockDiagonal_apply_ne _ _ _ (Ne.symm ht),map_zero,zero_mul]
    simp⟩,B.translated_det u o⟩

@[simp] theorem pack_value (u : Labels E) (i : J) :
    P.value φ (B.pack u).val i = B.translated u i := rfl

omit [DecidableEq J] [Fintype J] in
theorem unit (i : J) : IsUnit (B.basis i) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [B.det]; exact isUnit_one)

theorem injective : Function.Injective B.pack := by
  intro u v h
  have he := congrArg (fun y : P.Frames φ o => P.value φ y.val o) h
  change B.basis o * (B.embed o).mapMatrix u.val = B.basis o * (B.embed o).mapMatrix v.val at he
  have hu := (B.unit o).mul_right_inj.mp he
  apply Subtype.ext
  ext i j
  exact (B.embed o).injective (congrArg (fun T => T i j) hu)


def coord (w : P.Frames φ o) (i : J) :=
  (B.basis i)⁻¹ * P.value φ w.val i

theorem combine (w : P.Frames φ o) (i : J) :
    B.basis i * B.coord w i = P.value φ w.val i := by
  rw [coord,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (by rw [B.det]; exact isUnit_one),one_mul]

theorem coord_det (w : P.Frames φ o) : (B.coord w o).det = 1 := by
  have h := congrArg Matrix.det (B.combine w o)
  rwa [Matrix.det_mul,B.det,one_mul,w.property] at h

variable [CharP K 2]

theorem coord_step (w : P.Frames φ o) (i : J) :
    (frobenius L 2).mapMatrix (B.coord w i) = B.coord w (P.step i) := by
  apply ((B.unit i).map (frobenius L 2).mapMatrix).mul_right_inj.mp
  rw [← map_mul,B.combine,P.eval_step,B.move,Matrix.mul_assoc,B.combine]

theorem descends (w : P.Frames φ o) :
    ∃ u : Labels E, (B.embed o).mapMatrix u.val = B.coord w o := by
  obtain ⟨n,hq,hn⟩ := B.period
  have h (a b : Fin 2) (k : ℕ) :
      B.coord w (P.step^[k] o) a b = (B.coord w o a b)^(2^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',← B.coord_step,RingHom.mapMatrix_apply,Matrix.map_apply,
        frobenius_def,ih,pow_succ (2:ℕ) k,pow_mul]
  have hh (a b : Fin 2) : ∃ y, B.embed o y = B.coord w o a b := by
    apply fixed
    rw [hq,← h,hn]
  choose f hf using hh
  let m := Matrix.of f
  have hm : (B.embed o).mapMatrix m = B.coord w o := Matrix.ext fun i j => hf i j
  have hd : m.det = 1 := by
    apply (B.embed o).injective
    rw [RingHom.map_det,hm,B.coord_det,map_one]
  exact ⟨⟨m,hd⟩,hm⟩

theorem surjective : Function.Surjective B.pack := by
  intro w
  obtain ⟨u,hu⟩ := B.descends w
  have he (i : J) : (B.embed i).mapMatrix u.val = B.coord w i := by
    obtain ⟨n,rfl⟩ := P.cycle o i
    induction n with
    | zero => exact hu
    | succ n ih =>
      rw [Function.iterate_succ_apply',← B.coord_step,← ih]
      ext a b
      exact B.next _ _
  refine ⟨u,Subtype.ext (Subtype.ext ?_)⟩
  funext t
  rcases t with ⟨a,i,b⟩
  change B.translated u i a b = P.value φ w.val i a b
  rw [translated,he,B.combine]

/-- No stabilizer factor is inserted in the joint trace. -/
def equiv : Labels E ≃ P.Frames φ o :=
  Equiv.ofBijective B.pack ⟨B.injective,B.surjective⟩

theorem sum [IsAlgClosed L] [Fintype (Labels E)] (x : P.alg) :
    φ (P.trace x) = ∑ u : Labels E, atPoint P.linear φ (B.pack u).val x := by
  let _ := Fintype.ofEquiv _ B.equiv
  rw [P.frames φ o,← Equiv.sum_comp B.equiv]
  rfl

end Trivialization
end Cyclic.Connection

namespace Middle.Denominator.Orbit
open Cyclic.Connection Fibre Clearing
variable {p : ℕ} {F L J I E : Type} [Field F] [CharP F 2] [Field L] [CharP L 2]
  [Fintype J] [DecidableEq J] {D : Denominator p F} (w : D.Orbit J)

theorem on_sample (φ : F →+* L) (v : Label p → L)
    (hv : (shape v).det = (D.B^2).map φ) (o : J) (y : w.framesAt φ v hv o)
    (r : Fin 2) (k : ℕ) (j : J) (c : Fin 2) :
    w.onFrame φ v hv o (w.moving.sample r k j c) y =
      φ (w.z j)^k * w.link.value (D.point φ v hv) y.val j (Band.side r k) c := by
  have hc (a : F) : D.point φ v hv (D.ground a) = φ a := eval₂Hom_C _ _ _
  rw [onFrame,Moving.sample,map_mul,map_pow]
  have he := congrArg (fun M => M (Band.side r k) c)
    (w.link.eval_entry (D.point φ v hv) y.val j)
  rw [← he]
  change eval₂Hom (D.point φ v hv) y.val.val (C (D.ground (w.z j))) ^ k * _ = _
  rw [eval₂Hom_C,hc]
  rfl

theorem on_flag (φ : F →+* L) (v : Label p → L)
    (hv : (shape v).det = (D.B^2).map φ) (o : J) (y : w.framesAt φ v hv o)
    {n : ℕ} {A : Type} [Fintype A] [DecidableEq A] (e : A ≃ Fin n)
    (r : Fin 2) (j : A → J) (c : A → Fin 2) :
    w.onFrame φ v hv o (w.moving.ordinary e r j c) y =
      (Matrix.of fun i a => φ (w.z (j a))^(e i).val *
        w.link.value (D.point φ v hv) y.val (j a) (Band.side r (e i).val) (c a)).det := by
  rw [onFrame,Moving.ordinary,RingHom.map_det]
  congr 1
  exact Matrix.ext fun _ _ => w.on_sample φ v hv o y _ _ _ _

variable [Field E] [Fintype E]

/-- For an actual moving level take E to be its residue field and e
the physical level label, with inversion absorbed in e if required. -/
theorem labelled_chart (φ : F →+* L) (o : J) (r : ℕ) (x : w.link.alg) (a : L)
    (z : Label p → L) (value : I → L) (e : I ≃ Trivialization.Labels E)
    (hc : a ≠ 0 → ∃ (v : Label p → L) (hv : (shape v).det = (D.B^2).map φ)
        (B : w.link.Trivialization (D.point φ v hv) E o),
          z = (fun i => a^3 * v i) ∧
          ∀ i, value i = a^r * w.onFrame φ v hv o x (B.pack (e i))) :
    w.Chart φ o r x a z value := by
  let _ := D.two
  intro ha
  obtain ⟨v,hv,B,hz,h⟩ := hc ha
  exact ⟨v,hv,e.trans B.equiv,hz,h⟩

end Middle.Denominator.Orbit

end Return

/-! ## Supported transpose transfer

Chain entries are grouped by their face y. An incidence list is grouped
by the lower face f, with all y above that face in the same block. In
particular the top vertical kernel and the primal decoder use exactly
the same support. A block can contain an entire shared spectator.
-/

namespace Transfer
variable {F A B : Type} [Fintype F] [AddCommGroup A] [AddCommGroup B]

/-- All zero tests on the given finite face type. -/
structure Blocks (F A : Type) [AddCommGroup A] where
  off : F → AddSubgroup A
  detects : ∀ x, (∀ f, x ∈ off f) → x = 0

namespace Blocks
variable (s : Blocks F A)

def support (x : A) : Finset F := by
  classical
  exact Finset.univ.filter fun f => x ∉ s.off f

def count (x : A) := (s.support x).card

theorem live (x : A) (f : F) : f ∈ s.support x ↔ x ∉ s.off f := by
  classical
  simp [support]

@[simp] theorem empty (x : A) : s.count x = 0 ↔ x = 0 := by
  classical
  rw [count,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  simp only [live,not_not]
  exact ⟨s.detects _,by rintro rfl i; exact (s.off i).zero_mem⟩

theorem add (x y : A) : s.count (x+y) ≤ s.count x + s.count y := by
  classical
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le (s.support x) (s.support y))
  intro f hf
  rw [Finset.mem_union,live,live]
  by_contra! h
  exact (s.live _ f).mp hf ((s.off f).add_mem h.1 h.2)

/-- A common bounded incidence relation supplies all column support
estimates for maps implemented on the corresponding blocks. -/
theorem local_map (t : Blocks F B) (g : A → B) (near : F → Finset F) {k : ℕ}
    (hk : ∀ f, (near f).card ≤ k)
    (hs : ∀ x y, (∀ f, y ∈ near f → x ∈ s.off f) → g x ∈ t.off y) (x : A) :
    t.count (g x) ≤ k * s.count x := by
  classical
  have h : t.support (g x) ⊆ (s.support x).biUnion near := by
    intro y hy
    by_contra hn
    refine (t.live _ _).mp hy (hs x y ?_)
    intro f hf
    by_contra h'
    exact hn (Finset.mem_biUnion.mpr ⟨f,(s.live _ _).mpr h',hf⟩)
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  exact (Finset.sum_le_sum fun f _ => hk f).trans_eq (by simp [count,mul_comm])

end Blocks

/-- Local incidence data. The lifts are required only on cycles in
the indicated range. No map between global cohomology groups is input. -/
structure Stair (F A B : Type) [Fintype F] [AddCommGroup A] [AddCommGroup B] where
  dim : ℕ
  fan : ℕ
  faces : Blocks F A
  lists : Blocks F B
  chain : ℕ → AddSubgroup A
  cell : ℕ → ℕ → AddSubgroup B
  boundary : A →+ A
  V : B →+ B
  H : B →+ B
  copy : A →+ B
  read : B →+ A
  up : B →+ B
  back : B →+ B
  double : ∀ x : B, x+x = 0
  vv : ∀ x, V (V x) = 0
  hh : ∀ x, H (H x) = 0
  vh : ∀ x, V (H x) = H (V x)
  vc : ∀ x, V (copy x) = copy (boundary x)
  hc : ∀ x, H (copy x) = 0
  retract : ∀ x, read (copy x) = x
  include_chain : ∀ {t x}, x ∈ chain t → copy x ∈ cell 0 t
  down : ∀ {r t x}, x ∈ cell r (t+1) → V x ∈ cell r t
  right : ∀ {r t x}, x ∈ cell r t → H x ∈ cell (r+1) t
  local_V : ∀ {r t x}, t < dim → x ∈ cell r t → V x = 0 →
    up x ∈ cell r (t+1) ∧ V (up x) = x
  local_H : ∀ {r t x}, x ∈ cell (r+1) t → H x = 0 →
    back x ∈ cell r t ∧ H (back x) = x
  vertices : ∀ {t x}, x ∈ cell 0 t → H x = 0 → read x ∈ chain t ∧ copy (read x) = x
  b_cost : ∀ x, faces.count (boundary x) ≤ fan * faces.count x
  c_cost : ∀ x, lists.count (copy x) ≤ fan * faces.count x
  r_cost : ∀ x, faces.count (read x) ≤ fan * lists.count x
  v_cost : ∀ x, lists.count (V x) ≤ fan * lists.count x
  h_cost : ∀ x, lists.count (H x) ≤ fan * lists.count x
  u_cost : ∀ x, lists.count (up x) ≤ fan * lists.count x
  a_cost : ∀ x, lists.count (back x) ≤ fan * lists.count x

namespace Stair
variable (T : Stair F A B)

theorem inject : Function.Injective T.copy := Function.LeftInverse.injective T.retract

theorem complex (x : A) : T.boundary (T.boundary x) = 0 := by
  apply T.inject
  rw [← T.vc,← T.vc,T.vv,map_zero]

/-- Begin at chain degree p, so the filling is in degree p+1.
This makes the last transpose call the case p=0. -/
def climb : ℕ → A → B
  | 0,x => T.up (T.copy x)
  | d+1,x => T.up (T.H (climb d x))

def obstruction (d : ℕ) (s : A) := T.H (T.climb d s)

/-- For the proof only. The old preimage x never reaches the decoder. -/
def shadow : ℕ → A → B
  | 0,x => T.climb 0 (T.boundary x) + T.copy x
  | d+1,x => T.climb (d+1) (T.boundary x) + T.H (T.up (shadow d x))

def descend : ℕ → A → B → A
  | 0,s,y => T.read (T.climb 0 s + y)
  | d+1,s,y => descend d s (T.V (T.back (T.climb (d+1) s + y)))

def climbCost : ℕ → ℕ
  | 0 => T.fan * T.fan
  | d+1 => T.fan * (T.fan * climbCost d)

def hiddenCost : ℕ → ℕ
  | 0 => T.climbCost 0 * T.fan + T.fan
  | d+1 => T.climbCost (d+1) * T.fan + T.fan * (T.fan * hiddenCost d)

def returnCost : ℕ → ℕ
  | 0 => T.fan * (T.climbCost 0 + 1)
  | d+1 => returnCost d * (1 + T.fan * (T.fan * (T.climbCost (d+1) + 1)))

theorem climb_size (d : ℕ) (s : A) :
    T.lists.count (T.climb d s) ≤ T.climbCost d * T.faces.count s := by
  induction d with
  | zero =>
    rw [climbCost,mul_assoc,climb]
    exact (T.u_cost _).trans (Nat.mul_le_mul_left _ (T.c_cost _))
  | succ d ih =>
    rw [climbCost,mul_assoc,mul_assoc,climb]
    exact (T.u_cost _).trans (Nat.mul_le_mul_left _ ((T.h_cost _).trans (Nat.mul_le_mul_left _ ih)))

theorem shadow_size (d : ℕ) (x : A) :
    T.lists.count (T.shadow d x) ≤ T.hiddenCost d * T.faces.count x := by
  have h (k : ℕ) : T.lists.count (T.climb k (T.boundary x)) ≤
      T.climbCost k * T.fan * T.faces.count x := by
    rw [mul_assoc]
    exact (T.climb_size _ _).trans (Nat.mul_le_mul_left _ (T.b_cost _))
  induction d with
  | zero =>
    rw [hiddenCost,add_mul,shadow]
    exact (T.lists.add _ _).trans (Nat.add_le_add (h 0) (T.c_cost _))
  | succ d ih =>
    rw [hiddenCost,add_mul,shadow]
    refine (T.lists.add _ _).trans (Nat.add_le_add (h _) ?_)
    rw [mul_assoc,mul_assoc]
    exact (T.h_cost _).trans (Nat.mul_le_mul_left _ ((T.u_cost _).trans (Nat.mul_le_mul_left _ ih)))

theorem return_size (d : ℕ) (s : A) (y : B) :
    T.faces.count (T.descend d s y) ≤ T.returnCost d * (T.faces.count s + T.lists.count y) := by
  have h (k : ℕ) (z : B) : T.lists.count (T.climb k s + z) ≤
      (T.climbCost k + 1) * (T.faces.count s + T.lists.count z) := by
    rw [add_mul,one_mul]
    exact (T.lists.add _ _).trans (Nat.add_le_add
      ((T.climb_size _ _).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))) (Nat.le_add_left ..))
  induction d generalizing y with
  | zero =>
    rw [returnCost,mul_assoc,descend]
    exact (T.r_cost _).trans (Nat.mul_le_mul_left _ (h _ _))
  | succ d ih =>
    rw [returnCost,mul_assoc,descend]
    refine (ih _).trans (Nat.mul_le_mul_left _ ?_)
    rw [add_mul,one_mul,mul_assoc,mul_assoc]
    exact Nat.add_le_add (Nat.le_add_right ..) ((T.v_cost _).trans (Nat.mul_le_mul_left _
      ((T.a_cost _).trans (Nat.mul_le_mul_left _ (h _ _)))))

theorem boundary_grade {p : ℕ} {x : A} (hx : x ∈ T.chain (p+1)) :
    T.boundary x ∈ T.chain p := by
  have hm := T.down (T.include_chain hx)
  rw [T.vc] at hm
  simpa only [T.retract] using (T.vertices hm (T.hc _)).1

def source : ℕ → A → B
  | 0,s => T.copy s
  | d+1,s => T.obstruction d s

variable {p d : ℕ} {s x : A}

theorem climb_spec (hd : p+d < T.dim) (hs : s ∈ T.chain p) (hz : T.boundary s = 0) :
    T.climb d s ∈ T.cell d (p+d+1) ∧ T.V (T.climb d s) = T.source d s ∧
    T.V (T.obstruction d s) = 0 := by
  induction d with
  | zero =>
    have hu := T.local_V hd (T.include_chain hs) (by rw [T.vc,hz,map_zero])
    refine ⟨hu.1,hu.2,?_⟩
    rw [obstruction,T.vh,climb,hu.2,T.hc]
  | succ d ih =>
    obtain ⟨hm,_,hv⟩ := ih (by omega)
    have hu := T.local_V hd (T.right hm) hv
    refine ⟨hu.1,hu.2,?_⟩
    rw [obstruction,T.vh,climb,hu.2,T.hh]

theorem shadow_spec (hd : p+d < T.dim) (hx : x ∈ T.chain (p+1)) :
    T.shadow d x ∈ T.cell d (p+d+1) ∧ T.V (T.shadow d x) = 0 ∧
    T.H (T.shadow d x) = T.obstruction d (T.boundary x) := by
  induction d with
  | zero =>
    have h := T.climb_spec hd (T.boundary_grade hx) (T.complex x)
    rw [shadow]
    exact ⟨(T.cell _ _).add_mem h.1 (T.include_chain hx),
      by rw [map_add,h.2.1,source,T.vc,T.double],
      by rw [map_add,T.hc,add_zero,obstruction]⟩
  | succ d ih =>
    obtain ⟨hm,hv,hh⟩ := ih (by omega)
    have hu := T.local_V hd hm hv
    have h := T.climb_spec hd (T.boundary_grade hx) (T.complex x)
    rw [shadow]
    exact ⟨(T.cell _ _).add_mem h.1 (T.right hu.1),
      by rw [map_add,h.2.1,source,T.vh,hu.2,hh,T.double],
      by rw [map_add,T.hh,add_zero,obstruction]⟩

/-- Correctness of the backwards lift for every compatible answer,
including the case in which there is just a vertex read. -/
theorem descend_spec (hd : p+d < T.dim) (hs : s ∈ T.chain p) (hz : T.boundary s = 0)
    {y : B} (hy : y ∈ T.cell d (p+d+1)) (hv : T.V y = 0) (hh : T.H y = T.obstruction d s) :
    T.descend d s y ∈ T.chain (p+1) ∧ T.boundary (T.descend d s y) = s := by
  induction d generalizing y with
  | zero =>
    have h := T.climb_spec hd hs hz
    have he := T.vertices ((T.cell _ _).add_mem h.1 hy) (by rw [map_add,hh,obstruction,T.double])
    refine ⟨he.1,T.inject ?_⟩
    rw [← T.vc,descend,he.2,map_add,h.2.1,hv,add_zero,source]
  | succ d ih =>
    have h := T.climb_spec hd hs hz
    have he := T.local_H ((T.cell _ _).add_mem h.1 hy) (by rw [map_add,hh,obstruction,T.double])
    rw [descend]
    refine ih (by omega) (T.down he.1) (T.vv _) ?_
    rw [← T.vh,he.2,map_add,h.2.1,hv,add_zero,source]

def Top (r : ℕ) (y : B) := y ∈ T.cell r T.dim ∧ T.V y = 0

def Small (d radius C : ℕ) (trial : B → B) :=
  ∀ x, T.Top d x → T.lists.count x ≤ radius →
    T.Top d (trial (T.H x)) ∧ T.H (trial (T.H x)) = T.H x ∧
      T.lists.count (trial (T.H x)) ≤ C * T.lists.count (T.H x)

def solve (d : ℕ) (trial : B → B) (s : A) :=
  T.descend d s (trial (T.obstruction d s))

def decodeCost (d C : ℕ) := T.returnCost d * (1 + C * (T.fan * T.climbCost d))

theorem obstruction_spec (hd : p+d+1 = T.dim) (hs : s ∈ T.chain p) (hz : T.boundary s = 0) :
    T.Top (d+1) (T.obstruction d s) ∧ T.H (T.obstruction d s) = 0 ∧
    T.lists.count (T.obstruction d s) ≤ T.fan * T.climbCost d * T.faces.count s := by
  obtain ⟨hm,_,hv⟩ := T.climb_spec (p:=p) (d:=d) (by omega) hs hz
  rw [hd] at hm
  exact ⟨⟨T.right hm,hv⟩,T.hh _,(T.h_cost _).trans
    ((Nat.mul_le_mul_left _ (T.climb_size _ _)).trans_eq (mul_assoc _ _ _).symm)⟩

theorem promise (hd : p+d+1 = T.dim) (hx : x ∈ T.chain (p+1)) :
    T.Top d (T.shadow d x) ∧ T.H (T.shadow d x) = T.obstruction d (T.boundary x) ∧
    T.lists.count (T.shadow d x) ≤ T.hiddenCost d * T.faces.count x := by
  obtain ⟨hm,hv,hh⟩ := T.shadow_spec (p:=p) (d:=d) (by omega) hx
  rw [hd] at hm
  exact ⟨⟨hm,hv⟩,hh,T.shadow_size _ _⟩

theorem fill (hd : p+d+1 = T.dim) (hs : s ∈ T.chain p) (hz : T.boundary s = 0)
    {y : B} (hy : T.Top d y) (he : T.H y = T.obstruction d s) {C : ℕ}
    (hw : T.lists.count y ≤ C * T.lists.count (T.obstruction d s)) :
    T.descend d s y ∈ T.chain (p+1) ∧ T.boundary (T.descend d s y) = s ∧
    T.faces.count (T.descend d s y) ≤ T.decodeCost d C * T.faces.count s := by
  have hm : y ∈ T.cell d (p+d+1) := hd.symm ▸ hy.1
  obtain ⟨hg,hb⟩ := T.descend_spec (by omega) hs hz hm hy.2 he
  refine ⟨hg,hb,(T.return_size _ _ _).trans ?_⟩
  rw [decodeCost,mul_assoc,add_mul,one_mul,mul_assoc C]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (hw.trans (Nat.mul_le_mul_left _ (T.obstruction_spec hd hs hz).2.2)) _)

/-- The algorithm sees the boundary alone. The input x is quantified
only to state the promise. No unrestricted filling at top is used. -/
theorem small (hd : p+d+1 = T.dim) {radius C : ℕ} {trial : B → B} (h : T.Small d radius C trial)
    (hx : x ∈ T.chain (p+1)) (hr : T.hiddenCost d * T.faces.count x ≤ radius) :
    let u := T.solve d trial (T.boundary x)
    u ∈ T.chain (p+1) ∧ T.boundary u = T.boundary x ∧
    T.faces.count u ≤ T.decodeCost d C * T.faces.count (T.boundary x) := by
  obtain ⟨ht,he,hw⟩ := T.promise hd hx
  have hy := h _ ht (hw.trans hr)
  rw [he] at hy
  exact T.fill hd (T.boundary_grade hx) (T.complex x) hy.1 hy.2.1 hy.2.2

/-- Degree one to zero in the transpose. At the other end the only
call is out of K^(D-1), even when the obstruction is in K^D. -/
theorem into_top (hd : d+1 = T.dim) {radius C : ℕ} {trial : B → B}
    (h : T.Small d radius C trial) (hx : x ∈ T.chain 1)
    (hr : T.hiddenCost d * T.faces.count x ≤ radius) :
    let u := T.solve d trial (T.boundary x)
    u ∈ T.chain 1 ∧ T.boundary u = T.boundary x ∧
    T.faces.count u ≤ T.decodeCost d C * T.faces.count (T.boundary x) :=
  T.small (p:=0) (by simpa using hd) h hx hr

theorem unrestricted (hd : p+d+1 = T.dim) {C : ℕ}
    (fillK : ∀ b, T.Top d b → ∃ y, T.Top d y ∧ T.H y = T.H b ∧
      T.lists.count y ≤ C * T.lists.count (T.H b)) (hx : x ∈ T.chain (p+1)) :
    ∃ u, u ∈ T.chain (p+1) ∧ T.boundary u = T.boundary x ∧
      T.faces.count u ≤ T.decodeCost d C * T.faces.count (T.boundary x) := by
  obtain ⟨ht,he,_⟩ := T.promise hd hx
  obtain ⟨y,hy,hb,hw⟩ := fillK _ ht
  rw [he] at hb hw
  exact ⟨_,T.fill hd (T.boundary_grade hx) (T.complex x) hy hb hw⟩

theorem distance (hd : p+d+1 = T.dim) {radius : ℕ}
    (distK : ∀ z, T.Top (d+1) z → T.H z = 0 → T.lists.count z ≤ radius →
      ∃ y, T.Top d y ∧ T.H y = z)
    (hs : s ∈ T.chain p) (hz : T.boundary s = 0)
    (hw : T.fan * T.climbCost d * T.faces.count s ≤ radius) :
    ∃ u, u ∈ T.chain (p+1) ∧ T.boundary u = s := by
  obtain ⟨ht,hc,h⟩ := T.obstruction_spec hd hs hz
  obtain ⟨y,hy,he⟩ := distK _ ht hc (h.trans hw)
  exact ⟨_,T.descend_spec (p:=p) (d:=d) (y:=y) (by omega) hs hz
    (by rw [hd]; exact hy.1) hy.2 he⟩

theorem climb_add (d : ℕ) (x y : A) : T.climb d (x+y) = T.climb d x + T.climb d y := by
  induction d with
  | zero => simp [climb]
  | succ d ih => simp only [climb,ih,map_add]

theorem descend_add (d : ℕ) (s t : A) (u v : B) :
    T.descend d (s+t) (u+v) = T.descend d s u + T.descend d t v := by
  induction d generalizing u v with
  | zero => rw [descend,descend,descend,T.climb_add,add_add_add_comm,map_add]
  | succ d ih =>
    rw [descend,descend,descend,T.climb_add,add_add_add_comm,map_add,map_add,ih]

/-- The two terms of (5.8) can be implemented independently, with
the same block supports. Only the sum is asserted to fill. -/
theorem separate (d : ℕ) (s : A) (y : B) :
    T.descend d s y = T.descend d 0 y + T.descend d s 0 := by
  simpa only [zero_add,add_zero] using T.descend_add d 0 s y 0

end Stair
end Transfer

namespace Transfer
variable {F A B I J U : Type} [Fintype F] [AddCommGroup A] [AddCommGroup B]
  {T : Stair F A B} {p d : ℕ}

/-- Binary coordinates at one degree. The same finite face types and
zero tests are used by the transpose transfer above. -/
structure Coordinates (T : Stair F A B) (p : ℕ) (I : Type) [Fintype I] [DecidableEq F] where
  put : (I → ZMod 2) →+ A
  get : A →+ (I → ZMod 2)
  grade : ∀ u, put u ∈ T.chain p
  left : ∀ u, get (put u) = u
  right : ∀ {x}, x ∈ T.chain p → put (get x) = x
  atFace : I → F
  width : ℕ
  length : ∀ f, (Finset.univ.filter fun i => atFace i = f).card ≤ width
  live : ∀ u f, put u ∉ T.faces.off f ↔ ∃ i, atFace i = f ∧ u i ≠ 0

namespace Coordinates
variable [Fintype I] [Fintype J] [Fintype U] [DecidableEq F]

def bits (x : I → ZMod 2) := (Finset.univ.filter fun i => x i ≠ 0).card

variable (X : Coordinates T (p+1) I) (Y : Coordinates T p J)

theorem packed (Z : Coordinates T d I) (x : I → ZMod 2) :
    T.faces.count (Z.put x) ≤ bits x ∧ bits x ≤ Z.width * T.faces.count (Z.put x) := by
  classical
  let s := Finset.univ.filter (fun i => x i ≠ 0)
  have he : T.faces.support (Z.put x) = s.image Z.atFace := by
    ext f
    rw [Blocks.live,Z.live,Finset.mem_image]
    simp [s,and_comm]
  have hs : s ⊆ (T.faces.support (Z.put x)).biUnion
      (fun f => Finset.univ.filter (fun i => Z.atFace i = f)) := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨Z.atFace i,he.symm ▸ Finset.mem_image_of_mem _ hi,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  constructor
  · rw [Blocks.count,he]
    exact Finset.card_image_le
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun f _ => Z.length f).trans_eq (by simp [Blocks.count,mul_comm])))

theorem unpack (Z : Coordinates T d I) {x : A} (hx : x ∈ T.chain d) :
    bits (Z.get x) ≤ Z.width * T.faces.count x := by
  have h := (Z.packed (Z.get x)).2
  rwa [Z.right hx] at h

def arrow : (I → ZMod 2) →ₗ[ZMod 2] J → ZMod 2 where
  toFun x := Y.get (T.boundary (X.put x))
  map_add' x y := by simp
  map_smul' c x := by
    have h : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases h c with rfl | rfl <;> simp

theorem read_arrow (x : I → ZMod 2) :
    Y.put (X.arrow Y x) = T.boundary (X.put x) :=
  Y.right (T.boundary_grade (X.grade x))

theorem spread (x : I → ZMod 2) :
    bits (X.arrow Y x) ≤ Y.width * T.fan * bits x :=
  (Y.unpack (T.boundary_grade (X.grade x))).trans
    ((Nat.mul_le_mul_left _ ((T.b_cost _).trans
      (Nat.mul_le_mul_left _ (X.packed x).1))).trans_eq (mul_assoc _ _ _).symm)

def decode (d : ℕ) (trial : B → B) (s : J → ZMod 2) := X.get (T.solve d trial (Y.put s))

theorem small (hd : p+d+1 = T.dim) {trial : B → B} {radius C r : ℕ}
    (ht : T.Small d radius C trial) (hr : T.hiddenCost d * r ≤ radius)
    (x : I → ZMod 2) (hx : bits x ≤ r) :
    X.arrow Y (X.decode Y d trial (X.arrow Y x)) = X.arrow Y x ∧
    bits (X.decode Y d trial (X.arrow Y x)) ≤ X.width * T.decodeCost d C * bits (X.arrow Y x) := by
  obtain ⟨hm,he,hw⟩ := T.small hd ht (X.grade x)
    ((Nat.mul_le_mul_left _ ((X.packed x).1.trans hx)).trans hr)
  rw [decode,X.read_arrow]
  constructor
  · change Y.get (T.boundary (X.put (X.get _))) = Y.get (T.boundary (X.put x))
    rw [X.right hm,he]
  · refine (X.unpack hm).trans ?_
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_left _ ?_))
    rw [← X.read_arrow Y]
    exact (Y.packed _).1

theorem fills (hd : p+d+1 = T.dim) {C : ℕ}
    (h : ∀ b, T.Top d b → ∃ y, T.Top d y ∧ T.H y = T.H b ∧
      T.lists.count y ≤ C * T.lists.count (T.H b)) (x : I → ZMod 2) :
    ∃ u, X.arrow Y u = X.arrow Y x ∧ bits u ≤ X.width * T.decodeCost d C * bits (X.arrow Y x) := by
  obtain ⟨u,hm,he,hw⟩ := T.unrestricted hd h (X.grade x)
  refine ⟨X.get u,?_,(X.unpack hm).trans ?_⟩
  · change Y.get (T.boundary (X.put (X.get u))) = Y.get (T.boundary (X.put x))
    rw [X.right hm,he]
  · rw [mul_assoc]
    refine Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_left _ ?_))
    rw [← X.read_arrow Y]
    exact (Y.packed _).1

variable (U₁ : Coordinates T (p+2) U)

theorem chain (x : U → ZMod 2) : X.arrow Y (U₁.arrow X x) = 0 := by
  change Y.get (T.boundary (X.put (U₁.arrow X x))) = 0
  rw [U₁.read_arrow,T.complex,map_zero]

theorem cycles (hd : (p+1)+d+1 = T.dim) {radius : ℕ}
    (hk : ∀ z, T.Top (d+1) z → T.H z = 0 → T.lists.count z ≤ radius →
      ∃ y, T.Top d y ∧ T.H y = z)
    (x : I → ZMod 2) (hx : X.arrow Y x = 0)
    (hr : T.fan * T.climbCost d * bits x ≤ radius) : ∃ v, U₁.arrow X v = x := by
  have h : T.boundary (X.put x) = 0 := by rw [← X.read_arrow Y,hx,map_zero]
  obtain ⟨u,hm,he⟩ := T.distance hd hk (X.grade x) h
    ((Nat.mul_le_mul_left _ (X.packed x).1).trans hr)
  refine ⟨U₁.get u,?_⟩
  change X.get (T.boundary (U₁.put (U₁.get u))) = x
  rw [U₁.right hm,he,X.left]

end Coordinates
end Transfer

/-! ## D2. Independent simultaneous products after the second evaluation

The radix is a natural number. There is no reduction of an exponent
in the power basis, even in characteristic two. The last digit records
the squared norm before passage to the field.
-/

namespace Lists

variable {p d u q : ℕ}

def digits (q : ℕ) : {p : ℕ} → (Fin p → ℕ) → ℕ → ℕ
  | 0, _, s => s
  | p+1, x, s => x 0 + q * digits q (fun i : Fin p => x i.succ) s

theorem digits_add (q : ℕ) (x y : Fin p → ℕ) (a b : ℕ) :
    digits q x a + digits q y b = digits q (x+y) (a+b) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [digits,Pi.add_apply]
    rw [add_add_add_comm,← mul_add,ih]
    rfl

theorem digits_lt {x : Fin p → ℕ} (h : ∀ i, x i < q) (s : ℕ) :
    digits q x s < (s+1)*q^p := by
  induction p with
  | zero => simp [digits]
  | succ p ih =>
    specialize ih (x:=fun i => x i.succ) (fun i => h _)
    rw [digits,pow_succ,← mul_assoc,mul_comm _ q]
    have z := Nat.mul_le_mul_left q ih
    rw [Nat.mul_succ] at z
    have := h 0
    omega

theorem digits_inj {x y : Fin p → ℕ} {a b : ℕ} (hx : ∀ i, x i < q) (hy : ∀ i, y i < q)
    (e : digits q x a = digits q y b) : x = y ∧ a = b := by
  induction p with
  | zero => exact ⟨Subsingleton.elim _ _,e⟩
  | succ p ih =>
    rw [digits,digits] at e
    have r := congrArg (· % q) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hx 0),Nat.mod_eq_of_lt (hy 0)] at r
    rw [r] at e
    obtain ⟨f,g⟩ := ih (x:=fun i => x i.succ) (y:=fun i => y i.succ)
      (fun i => hx _) (fun i => hy _) (Nat.eq_of_mul_eq_mul_left
        (Nat.zero_lt_of_lt (hx 0)) (Nat.add_left_cancel e))
    exact ⟨funext (Fin.cases r (fun i => congrFun f i)),g⟩

abbrev Box (p d : ℕ) := Fin p → Fin d

def coord (x : Box p d) (i : Fin p) : ℕ := x i
def height (x : Box p d) : ℕ := ∑ i, (coord x i)^2
def index (x : Box p d) := digits (3*d) (coord x) (height x)
def bound (p : ℕ) := (3*p+1)*3^p

theorem side (x y z : Box p d) (i : Fin p) :
    (coord x + coord y + coord z) i < 3*d := by
  simp only [Pi.add_apply,coord]
  omega

theorem height_le (x : Box p d) : height x ≤ p*d^2 := by
  calc
    _ ≤ ∑ _i : Fin p, d^2 := Finset.sum_le_sum fun i _ =>
      Nat.pow_le_pow_left (x i).isLt.le _
    _ = p*d^2 := by simp

theorem fits (hd : 1 ≤ d) (x y z : Box p d) :
    index x + index y + index z < bound p * d^(p+2) := by
  unfold index
  rw [digits_add,digits_add]
  calc
    _ < _ := digits_lt (side x y z) _
    _ ≤ (3*p+1)*d^2*(3*d)^p := by
      apply Nat.mul_le_mul_right
      have : 1 ≤ d^2 := Nat.one_le_pow _ _ hd
      rw [add_mul,one_mul,mul_assoc]
      have := height_le x
      have := height_le y
      have := height_le z
      omega
    _ = _ := by unfold bound; rw [pow_add,mul_pow]; ring

theorem convex {x y z h : ℕ} (a : x+y+z = h+h+h) :
    h^2+h^2+h^2 ≤ x^2+y^2+z^2 ∧
    (x^2+y^2+z^2 ≤ h^2+h^2+h^2 → x = h ∧ y = h ∧ z = h) := by
  have eq : (x:ℤ)+y+z = h+h+h := by exact_mod_cast a
  have D : ((x:ℤ)-h)^2 + ((y:ℤ)-h)^2 + ((z:ℤ)-h)^2 =
      ((x:ℤ)^2+y^2+z^2)-(h^2+h^2+h^2) := by
    linear_combination -2*(h:ℤ) * eq
  have c := sq_nonneg ((x:ℤ)-h)
  have d := sq_nonneg ((y:ℤ)-h)
  have e := sq_nonneg ((z:ℤ)-h)
  constructor
  · have : (h:ℤ)^2+h^2+h^2 ≤ (x:ℤ)^2+y^2+z^2 := by omega
    exact_mod_cast this
  intro t
  have h₁ : (x:ℤ)^2+y^2+z^2 ≤ (h:ℤ)^2+h^2+h^2 := by exact_mod_cast t
  have X := sub_eq_zero.mp (sq_eq_zero_iff.mp (show ((x:ℤ)-h)^2 = 0 by omega))
  have Y := sub_eq_zero.mp (sq_eq_zero_iff.mp (show ((y:ℤ)-h)^2 = 0 by omega))
  have Z := sub_eq_zero.mp (sq_eq_zero_iff.mp (show ((z:ℤ)-h)^2 = 0 by omega))
  omega

theorem select (h x y z : Box p d) :
    index x + index y + index z = index h + index h + index h ↔ x = h ∧ y = h ∧ z = h := by
  refine ⟨fun t => ?_,by rintro ⟨rfl,rfl,rfl⟩; rfl⟩
  simp only [index,digits_add] at t
  obtain ⟨vec,weight⟩ := digits_inj (side x y z) (side h h h) t
  have C (i : Fin p) := convex (x:=coord x i) (y:=coord y i) (z:=coord z i)
    (h:=coord h i) (congrFun vec i)
  simp only [height,← Finset.sum_add_distrib] at weight
  have all (i : Fin p) : coord x i = coord h i ∧ coord y i = coord h i ∧ coord z i = coord h i := by
    apply (C i).2
    by_contra! ht
    exact (Finset.sum_lt_sum (s:=Finset.univ) (fun j _ => (C j).1)
      ⟨i,Finset.mem_univ _,ht⟩).ne weight.symm
  exact ⟨funext fun i => Fin.ext (all i).1,funext fun i => Fin.ext (all i).2.1,
    funext fun i => Fin.ext (all i).2.2⟩


/-- Take the largest useful digit, capped by the desired side.
Dimension one always contributes a coordinate, even if no positive
digit fits the generic bound. -/
def width (p u h : ℕ) := Nat.findGreatest (fun d => d = 1 ∨ bound p * d^(p+2) ≤ h) u
def overhead (p : ℕ) := bound p * 2^(p+2)

theorem pos (p h : ℕ) (hu : 1 ≤ u) : 1 ≤ width p u h := by
  unfold width
  exact Nat.le_findGreatest hu (.inl rfl)

theorem digits_zero (q : ℕ) (p : ℕ) : digits q (0 : Fin p → ℕ) 0 = 0 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [digits]
    change 0 + q * digits q (0 : Fin p → ℕ) 0 = _
    rw [ih,mul_zero,zero_add]

theorem unit_index (x : Box p 1) : index x = 0 := by
  have h : coord x = 0 := funext fun i => by
    change (x i).val = 0
    omega
  simp [index,height,h,digits_zero]

theorem room {h : ℕ} (hh : 1 ≤ h) (hu : 1 ≤ u) (x y z : Box p (width p u h)) :
    index x + index y + index z < h := by
  have hold : ∀ d : ℕ, 1 ≤ d → (d = 1 ∨ bound p * d^(p+2) ≤ h) →
      ∀ x y z : Box p d, index x + index y + index z < h := by
    intro d hd e x y z
    rcases e with rfl | e
    · simpa only [unit_index,add_zero] using (show 0 < h from hh)
    exact (fits hd _ _ _).trans_le e
  apply hold _ (pos p h hu) _ x y z
  unfold width
  exact Nat.findGreatest_spec (P:=fun d => d = 1 ∨ bound p * d^(p+2) ≤ h) hu (.inl rfl)

theorem small {h : ℕ} (hu : 1 ≤ u) (e : width p u h < u) :
    h < overhead p * u^2 * (width p u h)^p := by
  have lo := pos p h hu
  have hb : h < bound p * (width p u h + 1)^(p+2) :=
    lt_of_not_ge fun he => Nat.findGreatest_is_greatest
      (show Nat.findGreatest (fun d => d = 1 ∨ bound p * d^(p+2) ≤ h) u < width p u h + 1
        from Nat.lt_succ_self _) e (.inr he)
  calc
    _ < _ := hb
    _ ≤ bound p * (2*width p u h)^(p+2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = overhead p * (width p u h)^2 * (width p u h)^p := by
      rw [overhead,mul_pow,pow_add (width p u h)]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e.le _))

variable {ι : Type} [Fintype ι]

theorem aggregate {h : ι → ℕ} (hu : 1 ≤ u)
    (mass : overhead p * u^(p+2) ≤ ∑ i, h i) :
    u^p ≤ ∑ i, (width p u (h i))^p := by
  by_cases e : ∃ i, u ≤ width p u (h i)
  · obtain ⟨i,he⟩ := e
    exact (Nat.pow_le_pow_left he p).trans
      (Finset.single_le_sum (fun j _ => Nat.zero_le ((width p u (h j))^p)) (Finset.mem_univ i))
  push Not at e
  have t := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (small hu (e i)).le)
  rw [← Finset.mul_sum] at t
  rw [pow_add u p 2,mul_comm (u^p),← mul_assoc] at mass
  exact Nat.le_of_mul_le_mul_left (mass.trans t) (by unfold overhead bound; positivity)

variable (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E]

theorem component (p : ℕ) (hu : 1 ≤ u) :
    let S := Box p (width p u (Module.finrank F E))
    ∃ a b : S → E, ∀ h x y z : S, Algebra.trace F E (b h * a x * a y * a z) =
      if x = h ∧ y = h ∧ z = h then 1 else 0 := by
  classical
  let B := Field.powerBasisOfFiniteOfSeparable F E
  let S := Box p (width p u (Module.finrank F E))
  let i (x y z : S) : Fin B.dim :=
    ⟨index x + index y + index z,by rw [← B.finrank]; exact room Module.finrank_pos hu _ _ _⟩
  refine ⟨fun x => B.gen ^ index x,fun h => B.basis.traceDual (i h h h),?_⟩
  intro h x y z
  have e : i x y z = i h h h ↔ x = h ∧ y = h ∧ z = h :=
    Fin.ext_iff.trans (select h x y z)
  have t : B.gen ^ (index x + index y + index z) = B.basis (i x y z) :=
    (B.basis_eq_pow (i x y z)).symm
  rw [mul_assoc,mul_assoc,← pow_add,← pow_add,← add_assoc,t,B.basis.trace_traceDual_mul]
  simp only [e]

theorem ordinary :
    ∃ a b : Fin (Module.finrank F E) → E, ∀ h x,
      Algebra.trace F E (b h * a x) = if x = h then 1 else 0 :=
  let B := Module.finBasis F E
  ⟨B,B.traceDual,B.trace_traceDual_mul⟩

omit [Fintype ι] in
theorem disjoint {β : ι → Type} {i j : ι} {x : β i} {y : β j} (h : i ≠ j) :
    (⟨i,x⟩ : Sigma β) ≠ ⟨j,y⟩ := fun t => h (congrArg Sigma.fst t)

section Product

variable {F : Type} [Field F] (B : ι → Type) [∀ i, Field (B i)]
  [∀ i, Algebra F (B i)] [∀ i, FiniteDimensional F (B i)]
  [∀ i, Algebra.IsSeparable F (B i)]

def tr (F : Type) [Field F] (B : ι → Type) [∀ i, Field (B i)] [∀ i, Algebra F (B i)] :
    (∀ i, B i) →+ F where
  toFun x := ∑ i, Algebra.trace F (B i) (x i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_zero' := by simp

variable [DecidableEq ι]

omit [∀ i, FiniteDimensional F (B i)] [∀ i, Algebra.IsSeparable F (B i)] in
theorem single (i : ι) (a : B i) (x : ∀ j, B j) :
    tr F B (Pi.single i a * x) = Algebra.trace F (B i) (a * x i) := by
  change (∑ j, Algebra.trace F (B j) (Pi.single i a j * x j)) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

open scoped Classical

/-- Extension by zero in the actual field components. -/
theorem simultaneous (hu : 1 ≤ u) {b : ℕ} (hb : b ≤ u^p)
    (mass : overhead p * u^(p+2) ≤ ∑ i, Module.finrank F (B i)) :
    ∃ a k : Fin b → ∀ i, B i, ∀ h x y z,
      tr F B (k h * a x * a y * a z) = if x = h ∧ y = h ∧ z = h then 1 else 0 := by
  let T (i : ι) := Box p (width p u (Module.finrank F (B i)))
  have card : Fintype.card (Fin b) ≤ Fintype.card (Σ i, T i) := by
    simpa [T,Box,Fintype.card_sigma] using hb.trans (aggregate hu mass)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  choose a k good using fun i => component F (B i) p hu
  let atOne (c : ∀ i, T i → B i) (x : Sigma T) := Pi.single x.1 (c x.1 x.2)
  have diag : ∀ h x y z : Sigma T, tr F B (atOne k h * atOne a x * atOne a y * atOne a z) =
      if x = h ∧ y = h ∧ z = h then 1 else 0 := by
    rintro ⟨i,h⟩ ⟨j,x⟩ ⟨l,y⟩ ⟨m,z⟩
    dsimp only [atOne]
    rw [mul_assoc,mul_assoc,single]
    by_cases c : j = i
    · subst j
      by_cases f : l = i
      · subst l
        by_cases g : m = i
        · subst m
          simp [← mul_assoc,good]
        simp [Pi.single_eq_of_ne (Ne.symm g),disjoint g]
      simp [Pi.single_eq_of_ne (Ne.symm f),disjoint f]
    simp [Pi.single_eq_of_ne (Ne.symm c),disjoint c]
  exact ⟨atOne a ∘ e,atOne k ∘ e,fun h x y z => by
    simp only [Function.comp_apply,diag,e.injective.eq_iff]⟩

theorem linear {b : ℕ} (mass : b ≤ ∑ i, Module.finrank F (B i)) :
    ∃ a k : Fin b → ∀ i, B i, ∀ h x,
      tr F B (k h * a x) = if x = h then 1 else 0 := by
  let T (i : ι) := Fin (Module.finrank F (B i))
  have card : Fintype.card (Fin b) ≤ Fintype.card (Σ i, T i) := by
    simpa [T,Fintype.card_sigma] using mass
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  choose a k good using fun i => ordinary F (B i)
  let atOne (c : ∀ i, T i → B i) (x : Sigma T) := Pi.single x.1 (c x.1 x.2)
  have diag : ∀ h x : Sigma T, tr F B (atOne k h * atOne a x) = if x = h then 1 else 0 := by
    rintro ⟨i,h⟩ ⟨j,x⟩
    dsimp only [atOne]
    rw [single]
    by_cases he : j = i
    · subst j
      simp [good]
    simp [Pi.single_eq_of_ne (Ne.symm he),disjoint he]
  exact ⟨atOne a ∘ e,atOne k ∘ e,fun h x => by
    simp only [Function.comp_apply,diag,e.injective.eq_iff]⟩

end Product
end Lists

namespace Lists

/-- The finite separable algebra at a place. The number of components
and their degrees are allowed to change at every level. -/
structure Components (F : Type) [Field F] where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  B : ι → Type
  [field : ∀ i, Field (B i)]
  [alg : ∀ i, Algebra F (B i)]
  [dim : ∀ i, FiniteDimensional F (B i)]
  [sep : ∀ i, Algebra.IsSeparable F (B i)]

attribute [instance] Components.fin Components.dec Components.field Components.alg
  Components.dim Components.sep

namespace Components
variable {F : Type} [Field F] (a : Components F) {b u p : ℕ}

abbrev space := ∀ i, a.B i
def size := ∑ i, Module.finrank F (a.B i)
def trace : a.space →+ F := tr F a.B

theorem three (hu : 1 ≤ u) (hb : b ≤ u^p) (h : overhead p * u^(p+2) ≤ a.size) :
    ∃ x y : Fin b → a.space, ∀ i j k l,
      a.trace (y i * x j * x k * x l) = if j = i ∧ k = i ∧ l = i then 1 else 0 :=
  simultaneous a.B hu hb h

theorem one (h : b ≤ a.size) :
    ∃ x y : Fin b → a.space, ∀ i j, a.trace (y i * x j) = if j = i then 1 else 0 :=
  linear a.B h

theorem normal (h : 1 ≤ a.size) : ∃ x, a.trace x = 1 := by
  obtain ⟨x,y,e⟩ := a.one h
  exact ⟨y 0 * x 0,by simpa using e 0 0⟩

end Components
end Lists


/-! ## Uniform apolarity for a fixed finite list of affine monomials

Work over one algebraic closure from the outset. A hypothetical failure
at every reserve gives a functional on *all* polynomials over a residue
field. Its annihilator is proper. One point on that ideal requires just
a finite combination of shifts on the test list, which descends to an
index with enough reserve. Thus the bound precedes every realization
kernel, field of coefficients and walk.
-/

namespace Apolar
open scoped Classical
variable {K L : Type} [Field K] [Field L]
  {ι σ : Type} [Fintype ι] [Finite σ]

def short (K : Type) [Field K] : Ideal (ℕ → K) where
  carrier := {x | ∃ t : ℕ, ∀ n, t ≤ n → x n = 0}
  add_mem' := by
    rintro x y ⟨s,h⟩ ⟨t,k⟩
    exact ⟨max s t,fun i hi => by simp [h i ((le_max_left _ _).trans hi),
      k i ((le_max_right _ _).trans hi)]⟩
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  smul_mem' := by
    rintro a x ⟨s,h⟩
    exact ⟨s,fun i hi => by simp [h i hi]⟩

theorem residual [IsAlgClosed K] (π : (ℕ → K) →+* L) (onto : Function.Surjective π) :
    IsAlgClosed L := by
  apply IsAlgClosed.of_exists_root
  intro f hf irr
  have h : f ∈ Polynomial.lifts π :=
    (Polynomial.mem_lifts f).mpr (Polynomial.map_surjective _ onto f)
  obtain ⟨g,rfl,d,mon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic h hf
  let η (n : ℕ) := Pi.evalRingHom (fun _ : ℕ => K) n
  have root (n : ℕ) : ∃ a : K, (g.map (η n)).IsRoot a := by
    apply IsAlgClosed.exists_root
    rw [Polynomial.degree_eq_natDegree (mon.map (η n)).ne_zero,mon.natDegree_map,d]
    exact_mod_cast irr.natDegree_pos.ne'
  choose a ha using root
  have eq : g.eval a = 0 := by
    funext n
    change η n (g.eval a) = 0
    rw [← Polynomial.eval_map_apply]
    exact ha n
  exact ⟨π a,by rw [Polynomial.eval_map_apply,eq,map_zero]⟩

/-- Finite equations in the residue field hold simultaneously arbitrarily
far out. The proof uses idempotents of the product ring. -/
theorem simultaneous (π : (ℕ → K) →+* L) (kills : ∀ x ∈ short K, π x = 0)
    (f : ι → ℕ → K) (zero : ∀ i, π (f i) = 0) (t : ℕ) :
    ∃ n, t ≤ n ∧ ∀ i, f i n = 0 := by
  let c (i : ι) := 1 - f i * (f i)⁻¹
  have e : π (∏ i, c i) = 1 := by simp [map_prod,c,zero]
  by_contra! a
  have h : (∏ i, c i) ∈ short K := by
    refine ⟨t,fun n hn => ?_⟩
    obtain ⟨i,ne⟩ := a n hn
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [c,ne])
  exact one_ne_zero (e.symm.trans (kills _ h))


open MvPolynomial

abbrev Exp (σ : Type) := σ →₀ ℕ

def moment (a : Exp σ → K) : MvPolynomial σ K →ₗ[K] K :=
  (basisMonomials σ K).constr K a

omit [Finite σ] in
theorem moment_single (a : Exp σ → K) (u : Exp σ) (c : K) :
    moment a (monomial u c) = c * a u := by
  have e := (basisMonomials σ K).constr_basis K a u
  change moment a _ = _ at e
  rw [coe_basisMonomials] at e
  have h := (moment a).map_smul c (monomial u 1)
  rw [smul_monomial,smul_eq_mul,mul_one,e,smul_eq_mul] at h
  exact h

def ann (a : Exp σ → K) : Ideal (MvPolynomial σ K) where
  carrier := {f | ∀ g, moment a (g*f) = 0}
  add_mem' := fun {x y} hx hy z => by rw [mul_add,map_add,hx,hy,add_zero]
  zero_mem' := fun _ => by rw [mul_zero,map_zero]
  smul_mem' := fun g _ h r => by rw [smul_eq_mul,← mul_assoc]; exact h _

theorem point [IsAlgClosed K] (a : Exp σ → K) (ha : a 0 ≠ 0) :
    ∃ x : σ → K, ∀ f ∈ ann a, eval x f = 0 := by
  have ne : ann a ≠ ⊤ := by
    intro h
    have e : (1 : MvPolynomial σ K) ∈ ann a := by rw [h]; trivial
    have k := e (monomial 0 1)
    rw [mul_one,moment_single,one_mul] at k
    exact ha k
  obtain ⟨P,m,h⟩ := Ideal.exists_le_maximal _ ne
  obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K m
  rw [hx] at h
  refine ⟨x,fun f hf => ?_⟩
  rw [← aeval_eq_eval]
  exact (mem_vanishingIdeal_singleton_iff _ _).mp (h hf)

def value (x : σ → K) (u : Exp σ) := u.prod fun i n => x i ^ n

omit [Finite σ] in
theorem dual (ψ : (ι → K) →ₗ[K] K) (f : ι → K) :
    (∑ i, ψ (Pi.single i 1) * f i) = ψ f := by
  have h (i : ι) : f i • (Pi.single i 1 : ι → K) = Pi.single i (f i) := by
    ext j
    by_cases e : j = i <;> simp [e]
  conv => rhs; rw [← Finset.univ_sum_single f,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← h,map_smul,smul_eq_mul,mul_comm]

/-- A finite expression for a point on the annihilator, on any finite
test set. No rank or realization hypothesis is imposed on the moments. -/
theorem shifts [IsAlgClosed K] (t : ι → Exp σ) (a : Exp σ → K) (ha : a 0 ≠ 0) :
    ∃ (x : σ → K) (S : Finset (Exp σ)) (c : Exp σ → K), ∀ i,
      ∑ j ∈ S, c j * a (j+t i) = value x (t i) := by
  obtain ⟨x,hx⟩ := point a ha
  let v (d : Exp σ) (i : ι) := a (d+t i)
  let z : ι → K := fun i => value x (t i)
  have hz : z ∈ Submodule.span K (Set.range v) := by
    by_contra e
    obtain ⟨ψ,ne,le⟩ := Submodule.exists_le_ker_of_notMem e
    have kills (d : Exp σ) : ψ (v d) = 0 := le (Submodule.subset_span (Set.mem_range_self d))
    let f : MvPolynomial σ K := ∑ i, monomial (t i) (ψ (Pi.single i 1))
    have ideal : f ∈ ann a := by
      intro g
      induction g using MvPolynomial.induction_on' with
      | add p q hp hq => rw [add_mul,map_add,hp,hq,add_zero]
      | monomial d b =>
        simp only [f,Finset.mul_sum,monomial_mul_monomial,map_sum,moment_single,mul_assoc]
        rw [← Finset.mul_sum]
        change b * (∑ i, ψ (Pi.single i 1) * v d i) = 0
        rw [dual,kills,mul_zero]
    apply ne
    rw [← dual]
    have u := hx f ideal
    simp only [f,map_sum,eval_monomial] at u
    exact u
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  refine ⟨x,c.support,c,fun i => ?_⟩
  simpa only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc i

def Good (w : Exp σ → ℕ) (t : ι → Exp σ) (N : ℕ) (a : Exp σ → K) :=
  ∃ (x : σ → K) (S : Finset (Exp σ)) (c : Exp σ → K),
    (∀ j ∈ S, w j ≤ N) ∧ ∀ i, ∑ j ∈ S, c j * a (j+t i) = value x (t i)

omit [Finite σ] in
theorem map_value {R S : Type} [CommRing R] [CommRing S] (π : R →+* S) (x : σ → R)
    (u : Exp σ) :
    π (u.prod fun i n => x i ^ n) = u.prod fun i n => (π (x i)) ^ n := by
  simp [Finsupp.prod,map_prod]

theorem descend [IsAlgClosed L] (w : Exp σ → ℕ) (t : ι → Exp σ)
    (A : ℕ → Exp σ → K) (ha : ∀ n, A n 0 ≠ 0)
    (π : (ℕ → K) →+* L) (onto : Function.Surjective π)
    (kills : ∀ x ∈ short K, π x = 0) :
    ∃ n, Good w t n (A n) := by
  let B (j : Exp σ) (n : ℕ) := A n j
  let a (j : Exp σ) := π (B j)
  have a0 : a 0 ≠ 0 := by
    have b : B 0 * (B 0)⁻¹ = 1 := by ext n; simp [B,ha]
    have k := congrArg π b
    rw [map_mul,map_one] at k
    exact left_ne_zero_of_mul_eq_one k
  obtain ⟨x,S,c,e⟩ := shifts t a a0
  choose X hx using fun i => onto (x i)
  choose C hc using fun j => onto (c j)
  let f (i : ι) := (∑ j ∈ S, C j * B (j+t i)) - (t i).prod fun k s => X k ^ s
  have zero (i) : π (f i) = 0 := by
    simp only [f,map_sub,map_sum,map_mul,hc,map_value,hx,sub_eq_zero]
    exact e i
  obtain ⟨n,h,e'⟩ := simultaneous π kills f zero (S.sup w)
  refine ⟨n,fun i => X i n,S,fun j => C j n,fun j hj =>
    (Finset.le_sup hj).trans h,fun i => ?_⟩
  let η := Pi.evalRingHom (fun _ : ℕ => K) n
  have u : η (f i) = 0 := e' i
  simp only [f,map_sub,map_sum,map_mul,map_value,sub_eq_zero] at u
  exact u

/-- Uniformity over all coefficients and kernels, before the walking
parameter is chosen. K may be fixed as the algebraic closure of F₂. -/
theorem uniform (K : Type) [Field K] [IsAlgClosed K] (w : Exp σ → ℕ)
    (t : ι → Exp σ) :
    ∃ N : ℕ, ∀ a : Exp σ → K, a 0 ≠ 0 → Good w t N a := by
  by_contra! e
  choose A ha bad using e
  have h : short K ≠ ⊤ := by
    intro ht
    have k : (1 : ℕ → K) ∈ short K := by rw [ht]; trivial
    obtain ⟨s,a⟩ := k
    exact one_ne_zero (a s le_rfl)
  obtain ⟨M,hM,hSM⟩ := Ideal.exists_le_maximal _ h
  let := Ideal.Quotient.field M
  let π := Ideal.Quotient.mk M
  have hs : Function.Surjective π := Ideal.Quotient.mk_surjective
  let := residual π hs
  obtain ⟨n,q⟩ := descend w t A ha π hs (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hSM hx))
  exact bad n q


/-- Use the very weights and variables of the F5 clearing polynomial. -/
abbrev Poly (σ F : Type) [Field F] := MvPolynomial (Option σ) F
abbrev cost (u : Exp σ) := 3*Finsupp.degree u

def pad (n : ℕ) (u : Exp σ) : Exp (Option σ) :=
  Finsupp.equivFunOnFinite.symm (fun j => j.elim (n-cost u) u)

def top (p : Exp (Option σ)) : Exp σ :=
  Finsupp.equivFunOnFinite.symm (fun i => p (some i))

theorem weigh (p : Exp (Option σ)) :
    Finsupp.weight Return.Clearing.weight p = p none + cost (top p) := by
  let _ := Fintype.ofFinite σ
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fintype.sum_option]
  change p none • (1 : ℕ) + (∑ i, top p i • (3 : ℕ)) = _
  have eq : Finsupp.degree (top p) = ∑ i, top p i :=
    Finsupp.sum_fintype (top p) (fun _ c => c) (fun _ => rfl)
  simp only [cost,eq,smul_eq_mul,mul_comm,one_mul,Finset.mul_sum]

theorem lift_weight {n : ℕ} (u : Exp σ) (hu : cost u ≤ n) :
    Finsupp.weight Return.Clearing.weight (pad n u) = n := by
  rw [weigh]
  change n-cost u + cost (top (pad n u)) = _
  have eq : top (pad n u) = u := by ext; rfl
  rw [eq,Nat.sub_add_cancel hu]

theorem restore {n : ℕ} {u : Exp (Option σ)}
    (hu : Finsupp.weight Return.Clearing.weight u = n) :
    cost (top u) ≤ n ∧ u = pad n (top u) := by
  rw [weigh] at hu
  refine ⟨by omega,?_⟩
  ext (_|i)
  · change u none = n-cost (top u)
    omega
  rfl

theorem pad_zero (n : ℕ) : pad (σ:=σ) n 0 = Finsupp.single none n := by
  ext (_|i)
  · change n-cost (0 : Exp σ) = _
    simp [cost]
  change (0 : ℕ) = _
  simp

theorem append {n d : ℕ} {x y : Exp σ} (hx : cost x ≤ n) (hy : cost y ≤ d) :
    pad n x + pad d y = pad (n+d) (x+y) := by
  ext (_|i)
  · change (n-cost x)+(d-cost y) = n+d-cost (x+y)
    simp only [cost,map_add] at *
    omega
  rfl

theorem eval_pad (x : σ → K) (n : ℕ) (u : Exp σ) (c : K) :
    eval (fun i => i.elim 1 x) (monomial (pad n u) c) = c * value x u := by
  let _ := Fintype.ofFinite σ
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_option,
    value,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Option.elim_none,one_pow,one_mul]
  rfl

def Fits (K σ : Type) [Field K] (d n : ℕ) :=
  ∀ Λ : Poly σ K →ₗ[K] K, Λ (X none ^ n) ≠ 0 →
    ∃ (x : σ → K) (g : Poly σ K), IsWeightedHomogeneous Return.Clearing.weight g (n-d) ∧
      ∀ f : Poly σ K, IsWeightedHomogeneous Return.Clearing.weight f d →
        Λ (g*f) = eval (fun i => i.elim 1 x) f

/-- One homogeneous multiplier works on the entire homogeneous space.
Any linear functional on the weight-n submodule can first be extended
linearly. The proof uses its values only at that weight. -/
theorem f7 (K σ : Type) [Field K] [IsAlgClosed K] [Finite σ] (d : ℕ) :
    ∃ N, d ≤ N ∧ ∀ n, N ≤ n → Fits K σ d n := by
  let T := {j : Exp σ // Finsupp.degree j ≤ d}
  let _ : Fintype T := (Finsupp.finite_of_degree_le (σ:=σ) d).fintype
  obtain ⟨R,h⟩ := uniform K cost (fun j : T => j.val)
  refine ⟨d+R,by omega,fun n hn Λ nz => ?_⟩
  let a (j : Exp σ) := Λ (monomial (pad n j) 1)
  have a0 : a 0 ≠ 0 := by
    unfold a
    rw [pad_zero,← X_pow_eq_monomial]
    exact nz
  obtain ⟨x,S,c,hS,e⟩ := h a a0
  let g : Poly σ K := ∑ j ∈ S, monomial (pad (n-d) j) (c j)
  have cap (j) (hj : j ∈ S) : cost j ≤ n-d := (hS j hj).trans (by omega)
  refine ⟨x,g,IsWeightedHomogeneous.sum _ _ _ (fun j hj =>
    isWeightedHomogeneous_monomial _ _ _ (lift_weight j (cap j hj))),?_⟩
  have on (u : Exp σ) (hu : cost u ≤ d) :
      Λ (g * monomial (pad d u) 1) = value x u := by
    have lim : Finsupp.degree u ≤ d := by unfold cost at hu; omega
    unfold g
    rw [Finset.sum_mul,map_sum,← show (∑ j ∈ S, c j * a (j+u)) = value x u from e ⟨u,lim⟩]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [monomial_mul_monomial,append (cap j hj) hu,Nat.sub_add_cancel (by omega : d ≤ n),mul_one]
    have t := Λ.map_smul (c j) (monomial (pad n (j+u)) 1)
    rw [smul_monomial,smul_eq_mul,mul_one,smul_eq_mul] at t
    exact t
  intro f hf
  rw [f.as_sum,Finset.mul_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨h₁,h₂⟩ := restore (hf (mem_support_iff.mp hu))
  generalize f.coeff u = b
  rw [h₂,eval_pad]
  have t := Λ.map_smul b (g * monomial (pad d (top u)) 1)
  rw [← mul_smul_comm,smul_monomial,smul_eq_mul,mul_one,on _ h₁,smul_eq_mul] at t
  exact t


/-- Extension of a linear functional on the polynomial space. The
formula is needed for *arbitrary* further fields, including the fields
in which frames split. -/
def extend (φ : K →+* L) (Λ : Poly σ K →ₗ[K] K) : Poly σ L →ₗ[L] L :=
  moment fun j => φ (Λ (monomial j 1))

omit [Finite σ] in
theorem scaled (Λ : Poly σ K →ₗ[K] K) (j : Exp (Option σ)) (c : K) :
    Λ (monomial j c) = c * Λ (monomial j 1) := by
  have t := Λ.map_smul c (monomial j 1)
  rw [smul_monomial,smul_eq_mul,mul_one,smul_eq_mul] at t
  exact t

omit [Finite σ] in
theorem extend_map (φ : K →+* L) (Λ : Poly σ K →ₗ[K] K) (f : Poly σ K) :
    extend φ Λ (MvPolynomial.map φ f) = φ (Λ f) := by
  rw [f.as_sum]
  simp only [map_sum,map_monomial,extend,moment_single]
  exact Finset.sum_congr rfl fun j _ => by rw [scaled Λ j (f.coeff j),map_mul]

omit [Finite σ] in
theorem tower {D : Type} [Field D] (φ : K →+* L) (ψ : L →+* D)
    (Λ : Poly σ K →ₗ[K] K) :
    extend ψ (extend φ Λ) = extend (ψ.comp φ) Λ := by
  simp only [extend,moment_single,one_mul,RingHom.comp_apply]

omit [Finite σ] in
theorem same_grade {d : ℕ} (φ : K →+* L) (f : Poly σ K) :
    IsWeightedHomogeneous Return.Clearing.weight (MvPolynomial.map φ f) d ↔
      IsWeightedHomogeneous Return.Clearing.weight f d := by
  simp only [IsWeightedHomogeneous,coeff_map,map_ne_zero_iff φ φ.injective]

omit [Finite σ] in
theorem pull (φ : K →+* L) (f : Poly σ L) (h : ∀ j ∈ f.support, ∃ a, φ a = f.coeff j) :
    ∃ g : Poly σ K, MvPolynomial.map φ g = f := by
  choose! a ha using h
  refine ⟨∑ j ∈ f.support, monomial j (a j),?_⟩
  conv_rhs => rw [f.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [map_monomial,ha j hj]

omit [Fintype ι] in
/-- One finite extension for a finite list. The functions on the list
can include all of the second tests at the fixed base simultaneously. -/
theorem finite_list {F : Type} [Field F] [Finite F] [Algebra F K]
    [Algebra.IsAlgebraic F K] [Finite ι] {n d : ℕ} (h : Fits K σ d n)
    (Λ : ι → Poly σ F →ₗ[F] F) (good : ∀ i, Λ i (X none ^ n) ≠ 0) :
    ∃ E : IntermediateField F K, Finite E ∧ ∀ i,
      ∃ (x : σ → E) (g : Poly σ E), IsWeightedHomogeneous Return.Clearing.weight g (n-d) ∧
        ∀ f : Poly σ E, IsWeightedHomogeneous Return.Clearing.weight f d →
          extend (algebraMap F E) (Λ i) (g*f) = eval (fun k => k.elim 1 x) f := by
  have nz (i : ι) : extend (algebraMap F K) (Λ i) (X none ^ n) ≠ 0 := by
    have e := extend_map (algebraMap F K) (Λ i) (X none ^ n)
    rw [map_pow,map_X] at e
    rw [e]
    exact (map_ne_zero_iff _ (algebraMap F K).injective).mpr (good i)
  choose x g grade hg using fun i => h _ (nz i)
  let S := ⋃ i, Set.range (x i) ∪ (g i).coeff '' (g i).support
  have fs : S.Finite := Set.finite_iUnion fun i =>
    (Set.finite_range _).union ((g i).support.finite_toSet.image _)
  let E := IntermediateField.adjoin F S
  have hS := IntermediateField.subset_adjoin F S
  let _ : Finite S := fs
  let _ : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    (fun a _ => (Algebra.IsAlgebraic.isAlgebraic (R:=F) a).isIntegral)
  refine ⟨E,Module.finite_of_finite F,fun i => ?_⟩
  let y : σ → E := fun j => ⟨x i j,hS (Set.mem_iUnion.mpr ⟨i,Or.inl (Set.mem_range_self _)⟩)⟩
  let ψ := algebraMap E K
  obtain ⟨q,hq⟩ := pull ψ (g i) (fun j hj =>
    ⟨⟨_,hS (Set.mem_iUnion.mpr ⟨i,Or.inr ⟨j,hj,rfl⟩⟩)⟩,rfl⟩)
  refine ⟨y,q,(same_grade ψ _).mp (by rw [hq]; exact grade i),fun f hf => ?_⟩
  apply ψ.injective
  rw [← extend_map,tower,map_mul,hq,map_eval]
  have k : ψ.comp (algebraMap F E) = algebraMap F K := (IsScalarTower.algebraMap_eq F E K).symm
  have j : ψ ∘ (fun z : Option σ => z.elim 1 y) = fun z => z.elim 1 (x i) := by
    funext z
    cases z
    · exact map_one _
    · rfl
  rw [k,j]
  exact hg i _ ((same_grade ψ _).mpr hf)

abbrev Index (σ : Type) (n : ℕ) :=
  {j : Exp (Option σ) // Finsupp.weight Return.Clearing.weight j = n}

variable {n d : ℕ}

local instance : Finite (Index σ n) :=
  Finsupp.finite_of_nat_weight_eq Return.Clearing.weight
    (by rintro (_|i) <;> simp [Return.Clearing.weight]) n

def table (c : Index σ n → K) : Poly σ K →ₗ[K] K :=
  moment fun j => if h : Finsupp.weight Return.Clearing.weight j = n then c ⟨j,h⟩ else 0

def tabulate (n : ℕ) (Λ : Poly σ K →ₗ[K] K) (i : Index σ n) :=
  Λ (monomial i.val 1)

omit [Finite σ] in
theorem equal_on (Λ : Poly σ K →ₗ[K] K) (φ : K →+* L) (f : Poly σ L)
    (hf : IsWeightedHomogeneous Return.Clearing.weight f n) :
    extend φ (table (tabulate n Λ)) f = extend φ Λ f := by
  rw [f.as_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [extend,table,moment_single,dite_eq_left (hf (mem_support_iff.mp hj)),tabulate,one_mul]

omit [Finite σ] in
theorem at_max (n : ℕ) (Λ : Poly σ K →ₗ[K] K) :
    table (tabulate n Λ) (X none ^ n) = Λ (X none ^ n) := by
  have h : Finsupp.weight Return.Clearing.weight (Finsupp.single (none : Option σ) n) = n := by
    simp [Finsupp.weight_single,Return.Clearing.weight]
  rw [X_pow_eq_monomial,table,moment_single,one_mul,dite_eq_left h]
  rfl

/-- The same extension covers even second functionals which have
not yet been chosen. Only their weight-n coefficients are listed. -/
theorem all_tests {F : Type} [Field F] [Finite F] [Algebra F K]
    [Algebra.IsAlgebraic F K] (dn : d ≤ n) (h : Fits K σ d n) :
    ∃ E : IntermediateField F K, Finite E ∧
      ∀ Λ : Poly σ F →ₗ[F] F, Λ (X none ^ n) ≠ 0 →
        ∃ (x : σ → E) (g : Poly σ E), IsWeightedHomogeneous Return.Clearing.weight g (n-d) ∧
          ∀ f : Poly σ E, IsWeightedHomogeneous Return.Clearing.weight f d →
            extend (algebraMap F E) Λ (g*f) = eval (fun k => k.elim 1 x) f := by
  let T := {a : Index σ n → F // table a (X none ^ n) ≠ 0}
  obtain ⟨E,fin,u⟩ := finite_list (F:=F) h (fun a : T => table a.val) (fun a => a.property)
  refine ⟨E,fin,fun Λ nz => ?_⟩
  obtain ⟨x,g,hg,e⟩ := u ⟨tabulate n Λ,by rw [at_max]; exact nz⟩
  refine ⟨x,g,hg,fun f hf => ?_⟩
  have prod := hg.mul hf
  rw [Nat.sub_add_cancel dn] at prod
  rw [← equal_on Λ _ _ prod]
  exact e f hf

omit [Finite σ] in
/-- Transport a single successful test through any further coefficient
extension, including coefficients that did not exist at first selection. -/
theorem transport (φ : K →+* L) (Λ : Poly σ K →ₗ[K] K) (g : Poly σ K) (x : σ → K)
    (e : ∀ f : Poly σ K, IsWeightedHomogeneous Return.Clearing.weight f d →
      Λ (g*f) = eval (fun i => i.elim 1 x) f)
    (f : Poly σ L) (hf : IsWeightedHomogeneous Return.Clearing.weight f d) :
    extend φ Λ (MvPolynomial.map φ g * f) =
      eval (fun i => i.elim 1 (φ ∘ x)) f := by
  have k : φ ∘ (fun i : Option σ => i.elim 1 x) = fun i => i.elim 1 (φ ∘ x) := by
    funext i
    cases i
    · exact map_one _
    rfl
  rw [f.as_sum,Finset.mul_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have u := e (monomial j 1) (isWeightedHomogeneous_monomial _ _ _ (hf (mem_support_iff.mp hj)))
  have v := congrArg φ u
  rw [← extend_map,map_mul,map_eval,k,map_monomial,map_one] at v
  have t := (extend φ Λ).map_smul (f.coeff j) (MvPolynomial.map φ g * monomial j 1)
  rw [← mul_smul_comm,smul_monomial,smul_eq_mul,mul_one,v,smul_eq_mul,eval_monomial,one_mul] at t
  rw [eval_monomial]
  exact t

omit [Finite σ] in
theorem relation {R : Type} [CommRing R] (ρ : Poly σ K →+* R)
    (Λ : Poly σ K →ₗ[K] K) (g : Poly σ K) (x : σ → K) (dn : d ≤ n)
    (hg : IsWeightedHomogeneous Return.Clearing.weight g (n-d))
    (ker : ∀ f, IsWeightedHomogeneous Return.Clearing.weight f n → ρ f = 0 → Λ f = 0)
    (e : ∀ f : Poly σ K, IsWeightedHomogeneous Return.Clearing.weight f d →
      Λ (g*f) = eval (fun i => i.elim 1 x) f)
    {r : ℕ} (rd : r ≤ d) (f : Poly σ K) (hf : IsWeightedHomogeneous Return.Clearing.weight f r)
    (h : ρ f = 0) : eval (fun i => i.elim 1 x) f = 0 := by
  have t := ((isWeightedHomogeneous_X K Return.Clearing.weight (none : Option σ)).pow (d-r)).mul hf
  have id : (d-r) • Return.Clearing.weight (none : Option σ) + r = d := by
    simpa [Return.Clearing.weight] using Nat.sub_add_cancel rd
  rw [id] at t
  have a := hg.mul t
  rw [Nat.sub_add_cancel dn] at a
  have b := (e _ t).symm.trans (ker _ a (by simp [h]))
  simpa using b
end Apolar

namespace Apolar
open MvPolynomial Return.Clearing
variable {K L σ : Type} [Field K] [Field L] {d n : ℕ}

/-- A multiplier of the required degree, at one common point. -/
structure Test (Λ : Poly σ K →ₗ[K] K) (n d : ℕ) where
  v : σ → K
  g : Poly σ K
  dn : d ≤ n
  grade : IsWeightedHomogeneous weight g (n-d)
  acts : ∀ f : Poly σ K, IsWeightedHomogeneous weight f d →
    Λ (g*f) = eval (fun i => i.elim 1 v) f

namespace Test
variable {Λ : Poly σ K →ₗ[K] K} (a : Test Λ n d)

def over (φ : K →+* L) : Test (extend φ Λ) n d :=
  ⟨φ ∘ a.v,MvPolynomial.map φ a.g,a.dn,(same_grade _ _).mpr a.grade,
    transport _ _ _ _ a.acts⟩

theorem apply {r : ℕ} (hr : r ≤ d) (f : Poly σ K) (hf : IsWeightedHomogeneous weight f r) :
    Λ (a.g*(X none^(d-r)*f)) = eval (fun i => i.elim 1 a.v) f := by
  have t := ((isWeightedHomogeneous_X K weight (none : Option σ)).pow (d-r)).mul hf
  have id : (d-r) • weight (none : Option σ) + r = d := by
    simpa [weight] using Nat.sub_add_cancel hr
  rw [id] at t
  simpa using a.acts _ t

theorem products {I : Type} (s : Finset I) (r : I → ℕ) (hr : ∑ i ∈ s, r i ≤ d)
    (f : I → Poly σ K) (hf : ∀ i ∈ s, IsWeightedHomogeneous weight (f i) (r i)) :
    Λ (a.g*(X none^(d-∑ i ∈ s, r i)*∏ i ∈ s, f i)) =
      ∏ i ∈ s, eval (fun k => k.elim 1 a.v) (f i) := by
  rw [a.apply hr _ (IsWeightedHomogeneous.prod s f r hf),map_prod]

end Test
end Apolar

namespace Return.Middle.Denominator
open MvPolynomial Clearing Apolar

variable {C F K : Type} [Field F] [Field K] [CharP F 2] [CharP K 2] {p n d : ℕ}
  (D : Denominator p F)

def check (i : Fin p) := monomial (D.eqs.rules.head i) 1 - D.eqs.rules.rhs i

omit [CharP F 2] in
theorem check_bound (i : Fin p) : 3*(D.check i).totalDegree < 7 := by
  have h : Finsupp.degree (D.eqs.rules.head i) = 2 := by
    change Finsupp.degree (pair i i) = 2
    rw [pair,map_add,Finsupp.degree_single,Finsupp.degree_single]
  have hb : (D.check i).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_monomial_le _ _).trans_eq h)
      ((D.eqs.filtered i).trans_eq h))
  omega

theorem good (φ : F →+* K) (v : Label p → K) :
    (shape v).det = (D.B^2).map φ ↔ ∀ i, eval₂Hom φ v (D.check i) = 0 := by
  rw [← D.characterizes,D.factors φ v (eval₂Hom φ v) (eval₂Hom_C _ _) (eval₂Hom_X' _ _)]
  simp only [check,map_sub,sub_eq_zero]

def realize (a : C → K) (z : C → Label p → K) : Poly (Label p) K →+* (C → K) :=
  RingHom.pi fun c => eval (fun k => k.elim (a c) (z c))

/-- The point read from the actual section functional has the prescribed
determinant. Even singular top cubes are included in its kernel test. -/
theorem selected (φ : F →+* K) (a : C → K) (z : C → Label p → K)
    (chart : ∀ c, a c ≠ 0 → ∃ v, (shape v).det = (D.B^2).map φ ∧ z c = fun i => a c^3 * v i)
    {Λ : Poly (Label p) K →ₗ[K] K}
    (ker : ∀ f, IsWeightedHomogeneous weight f n → realize a z f = 0 → Λ f = 0)
    (t : Test Λ n d) (hd : 7 ≤ d) :
    (shape t.v).det = (D.B^2).map φ := by
  apply (D.good φ _).mpr
  intro i
  let f := poly 7 (D.check i)
  have h : IsWeightedHomogeneous weight (MvPolynomial.map φ f) 7 :=
    (same_grade _ _).mpr (homogeneous _ _ (D.check_bound i).le)
  have r : realize a z (MvPolynomial.map φ f) = 0 := by
    funext c
    change eval (fun k => k.elim (a c) (z c)) (MvPolynomial.map φ f) = 0
    rw [eval_map]
    change evalAt φ (a c) (z c) (poly 7 (D.check i)) = 0
    by_cases e : a c = 0
    · rw [e,excluded _ _ _ _ (D.check_bound i)]
    obtain ⟨v,hv,eq⟩ := chart c e
    rw [eq,opened _ _ _ _ _ (D.check_bound i).le,(D.good φ _).mp hv,mul_zero]
  have b := Apolar.relation (realize a z) Λ t.g t.v t.dn t.grade ker t.acts hd _ h r
  rw [eval_map] at b
  change evalAt φ 1 t.v (poly 7 (D.check i)) = 0 at b
  rw [formal _ _ _ _ (D.check_bound i).le] at b
  exact b

namespace Orbit

variable {D} {J : Type} [Fintype J] [DecidableEq J] [IsAlgClosed K]
    (w : D.Orbit J)

theorem moment_trace (φ : F →+* K) {Λ : Poly (Label p) K →ₗ[K] K}
    (t : Test Λ n d) (hv : (shape t.v).det = (D.B^2).map φ)
    (o : J) [Fintype (w.framesAt φ t.v hv o)] (r : ℕ) {h : ℕ} {x : w.link.alg}
    (hx : w.link.Packed D.grade h x) (size : r+(3*(2*h)+1) ≤ d) :
    Λ (t.g * (X none ^ (d-(r+(3*(2*h)+1))) * MvPolynomial.map φ (w.cleared r h x))) =
      ∑ y, w.onFrame φ t.v hv o x y := by
  rw [t.apply size _ ((same_grade _ _).mpr (w.weight_exact r hx)),eval_map]
  exact w.formal_point φ t.v hv o r hx

end Orbit
end Return.Middle.Denominator


namespace Apolar
open MvPolynomial

/-- The two fixed reserves precede the base. The first extension and
test precede all second functionals. The second extension works for the
entire list, hence also the test selected after shortening and descent. -/
theorem reserves (K σ : Type) [Field K] [IsAlgClosed K] [Finite σ] (a b : ℕ) :
    ∃ A B : ℕ, a ≤ A ∧ b ≤ B ∧ ∀ n m, A ≤ n → B ≤ m →
      ∀ (F : Type) [Field F] [Finite F] [Algebra F K] [Algebra.IsAlgebraic F K],
      ∀ Λ : Poly σ F →ₗ[F] F, Λ (X none ^ n) ≠ 0 →
      ∃ E : IntermediateField F K, Finite E ∧
        Nonempty (Test (extend (algebraMap F E) Λ) n a) ∧
        ∃ D : IntermediateField E K, Finite D ∧
          ∀ Ψ : Poly σ E →ₗ[E] E, Ψ (X none ^ m) ≠ 0 →
          Nonempty (Test (extend (algebraMap E D) Ψ) m b) := by
  obtain ⟨A,hA,u⟩ := f7 K σ a
  obtain ⟨B,hB,v⟩ := f7 K σ b
  refine ⟨A,B,hA,hB,?_⟩
  intro n m hn hm F _ _ _ _ Λ nz
  obtain ⟨E,f,h⟩ := all_tests (F:=F) (hA.trans hn) (u n hn)
  obtain ⟨x,g,hg,w⟩ := h Λ nz
  refine ⟨E,f,⟨⟨x,g,hA.trans hn,hg,w⟩⟩,?_⟩
  let _ := Algebra.IsAlgebraic.tower_top (K:=F) E (A:=K)
  obtain ⟨D,l,t⟩ := all_tests (F:=E) (hB.trans hm) (v m hm)
  refine ⟨D,l,fun Ψ ne => ?_⟩
  obtain ⟨y,q,hq,r⟩ := t Ψ ne
  exact ⟨⟨y,q,hB.trans hm,hq,r⟩⟩

end Apolar


/-! ## P1. From scalar tests to common full section values -/

namespace First
open Module
open scoped Classical

variable {F X Y V W : Type} [Field F]
  [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- The inputs can be a linear section of the *formal* evaluation map.
No extension of the trace coordinate to the full output alphabet is needed. -/
theorem next (S : X →ₗ[F] Dual F Y) (inj : Function.Injective S)
    (M : X →ₗ[F] V) (N : Y →ₗ[F] W)
    (size : finrank F V + finrank F W < finrank F X) :
    ∃ x y, M x = 0 ∧ N y = 0 ∧ S x y = 1 := by
  have k : ¬ LinearMap.range (S.domRestrict M.ker) ≤ N.ker.dualAnnihilator := by
    intro e
    have h := Submodule.finrank_mono e
    have i : Function.Injective (S.domRestrict M.ker) := fun _ _ h => Subtype.ext (inj h)
    rw [LinearMap.finrank_range_of_inj i] at h
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq N.ker
    have := M.finrank_range_add_finrank_ker
    have := N.finrank_range_add_finrank_ker
    have := (LinearMap.range M).finrank_le
    have := (LinearMap.range N).finrank_le
    omega
  obtain ⟨_,⟨x,rfl⟩,ng⟩ := Set.not_subset.mp k
  change S x.val ∉ N.ker.dualAnnihilator at ng
  rw [Submodule.mem_dualAnnihilator] at ng
  push Not at ng
  obtain ⟨y,hy,nz⟩ := ng
  change S x.val y ≠ 0 at nz
  exact ⟨x.val,(S x.val y)⁻¹ • y,x.property, N.ker.smul_mem _ hy,by rw
    [map_smul,smul_eq_mul,inv_mul_cancel₀ nz]⟩

theorem paired (b : X →ₗ[F] Y →ₗ[F] V)
    (S : X →ₗ[F] Dual F Y) (inj : Function.Injective S)
    (m : ℕ) (size : 2*m*finrank F V ≤ finrank F X) (pos : 1 ≤ finrank F V) :
    ∃ (x : Fin m → X) (y : Fin m → Y),
      (∀ i, S (x i) (y i) = 1) ∧ ∀ i j, i ≠ j → b (x i) (y j) = 0 := by
  induction m with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    rw [mul_add,mul_one,add_mul] at size
    obtain ⟨x,y,h,e⟩ := ih (by omega)
    let M := LinearMap.pi fun j => b.flip (y j)
    let N := LinearMap.pi fun i => b (x i)
    have small : finrank F (Fin m → V) + finrank F (Fin m → V) < finrank F X := by
      rw [Module.finrank_pi_fintype]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      rw [mul_assoc 2 m] at size
      omega
    obtain ⟨a,c,u,v,t⟩ := next S inj M N small
    refine ⟨Fin.cons a x, Fin.cons c y,Fin.cases t (fun i => h i),?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun h => (h rfl).elim
    · exact fun _ => congrFun u _
    · exact fun _ => congrFun v _
    · exact fun h => e _ _ (fun a => h (congrArg Fin.succ a))

/-- A frequent value suffices because the first field and output
alphabet are bounded before the levels. -/
theorem repeat_value {I V : Type} [Fintype I] [Fintype V] [Nonempty V] (f : I → V)
    (t : ℕ) (h : Fintype.card V * t ≤ Fintype.card I) :
    ∃ (v : V) (e : Fin t ↪ I), ∀ j, f (e j) = v := by
  have some : ∃ v, t ≤ Fintype.card {i // f i = v} := by
    by_contra! miss
    have lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => miss i)
    rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv f)] at lt
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at lt
    omega
  obtain ⟨v,h⟩ := some
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin t) ≤ Fintype.card {i // f i = v} by simpa using h)
  exact ⟨v,e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

theorem common [Fintype V] (b : X →ₗ[F] Y →ₗ[F] V)
    (S : X →ₗ[F] Dual F Y) (inj : Function.Injective S) {t : ℕ}
    (size : 2*(Fintype.card V*t)*finrank F V ≤ finrank F X) (pos : 1 ≤ finrank F V) :
    ∃ (x : Fin t → X) (y : Fin t → Y) (v : V),
      (∀ i, S (x i) (y i) = 1) ∧ ∀ i j, b (x i) (y j) = if i = j then v else 0 := by
  obtain ⟨x,y,h,e⟩ := paired b S inj _ size pos
  obtain ⟨v,k,hk⟩ := repeat_value (fun i => b (x i) (y i)) t (by rw [Fintype.card_fin])
  refine ⟨x ∘ k,y ∘ k,v,fun i => h _,fun i j => ?_⟩
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact hk _
  rw [ite_eq_right hij]
  exact e _ _ (k.injective.ne hij)


omit [FiniteDimensional F X] in
/-- Lift the two lists in one prescribed way, so that each selected
value still has both its actual section and its formal evaluation. -/
theorem from_evaluation [Fintype V] (b : X →ₗ[F] X →ₗ[F] V)
    (a : X →ₗ[F] Y) (onto : Function.Surjective a)
    (S : Y →ₗ[F] Dual F Y) (inj : Function.Injective S) {t : ℕ}
    (size : 2*(Fintype.card V*t)*finrank F V ≤ finrank F Y) (pos : 1 ≤ finrank F V) :
    ∃ (x y : Fin t → X) (v : V),
      (∀ i, S (a (x i)) (a (y i)) = 1) ∧ ∀ i j, b (x i) (y j) = if i = j then v else 0 := by
  obtain ⟨w,hw⟩ := a.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let u : Y →ₗ[F] Y →ₗ[F] V := ((b.comp w).flip.comp w).flip
  obtain ⟨x,y,v,h,e⟩ := common u S inj size pos
  have z (q : Y) : a (w q) = q := LinearMap.congr_fun hw q
  exact ⟨w ∘ x,w ∘ y,v,by simp [Function.comp_apply,z,h],e⟩
end First

namespace Lists.Components
open Module
variable {F X V : Type} [Field F] (a : Components F)
  [AddCommGroup X] [Module F X]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def pairing : a.space →ₗ[F] Dual F a.space :=
  LinearMap.mk₂ F (fun x y => a.trace (x*y))
    (by intros; rw [add_mul,map_add])
    (by
      intro r x y
      rw [smul_mul_assoc]
      change (∑ i, Algebra.trace F (a.B i) (r • (x*y) i)) =
        r • ∑ i, Algebra.trace F (a.B i) ((x*y) i)
      simp [Finset.mul_sum])
    (by intros; rw [mul_add,map_add])
    (by
      intro r x y
      rw [mul_smul_comm]
      change (∑ i, Algebra.trace F (a.B i) (r • (x*y) i)) =
        r • ∑ i, Algebra.trace F (a.B i) ((x*y) i)
      simp [Finset.mul_sum])

theorem faithful : Function.Injective a.pairing := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  funext i
  apply (traceForm_nondegenerate F (a.B i)).1
  intro u
  have h : tr F a.B (x * Pi.single i u) = 0 := LinearMap.congr_fun hx (Pi.single i u)
  rw [mul_comm,single,mul_comm] at h
  exact h

theorem diagonal [Fintype V] (b : X →ₗ[F] X →ₗ[F] V)
    (f : X →ₗ[F] a.space) (onto : Function.Surjective f)
    {t : ℕ} (size : 2*(Fintype.card V*t)*finrank F V ≤ a.size) (pos : 1 ≤ finrank F V) :
    ∃ (x y : Fin t → X) (v : V), (∀ i, a.trace (f (x i)*f (y i)) = 1) ∧
      ∀ i j, b (x i) (y j) = if i = j then v else 0 :=
  First.from_evaluation b f onto a.pairing a.faithful
    (by unfold space; rw [Module.finrank_pi_fintype]; exact size) pos

end Lists.Components


/-! ## Separable shortening

Rows are chosen simultaneously for all earlier prefixes, treating all
later indices as an entire suffix. A prefix keeps exactly the image
attainable while all preceding rows vanish as vectors.
-/

namespace Shorten
open Module
open scoped Classical

variable {F X Y R Z : Type} [Field F]
  [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup R] [Module F R] [FiniteDimensional F R]
  [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]

abbrev dim (f : X →ₗ[F] Y) := finrank F f.range

omit [FiniteDimensional F Y] [FiniteDimensional F Z] in
theorem by_ker (f : X →ₗ[F] Y) (g : X →ₗ[F] Z) (h : g.ker ≤ f.ker) :
    dim f ≤ dim g := by
  have := Submodule.finrank_mono h
  have := f.finrank_range_add_finrank_ker
  have := g.finrank_range_add_finrank_ker
  unfold dim
  omega

omit [FiniteDimensional F Y] in
theorem cost (f : X →ₗ[F] Y) (g : X →ₗ[F] Z) :
    dim f ≤ dim (f.domRestrict g.ker) + finrank F Z := by
  have h : finrank F (f.domRestrict g.ker).ker ≤ finrank F f.ker := by
    let v : (f.domRestrict g.ker).ker →ₗ[F] f.ker :=
      (g.ker.subtype.comp (f.domRestrict g.ker).ker.subtype).codRestrict f.ker
        (fun x => x.property)
    exact LinearMap.finrank_le_finrank_of_injective (f:=v)
      (fun x y e => Subtype.ext (Subtype.ext (congrArg (fun t : f.ker => t.val) e)))
  have := f.finrank_range_add_finrank_ker
  have := g.finrank_range_add_finrank_ker
  have := g.range.finrank_le
  have := (f.domRestrict g.ker).finrank_range_add_finrank_ker
  unfold dim
  omega

/-- A low-rank row test for a scalar image. The test at each row may
have a different image space. The uncontrolled complement is costed at
the entire suffix dimension per dual direction. -/
theorem basis_cost [Fintype R] (T : X →ₗ[F] R →ₗ[F] Z) (s : Set R) {a b : ℕ}
    (small : ∀ r ∈ s, a * dim (T.flip r) ≤ b) :
    a * dim T ≤ finrank F R * b +
      a * finrank F (R ⧸ Submodule.span F s) * finrank F Z := by
  obtain ⟨U,us,h,ind⟩ := exists_linearIndependent F s
  let P := Submodule.span F s
  obtain ⟨v,hv⟩ := P.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr P.mkQ_surjective)
  let f := LinearMap.pi fun u : U => (T.flip u.val).rangeRestrict
  let g : X →ₗ[F] ((R ⧸ P) →ₗ[F] Z) := {
    toFun x := (T x).comp v
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  have le : (f.prod g).ker ≤ T.ker := by
    intro x hx
    have e : f x = 0 := congrArg Prod.fst (show (f x,g x) = (0,0) from hx)
    have d : g x = 0 := congrArg Prod.snd (show (f x,g x) = (0,0) from hx)
    have j : P ≤ (T x).ker := by
      rw [show P = Submodule.span F U from h.symm]
      exact Submodule.span_le.mpr fun r hr => congrArg Subtype.val (congrFun e ⟨r,hr⟩)
    apply LinearMap.ext
    intro y
    have hy : y-v (P.mkQ y) ∈ P := by
      suffices y-v (P.mkQ y) ∈ P.mkQ.ker by rwa [P.ker_mkQ] at this
      rw [LinearMap.mem_ker,map_sub]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hv (P.mkQ y)).symm
    have hy' : T x (y-v (P.mkQ y)) = 0 := j hy
    rw [map_sub,sub_eq_zero] at hy'
    exact hy'.trans (LinearMap.congr_fun d _)
  have r := (by_ker T _ le).trans (LinearMap.range (f.prod g)).finrank_le
  have m : a * (∑ u : U, dim (T.flip u.val)) ≤ finrank F R * b := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _u : U, b := Finset.sum_le_sum fun i _ => small _ (us i.property)
      _ = Fintype.card U*b := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ind.fintype_card_le_finrank
  rw [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_linearMap] at r
  exact (Nat.mul_le_mul_left _ r).trans (by rw [mul_add,← mul_assoc]; exact Nat.add_le_add m le_rfl)

theorem few [Fintype F] [Fintype R] (T : X →ₗ[F] R →ₗ[F] Z) {k a : ℕ}
    (ha : 0 < a) (pos : 0 < finrank F Z)
    (size : finrank F R * finrank F Z ≤ 2*a*dim T) (hk : 4*a*k ≤ finrank F R) :
    Fintype.card F ^ k * Fintype.card {r // 4*a*dim (T.flip r) < finrank F Z} ≤ Fintype.card R := by
  let s := {r | 4*a*dim (T.flip r) < finrank F Z}
  let P := Submodule.span F s
  have e : finrank F R ≤ 4*a*finrank F (R ⧸ P) := by
    apply Nat.le_of_mul_le_mul_right _ pos
    have u := basis_cost T s (a:=4*a) (b:=finrank F Z) (fun _ h => le_of_lt h)
    change 4*a*dim T ≤ finrank F R * finrank F Z + 4*a*finrank F (R ⧸ P) * finrank F Z at u
    rw [mul_assoc 4] at u
    rw [mul_assoc 2] at size
    omega
  have d := Nat.le_of_mul_le_mul_left (hk.trans e) (show 0 < 4*a by positivity)
  have j : k + finrank F P ≤ finrank F R :=
    (Nat.add_le_add_right d _).trans_eq P.finrank_quotient_add_finrank
  let v : (↥s) → P := fun x => ⟨x.val,Submodule.subset_span x.property⟩
  have i : Function.Injective v := fun _ _ h => Subtype.ext (congrArg (fun x : P => x.val) h)
  refine (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective v i)).trans ?_
  rw [Module.card_eq_pow_finrank (K:=F) (V:=P),← pow_add,
    Module.card_eq_pow_finrank (K:=F) (V:=R)]
  exact Nat.pow_le_pow_right Fintype.card_pos j

theorem avoid {J R : Type} [Fintype J] [Fintype R] [Nonempty R]
    {q : ℕ} (small : Fintype.card J < q) (bad : J → R → Prop) [∀ j, DecidablePred (bad j)]
    (bound : ∀ j, q * Fintype.card {r // bad j r} ≤ Fintype.card R) :
    ∃ r, ∀ j, ¬ bad j r := by
  by_contra! h
  choose t ht using h
  let e : R → Σ j, {r // bad j r} := fun r => ⟨t r,r,ht r⟩
  have i : Function.Injective e := fun _ _ h => congrArg (fun a => a.2.val) h
  have l := Fintype.card_le_of_injective e i
  rw [Fintype.card_sigma] at l
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bound j)
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul] at a
  exact (Nat.mul_lt_mul_of_pos_right small (Fintype.card_pos (α:=R))).not_ge
    ((Nat.mul_le_mul_left q l).trans a)

variable {V I B D J : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [Fintype I] [Fintype B] [Fintype J]

def scan (I : Type) (φ : Dual F V) : (I → V) →ₗ[F] I → F :=
  LinearMap.pi fun i => φ.comp (LinearMap.proj i)

def slice (V B : Type) [AddCommGroup V] [Module F V] (r : I → F) :
    (I × B → V) →ₗ[F] B → V :=
  LinearMap.pi fun j => ∑ i, r i • (LinearMap.proj (i,j))

omit [FiniteDimensional F V] [Fintype B] in
theorem entry (x : I × B → V) (r : I → F) (j : B) :
    slice V B r x j = ∑ i, r i • x (i,j) := by
  simp [slice,LinearMap.sum_apply]

/-- The scalar rank test is evaluated *after* taking a full row in
the vector alphabet. -/
def probe (U : Submodule F (I × B → V)) (φ : Dual F V) :
    U →ₗ[F] (I → F) →ₗ[F] B → F :=
  LinearMap.mk₂ F (fun x r => scan B φ (slice V B r x.val))
    (by intros; simp)
    (by intros; simp)
    (by intros; ext; simp [scan,entry,add_smul,Finset.sum_add_distrib])
    (by intros; ext; simp [scan,entry,mul_smul,Finset.mul_sum])

abbrev view (U : Submodule F (I → V)) (φ : Dual F V) := (scan I φ).domRestrict U

theorem test_rank (U : Submodule F (I × B → V)) (φ : Dual F V) :
    dim (view U φ) ≤ dim (probe U φ) := by
  apply by_ker
  intro x hx
  change probe U φ x = 0 at hx
  change view U φ x = 0
  ext ⟨i,j⟩
  have h := congrFun (LinearMap.congr_fun hx (Pi.single i 1)) j
  simp [probe,scan,entry,Pi.single_apply,ite_smul] at h
  exact h

omit [FiniteDimensional F V] [Fintype B] in
theorem image (U : Submodule F (I × B → V)) (r : I → F) (φ : Dual F V) :
    dim (view (U.map (slice V B r)) φ) = dim ((probe U φ).flip r) := by
  suffices (view (U.map (slice V B r)) φ).range = ((probe U φ).flip r).range by
    rw [dim,dim,this]
  ext v
  constructor
  · rintro ⟨⟨_,x,hx,rfl⟩,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨⟨slice V B r x.val, x.val,x.property,rfl⟩,rfl⟩

def Dense (a : ℕ) (U : Submodule F (I → V)) :=
  ∀ φ : Dual F V, φ ≠ 0 → Fintype.card I ≤ a * dim (view U φ)

abbrev Active (F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  {φ : Dual F V // φ ≠ 0}

variable [Fintype F] [DecidableEq I] [Fintype (Active F V)] {a k : ℕ}

theorem simultaneous (ha : 0 < a) [Nonempty B]
    (hk : 4*a*k ≤ Fintype.card I)
    (hj : Fintype.card J * Fintype.card (Active F V) < Fintype.card F ^ k)
    (U : J → Submodule F (I × B → V)) (h : ∀ j, Dense (2*a) (U j)) :
    ∃ r : I → F, ∀ j, Dense (4*a) ((U j).map (slice V B r)) := by
  let bad (j : J × Active F V) (r : I → F) :=
    4*a*dim ((probe (U j.1) j.2.val).flip r) < Fintype.card B
  rw [← Fintype.card_prod] at hj
  have b (j : J × Active F V) :
      Fintype.card F ^ k * Fintype.card {r // bad j r} ≤ Fintype.card (I → F) := by
    have up := (h j.1 j.2.val j.2.property).trans
      (Nat.mul_le_mul_left _ (test_rank (U j.1) j.2.val))
    rw [Fintype.card_prod] at up
    have t := few (probe (U j.1) j.2.val) (k:=k) (a:=a) ha
      (by rw [Module.finrank_pi]; exact Fintype.card_pos) (by rwa [Module.finrank_pi,Module.finrank_pi])
      (by rwa [Module.finrank_pi])
    rw [Module.finrank_pi F (ι:=B)] at t
    exact t
  obtain ⟨r,good⟩ := avoid hj bad b
  refine ⟨r,fun j φ ne => ?_⟩
  rw [image]
  exact le_of_not_gt (good ⟨j,φ,ne⟩)

def Wide (a t : ℕ) (U : Submodule F (I × B → V)) :=
  ∀ φ : Dual F V, φ ≠ 0 → Fintype.card (I × B) + t*(2*a*finrank F (B → V)) ≤
    2*a*dim (view U φ)

def prior (U : Submodule F (I × B → V)) (r : I → F) := U ⊓ (slice V B r).ker

omit [Fintype F] [Fintype (Active F V)] [DecidableEq I] in
theorem Wide.prior {U : Submodule F (I × B → V)} {t : ℕ}
    (h : Wide a (t+1) U) (r : I → F) : Wide a t (Shorten.prior U r) := by
  intro φ ne
  let g := (slice V B r).domRestrict U
  have u : LinearMap.range ((view U φ).domRestrict g.ker) ≤
      LinearMap.range (view (Shorten.prior U r) φ) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val.val,x.val.property,x.property⟩,rfl⟩
  have lim := Nat.mul_le_mul_left (2*a) ((cost (view U φ) g).trans
    (Nat.add_le_add (Submodule.finrank_mono u) le_rfl))
  rw [mul_add] at lim
  have est := h φ ne
  rw [Nat.succ_mul] at est
  unfold dim at *
  omega

/-- Choosing a row reduces the unprojected spaces by a full vector
kernel. The already selected indices will be prescribed in this order.
Only the map on the suffix is left unspecified. -/
theorem rows (D : Type) (ha : 0 < a) [Nonempty B]
    (hk : 4*a*k ≤ Fintype.card I)
    (hj : Fintype.card J * Fintype.card (Active F V) < Fintype.card F ^ k)
    (t : ℕ) (U : J → Submodule F (I × B → V)) (h : ∀ j, Wide a t (U j)) :
    ∃ (r : Fin t → I → F) (W : J × Fin t → Submodule F (B → V)),
      (∀ j, Dense (4*a) (W j)) ∧ ∀ L : (B → V) →ₗ[F] D → V,
        (∀ j z, ∃ y ∈ W j, L y = z) →
        ∀ j (z : Fin t → D → V), ∃ x ∈ U j, ∀ i, L (slice V B (r i) x) = z i := by
  induction t generalizing U with
  | zero =>
    exact ⟨Fin.elim0,fun j => Fin.elim0 j.2,fun j => Fin.elim0 j.2,
      fun _ _ j _ => ⟨0,(U j).zero_mem,fun i => Fin.elim0 i⟩⟩
  | succ t ih =>
    have d (j) : Dense (2*a) (U j) :=
      fun φ ne => (Nat.le_add_right _ _).trans (h j φ ne)
    obtain ⟨q,s⟩ := simultaneous ha hk hj U d
    obtain ⟨p,Y,dense,lift⟩ := ih (fun j => prior (U j) q) (fun j => (h j).prior q)
    let W (j : J × Fin (t+1)) : Submodule F (B → V) := Fin.cases ((U j.1).map (slice V B q))
      (fun i => Y (j.1,i)) j.2
    refine ⟨Fin.cons q p,W,?_,?_⟩
    · rintro ⟨j,i⟩
      cases i using Fin.cases
      · exact s j
      exact dense _
    intro L full j z
    obtain ⟨_,⟨x,hx,rfl⟩,eq⟩ := full (j,0) (z 0)
    obtain ⟨y,hy,ey⟩ := lift L (fun ⟨j,i⟩ => full (j,i.succ)) j
      (fun i => z i.succ - L (slice V B (p i) x))
    refine ⟨x+y,(U j).add_mem hx hy.1,?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      change L (slice V B q (x+y)) = z 0
      rw [map_add,show slice V B q y = 0 from hy.2,add_zero]
      exact eq
    | succ i =>
      change L (slice V B (p i) (x+y)) = _
      rw [map_add,map_add,ey,add_comm,sub_add_cancel]


/-- Independent matrices in the axes. Grid spaces remain ordinary
function spaces throughout, including at zero remaining axes. -/
abbrev Grid (m s : ℕ) := Fin m → Fin s
abbrev Axes (F : Type) (m s t : ℕ) := Fin m → Fin t → Fin s → F

variable {m s t u : ℕ}

def coeff (A : Axes F m s t) (j : Grid m t) (i : Grid m s) :=
  ∏ c, A c (j c) (i c)

def tensor (V : Type) [AddCommGroup V] [Module F V] (A : Axes F m s t) :
    (Grid m s → V) →ₗ[F] Grid m t → V :=
  LinearMap.pi fun j => ∑ i, coeff A j i • (LinearMap.proj i)

omit [FiniteDimensional F V] [Fintype F] [Fintype (Active F V)] in
theorem tensor_at (A : Axes F m s t) (x : Grid m s → V) (j : Grid m t) :
    tensor V A x j = ∑ i, coeff A j i • x i := by simp [tensor,LinearMap.sum_apply]

def head (m s : ℕ) : Fin s × Grid m s ≃ Grid (m+1) s :=
  Fin.consEquiv (fun _ => Fin s)

omit [FiniteDimensional F V] [Fintype F] [Fintype (Active F V)] in
theorem tensor_step (A : Axes F m s t) (R : Fin t → Fin s → F)
    (x : Grid (m+1) s → V) (j : Fin t) (z : Grid m t) :
    tensor V (m:=m+1) (Fin.cons R A) x (head m t (j,z)) =
      tensor V A (slice V _ (R j) (x ∘ head m s)) z := by
  rw [tensor_at,← Equiv.sum_comp (head m s),Fintype.sum_prod_type,Finset.sum_comm,tensor_at]
  apply Finset.sum_congr rfl
  intro y _
  rw [entry,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul,mul_comm,coeff,Fin.prod_univ_succ]
  simp [head,Fin.consEquiv_apply,coeff]

omit [FiniteDimensional F V] [Fintype F] [Fintype (Active F V)] [DecidableEq I] in
theorem Dense.reindex {U : Submodule F (I → V)} (h : Dense a U) (e : B ≃ I) :
    Dense a (U.map (LinearEquiv.funCongrLeft F V e).toLinearMap) := by
  intro φ ne
  have w : (view (U.map (LinearEquiv.funCongrLeft F V e).toLinearMap) φ).range =
      (view U φ).range.map (LinearEquiv.funCongrLeft F F e).toLinearMap := by
    ext v
    constructor
    · rintro ⟨⟨_,x,hx,rfl⟩,rfl⟩
      exact ⟨scan I φ x,⟨⟨_,hx⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨⟨x.val ∘ e,x.val,x.property,rfl⟩,rfl⟩
  rw [Fintype.card_congr e,dim,w]
  have eq := (view U φ).range.equivMapOfInjective
    (LinearEquiv.funCongrLeft F F e).toLinearMap (LinearEquiv.funCongrLeft F F e).injective
  rw [← eq.finrank_eq]
  exact h φ ne

omit [FiniteDimensional F V] [Fintype F] [Fintype (Active F V)] [DecidableEq I] in
theorem Dense.zero [Unique I] {U : Submodule F (I → V)} (h : Dense a U) :
    ∀ y, y ∈ U := by
  intro y
  let L : (I → V) →ₗ[F] V := LinearMap.proj default
  by_contra e
  have k : y default ∉ U.map L := by
    rintro ⟨x,hx,w⟩
    have eq : x = y := funext fun i => by rw [Subsingleton.elim i default]; exact w
    exact e (eq ▸ hx)
  obtain ⟨φ,ne,r⟩ := Submodule.exists_le_ker_of_notMem k
  have z : view U φ = 0 := by
    ext x i
    rw [Subsingleton.elim i default]
    exact r (show L x.val ∈ U.map L from ⟨x.val,x.property,rfl⟩)
  have p := h φ (fun he => ne (by rw [he]; rfl))
  rw [z,dim,LinearMap.range_zero] at p
  simp at p

omit [Fintype F] [Fintype (Active F V)] [DecidableEq I] in
theorem Dense.wide {U : Submodule F (I × B → V)} (h : Dense a U)
    (size : t*(2*a*finrank F V) ≤ Fintype.card I) : Wide a t U := by
  intro φ ne
  have e : t*(2*a*finrank F (B → V)) ≤ Fintype.card (I × B) := by
    rw [Fintype.card_prod,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
      smul_eq_mul,mul_comm (Fintype.card B),← mul_assoc (2*a),← mul_assoc t]
    exact Nat.mul_le_mul_right _ size
  rw [mul_assoc 2 a (dim _)]
  have k := h φ ne
  omega

theorem project_all (ha : 0 < a) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hk : 4^m*a*k ≤ s) (size : 4^m*(t*(2*a*finrank F V)) ≤ s)
    (hj : (Fintype.card J * t^m) * Fintype.card (Active F V) < Fintype.card F ^ k)
    (U : J → Submodule F (Grid m s → V)) (h : ∀ j, Dense a (U j)) :
    ∃ A : Axes F m s t, ∀ j z, ∃ x ∈ U j, tensor V A x = z := by
  induction m generalizing a J with
  | zero =>
    refine ⟨Fin.elim0,fun j z => ⟨fun _ => z default,(h j).zero _,?_⟩⟩
    funext i
    rw [tensor_at,Fintype.sum_unique]
    simp [coeff,Subsingleton.elim i default]
  | succ m ih =>
    let _ : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
    let T (j) := (U j).map (LinearEquiv.funCongrLeft F V (head m s)).toLinearMap
    have small : 4*a*k ≤ Fintype.card (Fin s) := by
      rw [Fintype.card_fin]
      rw [pow_succ,mul_assoc, mul_assoc] at hk
      rw [mul_assoc 4]
      exact (Nat.le_mul_of_pos_left _ (by positivity)).trans hk
    have count : Fintype.card J * Fintype.card (Active F V) < Fintype.card F ^ k :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos ht _))) hj
    have w (j) : Wide a t (T j) :=
      ((h j).reindex (head m s)).wide (by
        rw [Fintype.card_fin]
        exact (Nat.le_mul_of_pos_left _ (by positivity)).trans size)
    obtain ⟨r,Y,dense,lift⟩ := rows (Grid m t) ha small count t T w
    have ask : 4^m*(4*a)*k ≤ s := by rw [← mul_assoc,← pow_succ]; exact hk
    have ask' : 4^m*(t*(2*(4*a)*finrank F V)) ≤ s := by
      calc
        _ = 4^(m+1)*(t*(2*a*finrank F V)) := by ring
        _ ≤ _ := size
    have next : Fintype.card (J × Fin t) * t^m * Fintype.card (Active F V) <
        Fintype.card F ^ k := by
      rw [Fintype.card_prod,Fintype.card_fin,mul_assoc (Fintype.card J),← pow_succ']
      exact hj
    obtain ⟨A,sur⟩ := ih (a:=4*a) (by positivity) ask ask' next Y dense
    refine ⟨Fin.cons r A,fun j z => ?_⟩
    obtain ⟨_,⟨x,hx,rfl⟩,ok⟩ := lift (tensor V A) sur j
      (fun i k => z (head m t (i,k)))
    refine ⟨x,hx,funext fun y => ?_⟩
    obtain ⟨⟨i,q⟩,rfl⟩ := (head m t).surjective y
    rw [tensor_step]
    exact congrFun (ok i) q


end Shorten
namespace Shorten

open Module
open scoped Classical
variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] {m s t u a h : ℕ}

def fee (m h a : ℕ) := 4^m * a * (m+h+1+2*h)

theorem fee_pos (m h : ℕ) (ha : 0 < a) : 0 < fee m h a := by unfold fee; positivity

/-- A fixed loss in each side suffices. With k=mt+h+1 the simultaneous
avoidance estimate follows from t ≤ 2^t. No growing field is used. -/
theorem project [Fintype F] [FiniteDimensional F V] (U : Submodule F (Grid m s → V))
    (ha : 0 < a) (ht : 1 ≤ t) (lim : finrank F V ≤ h)
    (size : fee m h a * t ≤ s) (hU : Dense a U) :
    ∃ A : Axes F m s t, ∀ z, ∃ x ∈ U, tensor V A x = z := by
  let _ : Finite (Dual F V) := Module.finite_of_finite F
  let _ := Fintype.ofFinite (Dual F V)
  let k := t*m+h+1
  have pos : 1 ≤ s := (Nat.mul_pos (fee_pos m h ha) ht).trans_le size
  have hk : 4^m * a * k ≤ s := by
    unfold fee at size
    rw [mul_assoc (4^m*a)] at size
    apply le_trans _ size
    apply Nat.mul_le_mul_left
    dsimp only [k]
    have p := Nat.le_mul_of_pos_right (h+1+2*h) ht
    rw [show m+h+1+2*h = m+(h+1+2*h) by omega,add_mul,mul_comm m t]
    omega
  have price : 4^m*(t*(2*a*finrank F V)) ≤ s := by
    calc
      _ = 4^m * a * (2*finrank F V) * t := by ring
      _ ≤ fee m h a * t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ _ := size
  have q : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have bound : Fintype.card (Active F V) ≤ Fintype.card F^h := by
    apply le_trans (Fintype.card_subtype_le (fun φ : Dual F V => φ ≠ 0))
    rw [Module.card_eq_pow_finrank (K:=F) (V:=Dual F V),Subspace.dual_finrank_eq]
    exact Nat.pow_le_pow_right Fintype.card_pos lim
  have count : Fintype.card Unit*t^m*Fintype.card (Active F V) < Fintype.card F^k := by
    simp only [Fintype.card_unit,one_mul]
    have b : t ≤ Fintype.card F^t :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left q _)
    calc
      _ ≤ (Fintype.card F^t)^m * Fintype.card F^h :=
        Nat.mul_le_mul (Nat.pow_le_pow_left b _) bound
      _ = Fintype.card F^(t*m+h) := by rw [pow_add,pow_mul]
      _ < _ := (pow_lt_pow_right₀ Fintype.one_lt_card (Nat.lt_succ_self _))
  obtain ⟨A,j⟩ := project_all ha pos ht hk price count (fun _ => U) (fun _ => hU)
  exact ⟨A,j ()⟩

def transpose (A : Axes F m s t) : Axes F m t s := fun c i j => A c j i

def times (A : Axes F m t u) (B : Axes F m s t) : Axes F m s u :=
  fun c h i => ∑ j, A c h j * B c j i

def unit (F : Type) [Field F] (m s : ℕ) : Axes F m s s :=
  fun _ h i => if h = i then 1 else 0

theorem compose (A : Axes F m t u) (B : Axes F m s t) (x : Grid m s → V) :
    tensor V A (tensor V B x) = tensor V (times A B) x := by
  ext k
  simp only [tensor_at,Finset.smul_sum,smul_smul,coeff,times]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_smul, Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem identity (x : Grid m s → V) : tensor V (unit F m s) x = x := by
  ext j
  simp only [tensor_at,coeff,unit,Finset.prod_ite_zero,Finset.prod_const_one,
    Finset.mem_univ,forall_const,← funext_iff,ite_smul,one_smul,zero_smul]
  simp

def applyEach (w : V →ₗ[F] W) (I : Type) : (I → V) →ₗ[F] I → W :=
  LinearMap.pi fun i => w.comp (LinearMap.proj i)

theorem natural (w : V →ₗ[F] W) (A : Axes F m s t) (x : Grid m s → V) :
    applyEach w _ (tensor V A x) = tensor W A (applyEach w _ x) := by
  ext i
  change w (tensor V A x i) = _
  simp [tensor_at,applyEach]

/-- If the tensor is onto over scalars, each constituent matrix has
a right inverse. Read off one column by freezing every other output
coordinate. This proof also covers axes of length one. -/
theorem invert (A : Axes F m s t)
    (on : Function.Surjective (tensor F A)) :
    ∃ B : Axes F m t s, times A B = unit F m t := by
  choose x hx using fun (c : Fin m) (j : Fin t) =>
    on (fun z => if z c = j then 1 else 0)
  let v (c : Fin m) (j : Fin t) (i : Grid m s) :=
    (∏ d ∈ Finset.univ.erase c, A d j (i d)) * x c j i
  let B : Axes F m t s := fun c k j =>
    ∑ i, if i c = k then v c j i else 0
  refine ⟨B,?_⟩
  funext c h j
  let z (d : Fin m) := if d = c then h else j
  have e := congrFun (hx c j) z
  rw [tensor_at] at e
  simp only [z,ite_true,smul_eq_mul] at e
  change (∑ k, A c h k * ∑ i, if i c = k then v c j i else 0) =
    if h = j then 1 else 0
  rw [← e]
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,v,← mul_assoc]
  congr 1
  rw [coeff,← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
  simp only [ite_true]
  congr 1
  exact Finset.prod_congr rfl (fun a ha => by rw [ite_eq_right (Finset.mem_erase.mp ha).1])

theorem reverse (A : Axes F m s t) (B : Axes F m t s) (e : times A B = unit F m t) :
    times (transpose B) (transpose A) = unit F m t := by
  funext c i j
  have h := congrFun (congrFun (congrFun e c) j) i
  simpa only [transpose,times,unit,eq_comm,mul_comm] using h

/-- Adjointness on the whole grid with vector-valued labels. -/
def contract {I : Type} [Fintype I] (p : I → Dual F V) (x : I → V) := ∑ i, p i (x i)

theorem adjoint (A : Axes F m s t) (p : Grid m s → Dual F V) (x : Grid m t → V) :
    contract p (tensor V (transpose A) x) = contract (tensor (Dual F V) A p) x := by
  simp only [contract,tensor_at,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    coeff,transpose]
  rw [Finset.sum_comm]

variable {I : Type} [Fintype I]

theorem detected (x : I → V) (e : ∀ p : I → Dual F V, contract p x = 0) : x = 0 := by
  ext i
  by_contra ne
  obtain ⟨φ,u,_⟩ := Submodule.exists_le_ker_of_notMem (p:=(⊥ : Submodule F V))
    (show x i ∉ (⊥ : Submodule F V) from ne)
  have h := e (Pi.single i φ)
  rw [contract,Finset.sum_eq_single i] at h
  · rw [Pi.single_eq_same] at h
    exact u h
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    rfl
  simp

variable [FiniteDimensional F V]

omit [FiniteDimensional F V] in
omit [Fintype I] in
theorem surj (φ : Dual F V) (ne : φ ≠ 0) : Function.Surjective (scan I φ) := by
  have z : ∃ v, φ v ≠ 0 := by
    by_contra! e
    exact ne (LinearMap.ext e)
  obtain ⟨v,h⟩ := z
  exact fun f => ⟨fun i => (f i / φ v) • v,funext fun i => by simp [scan,h]⟩

theorem codim (P : Submodule F (I → V)) (lim : 2*finrank F ((I → V) ⧸ P) ≤ Fintype.card I) :
    Dense 2 P := by
  intro φ ne
  have k : dim (scan I φ) = Fintype.card I := by
    rw [dim,LinearMap.range_eq_top.mpr (surj φ ne),finrank_top,Module.finrank_pi]
  have h := cost (scan I φ) P.mkQ
  rw [P.ker_mkQ,k] at h
  unfold view
  omega

def annihilate (P : Submodule F (I → V)) : (I → Dual F V) →ₗ[F] Dual F P :=
  LinearMap.mk₂ F (fun p x => contract p x.val)
    (by intros; simp [contract,Finset.sum_add_distrib])
    (by intros; simp [contract,Finset.mul_sum])
    (by intros; simp [contract,Finset.sum_add_distrib])
    (by intros; simp [contract,Finset.mul_sum])

omit [FiniteDimensional F V] in
theorem scalar_onto [Nontrivial V] (A : Axes F m s t)
    (h : Function.Surjective (tensor (Dual F V) A)) :
    Function.Surjective (tensor F A) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨φ,nz,_⟩ := Submodule.exists_le_ker_of_notMem
    (show v ∉ (⊥ : Submodule F V) from hv)
  intro y
  obtain ⟨p,hp⟩ := h (fun i => (y i / φ v) • φ)
  refine ⟨fun i => p i v,funext fun j => ?_⟩
  have e := LinearMap.congr_fun (congrFun hp j) v
  simpa [tensor_at,LinearMap.sum_apply,nz] using e

/-- A thin obstruction space can be avoided on the image of the
transpose of a second separable projection. -/
theorem exclude [Fintype F] [Nontrivial V] (P : Submodule F (Grid m s → V))
    (lim : 2 * finrank F P ≤ s^m) (ht : 1 ≤ t) (dimV : finrank F V ≤ h)
    (size : fee m h 2 * t ≤ s) :
    ∃ (A : Axes F m s t) (B : Axes F m t s), times A B = unit F m t ∧
      ∀ z, tensor V B z ∈ P → z = 0 := by
  let T := annihilate P
  have d : Dense 2 T.ker := by
    apply codim
    rw [T.quotKerEquivRange.finrank_eq,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    have j := T.range.finrank_le
    rw [Subspace.dual_finrank_eq] at j
    exact (Nat.mul_le_mul_left 2 j).trans lim
  obtain ⟨B,hB⟩ := project T.ker (by decide) ht (by rwa [Subspace.dual_finrank_eq]) size d
  have on : Function.Surjective (tensor (Dual F V) B) := fun z => by
    obtain ⟨x,_,e⟩ := hB z
    exact ⟨x,e⟩
  obtain ⟨A,hA⟩ := invert B (scalar_onto B on)
  refine ⟨transpose A,transpose B,reverse B A hA,fun z hz => detected (F:=F) z (fun p => ?_)⟩
  obtain ⟨x,hx,rfl⟩ := hB p
  rw [← adjoint]
  exact LinearMap.congr_fun (show T x = 0 from hx) ⟨_,hz⟩

/- The alphabet is fixed and finite. Keep all low-rank functionals,
so a stable pair of thresholds can be selected by finite descent. -/
def low (U : Submodule F (I → V)) (a : ℕ) (φ : Dual F V) :=
  a * dim (view U φ) < Fintype.card I

def heart (U : Submodule F (I → V)) (a : ℕ) : Submodule F V where
  carrier := {v | ∀ φ, low U a φ → φ v = 0}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy φ h => by rw [map_add,hx φ h,hy φ h,add_zero]
  smul_mem' := fun c _ hx φ h => by rw [map_smul,hx φ h,smul_zero]

omit [FiniteDimensional F V] in
theorem keep (U : Submodule F (I → V)) (ha : 0 < a) (v : V)
    (hv : ∀ r : I → F, (fun i => r i • v) ∈ U) : v ∈ heart U a := by
  intro φ h
  by_contra ne
  have on : Function.Surjective (view U φ) := fun r =>
    ⟨⟨_,hv (fun i => r i / φ v)⟩,funext fun i => by simp [view,scan,ne]⟩
  unfold low dim at h
  rw [LinearMap.range_eq_top.mpr on,finrank_top,Module.finrank_pi] at h
  exact h.not_ge (Nat.le_mul_of_pos_left _ ha)

abbrev residue (U : Submodule F (I → V)) (a : ℕ) :=
  (φ : {φ // low U a φ}) → (view U φ.val).range

def inspect (U : Submodule F (I → V)) (a : ℕ) : U →ₗ[F] residue U a :=
  LinearMap.pi fun φ => (view U φ.val).rangeRestrict

omit [FiniteDimensional F V] in
theorem kept (U : Submodule F (I → V)) (a : ℕ) (x : U)
    (hx : x ∈ (inspect U a).ker) (i : I) : x.val i ∈ heart U a :=
  fun φ h => congrFun (congrArg Subtype.val
    (congrFun (show inspect U a x = 0 from hx) ⟨φ,h⟩)) i

def trim (U : Submodule F (I → V)) (a : ℕ) :
    (inspect U a).ker →ₗ[F] I → heart U a :=
  LinearMap.pi fun i =>
    (((LinearMap.proj i).comp U.subtype).domRestrict (inspect U a).ker).codRestrict _
      (fun x => kept U a _ x.property i)

variable [Fintype (Dual F V)] {b H : ℕ}

omit [FiniteDimensional F V] in
theorem bill (U : Submodule F (I → V)) (cap : Fintype.card (Dual F V) ≤ H)
    (gap : ∀ φ, low U a φ → low U b φ) :
    b * finrank F (residue U a) ≤ H * Fintype.card I := by
  rw [Module.finrank_pi_fintype,Finset.mul_sum]
  calc
    _ ≤ ∑ _φ : {φ // low U a φ}, Fintype.card I :=
      Finset.sum_le_sum fun φ _ => le_of_lt (gap φ.val φ.property)
    _ = Fintype.card {φ // low U a φ} * Fintype.card I := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans cap)

theorem remaining (U : Submodule F (I → V))
    (price : 2*a*finrank F (residue U a) ≤ Fintype.card I) :
    Dense (2*a) (trim U a).range := by
  intro ψ ne
  obtain ⟨φ,hφ⟩ := LinearMap.exists_extend ψ
  have lb : Fintype.card I ≤ a * dim (view U φ) := by
    by_contra! h
    exact ne (LinearMap.ext fun x => (LinearMap.congr_fun hφ x).symm.trans (x.property φ h))
  have le : ((view U φ).domRestrict (inspect U a).ker).range ≤
      (view (trim U a).range ψ).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,LinearMap.mem_range_self (trim U a) x⟩,funext fun i =>
      (LinearMap.congr_fun hφ (trim U a x i)).symm⟩
  have r := (cost (view U φ) (inspect U a)).trans
    (Nat.add_le_add_right (Submodule.finrank_mono le) _)
  have c := lb.trans (Nat.mul_le_mul_left _ r)
  rw [mul_add] at c
  rw [mul_assoc 2] at price ⊢
  unfold dim at *
  omega

/- Splittings on both shortened grids. In the trivial-alphabet case
one can still use coordinate truncation. -/
omit [Fintype (Dual F V)] in
theorem split [Fintype F] (U : Submodule F (Grid m s → V))
    (ha : 0 < a) (ht : 1 ≤ t) (lim : finrank F V ≤ h)
    (size : fee m h a * t ≤ s) (hU : Dense a U) :
    ∃ (A : Axes F m s t) (B : Axes F m t s),
      times A B = unit F m t ∧ ∀ z, ∃ x ∈ U, tensor V A x = z := by
  cases subsingleton_or_nontrivial V with
  | inl tr =>
    have j := (Nat.le_mul_of_pos_left t (fee_pos m h ha)).trans size
    let e := Fin.castLE j
    let A : Axes F m s t := fun _ i k => if e i = k then 1 else 0
    refine ⟨A,transpose A,?_,fun _ => ⟨0,U.zero_mem,Subsingleton.elim _ _⟩⟩
    funext c i l
    simp [times,transpose,A,unit,e,eq_comm]
  | inr tr =>
    obtain ⟨A,hA⟩ := project U ha ht lim size hU
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    obtain ⟨φ,nz,_⟩ := Submodule.exists_le_ker_of_notMem
      (show v ∉ (⊥ : Submodule F V) from hv)
    have on : Function.Surjective (tensor F A) := by
      intro f
      obtain ⟨x,_,hx⟩ := hA (fun i => (f i / φ v) • v)
      refine ⟨applyEach φ _ x,?_⟩
      rw [← natural,hx]
      ext i
      simp [applyEach,nz]
    obtain ⟨B,j⟩ := invert A on
    exact ⟨A,B,j,hA⟩

/-- Both inclusions of (8.1) are expressed using one intermediate
grid and the same section. Complete directions are retained. -/
structure Separation (U : Submodule F (Grid m s → V)) (w : V →ₗ[F] W) (u : ℕ) where
  t : ℕ
  base : Submodule F V
  A : Axes F m s t
  back : Axes F m t s
  short : Axes F m t u
  sectionMap : Axes F m u t
  first : times A back = unit F m t
  second : times short sectionMap = unit F m u
  complete : ∀ v : V, (∀ r : Grid m s → F, (fun i => r i • v) ∈ U) → v ∈ base
  lift : ∀ y : Grid m t → V, (∀ i, y i ∈ base) → ∃ x ∈ U, tensor V A x = y
  only : ∀ x ∈ U, ∀ z : Grid m u → W, applyEach w _ (tensor V A x) =
    tensor W sectionMap z → ∀ i, z i ∈ base.map w

variable [Fintype F] [FiniteDimensional F W]

theorem separate_at (U : Submodule F (Grid m s → V)) (w : V →ₗ[F] W)
    (hv : finrank F V ≤ h) (hw : finrank F W ≤ h) (ha : 0 < a) (hu : 1 ≤ u)
    (size : fee m h (2*a) * t ≤ s) (room : fee m (h+1) 2 * u ≤ t)
    (price : 2*a*finrank F (residue U a) ≤ s^m)
    (thin : 2*finrank F (residue U a) ≤ t^m) :
    Nonempty (Separation U w u) := by
  let C := heart U a
  let Q := C.map w
  let q : W →ₗ[F] ((W ⧸ Q) × F) := Q.mkQ.prod 0
  have ht := (Nat.mul_pos (fee_pos m (h+1) (by decide : 0 < 2)) hu).trans_le room
  have d := remaining U (a:=a) (by simpa [Grid] using price)
  obtain ⟨A,B,r,hA⟩ := split _ (by omega : 0 < 2*a) ht
    (C.finrank_le.trans hv) size d
  let P := ((applyEach (q.comp w) _).comp (tensor V A)).domRestrict U
  have small : dim P ≤ finrank F (residue U a) := by
    apply le_trans (by_ker P (inspect U a) ?_) (inspect U a).range.finrank_le
    intro x hx
    change applyEach (q.comp w) _ (tensor V A x.val) = 0
    have e : applyEach (q.comp w) _ x.val = 0 := by
      funext i
      have j : w (x.val i) ∈ Q := ⟨_,kept U a x hx i,rfl⟩
      exact Prod.ext (Submodule.Quotient.mk_eq_zero Q |>.mpr j) rfl
    rw [natural,e,map_zero]
  have bound : finrank F ((W ⧸ Q) × F) ≤ h+1 := by
    rw [Module.finrank_prod,Module.finrank_self]
    have := Q.finrank_quotient_add_finrank
    omega
  obtain ⟨J,L,hJ,n⟩ := exclude P.range ((Nat.mul_le_mul_left _ small).trans thin) hu bound room
  refine ⟨⟨t,C,A,B,J,L,r,hJ,keep U ha,?_,?_⟩⟩
  · intro y hy
    obtain ⟨_,⟨x,rfl⟩,he⟩ := hA (fun i => ⟨y i,hy i⟩)
    refine ⟨x.val.val,x.val.property,?_⟩
    have j := natural C.subtype A (trim U a x)
    rw [he] at j
    exact j.symm
  · intro x hx z hz i
    have e : applyEach q _ z = 0 := by
      apply n
      refine ⟨⟨x,hx⟩,?_⟩
      change applyEach q _ (applyEach w _ (tensor V A x)) = _
      rw [hz,natural]
    exact (Submodule.Quotient.mk_eq_zero Q).mp (congrArg Prod.fst (congrFun e i))

def next (m h H a : ℕ) := H * (2*a + 2*(2*fee m h (2*a))^m)

def reserve (m h H : ℕ) : ℕ → ℕ → ℕ
  | 0, a => fee m h (2*a) * fee m (h+1) 2
  | n+1, a => max (fee m h (2*a) * fee m (h+1) 2) (reserve m h H n (next m h H a))

theorem stable (U : Submodule F (Grid m s → V)) (w : V →ₗ[F] W)
    (hv : finrank F V ≤ h) (hw : finrank F W ≤ h) (ha : 0 < a) (hu : 1 ≤ u)
    (cap : Fintype.card (Dual F V) ≤ H)
    (gap : ∀ φ, low U a φ → low U (next m h H a) φ)
    (size : fee m h (2*a) * fee m (h+1) 2 * u ≤ s) :
    Nonempty (Separation U w u) := by
  let d := fee m h (2*a)
  let t := s / d
  have p : 0 < d := fee_pos m h (by omega)
  have hp := Fintype.card_pos.trans_le cap
  have room : fee m (h+1) 2 * u ≤ t :=
    (Nat.le_div_iff_mul_le p).mpr (by rw [mul_comm,← mul_assoc]; exact size)
  have ht : 0 < t := (Nat.mul_pos (fee_pos m _ (by decide : 0 < 2)) hu).trans_le room
  have dsmall : d*t ≤ s := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have sup : s ≤ 2*d*t := by
    have e : s%d + d*t = s := Nat.mod_add_div s d
    have := Nat.mod_lt s p
    have := Nat.le_mul_of_pos_right d ht
    rw [mul_assoc]
    omega
  have lowbill := bill U cap gap
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,next,mul_assoc H] at lowbill
  have price := Nat.le_of_mul_le_mul_left lowbill hp
  rw [add_mul] at price
  refine separate_at U w hv hw ha hu dsmall room (by omega) ?_
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*d)^m by positivity)
  rw [mul_left_comm,← mul_assoc 2,← mul_pow]
  exact (Nat.le_of_add_left_le price).trans (Nat.pow_le_pow_left sup _)

theorem descend (U : Submodule F (Grid m s → V)) (w : V →ₗ[F] W)
    (hv : finrank F V ≤ h) (hw : finrank F W ≤ h) (hu : 1 ≤ u)
    (cap : Fintype.card (Dual F V) ≤ H) (n : ℕ) (ha : 0 < a)
    (fuel : (Finset.univ.filter (low U a)).card ≤ n)
    (size : reserve m h H n a * u ≤ s) :
    Nonempty (Separation U w u) := by
  induction n generalizing a with
  | zero =>
    refine stable U w hv hw ha hu cap (fun φ h => ?_) size
    have j : 0 < (Finset.univ.filter (low U a)).card :=
      Finset.card_pos.mpr ⟨φ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    omega
  | succ n ih =>
    rw [reserve] at size
    let b := next m h H a
    by_cases gap : ∀ φ, low U a φ → low U b φ
    · exact stable U w hv hw ha hu cap gap ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans size)
    have hp := Fintype.card_pos.trans_le cap
    have le : a ≤ b := (show a ≤ 2*a + 2*(2*fee m h (2*a))^m by omega).trans
      (Nat.le_mul_of_pos_left _ hp)
    have j : Finset.univ.filter (low U b) ⊂ Finset.univ.filter (low U a) := by
      simp only [Finset.ssubset_iff_subset_ne]
      constructor
      · intro φ he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_lt (Nat.mul_le_mul_right _ le) (Finset.mem_filter.mp he).2⟩
      · intro e
        apply gap
        simpa using (show ∀ φ, φ ∈ Finset.univ.filter (low U a) →
          φ ∈ Finset.univ.filter (low U b) from fun _ h => e.symm ▸ h)
    exact ih (ha.trans_le le) (Nat.le_of_lt_succ ((Finset.card_lt_card j).trans_le fuel))
      ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans size)

def loss (m h q : ℕ) := reserve m h (q^h) (q^h) 1 + 1

omit [Fintype (Dual F V)] in
theorem separate (U : Submodule F (Grid m s → V)) (w : V →ₗ[F] W)
    (hv : finrank F V ≤ h) (hw : finrank F W ≤ h) (hu : 1 ≤ u)
    (size : loss m h (Fintype.card F) * u ≤ s) :
    Nonempty (Separation U w u) := by
  let _ : Finite (Dual F V) := Module.finite_of_finite F
  let _ := Fintype.ofFinite (Dual F V)
  have cap : Fintype.card (Dual F V) ≤ Fintype.card F ^ h := by
    rw [Module.card_eq_pow_finrank (K:=F) (V:=Dual F V),Subspace.dual_finrank_eq]
    exact Nat.pow_le_pow_right Fintype.card_pos hv
  exact descend U w hv hw hu cap _ (by decide : 0 < 1) ((Finset.card_le_univ _).trans cap)
    ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans size)

namespace Separation

variable {X T : Type} [AddCommGroup X] [Module F X] [AddCommGroup T] [Module F T]
  {v : X →ₗ[F] Grid m s → V} {w : V →ₗ[F] W} (p : Separation v.range w u)
  (S : (Grid m p.t → V) →ₗ[F] T)

def reduced : X →ₗ[F] Grid m p.t → V := (tensor V p.A).comp v

def splitOff : X →ₗ[F] Grid m u → V := (tensor V p.short).comp p.reduced

def publicMap : X →ₗ[F] Grid m u → W := (applyEach w _).comp p.splitOff

/-- The actual equation is a difference of two sweeps *before* w. -/
def equation : X →ₗ[F] T := S.comp p.reduced -
  S.comp ((tensor V p.sectionMap).comp p.splitOff)

def letters := p.base.map w

omit [Fintype F] [FiniteDimensional F V] [Fintype (Dual F V)] [FiniteDimensional F W] in
theorem supported (test : ∀ y, S y = 0 → applyEach w _ y = 0)
    (x : X) (hx : x ∈ (p.equation S).ker) : ∀ i, p.publicMap x i ∈ p.letters := by
  have eq : S (p.reduced x - tensor V p.sectionMap (p.splitOff x)) = 0 := by
    rw [map_sub]
    exact hx
  have e := test _ eq
  rw [map_sub,sub_eq_zero,natural] at e
  exact p.only (v x) (LinearMap.mem_range_self v x) _ e

omit [Fintype F] [FiniteDimensional F V] [Fintype (Dual F V)] [FiniteDimensional F W] in
theorem realize (z : Grid m u → W) (hz : ∀ i, z i ∈ p.letters) :
    ∃ x ∈ (p.equation S).ker, p.publicMap x = z := by
  choose y hy e using fun i => (Submodule.mem_map.mp (hz i))
  have inside : ∀ i, tensor V p.sectionMap y i ∈ p.base := by
    intro i
    rw [tensor_at]
    exact p.base.sum_mem fun j _ => p.base.smul_mem _ (hy j)
  obtain ⟨_,⟨x,rfl⟩,h⟩ := p.lift _ inside
  change p.reduced x = tensor V p.sectionMap y at h
  have d : p.splitOff x = y := by
    change tensor V p.short (p.reduced x) = y
    rw [h,compose,p.second,identity]
  refine ⟨x,?_,?_⟩
  · change S (p.reduced x) - S (tensor V p.sectionMap (p.splitOff x)) = 0
    rw [h,d,sub_self]
  · change applyEach w _ (p.splitOff x) = z
    rw [d]
    exact funext e

omit [Fintype F] [FiniteDimensional F V] [Fintype (Dual F V)] [FiniteDimensional F W] in
theorem exact_image (test : ∀ y, S y = 0 → applyEach w _ y = 0) :
    ∀ z, z ∈ (p.publicMap.domRestrict (p.equation S).ker).range ↔
      ∀ i, z i ∈ p.letters := by
  intro z
  constructor
  · rintro ⟨x,rfl⟩
    exact p.supported S test x x.property
  · intro h
    obtain ⟨x,hx,e⟩ := p.realize S z h
    exact ⟨⟨x,hx⟩,e⟩

end Separation

end Shorten

/-! ## Ordered sweeps on full labels

Work on the direct sum of all profiles. A homogeneous operation is zero
where the output profile is out of range. A sweep is an ordered product,
with sums inside it. Only the indicated operators are interchanged.
-/

namespace Sweep

open Shorten Module
open scoped Classical

variable {F X : Type} [Field F] [AddCommGroup X] [Module F X] {m s t : ℕ}

abbrev Op (F X : Type) [Field F] [AddCommGroup X] [Module F X] := Module.End F X

def chain {R : Type} [Monoid R] (f : Fin m → R) : R := (List.ofFn f).prod

theorem start {R : Type} [Monoid R] (f : Fin (m+1) → R) :
    chain f = f 0 * chain (fun c : Fin m => f c.succ) := by
  simp [chain,List.ofFn_succ]

theorem pass {R : Type} [Monoid R] (A : R) (f : Fin m → R)
    (h : ∀ i, Commute A (f i)) : Commute A (chain f) := by
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    rw [start]
    exact (h 0).mul_right (ih _ fun i => h _)

theorem gather {R : Type} [Monoid R] (f g : Fin m → R)
    (h : ∀ i j, i ≠ j → Commute (g i) (f j)) :
    chain (fun i => f i * g i) = chain f * chain g := by
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    rw [start,start f,start g,ih (fun i => f i.succ) (fun i => g i.succ)
      (fun i j n => h _ _ fun e => n (Fin.succ_injective _ e))]
    rw [mul_assoc,← mul_assoc (g 0),(pass (g 0) _ (fun i => h _ _ (Fin.succ_ne_zero i).symm)).eq]
    simp only [mul_assoc]

theorem reorder {R : Type} [Monoid R] (e : Equiv.Perm (Fin m)) (f : Fin m → R)
    (h : ∀ i j, i ≠ j → Commute (f i) (f j)) : chain (f ∘ e) = chain f := by
  apply ((e.ofFn_comp_perm f).symm.prod_eq' ?_).symm
  have n : (List.ofFn (fun i : Fin m => i)).Nodup := List.nodup_ofFn.mpr Function.injective_id
  have u : (List.map f (List.ofFn (fun i : Fin m => i))).Pairwise Commute :=
    List.pairwise_map.mpr (n.imp (fun {i j} => h i j))
  simpa [Function.comp_def] using u

theorem distribute {R : Type} [Semiring R] (f : Fin m → Fin s → R) :
    chain (fun c => ∑ i, f c i) = ∑ i : Grid m s, chain (fun c => f c (i c)) := by
  induction m with
  | zero => simp [chain,Grid]
  | succ m ih =>
    rw [start,ih (fun c => f c.succ),Finset.sum_mul,← Equiv.sum_comp (head m s),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [start (fun c => f c (head m s (i,j) c))]
    simp [head,Fin.consEquiv_apply]

theorem scaled (f : Fin m → Op F X) (a : Fin m → F) :
    chain (fun c => a c • f c) = (∏ c, a c) • chain f := by
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    rw [start,start f,Fin.prod_univ_succ,ih (fun c => f c.succ) (fun c => a c.succ),
      smul_mul_assoc,mul_smul_comm,mul_smul]

def lift (R : Fin m → Fin t → Op F X) :
    (Grid m t → X) →ₗ[F] X :=
  ∑ j, (chain (fun c => R c (j c))).comp (LinearMap.proj j)

theorem lift_at (R : Fin m → Fin t → Op F X) (y : Grid m t → X) :
    lift R y = ∑ j, chain (fun c => R c (j c)) (y j) := by
  simp [lift,LinearMap.sum_apply]

/-- Combine columns at each place before beginning the sweep. -/
def absorb (R : Fin m → Fin t → Op F X) (A : Axes F m s t) (c : Fin m) (i : Fin s) :=
  ∑ j, A c j i • R c j

theorem change (R : Fin m → Fin t → Op F X) (A : Axes F m s t) (y : Grid m s → X) :
    lift (absorb R A) y = lift R (tensor X A y) := by
  rw [lift_at,lift_at]
  simp only [absorb,distribute,LinearMap.sum_apply,scaled,LinearMap.smul_apply,
    tensor_at,map_sum,map_smul,coeff]
  rw [Finset.sum_comm]

/-- Equality on an invariant domain is propagated only in the
order in which each factor is used. -/
theorem same (K : Submodule F X) (f g : Fin m → Op F X)
    (h : ∀ i, ∀ x ∈ K, f i x = g i x)
    (cl : ∀ i, ∀ x ∈ K, g i x ∈ K)
    (x : X) (hx : x ∈ K) : chain f x = chain g x ∧ chain g x ∈ K := by
  induction m with
  | zero => simp [chain,hx]
  | succ m ih =>
    obtain ⟨e,j⟩ := ih (fun c => f c.succ) (fun c => g c.succ)
      (fun c => h _) (fun c => cl _)
    rw [start,start g,Module.End.mul_apply,Module.End.mul_apply,e]
    exact ⟨h _ _ j,cl _ _ j⟩

variable {k w : ℕ}

/-- One output per physical spare column. It is only necessary for the
column numbers to be distinct *inside* each piece. -/
def piece (N N₀ : Op F X) (P₀ Q₀ : Fin w → Op F X)
    (Q R : Fin s → Op F X) (slot : Fin s → Fin w) (J : Finset (Fin s)) : Op F X :=
  N₀ * (∑ j ∈ J, R j * Q₀ (slot j)) * (N * (∑ i ∈ J, P₀ (slot i) * Q i))

def step (N N₀ : Op F X) (P₀ Q₀ : Fin w → Op F X)
    (Q R : Fin s → Op F X) (part : Fin s → Fin k) (slot : Fin s → Fin w) : Op F X :=
  ∑ d, piece N N₀ P₀ Q₀ Q R slot (Finset.univ.filter fun i => part i = d)

theorem commute_apply {A B : Op F X} (h : Commute A B) (x : X) :
    A (B x) = B (A x) := LinearMap.congr_fun h.eq x

structure Spare (F X : Type) [Field F] [AddCommGroup X] [Module F X] (w : ℕ) where
  K : Submodule F X
  N : Op F X
  P : Fin w → Op F X
  Q : Fin w → Op F X
  L : Op F X
  diag : ∀ i j, ∀ x ∈ K, N (Q j (P i x)) = if i = j then L x else 0
  cl : ∀ x ∈ K, L x ∈ K

namespace Spare

variable (b : Spare F X w)

theorem stream (N : Op F X) (Q R : Fin s → Op F X)
    (part : Fin s → Fin k) (slot : Fin s → Fin w)
    (faithful : ∀ i j, part i = part j → slot i = slot j → i = j)
    (np : ∀ i, Commute N (b.P i))
    (nr : ∀ j, Commute b.N (R j))
    (lr : ∀ j, Commute b.L (R j))
    (z : X) (ok : ∀ i, N (Q i z) ∈ b.K) :
    step N b.N b.P b.Q Q R part slot z =
      (b.L * ∑ i, R i * (N * Q i)) z := by
  have entry (d : Fin k) (i j : Fin s) (hi : part i = d) (hj : part j = d) :
      b.N (R j (b.Q (slot j) (N (b.P (slot i) (Q i z))))) =
        if i = j then b.L (R i (N (Q i z))) else 0 := by
    rw [commute_apply (nr _),commute_apply (np _),b.diag _ _ _ (ok i)]
    split_ifs with e h h
    · subst j; rw [commute_apply (lr _)]
    · exact (h (faithful _ _ (hi.trans hj.symm) e)).elim
    · exact (e (congrArg slot h)).elim
    · rw [map_zero]
  unfold step
  rw [LinearMap.sum_apply,Module.End.mul_apply,LinearMap.sum_apply,map_sum,
    ← Finset.sum_fiberwise Finset.univ part (fun i => b.L ((R i * (N * Q i)) z))]
  apply Finset.sum_congr rfl
  intro d _
  simp only [piece,Module.End.mul_apply,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact (entry d i i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi).2).trans
      (ite_eq_left rfl)
  · intro j hj ne
    rw [entry d i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2,ite_eq_right ne.symm]

/-- Processing the displaced list last avoids any requirement that its
output commute with the spare norm. -/
theorem last (N : Op F X) (Q R : Fin s → Op F X)
    (nr : ∀ j, Commute N (R j)) :
    b.L * (N * ∑ i, R i * Q i) = b.L * ∑ i, R i * (N * Q i) := by
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,(nr i).eq,mul_assoc]

end Spare

def read (B : Fin m → Fin s → Op F X) : X →ₗ[F] Grid m s → X :=
  LinearMap.pi fun i => chain (fun c => B c (i c))

def model (L : Op F X) (R B : Fin m → Fin s → Op F X) (c : Fin m) :=
  L * ∑ i, R c i * B c i

/-- Relations of the multiplications and data norms at distinct places. -/
structure Joint (L : Op F X) (R : Fin m → Fin t → Op F X)
    (B : Fin m → Fin s → Op F X) : Prop where
  lr : ∀ c i, Commute L (R c i)
  lb : ∀ c i, Commute L (B c i)
  rr : ∀ c d, c ≠ d → ∀ i j, Commute (R c i) (R d j)
  bb : ∀ c d, c ≠ d → ∀ i j, Commute (B c i) (B d j)
  br : ∀ c d, c ≠ d → ∀ i j, Commute (B c i) (R d j)

namespace Joint
variable {L : Op F X} {R : Fin m → Fin t → Op F X} {B : Fin m → Fin s → Op F X}

theorem adjust (h : Joint L R B) (A : Axes F m s t) : Joint L (absorb R A) B where
  lr c _i := Commute.sum_right _ _ _ fun j _ => (h.lr c j).smul_right _
  lb := h.lb
  rr c d ne _i _j := Commute.sum_left _ _ _ fun p _ => (Commute.sum_right _ _ _ fun q _ =>
    (h.rr c d ne p q).smul_right _).smul_left _
  bb := h.bb
  br c d ne i _j := Commute.sum_right _ _ _ fun q _ => (h.br c d ne i q).smul_right _

variable {Y : Fin m → Fin s → Op F X}

theorem shuffle (h : Joint L Y B) (c d : Fin m) (ne : c ≠ d) :
    Commute (model L Y B c) (model L Y B d) := by
  have u (c) : Commute L (∑ i, Y c i * B c i) :=
    Commute.sum_right _ _ _ fun i _ => (h.lr c i).mul_right (h.lb c i)
  exact ((Commute.refl L).mul_right (u d)).mul_left ((u c).symm.mul_right
    (Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
      ((h.rr c d ne i j).mul_right (h.br d c ne.symm j i).symm).mul_left
        ((h.br c d ne i j).mul_right (h.bb c d ne i j))))

theorem eval (h : Joint L Y B) (x : X) :
    chain (model L Y B) x = lift Y (applyEach (L^m) _ (read B x)) := by
  have p : chain (fun _ : Fin m => L) = L^m := by simp [chain,List.ofFn_const]
  unfold model
  rw [gather _ _ (fun i j _ => (Commute.sum_right _ _ L
    (fun k _ => (h.lr i k).mul_right (h.lb i k))).symm),p,distribute,Module.End.mul_apply,
    LinearMap.sum_apply,map_sum,lift_at]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gather (fun c => Y c (i c)) (fun c => B c (i c))
    (fun c d ne => h.br c d ne _ _),Module.End.mul_apply,
    commute_apply ((pass L _ (fun c => h.lr c (i c))).pow_left _)]
  rfl

/-- It suffices for all but the last output direction to return to
the spare-invariant subspace. -/
theorem ordered (h : Joint L Y B) (K : Submodule F X) (e : Equiv.Perm (Fin m))
    (f : Fin m → Op F X)
    (each : ∀ c, ∀ x ∈ K, f c x = model L Y B c x)
    (inside : ∀ i : Fin m, i.val ≠ 0 → ∀ x ∈ K, model L Y B (e i) x ∈ K)
    (x : X) (hx : x ∈ K) :
    chain (f ∘ e) x = lift Y (applyEach (L^m) _ (read B x)) := by
  rw [← h.eval,← reorder e _ h.shuffle]
  cases m with
  | zero => simp [chain]
  | succ m =>
    rw [start,start (model L Y B ∘ e),Module.End.mul_apply,Module.End.mul_apply]
    obtain ⟨r,j⟩ := same K (fun c : Fin m => f (e c.succ)) (fun c => model L Y B (e c.succ))
      (fun c => each _) (fun c => inside _ (by simp)) x hx
    exact (congrArg (f (e 0)) r).trans (each _ _ j)

end Joint

/-- One physical arrangement of the columns, including its last
direction. The implementation on the full label is retained. -/
structure Route (m s k w : ℕ) where
  part : Fin s → Fin k
  slot : Fin s → Fin w
  faithful : ∀ i j, part i = part j → slot i = slot j → i = j
  order : Equiv.Perm (Fin m)
  moved : Fin m → Prop
  last : ∀ i, moved (order i) → i.val = 0

def Route.move (part : Fin s → Fin k) (slot : Fin s → Fin w)
    (faithful : ∀ i j, part i = part j → slot i = slot j → i = j)
    (d : Fin m) : Route m s k w where
  part := part
  slot := slot
  faithful := faithful
  order := Equiv.swap (⟨0,Nat.zero_lt_of_lt d.isLt⟩ : Fin m) d
  moved c := c = d
  last i h := by
    let z : Fin m := ⟨0,Nat.zero_lt_of_lt d.isLt⟩
    have e : Equiv.swap z d i = Equiv.swap z d z := h.trans (Equiv.swap_apply_left _ _).symm
    exact congrArg Fin.val ((Equiv.swap z d).injective e)

structure Data (b : Spare F X w) (m s : ℕ) where
  N : Fin m → Op F X
  Q : Fin m → Fin s → Op F X
  np : ∀ c i, Commute (N c) (b.P i)
  closed : ∀ c i, ∀ x ∈ b.K, N c (Q c i x) ∈ b.K

namespace Data

variable {b : Spare F X w} (d : Data b m s)

def B (c : Fin m) (i : Fin s) := d.N c * d.Q c i

def action (a : Route m s k w) (Y : Fin m → Fin s → Op F X) (c : Fin m) :=
  if a.moved c then b.L * (d.N c * ∑ i, Y c i * d.Q c i)
  else step (d.N c) b.N b.P b.Q (d.Q c) (Y c) a.part a.slot

def run (a : Route m s k w) (R : Fin m → Fin t → Op F X)
    (A : Axes F m s t) : Op F X := chain (d.action a (absorb R A) ∘ a.order)

structure Ready (a : Route m s k w) (R : Fin m → Fin t → Op F X) : Prop where
  compat : Joint b.L R d.B
  regular : ∀ c, ¬ a.moved c → ∀ i, Commute b.N (R c i)
  keep : ∀ c, ¬ a.moved c → ∀ i, ∀ x ∈ b.K, R c i x ∈ b.K
  displaced : ∀ c, a.moved c → ∀ i, Commute (d.N c) (R c i)

/-- The full extension implements (8.4) on the invariant input.
The same formula covers arbitrary separable contractions and movement. -/
theorem sweep (a : Route m s k w) (R : Fin m → Fin t → Op F X) (h : d.Ready a R)
    (A : Axes F m s t) (x : X) (hx : x ∈ b.K) :
    d.run a R A x = lift R (applyEach (b.L^m) _ (tensor X A (read d.B x))) := by
  rw [natural,← change]
  let Y := absorb R A
  have g := h.compat.adjust A
  apply g.ordered b.K a.order _ _ _ x hx
  · intro c z hz
    unfold action
    split
    · next hc =>
      exact LinearMap.congr_fun (b.last (d.N c) (d.Q c) (Y c) (fun i => Commute.sum_right _ _ _ fun j _ =>
        (h.displaced c hc j).smul_right (A c j i))) z
    · next hc =>
      exact b.stream (d.N c) (d.Q c) (Y c) a.part a.slot a.faithful (d.np c)
        (fun i => Commute.sum_right _ _ _ fun j _ => (h.regular c hc j).smul_right (A c j i))
        (g.lr c) z (fun i => d.closed c i z hz)
  · intro i ne z hz
    have hc : ¬ a.moved (a.order i) := fun e => ne (a.last i e)
    simp only [model,Module.End.mul_apply,LinearMap.sum_apply,absorb,LinearMap.smul_apply]
    exact b.cl _ (b.K.sum_mem fun j _ => b.K.sum_mem fun l _ =>
      b.K.smul_mem _ (h.keep _ hc l _ (d.closed _ j z hz)))

end Data

/-- Pairing data on one invariant space of the ambient direct sum.
No projection or invertibility of a norm or base multiplier is required. -/
structure Pairing (Z : Submodule F X) (P B : Fin m → Fin s → Op F X) where
  lam : Fin m → Op F X
  commute : ∀ c d, c ≠ d → ∀ i j, Commute (P c i) (B d j)
  stay : ∀ c, ∀ x ∈ Z, lam c x ∈ Z
  diagonal : ∀ c i j, ∀ x ∈ Z, B c i (P c j x) = if i = j then lam c x else 0

namespace Pairing
variable {Z : Submodule F X} {P B : Fin m → Fin s → Op F X} (p : Pairing Z P B)

include p in
theorem entry (i j : Grid m s) (x : X) (hx : x ∈ Z) :
    chain (fun c => B c (i c)) (chain (fun c => P c (j c)) x) =
      if i = j then chain p.lam x else 0 := by
  let a (c : Fin m) : F := if i c = j c then 1 else 0
  have e := (same Z (fun c => B c (i c) * P c (j c)) (fun c => a c • p.lam c)
    (by intro c y hy; simp [p.diagonal c _ _ y hy,a]; split <;> simp)
    (fun c y hy => Z.smul_mem _ (p.stay c y hy)) x hx).1
  rw [gather _ _ (fun c d ne => p.commute c d ne _ _),Module.End.mul_apply,scaled,LinearMap.smul_apply] at e
  simpa only [a,Finset.prod_ite_zero,Finset.mem_univ,forall_const,← funext_iff,
    Finset.prod_const_one,ite_smul,one_smul,zero_smul] using e

theorem pair (y : Grid m s → X) (hy : ∀ i, y i ∈ Z) :
    read B (lift P y) = applyEach (chain p.lam) _ y := by
  funext i
  change chain (fun c => B c (i c)) (lift P y) = chain p.lam (y i)
  rw [lift_at,map_sum]
  simp_rw [fun j => p.entry i j _ (hy j)]
  simp

end Pairing

/-- Profile and invariant subspaces in the same ambient graded module.
The source inclusion is only the one for individual products of sections. -/
structure Diagram {b : Spare F X w} (d : Data b m s) (P : Fin m → Fin s → Op F X) where
  Z : Submodule F X
  p : Pairing Z P d.B
  Raw : Submodule F X
  initial : Raw ≤ b.K
  V₀ : Submodule F X
  V : Submodule F X
  W : Submodule F X
  normed : V₀ ≤ Z
  prepare : ∀ i : Grid m s, ∀ x ∈ V₀, chain (fun c => P c (i c)) x ∈ Raw
  image : ∀ x ∈ Raw, ∀ i, read d.B x i ∈ V
  base : ∀ x ∈ V₀, chain p.lam x ∈ V
  lifted : ∀ x ∈ V, (b.L^m) x ∈ Z
  final : ∀ x ∈ V, chain p.lam ((b.L^m) x) ∈ W

namespace Diagram

variable {b : Spare F X w} {d : Data b m s} {P : Fin m → Fin s → Op F X}
  (D : Diagram d P) {u : ℕ}

def v : D.Raw →ₗ[F] Grid m s → D.V :=
  LinearMap.pi fun i =>
    (((LinearMap.proj i).comp (read d.B)).domRestrict D.Raw).codRestrict D.V
      (fun x => D.image _ x.property i)

def letter : D.V →ₗ[F] D.W :=
  ((chain D.p.lam * b.L^m).domRestrict D.V).codRestrict D.W (fun x => D.final _ x.property)

def seed : D.V₀ →ₗ[F] D.V :=
  ((chain D.p.lam).domRestrict D.V₀).codRestrict D.V (fun x => D.base _ x.property)

abbrev Plan (u : ℕ) := Separation D.v.range D.letter u

/-- All complete directions from the initial norm survive shortening. -/
theorem delta (p : D.Plan u) (x : D.V₀) : D.letter (D.seed x) ∈ p.letters := by
  refine ⟨D.seed x,p.complete _ ?_,rfl⟩
  intro r
  let y (i : Grid m s) := r i • x.val
  have mem (i) : y i ∈ D.V₀ := D.V₀.smul_mem _ x.property
  have raw : lift P y ∈ D.Raw := by
    rw [lift_at]
    exact D.Raw.sum_mem fun i _ => D.prepare _ _ (mem i)
  refine ⟨⟨_,raw⟩,funext fun i => Subtype.ext ?_⟩
  change read d.B (lift P y) i = r i • (chain D.p.lam x.val)
  rw [D.p.pair y (fun i => D.normed (mem i))]
  exact map_smul (chain D.p.lam) _ _

def weighted (I : Type) : (I → D.V) →ₗ[F] I → X :=
  applyEach ((b.L^m).comp D.V.subtype) I

/-- Use the original P lists with the section of the first projection.
They need not be truncated or chosen again on the intermediate grid. -/
def strong (p : D.Plan u) : (Grid m p.t → D.V) →ₗ[F] X :=
  (lift P).comp ((D.weighted _).comp (tensor D.V p.back))

theorem tested (p : D.Plan u) (z : Grid m p.t → D.V) (hz : D.strong p z = 0) :
    applyEach D.letter _ z = 0 := by
  let y := tensor D.V p.back z
  let j := D.W.subtype.comp D.letter
  have e : applyEach j _ y = 0 := by
    have k := D.p.pair (D.weighted _ y) (fun i => D.lifted _ (y i).property)
    change read d.B (D.strong p z) = applyEach j _ y at k
    rw [hz,map_zero] at k
    exact k.symm
  have f := congrArg (tensor X p.A) e
  dsimp only [y] at f
  rw [map_zero,natural,compose,p.first,identity] at f
  exact funext fun i => Subtype.ext (congrFun f i)

/-- Equality of subspaces and the explicit lift used for the converse. -/
theorem independent (p : D.Plan u) (z : Grid m u → D.W) :
    z ∈ (p.publicMap.domRestrict (p.equation (D.strong p)).ker).range ↔
      ∀ i, z i ∈ p.letters :=
  p.exact_image (D.strong p) (D.tested p) z

theorem computes (a : Route m s k w) (R : Fin m → Fin t → Op F X) (h : d.Ready a R)
    (A : Axes F m s t) (x : D.Raw) :
    d.run a R A x.val = lift R (D.weighted _ (tensor D.V A (D.v x))) := by
  rw [d.sweep a R h A _ (D.initial x.property)]
  change lift R (applyEach (b.L^m) _ (tensor X A (applyEach D.V.subtype _ (D.v x)))) = _
  rw [← natural]
  rfl

def checkMap (p : D.Plan u) (a : Route m s k w) : Op F X :=
  d.run a P (times p.back p.A) -
    d.run a P (times p.back (times p.sectionMap (times p.short p.A)))

theorem check_eq (p : D.Plan u) (a : Route m s k w) (h : d.Ready a P) (x : D.Raw) :
    D.checkMap p a x.val = p.equation (D.strong p) x := by
  unfold checkMap
  rw [LinearMap.sub_apply,D.computes _ _ h,D.computes _ _ h]
  simp only [← compose]
  rfl

/-- The access map and the equation are full linear extensions, even
though their specified values refer to subspaces. -/
def access (p : D.Plan u) (a : Route m s k w) (R : Fin m → Fin u → Op F X) : Op F X :=
  chain D.p.lam * d.run a R (times p.short p.A)

theorem value (p : D.Plan u) (a : Route m s k w) (R : Fin m → Fin u → Op F X)
    (h : d.Ready a R) (central : ∀ c i, Commute (chain D.p.lam) (R c i)) (x : D.Raw) :
    D.access p a R x.val = lift R (applyEach D.W.subtype _ (p.publicMap x)) := by
  rw [access,Module.End.mul_apply,D.computes _ _ h,← compose,lift_at,lift_at,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [commute_apply (pass _ _ (fun c => central c (i c)))]
  rfl

/-- The single imposed equation is on actual raw inputs. Its two
sweeps, the public array, and all the output maps use the same plan. -/
theorem solve (p : D.Plan u) (a : Route m s k w) (h : d.Ready a P) (z : Grid m u → D.W) :
    (∃ x : D.Raw, D.checkMap p a x.val = 0 ∧ p.publicMap x = z) ↔
      ∀ i, z i ∈ p.letters := by
  simp_rw [D.check_eq p a h]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact p.supported _ (D.tested p) _ hx
  · exact p.realize _ _

theorem plan [Fintype F] [FiniteDimensional F X] {h : ℕ}
    (hv : finrank F D.V ≤ h) (hw : finrank F D.W ≤ h) (hu : 1 ≤ u)
    (size : loss m h (Fintype.card F)*u ≤ s) :
    Nonempty (D.Plan u) :=
  separate D.v.range D.letter hv hw hu size

end Diagram

/-! ## Execution and space of the full extensions

A composition uses one temporary label. In characteristic two the
commutator of the two additions restores even an unknown temporary
value. No independent family of equation witnesses is introduced.
-/

inductive Cost (P : Set (Op F X)) : Op F X → ℕ → ℕ → Prop
  | plain {A} (h : A ∈ P) : Cost P A 1 0
  | skip : Cost P 0 0 0
  | plus {A B r s t} : Cost P A r t → Cost P B s t → Cost P (A+B) (r+s) t
  | mul {A B r s t} : Cost P A r t → Cost P B s t → Cost P (A*B) (2*(r+s)) (t+1)
  | relax {A r s t u} : Cost P A r t → r ≤ s → t ≤ u → Cost P A s u

namespace Cost

variable {I : Type} {P : Set (Op F X)} {A B : Op F X} {r u : ℕ}

structure Call (P : Set (Op F X)) (I : Type) where
  source : I
  target : I
  ne : source ≠ target
  op : Op F X
  valid : op ∈ P

def add (i j : I) (A : Op F X) (x : I → X) := x + Pi.single j (A (x i))

def run (p : List (Call P I)) (x : I → X) :=
  p.foldl (fun y g => add g.source g.target g.op y) x

theorem restored [CharP F 2] (A B : Op F X) (i j k : I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (x : I → X) :
    add k j A (add i k B (add k j A (add i k B x))) = add i j (A*B) x := by
  have twice (y : X) : y+y = 0 := by
    rw [← one_smul F y,← add_smul,CharTwo.add_self_eq_zero,zero_smul]
  funext l
  by_cases h : l = k
  · subst l
    simp [add,Pi.single_eq_of_ne,ij,ik,jk.symm,add_assoc,twice]
  by_cases g : l = j
  · subst l
    simp [add,Pi.single_eq_of_ne,ij,ik,jk.symm,jk,add_assoc,twice]
    rw [add_left_comm (A (x k)),twice,add_zero]
  simp [add,Pi.single_eq_of_ne,g,h]

theorem compile [CharP F 2] (p : Cost P A r t) (i j : I) (ij : i ≠ j)
    (pool : Finset I) (hi : i ∉ pool) (hj : j ∉ pool) (room : t ≤ pool.card) :
    ∃ l : List (Call P I), l.length ≤ r ∧ ∀ x, run l x = add i j A x := by
  induction p generalizing pool i j with
  | @plain A h => exact ⟨[⟨i,j,ij,A,h⟩],le_rfl,fun _ => rfl⟩
  | skip => exact ⟨[],le_rfl,fun x => by simp [run,add]⟩
  | @plus A B r s t _ _ a b =>
    obtain ⟨l,hl,el⟩ := a i j ij pool hi hj room
    obtain ⟨n,hn,en⟩ := b i j ij pool hi hj room
    refine ⟨l++n,by simpa using Nat.add_le_add hl hn,fun x => ?_⟩
    rw [show run (l++n) x = run n (run l x) by simp [run],el,en]
    funext z
    by_cases h : z = j
    · subst z; simp [add,Pi.single_eq_of_ne,ij,add_assoc]
    simp [add,Pi.single_eq_of_ne,h]
  | @mul A B r s t _ _ a b =>
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (by omega : 0 < pool.card)
    have ik : i ≠ k := fun e => hi (e ▸ hk)
    have jk : j ≠ k := fun e => hj (e ▸ hk)
    have small : t ≤ (pool.erase k).card := by rw [Finset.card_erase_of_mem hk]; omega
    obtain ⟨l,hl,el⟩ := b i k ik (pool.erase k) (by simp [hi]) (by simp) small
    obtain ⟨n,hn,en⟩ := a k j jk.symm (pool.erase k) (by simp) (by simp [hj]) small
    refine ⟨l++n++l++n,by simp only [List.length_append]; omega,fun x => ?_⟩
    have split (a b : List (Call P I)) (y) : run (a++b) y = run b (run a y) := by simp [run]
    rw [split,split,split,el,en,el,en,restored _ _ _ _ _ ij ik jk]
  | relax _ h e a =>
    obtain ⟨l,hl,el⟩ := a i j ij pool hi hj (e.trans room)
    exact ⟨l,hl.trans h,el⟩

theorem sum (f : I → Op F X) (S : Finset I) (h : ∀ i ∈ S, Cost P (f i) r t) :
    Cost P (∑ i ∈ S, f i) (S.card * r) t := by
  induction S using Finset.induction_on with
  | empty => simpa using (Cost.skip (P:=P)).relax le_rfl (Nat.zero_le t)
  | @insert i S ne ih =>
    rw [Finset.sum_insert ne,Finset.card_insert_of_notMem ne,add_mul,one_mul,add_comm (S.card*r)]
    exact (h i (by simp)).plus (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem substitute {Q : Set (Op F X)} (p : Cost P A r t)
    (b : ∀ u ∈ P, Cost Q u s k) : Cost Q A (r*s) (t+k) := by
  induction p with
  | plain h => simpa using b _ h
  | skip => simpa using (Cost.skip (P:=Q)).relax le_rfl (Nat.zero_le k)
  | plus _ _ a d => rw [add_mul]; exact a.plus d
  | mul _ _ a d => rw [mul_assoc,add_mul,add_right_comm _ 1]; exact a.mul d
  | relax _ h e a => exact a.relax (Nat.mul_le_mul_right _ h) (Nat.add_le_add_right e _)

end Cost

/-- A bounded number of sequential directions. The extra scalar
factor per direction pays for restoring intermediate labels. -/
theorem chain_cost {P : Set (Op F X)} (id : 1 ∈ P) {r : ℕ} (hr : 1 ≤ r)
    (f : Fin m → Op F X) (h : ∀ c, Cost P (f c) r 2) :
    Cost P (chain f) (4^m*r) (m+2) := by
  induction m with
  | zero => simpa [chain] using (Cost.plain id).relax hr (by decide : 0 ≤ 2)
  | succ m ih =>
    rw [start,pow_succ,mul_comm (4^m),mul_assoc 4]
    have le := Nat.le_mul_of_pos_left r (by positivity : 0 < 4^m)
    exact (((h 0).relax le (by omega : 2 ≤ m+2)).mul
      (ih (fun c => f c.succ) fun _ => h _)).relax (by omega) (by omega)

structure Library {b : Spare F X w} (d : Data b m s) (G : Set (Op F X)) where
  S : Subalgebra F (Op F X)
  sectionOp : ∀ A ∈ S, A ∈ G
  dataNorm : ∀ c, d.N c ∈ G
  spareNorm : b.N ∈ G
  spareP : ∀ i, b.P i ∈ S
  spareQ : ∀ i, b.Q i ∈ S
  dataQ : ∀ c i, d.Q c i ∈ S
  multiplier : b.L ∈ S

namespace Library

variable {b : Spare F X w} {d : Data b m s} {G : Set (Op F X)} (g : Library d G)

theorem single (a : Route m s k w) (Y : Fin m → Fin s → Op F X)
    (hy : ∀ c i, Y c i ∈ g.S) (c : Fin m) :
    Cost G (d.action a Y c) (16*(k+1)) 2 := by
  unfold Data.action
  split
  · have j := Cost.plain (g.sectionOp _ (g.S.sum_mem fun i (_ : i ∈ Finset.univ) =>
      g.S.mul_mem (hy c i) (g.dataQ c i)))
    have e := (Cost.plain (g.dataNorm c)).mul j
    exact (((Cost.plain (g.sectionOp _ g.multiplier)).relax le_rfl (Nat.zero_le 1)).mul e).relax
      (by omega) le_rfl
  · have summand (J : Finset (Fin s)) :
        Cost G (piece (d.N c) b.N b.P b.Q (d.Q c) (Y c) a.slot J) 16 2 := by
      have i := Cost.plain (g.sectionOp _ (g.S.sum_mem fun i (_ : i ∈ J) =>
        g.S.mul_mem (g.spareP (a.slot i)) (g.dataQ c i)))
      have j := Cost.plain (g.sectionOp _ (g.S.sum_mem fun j (_ : j ∈ J) =>
        g.S.mul_mem (hy c j) (g.spareQ (a.slot j))))
      exact ((Cost.plain g.spareNorm).mul j).mul ((Cost.plain (g.dataNorm c)).mul i)
    unfold step
    exact (Cost.sum _ _ (fun _ _ => summand _)).relax (by simp; omega) le_rfl

def time (m k : ℕ) := 4^m * (16*(k+1))

theorem sweep (a : Route m s k w) (R : Fin m → Fin t → Op F X)
    (h : ∀ c i, R c i ∈ g.S) (A : Axes F m s t) :
    Cost G (d.run a R A) (time m k) (m+2) := by
  refine chain_cost (g.sectionOp _ g.S.one_mem) (by omega : 1 ≤ 16*(k+1)) _ (fun i => ?_)
  exact g.single a (absorb R A) (fun c i => g.S.sum_mem fun j _ =>
    g.S.toSubmodule.smul_mem _ (h c j)) _

variable {P : Fin m → Fin s → Op F X} (D : Diagram d P) {u : ℕ}

theorem equation [CharP F 2] (a : Route m s k w) (p : D.Plan u) (h : ∀ c i, P c i ∈ g.S) :
    Cost G (D.checkMap p a) (2*time m k) (m+2) := by
  have neg (A : Op F X) : -A = A := by
    rw [← neg_one_smul F A, CharTwo.neg_eq,one_smul]
  rw [Diagram.checkMap,sub_eq_add_neg,neg,two_mul]
  exact (g.sweep a P h _).plus (g.sweep a P h _)

theorem available (a : Route m s k w) (p : D.Plan u) (R : Fin m → Fin u → Op F X)
    (h : ∀ c i, R c i ∈ g.S) (central : chain D.p.lam ∈ g.S) :
    Cost G (D.access p a R) (4*time m k) (m+3) := by
  have ht : 1 ≤ time m k := by unfold time; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact (((Cost.plain (g.sectionOp _ central)).relax ht (Nat.zero_le (m+2))).mul
    (g.sweep a R h _)).relax (by omega) le_rfl

end Library

end Sweep

/-! ## The norm as a bounded linear description

Use the same projective frames as the finite cover. Left multiplication
by the interchange gives the small cell and all upper-unipotent
translates of the other cell. The torus is odd, even though the
entire deck group has even order.
-/

namespace Norm

open Sweep
open scoped Classical

abbrev SL (K : Type) [Field K] := Matrix.SpecialLinearGroup (Fin 2) K

variable {K F X : Type} [Field K] [Field F] [AddCommGroup X] [Module F X]

def diag : Kˣ →* SL K where
  toFun u := Frame.upper u 0
  map_one' := by
    apply Subtype.ext
    change !![(↑(1 : Kˣ) : K),0;0,↑(1 : Kˣ)⁻¹] = (1 : Two K)
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    apply Subtype.ext
    change !![(↑(u*v) : K),0;0,↑(u*v)⁻¹] =
      !![(u:K),0;0,↑u⁻¹] * !![(v:K),0;0,↑v⁻¹]
    simp [mul_comm]

def up (x : K) := Frame.upper 1 x

theorem up_zero : up (0 : K) = 1 := diag.map_one

theorem up_diag (x : K) (u : Kˣ) :
    up x * diag u = Frame.upper u (x * (↑u⁻¹ : K)) := by
  apply Subtype.ext
  change !![(↑(1 : Kˣ) : K),x;0,↑(1 : Kˣ)⁻¹] * !![(u:K),0;0,↑u⁻¹] =
    !![(u:K),x*↑u⁻¹;0,↑u⁻¹]
  simp

theorem conjugate (u : Kˣ) : diag u * up 1 = up ((u:K)^2) * diag u := by
  rw [up_diag]
  apply Subtype.ext
  change !![(u:K),0;0,↑u⁻¹] * !![(↑(1 : Kˣ) : K),1;0,↑(1 : Kˣ)⁻¹] =
    !![(u:K),(u:K)^2*↑u⁻¹;0,↑u⁻¹]
  simp [sq]

variable [CharP K 2]

def flip (K : Type) [Field K] : SL K := Frame.basis none

omit [CharP K 2] in
theorem interchange (u : Kˣ) : flip K * diag u = diag u⁻¹ * flip K := by
  apply Subtype.ext
  change !![(0:K),-1;1,0] * !![(u:K),0;0,↑u⁻¹] =
    !![(↑u⁻¹:K),0;0,↑(u⁻¹)⁻¹] * !![(0:K),-1;1,0]
  simp

theorem cell (x : K) : flip K * Frame.basis (some x) = up x * flip K := by
  apply Subtype.ext
  change !![(0:K),-1;1,0] * !![(1:K),0;x,1] =
    !![(↑(1 : Kˣ) : K),x;0,↑(1 : Kˣ)⁻¹] * !![(0:K),-1;1,0]
  simp [CharTwo.neg_eq]

theorem flip_sq : flip K * Frame.basis none = (1 : SL K) := by
  apply Subtype.ext
  change !![(0:K),-1;1,0] * !![(0:K),-1;1,0] = (1 : Two K)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,CharTwo.neg_eq]

variable [Fintype K] [DecidableEq K] [CharP F 2] (ρ : SL K →* Op F X)

def P := ∑ u, ρ (diag u)
def S := P ρ + P ρ * ρ (up 1) * P ρ
def N := ∑ g, ρ g

omit [CharP K 2] [CharP F 2] in
theorem left (u : Kˣ) : ρ (diag u) * P ρ = P ρ := by
  simp only [P,Finset.mul_sum,← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft u) (fun v => ρ (diag v))

omit [CharP K 2] [CharP F 2] in
theorem right (u : Kˣ) : P ρ * ρ (diag u) = P ρ := by
  simp only [P,Finset.sum_mul,← map_mul]
  exact Equiv.sum_comp (Equiv.mulRight u) (fun v => ρ (diag v))

theorem odd {F : Type} [Field F] [CharP F 2] [Module F X] (x : X) : (Fintype.card Kˣ) • x = x := by
  have j : (Fintype.card Kˣ : F) = 1 := by
    obtain ⟨n,_,q⟩ := FiniteField.card K 2
    rw [Fintype.card_units,Nat.cast_sub (Fintype.card_pos),q,Nat.cast_pow,Nat.cast_ofNat,
      CharTwo.two_eq_zero,zero_pow n.ne_zero,Nat.cast_one,zero_sub,CharTwo.neg_eq]
  rw [← Nat.cast_smul_eq_nsmul F, j,one_smul]

theorem fixes (x : X) (h : ∀ u, ρ (diag u) x = x) : P ρ x = x := by
  simp only [P,LinearMap.sum_apply,h,Finset.sum_const,Finset.card_univ]
  exact odd (F:=F) (K:=K) x

theorem proj : P ρ * P ρ = P ρ := by
  apply LinearMap.ext
  intro x
  exact fixes ρ _ fun u => LinearMap.congr_fun (left ρ u) x

theorem torus (a : Kˣ) (gen : ∀ t, t ∈ Submonoid.powers a) (x y : X) :
    P ρ x = y ↔ ρ (diag a) y = y ∧ ∃ z, x - y = z - ρ (diag a) z := by
  let D := ρ.comp diag
  let U := (1 - D a : Op F X).range
  have into (n : ℕ) : x - D (a^n) x ∈ U := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step : D (a^n) x - D a (D (a^n) x) ∈ U := ⟨_,rfl⟩
      rw [pow_succ',map_mul,Module.End.mul_apply,← sub_add_sub_cancel x (D (a^n) x)]
      exact U.add_mem ih step
  constructor
  · rintro rfl
    refine ⟨LinearMap.congr_fun (left ρ a) x,?_⟩
    have h : (∑ t : Kˣ, (x - D t x)) ∈ U := by
      apply U.sum_mem
      intro t _
      obtain ⟨n,rfl⟩ := gen t
      exact into n
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,odd (F:=F) (K:=K)] at h
    unfold P
    rw [LinearMap.sum_apply]
    obtain ⟨z,hz⟩ := h
    exact ⟨z,hz.symm⟩
  · rintro ⟨hy,z,e⟩
    have all (u : Kˣ) : D u y = y := by
      obtain ⟨n,rfl⟩ := gen u
      change D (a^n) y = y
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ',map_mul,Module.End.mul_apply,ih]; exact hy
    have j := congrArg (P ρ) e
    rw [map_sub,map_sub,fixes ρ y all,← Module.End.mul_apply,right,sub_self] at j
    exact sub_eq_zero.mp j


theorem split_sum (f : K → X) : ∑ x, f x = f 0 + ∑ u : Kˣ, f ((u:K)^2) := by
  let e : Kˣ ≃ Kˣ := Equiv.ofBijective (fun u => u^2)
    (Finite.injective_iff_bijective.mp fun i j h => Units.ext (CharTwo.sq_injective
      (by simpa using congrArg (fun u : Kˣ => (u:K)) h)))
  let j : Kˣ ≃ {x : K // x ≠ 0} := e.trans unitsEquivNeZero
  rw [← Equiv.sum_comp (Equiv.optionSubtypeNe (0:K)) f,Fintype.sum_option]
  have hs (u : Kˣ) : Equiv.optionSubtypeNe 0 (some (j u)) = (u:K)^2 := by
    change (↑(u^2) : K) = _
    simp
  rw [← Equiv.sum_comp j (fun u => f (Equiv.optionSubtypeNe 0 (some u)))]
  simp only [hs]
  rfl


omit [CharP F 2] in
theorem unipotent : (∑ x : K, ρ (up x)) * P ρ = S ρ := by
  rw [Finset.sum_mul,split_sum (fun x => ρ (up x) * P ρ),up_zero,map_one,one_mul,S]
  apply congrArg (P ρ + ·)
  conv_rhs => lhs; lhs; unfold P
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← map_mul ρ,conjugate,map_mul ρ,mul_assoc,left ρ u]

omit [CharP F 2] in
theorem triangular : (∑ u, ∑ x, ρ (Frame.upper u x)) = S ρ := by
  rw [← unipotent]
  conv_rhs => rhs; unfold P
  rw [Finset.mul_sum]
  simp only [Finset.sum_mul,← map_mul ρ,up_diag]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (Equiv.sum_comp (Equiv.mulRight₀ (↑u⁻¹:K) (Units.ne_zero _))
    (fun x => ρ (Frame.upper u x))).symm

omit [CharP K 2] [CharP F 2] in
theorem twist : ρ (flip K) * P ρ = P ρ * ρ (flip K) := by
  simp only [P,Finset.mul_sum,Finset.sum_mul,← map_mul ρ,interchange]
  exact Equiv.sum_comp (Equiv.inv Kˣ) (fun u => ρ (diag u * flip K))

theorem cells : N ρ = S ρ + S ρ * ρ (flip K) * S ρ := by
  have main (c) : (∑ y : Kˣ × K, ρ (flip K * Frame.split (c,y))) =
       ρ (flip K * Frame.basis c) * S ρ := by
    rw [← triangular,Fintype.sum_prod_type]
    simp only [Finset.mul_sum,← map_mul ρ,mul_assoc]
    rfl
  have j : P ρ * S ρ = S ρ := by
    rw [S,mul_add,proj,← mul_assoc,← mul_assoc,proj]
  have k : P ρ * (ρ (flip K) * S ρ) = ρ (flip K) * S ρ := by
    rw [← mul_assoc,← twist,mul_assoc,j]
  have q : N ρ = ∑ x, ρ (flip K * Frame.split x) :=
    (Equiv.sum_comp (Frame.split.trans (Equiv.mulLeft (flip K))) ρ).symm
  rw [q,Fintype.sum_prod_type,Fintype.sum_option,main,flip_sq,map_one,one_mul]
  simp_rw [main,cell,map_mul ρ,mul_assoc]
  rw [← Finset.sum_mul]
  have w := congrArg (fun z : Op F X => z * (ρ (flip K) * S ρ)) (unipotent ρ)
  rw [mul_assoc,k] at w
  rw [w]

/-- Three fixed deck operations suffice. The only implicit operation
in the expression on the right has an explicit two-equation graph. -/
theorem matchings :
    ∃ a : Kˣ,
      (∀ x y, P ρ x = y ↔ ρ (diag a) y = y ∧ ∃ z, x - y = z - ρ (diag a) z) ∧
      let U := P ρ + P ρ * ρ (up 1) * P ρ
      N ρ = U + U * ρ (flip K) * U := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_monoid_generator (α:=Kˣ)
  exact ⟨a,torus ρ a ha,cells ρ⟩

/-- Cost after solving the torus graph, before substitution of the
individual implementations. There is no dependence on the group size. -/
theorem bounded {G : Set (Op F X)} (p : P ρ ∈ G)
    (u : ρ (up 1) ∈ G) (v : ρ (flip K) ∈ G) : Cost G (N ρ) 81 4 := by
  have b : Cost G (S ρ) 11 2 :=
    ((Cost.plain p).relax le_rfl (by decide : 0 ≤ 2)).plus
      (((Cost.plain p).mul (Cost.plain u)).mul ((Cost.plain p).relax le_rfl (by decide : 0 ≤ 1)))
  rw [cells]
  exact (b.relax le_rfl (by decide : 2 ≤ 4)).plus
    ((b.mul ((Cost.plain v).relax le_rfl (by decide : 0 ≤ 2))).mul
      (b.relax le_rfl (by decide : 2 ≤ 3)))

end Norm

namespace Deck

open Sweep
open scoped Classical

variable {G F X R : Type} [Group G] [Fintype G]
  [Field F] [AddCommGroup X] [Module F X] [CommRing R]

/-- Additive section maps on the whole graded module. The ring map
need not be F-linear, allowing the Frobenius power in a multiplier. -/
structure Place (G F X R : Type) [Group G] [Field F] [AddCommGroup X] [Module F X]
    [CommRing R] (M : R →+* Op F X) where
  action : G →* Op F X
  onSection : G → R → R
  covariance : ∀ g s, action g * M s = M (onSection g s) * action g

namespace Place

variable {M : R →+* Op F X} (o : Place G F X R M)

def norm : Op F X := ∑ g, o.action g

def trace (s : R) := ∑ g, o.onSection g s

def fixed : Submodule F X where
  carrier := {x | ∀ g, o.action g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun {_ _} hx hy g => by rw [map_add,hx g,hy g]
  smul_mem' := fun c _ hx g => by rw [map_smul,hx g]

theorem invariant (x : X) : o.norm x ∈ o.fixed := by
  intro g
  simp only [norm,LinearMap.sum_apply,map_sum,← Module.End.mul_apply,← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => o.action h x)

theorem push (s : R) (x : X) (hx : x ∈ o.fixed) :
    o.norm (M s x) = M (o.trace s) x := by
  simp only [norm,trace,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Module.End.mul_apply,o.covariance,Module.End.mul_apply,hx g]

def base (s : R) := ∀ g, o.onSection g s = s

omit [Fintype G] in
theorem stays {s : R} (hs : o.base s) (x : X) (hx : x ∈ o.fixed) : M s x ∈ o.fixed := by
  intro g
  rw [← Module.End.mul_apply,o.covariance,hs g,Module.End.mul_apply,hx g]

theorem commute {s : R} (hs : o.base s) : Commute o.norm (M s) :=
  Commute.sum_left _ _ _ fun g _ => by
    show o.action g * M s = M s * o.action g
    rw [o.covariance,hs g]

variable {m s : ℕ}

def spare (P Q : Fin s → R) (L : R) (h : o.base L)
    (dual : ∀ i j, o.trace (Q j * P i) = if i = j then L else 0) :
    Spare F X s where
  K := o.fixed
  N := o.norm
  P := M ∘ P
  Q := M ∘ Q
  L := M L
  diag i j x hx := by
    simp only [Function.comp_apply,← Module.End.mul_apply,← map_mul,o.push _ x hx,dual]
    split <;> simp
  cl := o.stays h

end Place

variable {m s t w k : ℕ} {C : Option (Fin m) → Type}
  [∀ i, Group (C i)] [∀ i, Fintype (C i)] {M : R →+* Op F X}

/-- Actions and grading of the very same label module. The spare
index is none, and some c denotes a data place. -/
structure Cover (C : Option (Fin m) → Type) [∀ i, Group (C i)] (M : R →+* Op F X) where
  p : ∀ i, Place (C i) F X R M
  separate : ∀ i j, i ≠ j → ∀ g h, Commute ((p i).action g) ((p j).action h)
  grade : ℕ → Submodule F X
  preserve : ∀ i g n, ∀ x ∈ grade n, (p i).action g x ∈ grade n

namespace Cover

variable (o : Cover C M)

def over (j : Option (Fin m)) (r : R) := ∀ i, i ≠ j → (o.p i).base r
def base (r : R) := ∀ i, (o.p i).base r
def weight (d : ℕ) (r : R) := ∀ n, ∀ x ∈ o.grade n, M r x ∈ o.grade (n+d)

def Z : Submodule F X := ⨅ i, (o.p i).fixed
def N (i : Fin m) := (o.p (some i)).norm
def total := chain o.N * (o.p none).norm
def V (n : ℕ) := (o.grade n).map o.total

theorem orthogonal (i j) (ne : i ≠ j) : Commute (o.p i).norm (o.p j).norm :=
  Commute.sum_left _ _ _ fun g _ => Commute.sum_right _ _ _ fun h _ => o.separate i j ne g h

theorem cross (i j) (ne : i ≠ j) (g : C i) :
    Commute ((o.p i).action g) (o.p j).norm :=
  Commute.sum_right _ _ _ fun h _ => o.separate i j ne g h

omit [∀ i, Fintype (C i)] in
theorem mult (M : R →+* Op F X) (a b : R) : Commute (M a) (M b) := by
  show M a * M b = M b * M a
  rw [← map_mul,← map_mul,mul_comm]

theorem absorb (i) (g : C i) : (o.p i).action g * (o.p i).norm = (o.p i).norm := by
  simp only [Place.norm,Finset.mul_sum,← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (o.p i).action

theorem hit (A : Op F X) (f : Fin k → Op F X) (j : Fin k)
    (eq : A * f j = f j) (h : ∀ i, i ≠ j → Commute A (f i)) :
    A * chain f = chain f := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    rw [start,← mul_assoc]
    induction j using Fin.cases with
    | zero => rw [eq]
    | succ i =>
      rw [(h 0 (Fin.succ_ne_zero i).symm).eq,mul_assoc]
      rw [ih (fun i => f i.succ) i eq (fun a n => h _ fun u => n (Fin.succ_injective _ u))]

theorem invariant (n) : o.V n ≤ o.Z := by
  rintro _ ⟨x,_,rfl⟩
  refine (Submodule.mem_iInf _).mpr fun i g => ?_
  change (o.p i).action g (o.total x) = _
  rw [← Module.End.mul_apply,total,← mul_assoc]
  cases i with
  | none =>
    rw [(pass _ o.N (fun c => o.cross none (some c) (by simp) g)).eq,mul_assoc,o.absorb]
  | some i =>
    rw [hit _ o.N i (o.absorb _ g) (fun j ne => o.cross _ _ (by simpa using ne.symm) g)]

theorem transport {r : R} (h : o.base r) : Commute o.total (M r) :=
  (pass (M r) o.N (fun c => ((o.p (some c)).commute (h _)).symm)).symm.mul_left
    ((o.p none).commute (h _))

theorem raise {r : R} {d : ℕ} (h : o.base r) (q : o.weight d r) (n : ℕ) :
    ∀ x ∈ o.V n, M r x ∈ o.V (n+d) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,q n x hx,commute_apply (o.transport h) x⟩

omit [∀ i, Fintype (C i)] in
theorem raise_chain (E : ℕ → Submodule F X) (f : Fin k → Op F X) {d : ℕ}
    (step : ∀ i n, ∀ x ∈ E n, f i x ∈ E (n+d)) (n : ℕ) :
    ∀ x ∈ E n, chain f x ∈ E (n+k*d) := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    rw [start,Nat.succ_mul,← add_assoc]
    exact fun x hx => step 0 _ _ (ih (fun i => f i.succ) (fun i => step _) x hx)

end Cover

/-- The actual paired sections at a single place. -/
structure ListPair (o : Cover C M) (c : Option (Fin m)) (d s : ℕ) where
  P : Fin s → R
  Q : Fin s → R
  L : R
  first : ∀ i, o.over c (P i)
  second : ∀ i, o.over c (Q i)
  common : o.base L
  wp : ∀ i, o.weight d (P i)
  wq : ∀ i, o.weight d (Q i)
  wl : o.weight (2*d) L
  trace : ∀ i j, (o.p c).trace (Q j * P i) = if i = j then L else 0

structure Lists (o : Cover C M) (d s w : ℕ) where
  zero : ListPair o none d w
  axis : ∀ c, ListPair o (some c) d s

namespace Lists

variable {o : Cover C M} {d : ℕ} (l : Lists o d s w)

def spare : Spare F X w := (o.p none).spare l.zero.P l.zero.Q l.zero.L
  (l.zero.common none) l.zero.trace

def data : Data l.spare m s where
  N := o.N
  Q c i := M ((l.axis c).Q i)
  np c i := (o.p _).commute (l.zero.first i _ (by simp))
  closed c i x hx := by
    have e := (o.p none).stays ((l.axis c).second i none (by simp)) _ hx
    intro g
    rw [Cover.N,commute_apply (o.cross none (some c) (by simp) g),e g]

def P (c : Fin m) (i : Fin s) := M ((l.axis c).P i)

def pairs : Pairing o.Z l.P l.data.B where
  lam c := M (l.axis c).L
  commute c a ne i j := ((o.p _).commute ((l.axis c).first i _ (by simp [ne.symm]))).symm.mul_right
    (Cover.mult _ _ _)
  stay c x hx := (Submodule.mem_iInf _).mpr fun a =>
    (o.p a).stays ((l.axis c).common a) _ ((Submodule.mem_iInf _).mp hx a)
  diagonal c i j x hx := by
    have e := (Submodule.mem_iInf _).mp hx (some c)
    change (o.p (some c)).norm ((M ((l.axis c).Q i) * M ((l.axis c).P j)) x) = _
    rw [← map_mul,(o.p _).push _ x e,(l.axis c).trace]
    by_cases ne : i = j <;> simp [ne,Ne.symm]

theorem ready (a : Route m s k w) (r : Fin m → Fin t → R)
    (h : ∀ c i, o.over (if a.moved c then none else some c) (r c i)) :
    l.data.Ready a (fun c i => M (r c i)) where
  compat := {
    lr := fun c i => Cover.mult M _ _
    lb := fun c i => ((o.p (some c)).commute (l.zero.common _)).symm.mul_right (Cover.mult M _ _)
    rr := fun _ _ _ _ _ => Cover.mult M _ _
    bb := fun c j ne x y =>
      ((o.orthogonal _ _ (by simpa using ne : some c ≠ some j)).mul_right
        ((o.p _).commute ((l.axis j).second y _ (by simpa using ne)))).mul_left
        (((o.p _).commute ((l.axis c).second x _ (by simpa using ne.symm))).symm.mul_right
          (Cover.mult M _ _))
    br := fun c j ne x y =>
      ((o.p (some c)).commute (h j y _ (by split <;> simp [ne]))).mul_left (Cover.mult M _ _)
  }
  regular := fun c hc i => (o.p none).commute (h c i _ (by simp [hc]))
  keep := fun c hc i => (o.p none).stays (h c i _ (by simp [hc]))
  displaced := fun c hc i => (o.p _).commute (h c i _ (by simp [hc]))

theorem central (r : R) : Commute (chain l.pairs.lam) (M r) :=
  (pass _ _ (fun _ => Cover.mult M _ _)).symm

def raw (o : Cover C M) (d : ℕ) := (o.grade (m*d)).map (o.p none).norm

theorem prepare (i : Shorten.Grid m s) (x : X) (hx : x ∈ o.V 0) :
    chain (fun c => l.P c (i c)) x ∈ raw o d := by
  obtain ⟨x,hx,rfl⟩ := hx
  have grades : chain o.N x ∈ o.grade 0 := by
    have e := Cover.raise_chain o.grade o.N (d:=0) (fun c n y hy => by
      rw [add_zero,Cover.N,Place.norm,LinearMap.sum_apply]
      exact (o.grade n).sum_mem fun g _ => o.preserve _ _ _ y hy) 0 x hx
    simpa using e
  have v : (o.p none).norm * chain o.N = o.total :=
    (pass _ o.N (fun c => o.orthogonal none (some c) (by simp))).eq
  have q := Cover.raise_chain o.grade (fun c => l.P c (i c))
    (d:=d) (fun c => (l.axis c).wp (i c)) 0 _ grades
  rw [zero_add] at q
  refine ⟨_,q,?_⟩
  rw [commute_apply (pass _ (fun c => l.P c (i c)) (fun c => (o.p none).commute
    ((l.axis c).first (i c) _ (by simp)))),← v,Module.End.mul_apply]

theorem land (x : X) (hx : x ∈ raw o d) (i : Shorten.Grid m s) :
    read l.data.B x i ∈ o.V (2*(m*d)) := by
  obtain ⟨x,hx,rfl⟩ := hx
  let q (c : Fin m) := M ((l.axis c).Q (i c))
  have e := Cover.raise_chain o.grade q (d:=d) (fun c => (l.axis c).wq (i c)) (m*d) x hx
  rw [← two_mul] at e
  refine ⟨_,e,?_⟩
  change (o.total) (chain q x) = chain (fun c => o.N c * q c) ((o.p none).norm x)
  rw [gather o.N q (fun c j ne => ((o.p _).commute
    ((l.axis c).second (i c) (some j) (by simpa using ne.symm))).symm),
    Cover.total,Module.End.mul_apply,Module.End.mul_apply,
    commute_apply (pass _ q (fun c => (o.p none).commute ((l.axis c).second (i c) _ (by simp))))]

theorem lambda (n : ℕ) (x : X) (hx : x ∈ o.V n) :
    chain l.pairs.lam x ∈ o.V (n+2*(m*d)) := by
  rw [show n+2*(m*d) = n+m*(2*d) by ring]
  exact Cover.raise_chain o.V l.pairs.lam
    (fun c => o.raise (l.axis c).common (l.axis c).wl) n x hx

theorem spare_power (n : ℕ) (x : X) (hx : x ∈ o.V n) :
    (l.spare.L^m) x ∈ o.V (n+2*(m*d)) := by
  have e := Cover.raise_chain o.V (fun _ : Fin m => M l.zero.L)
    (fun _ => o.raise l.zero.common l.zero.wl) n x hx
  rw [show n+2*(m*d) = n+m*(2*d) by ring]
  simpa only [chain,List.ofFn_const,List.prod_replicate] using! e

/-- All profile assertions in the shortening and sweep are consequences
of the common grading, covariance and the paired section sums. -/
def diagram : Diagram l.data l.P where
  Z := o.Z
  p := l.pairs
  Raw := raw o d
  initial := by
    rintro _ ⟨x,_,rfl⟩
    exact (o.p none).invariant x
  V₀ := o.V 0
  V := o.V (2*(m*d))
  W := o.V (6*(m*d))
  normed := o.invariant 0
  prepare := l.prepare
  image := l.land
  base x hx := by simpa using l.lambda 0 x hx
  lifted x hx := o.invariant _ (l.spare_power _ x hx)
  final x hx := by
    rw [show 6*(m*d) = 2*(m*d)+2*(m*d)+2*(m*d) by ring]
    exact l.lambda _ _ (l.spare_power _ x hx)

def letters (o : Cover C M) : Set (Op F X) :=
  {A | A ∈ M.range ∨ ∃ i, A = (o.p i).norm}

def sectionSpace (h : ∀ a : F, algebraMap F (Op F X) a ∈ M.range) : Subalgebra F (Op F X) where
  toSubsemiring := M.range.toSubsemiring
  algebraMap_mem' := h

def library (h : ∀ a : F, algebraMap F (Op F X) a ∈ M.range) :
    Library l.data (letters o) where
  S := sectionSpace h
  sectionOp _ a := Or.inl a
  dataNorm c := Or.inr ⟨some c,rfl⟩
  spareNorm := Or.inr ⟨none,rfl⟩
  spareP _ := ⟨_,rfl⟩
  spareQ _ := ⟨_,rfl⟩
  dataQ _ _ := ⟨_,rfl⟩
  multiplier := ⟨_,rfl⟩

theorem product_mem (f : Fin k → R) : chain (fun i => M (f i)) ∈ M.range := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    rw [start]
    exact M.range.mul_mem ⟨_,rfl⟩ (ih fun i => f i.succ)

variable {u : ℕ}

theorem access (p : l.diagram.Plan u) (a : Route m s k w)
    (h : ∀ a : F, algebraMap F (Op F X) a ∈ M.range)
    (r : Fin m → Fin u → R)
    (locality : ∀ c i, o.over (if a.moved c then none else some c) (r c i)) :
    let U := l.diagram.access p a (fun c i => M (r c i))
    Cost (letters o) U (4*Library.time m k) (m+3) ∧
    ∀ x : l.diagram.Raw, U x.val =
      lift (fun c i => M (r c i)) (Shorten.applyEach l.diagram.W.subtype _ (p.publicMap x)) :=
  ⟨(l.library h).available _ _ _ _ (fun _ _ => ⟨_,rfl⟩)
    (product_mem (M:=M) (fun c => (l.axis c).L)),
   l.diagram.value p a _ (l.ready a r locality) (fun _ _ => l.central _)⟩

theorem strong [CharP F 2] (p : l.diagram.Plan u) (a : Route m s k w)
    (straight : ∀ c, ¬ a.moved c)
    (h : ∀ a : F, algebraMap F (Op F X) a ∈ M.range) :
    Cost (letters o) (l.diagram.checkMap p a) (2*Library.time m k) (m+2) ∧
    ∀ z, (∃ x : l.diagram.Raw, l.diagram.checkMap p a x.val = 0 ∧ p.publicMap x = z) ↔
      ∀ i, z i ∈ p.letters :=
  ⟨(l.library h).equation _ _ _ (fun _ _ => ⟨_,rfl⟩),
   l.diagram.solve p a (l.ready a (fun c => (l.axis c).P)
      (fun c i => by rw [ite_eq_right (straight c)]; exact (l.axis c).first i))⟩

end Lists
end Deck

namespace Sweep.Diagram

open Shorten

variable {F X : Type} [Field F] [AddCommGroup X] [Module F X] {m s w k u : ℕ}
  {b : Spare F X w} {d : Data b m s} {P : Fin m → Fin s → Op F X}
  (D : Diagram d P)

/-- Extend the entry map to the full ambient label, preserving
the restriction to the very same kernel. This extension is only for
describing the raw CSS code. The operations use checkMap and access. -/
theorem exposed (p : D.Plan u) (a : Route m s k w) (h : d.Ready a P) :
    ∃ e : X →ₗ[F] Grid m u → p.letters,
      (∀ x : D.Raw, D.checkMap p a x.val = 0 →
        applyEach p.letters.subtype _ (e x.val) = p.publicMap x) ∧
      ∀ z, ∃ x ∈ D.Raw ⊓ (D.checkMap p a).ker, e x = z := by
  let K := (p.equation (D.strong p)).ker
  let f : K →ₗ[F] Grid m u → p.letters := LinearMap.pi fun i =>
    (((LinearMap.proj i).comp p.publicMap).domRestrict K).codRestrict _
      (fun x => p.supported _ (D.tested p) _ x.property i)
  obtain ⟨g,hg⟩ := f.exists_extend
  obtain ⟨e,he⟩ := g.exists_extend
  have agree (x : D.Raw) (hx : D.checkMap p a x.val = 0) :
      applyEach p.letters.subtype _ (e x.val) = p.publicMap x := by
    rw [D.check_eq _ _ h] at hx
    have j : e x.val = f ⟨x,hx⟩ := (LinearMap.congr_fun he x).trans (LinearMap.congr_fun hg ⟨x,hx⟩)
    rw [j]
    rfl
  refine ⟨e,agree,fun z => ?_⟩
  obtain ⟨x,hx,j⟩ := (D.solve p a h (fun i => (z i).val)).mpr (fun i => (z i).property)
  exact ⟨x.val,⟨x.property,hx⟩,funext fun i => Subtype.ext (congrFun ((agree x hx).trans j) i)⟩

end Sweep.Diagram

namespace Deck

open Sweep Module
open scoped Classical

variable {F X R I J : Type} [Field F] [AddCommGroup X] [Module F X] [CommRing R]
  {m : ℕ} {C : Option (Fin m) → Type} [∀ i, Group (C i)] [∀ i, Fintype (C i)]
  {M : R →+* Op F X}

/-- One coordinate representative above each base coordinate suffices.
Only surjectivity of cocycles onto the designated profile is used. -/
structure Cocycles (o : Cover C M) (n : ℕ) (I J : Type) where
  E : Submodule F (J → F)
  q : E →ₗ[F] X
  represent : o.grade n ≤ q.range
  move : ∀ i, C i → J → J
  action : ∀ i, C i →* Op F E
  read : ∀ i g x j, (action i g x).val j = x.val (move i g j)
  descent : ∀ i g x, q (action i g x) = (o.p i).action g (q x)
  commute : ∀ i j, i ≠ j → ∀ g h, Commute (action i g) (action j h)
  rep : I → J
  orbit : ∀ j, ∃ i, Relation.ReflTransGen (fun x y => ∃ a g, move a g x = y) (rep i) j

namespace Cocycles

variable {o : Cover C M} {n : ℕ} (c : Cocycles o n I J)

def upstairs : Cover C (Int.castRingHom (Op F c.E)) where
  p i := {
    action := c.action i
    onSection _ := id
    covariance g s := (Int.cast_commute s (c.action i g)).symm.eq }
  separate := c.commute
  grade _ := ⊤
  preserve := by simp

theorem descend_norm (i) (x : c.E) :
    c.q ((c.upstairs.p i).norm x) = (o.p i).norm (c.q x) := by
  simp only [Place.norm,LinearMap.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun g _ => c.descent i g x

theorem descend_product {k : ℕ} (f : Fin k → Option (Fin m)) (x : c.E) :
    c.q (chain (fun i => (c.upstairs.p (f i)).norm) x) =
      chain (fun i => (o.p (f i)).norm) (c.q x) := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    rw [start,start (fun i => (o.p (f i)).norm),Module.End.mul_apply,Module.End.mul_apply,
      c.descend_norm,ih (fun i => f i.succ)]

theorem descend : o.V n ≤ (c.upstairs.V n).map c.q := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,rfl⟩ := c.represent hx
  refine ⟨_,⟨z,Submodule.mem_top,rfl⟩,?_⟩
  exact (c.descend_product some ((c.upstairs.p none).norm z)).trans
    (congrArg (fun y => chain o.N y) (c.descend_norm none z))

include c in
theorem limited [Fintype I] [Fintype J] :
    finrank F (o.V n) ≤ Fintype.card I := by
  let Y := c.upstairs.V n
  let record : Y →ₗ[F] I → F := LinearMap.pi fun i =>
    ((LinearMap.proj (c.rep i)).comp c.E.subtype).comp Y.subtype
  have one : Function.Injective record := by
    intro x y e
    have inv (r : Y) := (Submodule.mem_iInf _).mp (c.upstairs.invariant _ r.property)
    apply Subtype.ext
    apply Subtype.ext
    funext j
    obtain ⟨i,p⟩ := c.orbit j
    induction p with
    | refl => exact congrFun e i
    | @tail u v _ last ih =>
      obtain ⟨a,g,rfl⟩ := last
      have eq : c.action a g x.val = x.val := inv x a g
      have eqy : c.action a g y.val = y.val := inv y a g
      rw [← c.read,← c.read _ _ y.val,eq,eqy]
      exact ih
  have le := LinearMap.finrank_le_finrank_of_injective one
  rw [Module.finrank_pi] at le
  exact (Submodule.finrank_mono c.descend).trans ((Submodule.finrank_map_le _ _).trans le)

end Cocycles
end Deck

namespace Deck.Lists

open Sweep Shorten

/-- Selecting the very plan on which strong and access act. Only
the representatives on the base enter its side loss. -/
theorem plan {F X R I J Y T : Type} [Field F] [Fintype F] [AddCommGroup X] [Module F X]
    [FiniteDimensional F X] [CommRing R] [Fintype I] [Fintype J] [Fintype Y] [Fintype T]
    {m s w d h u : ℕ} {C : Option (Fin m) → Type} [∀ i, Group (C i)] [∀ i, Fintype (C i)]
    {M : R →+* Op F X} {o : Cover C M} (l : Lists o d s w)
    (v : Cocycles o (2*(m*d)) I J) (z : Cocycles o (6*(m*d)) Y T)
    (iv : Fintype.card I ≤ h) (iz : Fintype.card Y ≤ h)
    (hu : 1 ≤ u) (size : loss m h (Fintype.card F)*u ≤ s) :
    Nonempty (l.diagram.Plan u) :=
  l.diagram.plan (v.limited.trans iv) (z.limited.trans iz) hu size

end Deck.Lists

/-! ## Walking letters over the binary polynomial ring

The two column equations can be solved with a prescribed monic
coefficient. The map on the two lower polynomials has source and target
of the same cardinality. A zero determinant in its kernel forces both
polynomials to vanish by degree parity.
-/
namespace Walk
open Polynomial

variable {F : Type} [Field F] [CharP F 2]


class Four (F : Type) [Fintype F] : Prop where
  card : Fintype.card F = 4

def bar : F[X] →+* F[X] := mapRingHom (frobenius F 2)

@[simp] theorem bar_X : bar (X : F[X]) = X := map_X _

@[simp] theorem bar_C (a : F) : bar (C a) = C (a^2) := map_C _

theorem bar_coeff (a : F[X]) (i : ℕ) : (bar a).coeff i = a.coeff i ^ 2 :=
  coeff_map _ _

@[simp] theorem bar_deg (a : F[X]) : (bar a).degree = a.degree :=
  degree_map_eq_of_injective (frobenius F 2).injective a

theorem bar_monic {a : F[X]} (h : a.Monic) : (bar a).Monic := h.map _

def mat (a c : F[X]) : Two (F[X]) := !![a,c;X * bar c,bar a]

def Good (A : Two (F[X])) : Prop :=
  ∃ a c : F[X], a.Monic ∧ c.degree < a.degree ∧ A = mat a c

@[simp] theorem mat_det (a c : F[X]) :
    (mat a c).det = a * bar a + X * (c * bar c) := by
  simp [mat,Matrix.det_fin_two,sub_eq_add_neg,CharTwo.neg_eq]
  ring

theorem mat_sub (a b c d : F[X]) : mat (a-b) (c-d) = mat a c - mat b d := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [mat,mul_sub]

private theorem twice {u v w z : WithBot ℕ} (h : u < v) (g : w < z) :
    1 + (u+w) < v+z := by
  cases v using WithBot.recBotCoe with
  | bot => exact False.elim (not_lt_bot h)
  | coe v =>
    cases z using WithBot.recBotCoe with
    | bot => exact False.elim (not_lt_bot g)
    | coe z =>
      cases u using WithBot.recBotCoe <;> cases w using WithBot.recBotCoe <;>
        simp only [WithBot.bot_add,WithBot.add_bot,← WithBot.coe_one,
          ← WithBot.coe_add,WithBot.coe_lt_coe,WithBot.bot_lt_coe] at *
      omega

theorem det_head {a c : F[X]} (h : c.degree < a.degree) :
    (mat a c).det.degree = a.degree + a.degree ∧
    (a.Monic → (mat a c).det.Monic) := by
  have e : (X * (c * bar c)).degree < (a * bar a).degree := by
    simp only [degree_mul,degree_X,bar_deg]
    exact twice h h
  rw [mat_det,degree_add_eq_left_of_degree_lt e,degree_mul,bar_deg]
  exact ⟨rfl,fun ha => (ha.mul (bar_monic ha)).add_of_left e⟩

variable [Fintype F] [Four F]

@[simp] theorem bar_bar (a : F[X]) : bar (bar a) = a := by
  ext i
  rw [bar_coeff,bar_coeff,← pow_mul]
  simpa only [Four.card (F := F)] using FiniteField.pow_card (a.coeff i)

theorem mat_mul (a b c d : F[X]) :
    mat a c * mat b d = mat (a*b+X*(c*bar d)) (a*d+c*bar b) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [mat,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem adj {A : Two (F[X])} (h : Good A) : Good A.adjugate := by
  obtain ⟨a,c,ha,hc,rfl⟩ := h
  refine ⟨bar a,c,bar_monic ha,by rwa [bar_deg],?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [mat,Matrix.adjugate_fin_two,CharTwo.neg_eq]

theorem prod {A B : Two (F[X])} (h : Good A) (g : Good B) : Good (A*B) := by
  obtain ⟨a,c,ha,hc,rfl⟩ := h
  obtain ⟨b,d,hb,hd,rfl⟩ := g
  have e : (X * (c * bar d)).degree < (a*b).degree := by
    simp only [degree_mul,degree_X,bar_deg]
    exact twice hc hd
  refine ⟨_,_,(ha.mul hb).add_of_left e,?_,mat_mul a b c d⟩
  rw [degree_add_eq_left_of_degree_lt e,degree_mul]
  apply lt_of_le_of_lt (degree_add_le _ _)
  rw [degree_mul,degree_mul,bar_deg]
  exact max_lt (WithBot.add_lt_add_left hc.ne_bot hd) (WithBot.add_lt_add_right hd.ne_bot hc)

theorem fixed_det (a c : F[X]) : bar (mat a c).det = (mat a c).det := by
  simp only [mat_det,map_add,map_mul,bar_bar,bar_X]
  ring



omit [Fintype F] [Four F] in
theorem binary_lift {a : F[X]} (h : bar a = a) :
    ∃ b : (ZMod 2)[X], b.map (ZMod.castHom (dvd_refl 2) F) = a := by
  rw [← mem_lifts,lifts_iff_coeff_lifts]
  intro i
  have e := bar_coeff a i
  rw [h,sq,← sub_eq_zero] at e
  have f : a.coeff i * (1 - a.coeff i) = 0 := by rwa [mul_sub,mul_one]
  rcases mul_eq_zero.mp f with g|g
  · exact ⟨0,by rw [map_zero,g]⟩
  exact ⟨1,by rw [map_one]; exact sub_eq_zero.mp g⟩

omit [Fintype F] [Four F] in
theorem binary_map (b : (ZMod 2)[X]) :
    bar (b.map (ZMod.castHom (dvd_refl 2) F)) = b.map (ZMod.castHom (dvd_refl 2) F) := by
  ext i
  rw [bar_coeff,coeff_map,← map_pow]
  congr 1
  simpa only [ZMod.card] using FiniteField.pow_card (b.coeff i)

omit [Fintype F] [Four F] in
theorem det_zero {a c : F[X]} (h : (mat a c).det = 0) : a = 0 ∧ c = 0 := by
  rw [mat_det,← eq_neg_iff_add_eq_zero,CharTwo.neg_eq] at h
  have e := congrArg degree h
  simp only [degree_mul,degree_X,bar_deg] at e
  suffices a = 0 by
    subst a
    simp only [degree_zero,WithBot.bot_add] at e
    refine ⟨rfl,?_⟩
    by_contra hc
    rw [degree_eq_natDegree hc,← Nat.cast_add,← Nat.cast_one (R := WithBot ℕ),
      ← Nat.cast_add] at e
    exact WithBot.coe_ne_bot e.symm
  by_contra ha
  rw [degree_eq_natDegree ha,← Nat.cast_add] at e
  by_cases hc : c = 0
  · simp [hc] at e
  rw [degree_eq_natDegree hc,← Nat.cast_add,← Nat.cast_one (R := WithBot ℕ),
    ← Nat.cast_add,Nat.cast_inj] at e
  omega

omit [CharP F 2] in
theorem separate_coefficients : ∃ u : F, u - u^2 ≠ 0 := by
  classical
  have h : ({0,1} : Finset F).card < (Finset.univ : Finset F).card := by
    simp [Four.card]
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hu
  refine ⟨u,?_⟩
  rw [sq]
  have he := mul_ne_zero hu.1 (sub_ne_zero.mpr (Ne.symm hu.2))
  rwa [mul_sub,mul_one] at he

/-- The same place is used for the alphabet, the transverse product
and the reduction of short words. The kernel requirement concerns
only binary polynomials. -/
structure Place (F : Type) [Field F] [CharP F 2] where
  k : Type
  field : Field k
  finite : Fintype k
  binary : CharP k 2
  d : ℕ
  pos : 0 < d
  card : Fintype.card k = 2^(d+d)
  p : F[X]
  monic : p.Monic
  deg : p.degree = ↑(d+d)
  fixed : bar p = p
  red : F[X] →+* k
  root : red p = 0
  kernel : ∀ a, bar a = a → red a = 0 → p ∣ a

attribute [instance] Place.field Place.finite Place.binary

namespace Place
variable (P : Place F)

omit [Fintype F] [Four F] in
theorem x_ne : P.red X ≠ 0 := by
  intro h
  have e := degree_le_of_dvd (P.kernel _ bar_X h) X_ne_zero
  rw [P.deg,degree_X,← Nat.cast_one (R := WithBot ℕ),Nat.cast_le] at e
  have := P.pos
  omega

theorem both {a : F[X]} (h : P.red a = 0) (g : P.red (bar a) = 0) : P.p ∣ a := by
  obtain ⟨u,hu⟩ := separate_coefficients (F := F)
  have tr (b : F[X]) (hb : P.red b = 0) (hb' : P.red (bar b) = 0) : P.p ∣ b + bar b :=
    P.kernel _ (by rw [map_add,bar_bar,add_comm]) (by rw [map_add,hb,hb',zero_add])
  have e := tr (C u*a) (by rw [map_mul,h,mul_zero]) (by rw [map_mul,map_mul,g,mul_zero])
  rw [map_mul,bar_C] at e
  have f : P.p ∣ C (u-u^2)*a := by
    convert dvd_sub e (dvd_mul_of_dvd_right (tr a h g) (C (u^2))) using 1
    rw [map_sub]
    ring
  convert dvd_mul_of_dvd_right f (C (u-u^2)⁻¹) using 1
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hu,map_one,one_mul]

theorem vanishes {a c : F[X]} (e : P.red.mapMatrix (mat a c) = 0) :
    P.p ∣ a ∧ P.p ∣ c := by
  have h (i j : Fin 2) : P.red (mat a c i j) = 0 :=
    congrArg (fun M : Two P.k => M i j) e
  refine ⟨P.both (h 0 0) (h 1 1),P.both (h 0 1) ?_⟩
  have f : P.red (X * bar c) = 0 := h 1 0
  rw [map_mul] at f
  exact (mul_eq_zero.mp f).resolve_left P.x_ne

theorem divide (A : Two (F[X])) (g : Good A) (e : P.red.mapMatrix A = 0) :
    ∃ B, Good B ∧ A = P.p • B := by
  obtain ⟨a,c,ha,hc,rfl⟩ := g
  obtain ⟨⟨b,rfl⟩,⟨d,rfl⟩⟩ := P.vanishes e
  rw [degree_mul,degree_mul] at hc
  refine ⟨mat b d,⟨b,d,P.monic.of_mul_monic_left ha,lt_of_add_lt_add_left hc,rfl⟩,?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [mat,P.fixed]
  ring

omit [Fintype F] [Four F] in
theorem half {a c : F[X]} (ha : a.Monic) (h : c.degree < a.degree)
    (hd : (mat a c).det = P.p) : a.degree = ↑P.d := by
  have e := (det_head h).1
  rw [hd,P.deg,degree_eq_natDegree ha.ne_zero,← Nat.cast_add,Nat.cast_inj] at e
  rw [degree_eq_natDegree ha.ne_zero,Nat.cast_inj]
  omega

theorem nonzero (A : Two (F[X])) (g : Good A) (hd : A.det = P.p) :
    P.red.mapMatrix A ≠ 0 := by
  obtain ⟨a,c,ha,hc,rfl⟩ := g
  intro h
  have e := degree_le_of_dvd (P.vanishes h).1 ha.ne_zero
  rw [P.half ha hc hd,P.deg,Nat.cast_le] at e
  have := P.pos
  omega

theorem meets {A : Two P.k} (ha : A ≠ 0) {a c : F[X]}
    (h : A * P.red.mapMatrix (mat a c) = 0) : P.p ∣ (mat a c).det := by
  apply P.kernel _ (fixed_det a c)
  rw [RingHom.map_det]
  have e := congrArg (fun M : Two P.k => M * (P.red.mapMatrix (mat a c)).adjugate) h
  simp only [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one,
    Matrix.zero_mul] at e
  exact (smul_eq_zero.mp e).resolve_right ha

theorem trivial {A : Two P.k} (ha : A ≠ 0) {a c : F[X]}
    (h : A * P.red.mapMatrix (mat a c) = 0) (hu : a.degree < ↑P.d)
    (hv : c.degree < ↑P.d) : a = 0 ∧ c = 0 := by
  apply det_zero
  by_contra ne
  have e := degree_le_of_dvd (P.meets ha h) ne
  rw [P.deg,Nat.cast_add,mat_det] at e
  have f := e.trans (degree_add_le _ _)
  simp only [degree_mul,degree_X,bar_deg] at f
  exact (max_lt ((add_le_add le_rfl hu.le).trans_lt (WithBot.add_lt_add_right hu.ne_bot hu)) (twice hv hv)).not_ge f

/- The two entries in a single row are all the conditions on the
unknown polynomials. -/
omit [Fintype F] [Four F] in
theorem row (V : Two P.k) (hv : V ≠ 0) (hd : V.det = 0) :
    ∃ A : Two P.k, A ≠ 0 ∧ A * V = 0 ∧ ∀ B : Two P.k, (A*B) 1 = 0 := by
  obtain ⟨x,hx⟩ := column_exists V hv hd
  cases x with
  | none =>
    refine ⟨!![1,0;0,0],fun e => one_ne_zero (congrArg (fun M : Two P.k => M 0 0) e),
      hx.symm.killed ?_,?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [column,Matrix.mul_apply,Fin.sum_univ_two]
    intro B
    funext j
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  | some x =>
    refine ⟨!![-x,1;0,0],fun e => one_ne_zero (congrArg (fun M : Two P.k => M 0 1) e),
      hx.symm.killed ?_,?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [column,Matrix.mul_apply,Fin.sum_univ_two]
    intro B
    funext j
    simp [Matrix.mul_apply,Fin.sum_univ_two]

/-- Prescribe the leading coefficient, then invert the two column
conditions on pairs of polynomials of degree strictly below d. -/
theorem solve {A : Two P.k} (ha : A ≠ 0) (hr : ∀ B : Two P.k, (A*B) 1 = 0) :
    ∃ M, Good M ∧ M.det = P.p ∧ A * P.red.mapMatrix M = 0 := by
  classical
  let U := degreeLT F P.d
  let e : U ≃ (Fin P.d → F) := (degreeLTEquiv F P.d).toEquiv
  let : Fintype U := Fintype.ofEquiv _ e.symm
  have hu (x : U) : x.val.degree < ↑P.d := mem_degreeLT.mp x.property
  let m (x : U × U) := mat (X^P.d + x.1.val) x.2.val
  let f (x : U × U) : Fin 2 → P.k := (A * P.red.mapMatrix (m x)) 0
  have hi : Function.Injective f := by
    intro x y he
    have eq : A * P.red.mapMatrix (m x - m y) = 0 := by
      rw [map_sub,Matrix.mul_sub,sub_eq_zero]
      apply _root_.funext
      intro i
      fin_cases i
      · exact he
      · exact (hr _).trans (hr _).symm
    dsimp only [m] at eq
    rw [← mat_sub,add_sub_add_left_eq_sub] at eq
    obtain ⟨h₁,h₂⟩ := P.trivial ha eq
      ((degree_sub_le _ _).trans_lt (max_lt (hu x.1) (hu y.1)))
      ((degree_sub_le _ _).trans_lt (max_lt (hu x.2) (hu y.2)))
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp h₁)) (Subtype.ext (sub_eq_zero.mp h₂))
  have hc : Fintype.card (U × U) = Fintype.card (Fin 2 → P.k) := by
    rw [Fintype.card_prod,Fintype.card_congr e,Fintype.card_fun,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin,P.card,Four.card]
    rw [show 4 = 2^2 by decide,← pow_mul,← pow_add,← pow_mul]
    congr 1
    omega
  obtain ⟨x,hx⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩).2 0
  have eq : A * P.red.mapMatrix (m x) = 0 := by
    apply _root_.funext
    intro i
    fin_cases i
    · exact hx
    · exact hr _
  have h := hu x.1
  rw [← degree_X_pow (R := F)] at h
  have hd := degree_add_eq_left_of_degree_lt h
  rw [degree_X_pow] at hd
  have he := (hu x.2).trans_eq hd.symm
  have hm := (monic_X_pow P.d).add_of_left h
  refine ⟨m x,⟨_,_,hm,he,rfl⟩,?_,eq⟩
  apply eq_of_monic_of_dvd_of_natDegree_le P.monic ((det_head he).2 hm) (P.meets ha eq)
  exact (natDegree_eq_of_degree_eq (by rw [(det_head he).1,hd,P.deg,Nat.cast_add])).le

theorem lines (V : Two P.k) (hv : V ≠ 0) (hd : V.det = 0) :
    ∃! a : {M // Good M ∧ M.det = P.p}, Same (P.red.mapMatrix a.val) V := by
  obtain ⟨A,ha,he,hr⟩ := P.row V hv hd
  obtain ⟨M,hm,ed,eq⟩ := P.solve ha hr
  refine ⟨⟨M,hm,ed⟩,common_kernel ha (P.nonzero M hm ed) hv
    (by rw [← RingHom.map_det,ed,P.root]) hd eq he,?_⟩
  rintro ⟨N,hn,en⟩ hs
  have eq' : A * P.red.mapMatrix N = 0 := hs.symm.killed he
  apply Subtype.ext
  change N = M
  obtain ⟨a,c,ka,kc,rfl⟩ := hn
  obtain ⟨b,d,kb,kd,rfl⟩ := hm
  have da := P.half ka kc en
  have db := P.half kb kd ed
  have hab := degree_sub_lt_left (da.trans db.symm) ka.ne_zero (ka.trans kb.symm)
  have h : A * P.red.mapMatrix (mat (a-b) (c-d)) = 0 := by
    rw [mat_sub,map_sub,Matrix.mul_sub,eq,eq',sub_zero]
  obtain ⟨h₁,h₂⟩ := P.trivial ha h (hab.trans_eq da)
    ((degree_sub_le _ _).trans_lt (max_lt (kc.trans_eq da) (kd.trans_eq db)))
  rw [sub_eq_zero.mp h₁,sub_eq_zero.mp h₂]

end Place


omit [Fintype F] [Four F] in
theorem Place.apart (P Q : Place F) (h : P.p ≠ Q.p) : P.red Q.p ≠ 0 := by
  intro e
  have hd := P.kernel _ Q.fixed e
  have lt : P.p.degree < Q.p.degree := by
    apply lt_of_le_of_ne (degree_le_of_dvd hd Q.monic.ne_zero)
    exact fun eq => h.symm (eq_of_monic_of_dvd_of_natDegree_le P.monic Q.monic hd
      (natDegree_eq_of_degree_eq eq.symm).le)
  have ne : Q.red P.p ≠ 0 := fun f =>
    lt.not_ge (degree_le_of_dvd (Q.kernel _ P.fixed f) P.monic.ne_zero)
  obtain ⟨b,hb⟩ := hd
  have fb : bar b = b := by
    apply mul_left_cancel₀ P.monic.ne_zero
    rw [← P.fixed,← map_mul,P.fixed,← hb,Q.fixed]
  have rb := Q.root
  rw [hb,map_mul] at rb
  have db := Q.kernel b fb ((mul_eq_zero.mp rb).resolve_left ne)
  have bn : b ≠ 0 := by
    intro f
    exact Q.monic.ne_zero (hb.trans (by rw [f,mul_zero]))
  have le := degree_le_of_dvd db bn
  have dq := congrArg degree hb
  rw [degree_mul,P.deg,Q.deg,degree_eq_natDegree bn,← Nat.cast_add,Nat.cast_inj] at dq
  rw [Q.deg,degree_eq_natDegree bn,Nat.cast_le] at le
  have := P.pos
  omega

/-- The input of all the previously verified square, chart, path and
cancellation results. -/
def alphabet (w : D → Place F) (inj : Function.Injective (fun i => (w i).p))
    :
    Alphabet D (F[X]) where
  k i := (w i).k
  field i := (w i).field
  red i := (w i).red
  p i := (w i).p
  nz i := (w i).monic.ne_zero
  root i := (w i).root
  other {i j} h := (w i).apart (w j) (mt (@inj i j) h)
  good := Good
  adj _ := adj
  prod _ _ := prod
  divide i := (w i).divide
  lines i := (w i).lines
  nonzero i := (w i).nonzero


abbrev Coef := GaloisField 2 2

instance coefFinite : Fintype Coef := Fintype.ofFinite _

instance coefFour : Four Coef where
  card := by rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by decide)

def Place.atGen {K : Type} [Field K] [CharP K 2] [Fintype K] [Algebra (ZMod 2) K]
    (d : ℕ) (hd : 0 < d) (card : Fintype.card K = 2^(d+d))
    (i : F →+* K) (x : K) (hx : (minpoly (ZMod 2) x).natDegree = d+d) : Place F := by
  let j := ZMod.castHom (dvd_refl 2) F
  let q := minpoly (ZMod 2) x
  have mq : q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have aux (b : (ZMod 2)[X]) : eval₂RingHom i x (b.map j) = aeval x b := by
    change eval₂ i x _ = _
    rw [eval₂_map,aeval_def,Subsingleton.elim (i.comp j) (algebraMap (ZMod 2) K)]
  refine ⟨K,inferInstance,inferInstance,inferInstance,d,hd,card,q.map j,mq.map _,
    ?_,binary_map _,eval₂RingHom i x,(aux q).trans (minpoly.aeval _ _),?_⟩
  · rw [degree_map_eq_of_injective j.injective,degree_eq_natDegree mq.ne_zero,hx]
  intro a h ha
  obtain ⟨b,rfl⟩ := binary_lift h
  rw [aux] at ha
  exact map_dvd j (minpoly.dvd _ _ ha)

theorem Place.exists_d (d : ℕ) (h : 0 < d) : ∃ P : Place F, P.d = d := by
  let K := GaloisField 2 (d+d)
  have hn : d+d ≠ 0 := by omega
  let : Fintype K := Fintype.ofFinite _
  let : Algebra (ZMod 2) F := ZMod.algebra _ _
  have hf : Module.finrank (ZMod 2) F = 2 := by
    apply Nat.pow_right_injective (a := 2) (by decide)
    exact (FiniteField.pow_finrank_eq_card 2 F).trans (Four.card (F := F))
  have hk : Module.finrank (ZMod 2) K = d+d := GaloisField.finrank _ hn
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := F) (L := K)
    (by rw [hf,hk]; exact ⟨d,(two_mul d).symm⟩)
  let b := Field.powerBasisOfFiniteOfSeparable (ZMod 2) K
  refine ⟨Place.atGen d h ?_ i.toRingHom b.gen ?_,rfl⟩
  · rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 _ hn
  rw [b.natDegree_minpoly,← b.finrank,hk]

omit [Fintype F] [Four F] in
theorem Place.inj_degree {P Q : Place F} (h : P.p = Q.p) : P.d = Q.d := by
  have e := congrArg degree h
  rw [P.deg,Q.deg,Nat.cast_inj] at e
  omega

/-- Independently chosen even-degree places, including the original
distinct walking degrees. -/
theorem install (d : D → ℕ) (pos : ∀ i, 0 < d i) (inj : Function.Injective d) :
    ∃ w : D → Place F, (∀ i, (w i).d = d i) ∧ Function.Injective (fun i => (w i).p) := by
  choose w hw using fun i => Place.exists_d (F := F) (d i) (pos i)
  exact ⟨w,hw,fun i j e => inj ((hw i).symm.trans ((Place.inj_degree e).trans (hw j)))⟩

def Place.radical (P : Place F) (x : P.k) : P.k :=
  (Finite.surjective_of_injective (frobenius P.k 2).injective x).choose

omit [Fintype F] [Four F] in
theorem Place.sq (P : Place F) (x : P.k) : P.radical x ^ 2 = x :=
  (Finite.surjective_of_injective (frobenius P.k 2).injective x).choose_spec

variable {S : Type} (w : D → Place F) (inj : Function.Injective (fun i => (w i).p))
  (s : S → Place F) (sep : ∀ i j, (s j).p ≠ (w i).p)

def levels : Levels (alphabet w inj) S where
  K l := (s l).k
  field l := (s l).field
  res l := (s l).red
  root i l := (s l).radical ((s l).red (w i).p)
  nz i l h := (s l).apart (w i) (sep i l)
    (((s l).sq _).symm.trans (by rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)]))
  sq i l := (s l).sq _

omit [Fintype F] [Four F] in
theorem head_degree {a c : F[X]} (ha : a.Monic) (hc : c.degree < a.degree) {d : ℕ}
    (hd : (mat a c).det.degree = ↑(d+d)) : a.degree = ↑d := by
  rw [(det_head hc).1,degree_eq_natDegree ha.ne_zero,← Nat.cast_add,Nat.cast_inj] at hd
  rw [degree_eq_natDegree ha.ne_zero,Nat.cast_inj]
  omega

theorem separates [Fintype D] (j : S) (large : (∑ i, (w i).d) < (s j).d + (s j).d) :
    Point.Separates (levels w inj s sep) j := by
  classical
  intro l hl A B hA hB da db eq
  let n := ∑ i ∈ l.toFinset, (w i).d
  have hn : n < (s j).d + (s j).d :=
    lt_of_le_of_lt (Finset.sum_le_univ_sum_of_nonneg fun i => Nat.zero_le (w i).d) large
  have size : (l.map (alphabet w inj).p).prod.degree = ↑(n+n) := by
    rw [degree_list_prod,List.map_map,← List.sum_toFinset _ hl]
    change (∑ i ∈ l.toFinset, (w i).p.degree) = _
    simp only [Place.deg,Nat.cast_add,Finset.sum_add_distrib,← Nat.cast_sum,n]
  obtain ⟨a,c,ha,hc,rfl⟩ := hA
  obtain ⟨b,d,hb,hd,rfl⟩ := hB
  have da' := head_degree ha hc ((congrArg degree da).trans size)
  have db' := head_degree hb hd ((congrArg degree db).trans size)
  have h : (s j).red.mapMatrix (mat (a-b) (c-d)) = 0 := by
    rw [mat_sub,map_sub,sub_eq_zero]
    exact eq
  obtain ⟨hab,hcd⟩ := (s j).vanishes h
  have lt : (n : WithBot ℕ) < (s j).p.degree := by rw [(s j).deg,Nat.cast_lt]; exact hn
  have key {u v : F[X]} (dv : (s j).p ∣ u-v) (hu : u.degree ≤ ↑n) (hv : v.degree ≤ ↑n) :
      u = v := by
    by_contra hh
    exact lt.not_ge ((degree_le_of_dvd dv (sub_ne_zero.mpr hh)).trans
      ((degree_sub_le _ _).trans (max_le hu hv)))
  rw [key hab da'.le db'.le,key hcd (hc.le.trans da'.le) (hd.le.trans db'.le)]


/-! ## Simultaneous returns

The trace a + bar a is the second binary coordinate. Subtract the
prescribed scalar from the whole matrix before taking the determinant.
This gives the second copy of the product of the levels without choosing
a basis of the quadratic extension. -/

omit [Fintype F] [Four F] in
theorem scalar_mat {q : F[X]} (h : bar q = q) :
    mat q 0 = q • (1 : Two (F[X])) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [mat,h]

theorem good_word {i : D} (l : List ((alphabet w inj).Letter i)) :
    Good ((alphabet w inj).word l) ∧ ((alphabet w inj).word l).det = (w i).p ^ l.length := by
  induction l with
  | nil =>
    rw [Alphabet.word_nil,Matrix.det_one,List.length_nil,pow_zero]
    exact ⟨⟨1,0,monic_one,by simp,(by rw [scalar_mat (map_one bar),one_smul])⟩,rfl⟩
  | cons a l ih =>
    rw [Alphabet.word_cons,Matrix.det_mul,Alphabet.det_letter,ih.2,List.length_cons,pow_succ']
    exact ⟨prod a.2.1 ih.1,rfl⟩

omit [Fintype F] [Four F] in
theorem Place.red_zero (P : Place F) (b : F[X]) (h : P.p ∣ b) : P.red b = 0 := by
  obtain ⟨x,rfl⟩ := h
  rw [map_mul,P.root,zero_mul]

theorem joint_dvd (distinct : Function.Injective fun j => (s j).p) (u : Finset S)
    (b : F[X]) (h : ∀ j ∈ u, (s j).p ∣ b) : (∏ j ∈ u, (s j).p) ∣ b := by
  classical
  induction u using Finset.induction_on generalizing b with
  | empty => simp
  | @insert j t hj ih =>
    obtain ⟨c,rfl⟩ := h j (Finset.mem_insert_self j t)
    rw [Finset.prod_insert hj]
    apply mul_dvd_mul_left
    apply ih
    intro k hk
    have e := h k (Finset.mem_insert_of_mem hk)
    have ne := (s k).apart (s j) (mt (@distinct k j) (ne_of_mem_of_not_mem hk hj))
    have a := (s k).red_zero _ e
    have a' := (s k).red_zero _ (show (s k).p ∣ bar ((s j).p * c) by
      simpa only [(s k).fixed] using _root_.map_dvd bar e)
    rw [map_mul] at a
    rw [map_mul,(s j).fixed,map_mul] at a'
    exact (s k).both ((mul_eq_zero.mp a).resolve_left ne) ((mul_eq_zero.mp a').resolve_left ne)

theorem reduce_word {D' R' S' : Type} [CommRing R'] {P : Alphabet D' R'}
    (T : Levels P S') {i : D'} (l : List (P.Letter i)) (j : S') :
    (T.res j).mapMatrix (P.word l) =
      T.root i j ^ l.length • (((l.map T.tag).prod j).val) := by
  induction l with
  | nil =>
    rw [Alphabet.word_nil,map_one,List.map_nil,List.prod_nil,List.length_nil,pow_zero,one_smul]
    rfl
  | cons a l ih =>
    have ha : (T.res j).mapMatrix a.val = T.root i j • (T.tag a j).val := by
      change _ = T.root i j • ((T.root i j)⁻¹ • (T.res j).mapMatrix a.val)
      rw [smul_smul,mul_inv_cancel₀ (T.nz i j),one_smul]
    rw [Alphabet.word_cons,map_mul,ha,ih,List.map_cons,List.prod_cons,List.length_cons,
      pow_succ',Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rfl

theorem at_return {i : D} {l : List ((alphabet w inj).Letter i)}
    {t : ℕ} (len : l.length = t+t) (ret : (l.map (levels w inj s sep).tag).prod = 1)
    {a c : F[X]} (e : (alphabet w inj).word l = mat a c) (j : S) :
    (s j).p ∣ a - (w i).p ^ t ∧ (s j).p ∣ c := by
  let q := (w i).p ^ t
  have fq : bar q = q := by rw [show q = (w i).p ^ t from rfl,map_pow,(w i).fixed]
  have h := reduce_word (levels w inj s sep) l j
  rw [e,ret,len,← two_mul,pow_mul,Levels.sq,← map_pow] at h
  apply (s j).vanishes
  conv_lhs => rw [← sub_zero c,mat_sub,scalar_mat fq,map_sub]
  rw [sub_eq_zero]
  refine h.trans ?_
  have hs : (s j).red.mapMatrix (q • (1 : Two (F[X]))) =
      (s j).red q • (1 : Two (s j).k) := by
    conv_rhs => rw [← map_one (s j).red.mapMatrix]
    ext i' j'
    exact map_mul (s j).red q ((1 : Two (F[X])) i' j')
  exact hs.symm

variable [Fintype S]

def modulus := ∏ j, (s j).p

def height := ∑ j, ((s j).d+(s j).d)

omit [Fintype F] [Four F] in
theorem mod_monic : (modulus s).Monic :=
  monic_prod_of_monic _ _ fun j _ => (s j).monic

omit [Fintype F] [Four F] in
theorem mod_fixed : bar (modulus s) = modulus s := by
  simp only [modulus,map_prod,Place.fixed]

omit [Fintype F] [Four F] in
theorem mod_degree : (modulus s).degree = ↑(height s) := by
  simp only [modulus,degree_prod,Place.deg,height,Nat.cast_sum]

def tr (a : F[X]) := a + bar a

theorem fixed_tr (a : F[X]) : bar (tr a) = tr a := by
  rw [tr,map_add,bar_bar,add_comm]

omit [Fintype F] [Four F] in
theorem subtract_det {a c q : F[X]} (fq : bar q = q) (h : (mat a c).det = q^2) :
    (mat (a-q) c).det = q * tr a := by
  rw [mat_det] at h
  rw [mat_det,map_sub,fq,tr]
  have h2 : (2 : F[X]) = 0 := by simpa using (CharP.cast_eq_zero (F[X]) 2)
  linear_combination h + (q^2 - q * (a + bar a)) * h2


theorem double_trace (distinct : Function.Injective fun j => (s j).p)
    {q a c : F[X]} (fq : bar q = q) (ne : ∀ j, (s j).red q ≠ 0)
    (h : (mat a c).det = q^2) (ha : modulus s ∣ a-q) (hc : modulus s ∣ c) :
    (modulus s)^2 ∣ tr a := by
  have fc {u : F[X]} (hu : modulus s ∣ u) : modulus s ∣ bar u := by
    simpa only [mod_fixed s] using _root_.map_dvd bar hu
  have hv : modulus s ∣ tr a := by
    have e := dvd_sub ha (fc ha)
    rw [map_sub,fq,sub_sub_sub_cancel_right,CharTwo.sub_eq_add] at e
    exact e
  have hh : (modulus s)^2 ∣ q * tr a := by
    rw [← subtract_det fq h,mat_det,sq]
    exact dvd_add (mul_dvd_mul ha (fc ha)) (dvd_mul_of_dvd_right (mul_dvd_mul hc (fc hc)) _)
  obtain ⟨k,hk⟩ := hv
  have fk : bar k = k := by
    apply mul_left_cancel₀ (mod_monic s).ne_zero
    have e := congrArg bar hk
    rw [fixed_tr,map_mul,mod_fixed] at e
    exact e.symm.trans hk
  rw [sq,hk,mul_left_comm q, mul_dvd_mul_iff_left (mod_monic s).ne_zero] at hh
  rw [sq,hk]
  apply mul_dvd_mul_left
  apply joint_dvd s distinct
  intro j hj
  apply (s j).kernel k fk
  have e := (s j).red_zero _ (dvd_trans
    (Finset.dvd_prod_of_mem (fun i => (s i).p) hj) hh)
  rw [map_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (ne j)

structure Shell (q V : F[X]) (n : ℕ) (b : F[X] × F[X]) : Prop where
  monic : b.1.Monic
  head : b.1.degree = ↑n
  tail : b.2.degree < ↑n
  norm : (mat b.1 b.2).det = q^2
  residue : V ∣ b.1 - q
  double : V^2 ∣ tr b.1
  nz : tr b.1 ≠ 0

def coordinates {i : D} (l : List ((alphabet w inj).Letter i)) : F[X] × F[X] :=
  ((alphabet w inj).word l 0 0,(alphabet w inj).word l 0 1)

theorem reconstruct {i : D} (l : List ((alphabet w inj).Letter i)) :
    mat (coordinates w inj l).1 (coordinates w inj l).2 = (alphabet w inj).word l := by
  obtain ⟨a,c,_,_,h⟩ := (good_word w inj l).1
  rw [coordinates,h]
  rfl

theorem reduced_return (distinct : Function.Injective fun j => (s j).p)
    {i : D} {l : List ((alphabet w inj).Letter i)}
    {t : ℕ} (ht : 0 < t) (len : l.length = t+t) (hr : (alphabet w inj).Reduced l)
    (ret : (l.map (levels w inj s sep).tag).prod = 1) :
    Shell ((w i).p^t) (modulus s) (t*((w i).d+(w i).d)) (coordinates w inj l) := by
  let q := (w i).p^t
  have fq : bar q = q := by simp only [q,map_pow,Place.fixed]
  obtain ⟨⟨a,c,ha,hc,eq⟩,hn⟩ := good_word w inj l
  rw [eq,len,pow_add,← sq] at hn
  have deg : q.degree = ↑(t*((w i).d+(w i).d)) := by
    rw [show q = (w i).p^t from rfl,degree_pow,(w i).deg,nsmul_eq_mul,Nat.cast_mul]
  have dh := head_degree ha hc (d := t*((w i).d+(w i).d))
    (by rw [hn,sq,degree_mul,deg,Nat.cast_add])
  have e := at_return w inj s sep len ret eq
  have hv := joint_dvd s distinct Finset.univ _ (fun j _ => (e j).1)
  have hw := joint_dvd s distinct Finset.univ _ (fun j _ => (e j).2)
  rw [coordinates,eq]
  refine ⟨ha,dh,hc.trans_eq dh,hn,hv,double_trace s distinct fq
    (fun j => by rw [show q = (w i).p^t from rfl,map_pow]; exact pow_ne_zero _ ((s j).apart _ (sep i j)))
    hn hv hw,?_⟩
  change tr a ≠ 0
  intro hz
  have ed := subtract_det fq hn
  rw [hz,mul_zero] at ed
  obtain ⟨h₁,h₂⟩ := det_zero ed
  apply (alphabet w inj).reduced_rank l hr
  rw [eq,sub_eq_zero.mp h₁,h₂,scalar_mat fq,Alphabet.at_smul]
  have hq : (alphabet w inj).red i q = 0 := by
    change (w i).red ((w i).p ^ t) = 0
    rw [map_pow,(w i).root,zero_pow ht.ne']
  rw [hq,zero_smul]

open UniqueFactorizationMonoid

/- Counting differences in a binary coset needs only the order of the
coefficient field of the descent. The ambient polynomials are over F. -/
omit [Fintype F] [Four F] in
theorem binary_bound {V : F[X]} {m n : ℕ} (hV : V.degree = ↑m)
    (fV : bar V = V) (u : Finset (F[X]))
    (h : ∀ x ∈ u, ∀ y ∈ u, bar (x-y) = x-y ∧ V ∣ x-y ∧ (x-y).degree < ↑n) :
    u.card ≤ 2^(n-m) := by
  classical
  by_cases hu : u.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hu]
  obtain ⟨y,hy⟩ := hu
  have nv : V ≠ 0 := degree_ne_bot.mp (by rw [hV]; exact WithBot.coe_ne_bot)
  let j := ZMod.castHom (dvd_refl 2) F
  have lift (x : u) : ∃ b : degreeLT (ZMod 2) (n-m), x.val - y = V * b.val.map j := by
    obtain ⟨fx,⟨z,hz⟩,dx⟩ := h _ x.property _ hy
    have fz : bar z = z := by
      rw [hz,map_mul,fV] at fx
      exact mul_left_cancel₀ nv fx
    obtain ⟨b,rfl⟩ := binary_lift fz
    refine ⟨⟨b,mem_degreeLT.mpr ?_⟩,hz⟩
    by_cases hb : b = 0
    · simp [hb]
    rw [hz,degree_mul,hV,degree_map_eq_of_injective j.injective,
      degree_eq_natDegree hb,← Nat.cast_add,Nat.cast_lt] at dx
    rw [degree_eq_natDegree hb,Nat.cast_lt]
    omega
  choose f hf using lift
  let e := (degreeLTEquiv (ZMod 2) (n-m)).toEquiv
  have inj : Function.Injective (fun x : u => e (f x)) := by
    intro x x' he
    have hh := hf x
    rw [e.injective he,← hf x'] at hh
    exact Subtype.ext (sub_left_inj.mp hh)
  simpa [Fintype.card_fun,ZMod.card] using Fintype.card_le_of_injective _ inj

def loss (r : ℕ) := 4 * r^(4^r)

private theorem block_cost {r : ℕ} (hr : 0 < r) (j : ℕ) :
    (j+1)^r ≤ r^r * 2^j := by
  have a : j+1 ≤ r * (j/r+1) := by
    have b := Nat.mod_add_div j r
    have c := Nat.mod_lt j hr
    rw [mul_add,mul_one]
    omega
  have b : j/r+1 ≤ 2^(j/r) := Nat.lt_two_pow_self
  calc
    _ ≤ (r * 2^(j/r))^r := Nat.pow_le_pow_left (a.trans (Nat.mul_le_mul_left _ b)) _
    _ = r^r * 2^(j/r*r) := by rw [mul_pow,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self j r))

omit [CharP F 2] in
private theorem small_count (u : Finset (F[X])) (r : ℕ) :
    (u.filter fun x => x.natDegree < r).card ≤ 4^r := by
  let t := u.filter fun x => x.natDegree < r
  let e := (degreeLTEquiv F r).toEquiv
  let f (x : t) : degreeLT F r :=
    ⟨x.val,mem_degreeLT.mpr (degree_le_natDegree.trans_lt
       (Nat.cast_lt.mpr (Finset.mem_filter.mp x.property).2))⟩
  have hi : Function.Injective (fun x => e (f x)) :=
    fun _ _ h => Subtype.ext (congrArg (fun z : degreeLT F r => z.val) (e.injective h))
  simpa [t,Fintype.card_fun,Four.card] using Fintype.card_le_of_injective _ hi

omit [CharP F 2] [Fintype F] [Four F] in
private theorem count_weight [DecidableEq F] {p : F[X]} (hp : p ≠ 0) :
    ∑ x ∈ (normalizedFactors p).toFinset,
      (normalizedFactors p).count x * x.natDegree = p.natDegree := by
  have e := Finset.sum_multiset_map_count (normalizedFactors p) natDegree
  rw [← natDegree_multiset_prod _ (zero_notMem_normalizedFactors _),
    prod_normalizedFactors_eq hp,natDegree_normalize] at e
  simpa only [smul_eq_mul] using e.symm


omit [CharP F 2] in
private theorem choices [DecidableEq F] (u : Finset (F[X])) {p : F[X]}
    (hp : p ≠ 0) (hu : ∀ x ∈ u, x ∣ p) :
    u.card ≤ 4 * ∏ a ∈ (normalizedFactors p).toFinset, ((normalizedFactors p).count a + 1) := by
  let d := normalizedFactors p
  have sub (x : u) : normalizedFactors x.val ≤ d :=
    (dvd_iff_normalizedFactors_le_normalizedFactors
      (ne_zero_of_dvd_ne_zero hp (hu _ x.property)) hp).mp (hu _ x.property)
  let f (x : u) : F × (∀ a : d.toFinset, Fin (d.count a.val + 1)) :=
    (x.val.leadingCoeff,fun a => ⟨(normalizedFactors x.val).count a.val,
      Nat.lt_succ_of_le (Multiset.count_le_of_le _ (sub x))⟩)
  have hi : Function.Injective f := by
    intro x y he
    have h₁ : x.val.leadingCoeff = y.val.leadingCoeff := congrArg Prod.fst he
    have h₂ : normalizedFactors x.val = normalizedFactors y.val := by
      apply Multiset.ext'
      intro a
      by_cases ha : a ∈ d
      · exact congrArg (fun z => (z.2 ⟨a,Multiset.mem_toFinset.mpr ha⟩).val) he
      have hz (v : u) : (normalizedFactors v.val).count a = 0 :=
        Multiset.count_eq_zero_of_notMem (fun h => ha (Multiset.mem_of_le (sub v) h))
      rw [hz,hz]
    apply Subtype.ext
    exact (leadingCoeff_mul_prod_normalizedFactors _).symm.trans
      ((by rw [h₁,h₂] : C x.val.leadingCoeff * (normalizedFactors x.val).prod =
        C y.val.leadingCoeff * (normalizedFactors y.val).prod).trans
        (leadingCoeff_mul_prod_normalizedFactors _))
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_prod,Four.card,Fintype.card_pi] at h
  simp only [Fintype.card_fin] at h
  rw [← Finset.prod_attach]
  exact h

private theorem per_factor {r : ℕ} (hr : 0 < r) {d : ℕ} (hd : 0 < d) (j : ℕ) :
    (j+1)^r ≤ (if d < r then r^r else 1) * 2^(j*d) := by
  split
  · exact (block_cost hr j).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right j hd)))
  next h =>
    rw [one_mul]
    exact (Nat.pow_le_pow_left (show j+1 ≤ 2^j from Nat.lt_two_pow_self) r).trans
      (by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (le_of_not_gt h)))

/- The factor 4 pays for the leading coefficient. One fixed loss is
charged for each possible prime below degree r, never per occurrence. -/
omit [CharP F 2] in
theorem divisors (r : ℕ) (hr : 0 < r) {p : F[X]} (hp : p ≠ 0)
    (u : Finset (F[X])) (hu : ∀ x ∈ u, x ∣ p) :
    u.card ^ r ≤ (loss r)^r * 2^p.natDegree := by
  classical
  let m := normalizedFactors p
  let t := m.toFinset
  have fac : (∏ x ∈ t, (m.count x + 1)) ^ r ≤ (r^(4^r))^r * 2^p.natDegree := by
    rw [← Finset.prod_pow]
    calc
      _ ≤ ∏ x ∈ t, ((if x.natDegree < r then r^r else 1) * 2^(m.count x * x.natDegree)) := by
        apply Finset.prod_le_prod
        intro x hx
        have h := irreducible_of_normalized_factor x
          (Multiset.mem_toFinset.mp (show x ∈ (normalizedFactors p).toFinset from hx))
        exact per_factor hr (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible h)) _
      _ = (r^r)^((t.filter fun x => x.natDegree < r).card) * 2^p.natDegree := by
        rw [Finset.prod_mul_distrib,← Finset.prod_filter _ (fun _ => r^r),Finset.prod_const,
          Finset.prod_pow_eq_pow_sum,count_weight hp]
      _ ≤ _ := by
        rw [← pow_mul,← pow_mul,mul_comm r]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr
          (Nat.mul_le_mul_right _ (small_count t r)))
  exact (Nat.pow_le_pow_left (choices u hp hu) r).trans (by
    rw [loss,mul_pow,mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ fac)

theorem loss_pos {r : ℕ} (hr : 0 < r) : 0 < loss r := by
  unfold loss
  positivity

theorem norm_count {p : F[X]} {n r : ℕ} (hr : 0 < r) (u : Finset (F[X]))
    (h : ∀ c ∈ u, c * bar c = p ∧ c.degree < ↑n) :
    u.card^r ≤ (loss r)^r * 2^(n+n) := by
  by_cases hp : p = 0
  · have e : u.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      have e (c) (hc : c ∈ u) : c = 0 := by
        rcases mul_eq_zero.mp ((h c hc).1.trans hp) with g|g
        · exact g
        simpa using congrArg bar g
      exact fun a ha b hb => (e a ha).trans (e b hb).symm
    have := loss_pos hr
    exact (Nat.pow_le_pow_left e r).trans (by rw [one_pow]; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  by_cases ne : u.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp ne,zero_pow hr.ne']
  obtain ⟨c,hc⟩ := ne
  have hc' := h c hc
  have hd : p.natDegree ≤ n+n := by
    have d := congrArg degree hc'.1
    rw [degree_mul,bar_deg,degree_eq_natDegree hp] at d
    rw [← Nat.cast_le (α := WithBot ℕ),← d,Nat.cast_add]
    exact add_le_add hc'.2.le hc'.2.le
  exact (divisors r hr hp u (fun a ha => ⟨bar a,(h a ha).1.symm⟩)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd))

private theorem by_fibres {A B : Type} [DecidableEq B] (u : Finset A) (f : A → B)
    {r C : ℕ} (hr : 0 < r)
    (h : ∀ b ∈ u.image f, (u.filter fun a => f a = b).card ^ r ≤ C) :
    u.card^r ≤ C * (u.image f).card ^ r := by
  by_cases hu : u.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hu,zero_pow hr.ne']
  obtain ⟨b,hb,hm⟩ := Finset.exists_max_image (u.image f)
    (fun z => (u.filter fun a => f a = z).card) (hu.image _)
  refine (Nat.pow_le_pow_left (Finset.card_le_mul_card_image u _ hm) r).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (h b hb)

namespace Shell

variable {m n : ℕ} {q V : F[X]} {u : Finset (F[X] × F[X])}

omit [Fintype F] [Four F] in
theorem short {b : F[X] × F[X]} (h : Shell q V n b) : (tr b.1).degree < ↑n := by
  rw [tr,← CharTwo.sub_eq_add]
  exact (degree_sub_lt_left (bar_deg _).symm h.monic.ne_zero
    (h.monic.trans (bar_monic h.monic).symm)).trans_eq h.head

omit [Fintype F] [Four F] in
theorem minimum {b : F[X] × F[X]} (h : Shell q V n b) (hv : V.degree = ↑m) :
    m+m < n := by
  have he := (degree_le_of_dvd h.double h.nz).trans_lt h.short
  rw [sq,degree_mul,hv,← Nat.cast_add,Nat.cast_lt] at he
  exact he

variable [DecidableEq F]

theorem diagonals (hv : V.degree = ↑m) (fv : bar V = V) (h : ∀ b ∈ u, Shell q V n b) :
    (u.image Prod.fst).card ≤ 2^(n-m) * 2^(n-(m+m)) := by
  let a := u.image Prod.fst
  have e (x) (hx : x ∈ a) : ∃ c, Shell q V n (x,c) := by
    obtain ⟨⟨b,c⟩,hb,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨c,h _ hb⟩
  have et (x) (hx : x ∈ a.image tr) :
      bar x = x ∧ V^2 ∣ x ∧ x.degree < ↑n := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c,hc⟩ := e _ hz
    exact ⟨fixed_tr _,hc.double,hc.short⟩
  have bt : (a.image tr).card ≤ 2^(n-(m+m)) := by
    apply binary_bound (V := V^2) (by rw [sq,degree_mul,hv,Nat.cast_add]) (by rw [map_pow,fv])
    intro x hx y hy
    obtain ⟨fx,dx,lx⟩ := et x hx
    obtain ⟨fy,dy,ly⟩ := et y hy
    exact ⟨by rw [map_sub,fx,fy],dvd_sub dx dy,(degree_sub_le _ _).trans_lt (max_lt lx ly)⟩
  apply le_trans _ (Nat.mul_le_mul_left _ bt)
  apply Finset.card_le_mul_card_image
  intro b _
  apply binary_bound hv fv
  intro x hx y hy
  obtain ⟨hx,hxb⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hyb⟩ := Finset.mem_filter.mp hy
  obtain ⟨c,hc⟩ := e _ hx
  obtain ⟨d,hd⟩ := e _ hy
  have hxy : tr x = tr y := hxb.trans hyb.symm
  have dx : x.degree = ↑n := hc.head
  have dy : y.degree = ↑n := hd.head
  refine ⟨?_,?_,(degree_sub_lt_left (dx.trans dy.symm) hc.monic.ne_zero
    (hc.monic.trans hd.monic.symm)).trans_eq dx⟩
  · rw [tr,tr] at hxy
    rw [map_sub]
    have hzero : (x-y) + (bar x - bar y) = 0 := by linear_combination hxy
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hzero
  · simpa only [sub_sub_sub_cancel_right] using dvd_sub hc.residue hd.residue

theorem off_diagonal (h : ∀ b ∈ u, Shell q V n b) {r : ℕ} (hr : 0 < r)
    (a : F[X]) (ha : a ∈ u.image Prod.fst) :
    (u.filter fun b => b.1 = a).card ^ r ≤ (loss r)^r * 2^(n+n) := by
  obtain ⟨⟨a,c⟩,hc,rfl⟩ := Finset.mem_image.mp ha
  let t := u.filter fun b => b.1 = a
  have he : Set.InjOn Prod.snd (t : Set (F[X] × F[X])) := by
    intro x hx y hy e
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) e
  change t.card ^ r ≤ _
  rw [← Finset.card_image_of_injOn he]
  apply norm_count (p := c*bar c) hr
  intro x hx
  obtain ⟨⟨b,x⟩,hb,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hu,hab⟩ := Finset.mem_filter.mp hb
  change b = a at hab
  subst b
  refine ⟨?_,(h _ hu).tail⟩
  have e : (mat a x).det = (mat a c).det := (h _ hu).norm.trans (h _ hc).norm.symm
  rw [mat_det,mat_det] at e
  exact mul_left_cancel₀ X_ne_zero (add_left_cancel e)

omit [DecidableEq F] in
theorem count (hv : V.degree = ↑m) (fv : bar V = V) (h : ∀ b ∈ u, Shell q V n b)
    {r : ℕ} (hr : 0 < r) :
    (u.card * (2^m)^3)^r ≤ (loss r)^r * (2^n)^(2*r+2) := by
  classical
  by_cases hu : u.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hu,zero_pow hr.ne']
  obtain ⟨b,hb⟩ := hu
  have hm := (h _ hb).minimum hv
  let d := u.image Prod.fst
  have he : d.card * (2^m)^3 ≤ (2^n)^2 := by
    apply (Nat.mul_le_mul_right _ (diagonals hv fv h)).trans
    rw [← pow_add,← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_pow]
  calc
    _ ≤ ((loss r)^r * 2^(n+n) * d.card^r) * ((2^m)^3)^r :=
        Nat.mul_le_mul_right _ (by_fibres u Prod.fst hr (off_diagonal h hr))
    _ = (loss r)^r * 2^(n+n) * (d.card * (2^m)^3)^r := by rw [mul_pow,← mul_assoc]
    _ ≤ (loss r)^r * 2^(n+n) * ((2^n)^2)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
    _ = _ := by
      rw [mul_assoc,pow_add (2^n) (2*r),pow_mul (2^n) 2 r,mul_comm (2^(n+n)),
        pow_add,sq (2^n)]

end Shell

def Place.width (P : Place F) := P.d + P.d

def Place.size (P : Place F) := 2^P.width

def volume := 2^(height s)

/-- The simultaneous bound at exponent r, with no requirement on the
relative sizes of any levels. The choice r = 80 gives W4. -/
theorem returns (distinct : Function.Injective fun j => (s j).p)
    {i : D} {t r : ℕ} (ht : 0 < t) (hr : 0 < r)
    (u : Finset (List ((alphabet w inj).Letter i)))
    (ok : ∀ l ∈ u, l.length = t+t ∧ (alphabet w inj).Reduced l ∧
        (l.map (levels w inj s sep).tag).prod = 1) :
    (u.card * (volume s)^3)^r ≤ (loss r)^r * ((w i).size ^ t)^(2*r+2) := by
  classical
  have hi : Set.InjOn (coordinates w inj (i := i)) (↑u) := by
    intro l hl l' hl' e
    apply (alphabet w inj).reduced_inj (ok _ hl).2.1 (ok _ hl').2.1
      ((ok _ hl).1.trans (ok _ hl').1.symm)
    rw [← reconstruct w inj l,← reconstruct w inj l',e]
  rw [← Finset.card_image_of_injOn hi,Place.size,← pow_mul 2 (w i).width t,mul_comm (w i).width t]
  apply Shell.count (q := (w i).p^t) (mod_degree s) (mod_fixed s) _ hr
  intro b hb
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨len,red,ret⟩ := ok l hl
  exact reduced_return w inj s sep distinct ht len red ret


/-! ## Free reduction and the trace numerator -/
namespace Stack

structure Record (A : Type) where
  out : List A
  steps : List Bool
  erased : List A

variable {A : Type} (back : A → A)

def push (a : A) (r : Record A) : Record A :=
  ⟨a::r.out,true::r.steps,r.erased⟩

def pop (a : A) (r : Record A) : Record A :=
  ⟨r.out.tail,false::r.steps,a::r.erased⟩

def record [DecidableEq A] : List A → Record A
  | [] => ⟨[],[],[]⟩
  | a::l => let r := record l
            if r.out.head? = some (back a) then pop a r else push a r

def decode : List Bool → List A → List A → List A
  | [], _, _ => []
  | true::t, a::l, v => a :: decode t l v
  | false::t, l, a::v => a :: decode t (back a::l) v
  | _, _, _ => []

variable [DecidableEq A]

theorem roundtrip (l : List A) :
    decode back (record back l).steps (record back l).out (record back l).erased = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [record]
    split
    next e =>
      simp only [pop,decode]
      rw [List.cons_head?_tail e,ih]
    · simp only [push,decode,ih]

theorem size (l : List A) :
    (record back l).steps.length = l.length ∧
    (record back l).out.length + 2 * (record back l).erased.length = l.length := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    rw [record]
    split
    next e =>
      have hn : (record back l).out ≠ [] := by intro h; simp [h] at e
      have := List.length_pos_iff.mpr hn
      simp only [pop,List.length_cons,List.length_tail]
      omega
    · simp only [push,List.length_cons]
      omega

theorem multiplicity [Fintype A] (u : Finset (List A)) (m k : ℕ) (r : List A)
    (h : ∀ l ∈ u, l.length = m ∧ (record back l).out = r) (e : r.length + 2*k = m) :
    u.card ≤ 2^m * Fintype.card A ^ k := by
  have a (l : u) := h l.val l.property
  have sk (l : u) : (record back l.val).erased.length = k := by
    have he := (size back l.val).2
    rw [(a l).1,(a l).2] at he
    omega
  let f (l : u) : (Fin m → Bool) × (Fin k → A) :=
    (Equiv.vectorEquivFin _ _ ⟨(record back l.val).steps,(size back l.val).1.trans (a l).1⟩,
     Equiv.vectorEquivFin _ _ ⟨(record back l.val).erased,sk l⟩)
  have hi : Function.Injective f := by
    intro x y he
    have h₁ : (record back x.val).steps = (record back y.val).steps :=
      congrArg (fun z : List.Vector Bool m => z.val)
        ((Equiv.vectorEquivFin Bool m).injective (congrArg Prod.fst he))
    have h₂ : (record back x.val).erased = (record back y.val).erased :=
      congrArg (fun z : List.Vector A k => z.val)
        ((Equiv.vectorEquivFin A k).injective (congrArg Prod.snd he))
    apply Subtype.ext
    conv_lhs => rw [← roundtrip back x.val]
    rw [h₁,h₂,(a x).2,← (a y).2,roundtrip]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hi


theorem reduced (l : List A) :
    (record back l).out.IsChain (fun a b => b ≠ back a) := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a l ih =>
    rw [record]
    split
    · exact ih.tail
    next e =>
      apply ih.cons
      rintro b hb rfl
      exact e hb

theorem label {G : Type} [Monoid G] (tag : A → G)
    (inv : ∀ a, tag a * tag (back a) = 1) (l : List A) :
    ((record back l).out.map tag).prod = (l.map tag).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [record,List.map_cons,List.prod_cons,← ih]
    split
    next e =>
      obtain ⟨v,hv⟩ := List.head?_eq_some_iff.mp e
      simp only [pop,hv,List.tail_cons,List.map_cons,List.prod_cons,← mul_assoc,inv,one_mul]
    · rfl

end Stack

theorem directions_card (i : D) :
    Nat.card ((alphabet w inj).Letter i) = (w i).size+1 := by
  let : Fintype ((alphabet w inj).k i) := (w i).finite
  rw [Alphabet.directions_card,Nat.card_eq_fintype_card]
  exact congrArg (·+1) (w i).card

instance letterFinite {i : D} : Finite ((alphabet w inj).Letter i) :=
  Nat.finite_of_card_ne_zero (by rw [directions_card]; omega)


private theorem slice_bound {Q B L t r u v : ℕ} (hQ : 0 < Q)
    (hr : 0 < r) (large : B^3 ≤ Q^L) (ht : t ≤ L)
    (hu : u ≤ (2^(L+L) * (Q+1)^(L-t)) * v)
    (hv : t = 0 → v ≤ 1)
    (hv' : 0 < t → (v * B^3)^r ≤ (loss r)^r * (Q^t)^(2*r+2)) :
    (u * B^3)^r ≤ (2^(L+L) * loss r * (Q+1)^(L+L))^r * Q^(2*L) := by
  have q : 0 < Q+1 := by omega
  have le : Q ≤ Q+1 := Nat.le_succ _
  have bound : ((Q+1)^(L-t) * (v * B^3))^r ≤
      (loss r * (Q+1)^(L+L))^r * Q^(2*L) := by
    rcases Nat.eq_zero_or_pos t with h|h
    · subst t
      rw [Nat.sub_zero]
      have e : v * B^3 ≤ loss r * (Q+1)^L :=
        Nat.mul_le_mul ((hv rfl).trans (loss_pos hr)) (large.trans (Nat.pow_le_pow_left le L))
      apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ e) _)
      rw [mul_left_comm,pow_add]
      exact Nat.le_mul_of_pos_right _ (pow_pos hQ _)
    have e : (Q^t)^(2*r+2) ≤ ((Q+1)^(t+t))^r * Q^(2*L) := by
      rw [pow_add,← pow_mul,← pow_mul,← pow_mul]
      have e' : t*(2*r) = (t+t)*r := by ring
      rw [e']
      exact Nat.mul_le_mul (Nat.pow_le_pow_left le _) (Nat.pow_le_pow_right hQ (by omega))
    rw [mul_pow]
    apply le_trans (Nat.mul_le_mul_left _ ((hv' h).trans (Nat.mul_le_mul_left _ e)))
    rw [← mul_assoc _ _ (Q^(2*L)),← mul_pow,← mul_assoc,← mul_pow,
      mul_left_comm _ (loss r),← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right q (by omega))) _)
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hu) _)
  rw [mul_assoc _ v,mul_assoc, mul_pow, mul_assoc (2^(L+L)),mul_pow (2^(L+L)),
    mul_assoc]
  exact Nat.mul_le_mul_left _ bound

theorem all_returns (distinct : Function.Injective fun j => (s j).p)
    {i : D} {L r : ℕ} (hr : 0 < r) (large : (volume s)^3 ≤ (w i).size^L)
    (u : Finset (List ((alphabet w inj).Letter i)))
    (ok : ∀ l ∈ u, l.length = L+L ∧ (l.map (levels w inj s sep).tag).prod = 1) :
    (u.card * (volume s)^3)^r ≤
      (2^(3*L) * loss r * ((w i).size+1)^(L+L))^r * (w i).size^(2*L) := by
  classical
  let P := alphabet w inj
  let T := levels w inj s sep
  let A := P.Letter i
  let : Fintype A := Fintype.ofFinite _
  let out (l : List A) := (Stack.record P.back l).out
  let index (l : List A) := (out l).length / 2
  have he (l) (hl : l ∈ u) : index l ≤ L ∧ (out l).length = index l + index l := by
    have e := (Stack.size P.back l).2
    rw [(ok l hl).1] at e
    unfold index out
    omega
  have hQ : 0 < (w i).size := by unfold Place.size; positivity
  let cut (t : ℕ) := u.filter fun l => index l = t
  have b (t) (ht : t ≤ L) : ((cut t).card * (volume s)^3)^r ≤
      (2^(L+L) * loss r * ((w i).size+1)^(L+L))^r * (w i).size^(2*L) := by
    have hy (l) (hl : l ∈ cut t) : l ∈ u ∧ (out l).length = t+t := by
      obtain ⟨hu,hi⟩ := Finset.mem_filter.mp hl
      exact ⟨hu,by rw [← hi]; exact (he l hu).2⟩
    let v := (cut t).image out
    have hv (y) (h : y ∈ v) : y.length = t+t ∧ P.Reduced y ∧ (y.map T.tag).prod = 1 := by
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
      refine ⟨(hy l hl).2,Stack.reduced _ _,?_⟩
      exact (Stack.label P.back T.tag (fun a : A => T.step_back a) l).trans (ok l (hy l hl).1).2
    apply slice_bound (v := v.card) hQ hr large ht
    · apply Finset.card_le_mul_card_image
      intro y h
      have cA : Fintype.card A = (w i).size+1 :=
        (Fintype.card_eq_nat_card).trans (directions_card w inj i)
      rw [← cA]
      apply Stack.multiplicity (back := P.back) _ (L+L) (L-t) y
      · intro l hl
        obtain ⟨hu,hout⟩ := Finset.mem_filter.mp hl
        exact ⟨(ok l (hy _ hu).1).1,hout⟩
      rw [(hv y h).1]
      omega
    · intro hz
      apply Finset.card_le_one.mpr
      have z (y) (h : y ∈ v) : y = [] := List.length_eq_zero_iff.mp (by rw [(hv _ h).1,hz])
      exact fun a ha b hb => (z _ ha).trans (z _ hb).symm
    exact fun h => returns w inj s sep distinct h hr v hv
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image (Finset.range (L+1)) (fun j => (cut j).card)
    (by simp)
  have c : u.card ≤ 2^L * (cut t).card := by
    calc
      _ ≤ (cut t).card * (Finset.range (L+1)).card :=
        Finset.card_le_mul_card_image_of_maps_to (f := index)
          (fun l h => Finset.mem_range.mpr (Nat.lt_succ_of_le (he _ h).1)) _ hmax
      _ ≤ _ := by
        rw [Finset.card_range,mul_comm]
        exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ c) _)
  rw [mul_assoc,mul_pow]
  refine (Nat.mul_le_mul_left _ (b t (Nat.le_of_lt_succ (Finset.mem_range.mp ht)))).trans ?_
  rw [← mul_assoc,← mul_pow,← mul_assoc,← mul_assoc,← pow_add,show L+(L+L) = 3*L by omega]

/-- H absorbs the bounded loss of using differences of translates in
place of a spectral decomposition. It can be fixed before any levels. -/
def threshold (H s₀ : ℕ) := (8 * loss 80 * (2*H)^s₀)^20

theorem length_choice {A m : ℕ} (hm : 0 < m) (ha : m ≤ 2*A) :
    ∃ L : ℕ, 0 < L ∧ ((2:ℕ)^A)^3 ≤ (2^m)^L ∧ (2^m)^L ≤ (2^A)^5 := by
  refine ⟨3*A/m+1,Nat.succ_pos _,?_,?_⟩
  · rw [← pow_mul,← pow_mul]
    have e := Nat.mod_lt (3*A) hm
    have f := Nat.div_add_mod (3*A) m
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_add,mul_one]
    omega
  rw [← pow_mul,← pow_mul]
  have f := Nat.div_add_mod (3*A) m
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_add,mul_one]
  omega

private theorem absorb {Q B L H N O R s₀ c₀ : ℕ} (hL : 0 < L)
    (q : (8 * c₀ * (2*H)^s₀)^20 ≤ Q)
    (bl : Q^L ≤ B^5) (bo : B ≤ 2^s₀ * O)
    (r : (R * B^3)^80 ≤ (2^(3*L) * c₀ * N)^80 * Q^(2*L)) :
    (H^s₀ * R * B^3)^8 * Q^L ≤ (O * N)^8 := by
  have c : (2^(3*L) * c₀ * (2*H)^s₀)^80 ≤ Q^(4*L) := by
    have hu : 2^(3*L) * c₀ * (2*H)^s₀ ≤ (8 * c₀ * (2*H)^s₀)^L := by
      rw [pow_mul,mul_pow (8*c₀) _ L,mul_pow 8 c₀ L]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.le_self_pow hL.ne' _))
        (Nat.le_self_pow hL.ne' _)
    apply (Nat.pow_le_pow_left hu 80).trans
    apply le_trans _ (Nat.pow_le_pow_left q _)
    rw [← pow_mul,← pow_mul]
    exact le_of_eq (congrArg (fun n => (8 * c₀ * (2*H)^s₀)^n) (by omega))
  have p : (2^(3*L) * c₀ * (2*H)^s₀)^80 * Q^(2*L) * (Q^L)^10 ≤ B^80 := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c))
    rw [← pow_add,← pow_mul Q L,← pow_add,show 4*L+2*L+L*10 = L*16 by omega,pow_mul]
    exact (Nat.pow_le_pow_left bl 16).trans_eq (by rw [← pow_mul])
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by decide : 0 < (2:ℕ)) (s₀*8))
  rw [pow_mul 2 s₀ 8,← mul_assoc,← mul_pow,← mul_pow,← mul_assoc (2^s₀) O N]
  apply (Nat.pow_le_pow_iff_left (n := 10) (by decide)).mp
  rw [mul_pow _ (Q^L),← pow_mul _ 8 10,← pow_mul _ 8 10]
  rw [show 8*10 = (80 : ℕ) by decide]
  calc
    _ = ((2*H)^s₀)^80 * (R * B^3)^80 * (Q^L)^10 := by
        rw [← mul_pow, mul_pow 2 H s₀]
        simp only [mul_assoc,mul_left_comm,mul_comm]
    _ ≤ ((2*H)^s₀)^80 * ((2^(3*L) * c₀ * N)^80 * Q^(2*L)) * (Q^L)^10 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ r)
    _ = ((2^(3*L) * c₀ * (2*H)^s₀)^80 * Q^(2*L) * (Q^L)^10) * N^80 := by
        simp only [mul_pow]
        simp only [mul_assoc,mul_left_comm,mul_comm]
    _ ≤ (B*N)^80 := by rw [mul_pow B N]; exact Nat.mul_le_mul_right _ p
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ bo) _


abbrev Direct := ∀ j, Norm.SL (s j).k
abbrev Diagonals := ∀ j, (s j).kˣ

omit [Four F] [Fintype F] in
theorem size_direct :
    Nat.card (Direct s) ≤ (volume s)^3 ∧
    volume s ≤ 2^(Fintype.card S) * Nat.card (Diagonals s) := by
  have bv : volume s = ∏ j, Nat.card (s j).k := by
    simp only [Nat.card_eq_fintype_card,Place.card,Finset.prod_pow_eq_pow_sum,volume,height]
  rw [bv,← Finset.prod_pow,← Finset.card_univ,← Finset.prod_const]
  unfold Direct Diagonals Norm.SL
  rw [Nat.card_pi,Nat.card_pi,← Finset.prod_mul_distrib]
  constructor
  · apply Finset.prod_le_prod
    intro j _
    rw [Frame.card,pow_succ' (Nat.card (s j).k) 2]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  apply Finset.prod_le_prod
  intro j _
  rw [Nat.card_units]
  have h : 1 < Nat.card (s j).k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  omega

theorem trace_numerator (distinct : Function.Injective fun j => (s j).p)
    {H : ℕ} {i : D} (q : threshold H (Fintype.card S) ≤ (w i).size)
    (degrees : (w i).width ≤ 2 * height s) :
    ∃ L : ℕ, 0 < L ∧ ∀ u : Finset (List ((alphabet w inj).Letter i)),
      (∀ l ∈ u, l.length = L+L ∧ (l.map (levels w inj s sep).tag).prod = 1) →
      (H^Fintype.card S * u.card * Nat.card (Direct s))^8 * (w i).size^L ≤
        (Nat.card (Diagonals s) * ((w i).size+1)^(L+L))^8 := by
  obtain ⟨L,hL,bl,bh⟩ := length_choice (by have := (w i).pos; unfold Place.width; omega) degrees
  refine ⟨L,hL,fun u h => ?_⟩
  have e := all_returns w inj s sep distinct (r := 80) (by decide) bl u h
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (size_direct s).1) _)) (absorb hL q bh (size_direct s).2 e)


/-! ## The counting-measure argument over the rationals

A left translate commutes with every raw right-walk operator. We work
with the unnormalized sum to keep both the trace and the multiplicity
as literal counts.
-/
namespace Counting

variable {G : Type} [Group G] {A : Type}

abbrev Action (G : Type) := Module.End ℚ (G → ℚ)

def left : G →* Action G where
  toFun a :=
    { toFun f := fun x => f (a⁻¹*x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext x
    change f ((1:G)⁻¹*x) = f x
    simp
  map_mul' a b := by
    apply LinearMap.ext
    intro f
    funext x
    change f ((a*b)⁻¹*x) = f (b⁻¹*(a⁻¹*x))
    rw [_root_.mul_inv_rev,mul_assoc]

theorem left_apply (a : G) (f : G → ℚ) (x : G) : left a f x = f (a⁻¹*x) := rfl

theorem left_left (a b : G) (f : G → ℚ) : left a (left b f) = left (a*b) f := by
  rw [map_mul]; rfl

def walk [Fintype A] (tag : A → G) : Action G where
  toFun f := fun x => ∑ a, f (x * tag a)
  map_add' f g := by ext x; simp only [Pi.add_apply,Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    simp only [RingHom.id_apply,Pi.smul_apply,Finset.smul_sum]

theorem walk_apply [Fintype A] (tag : A → G) (f : G → ℚ) (x : G) :
    walk tag f x = ∑ a, f (x * tag a) := rfl

def Homogeneous (T : Action G) : Prop := ∀ g f, T (left g f) = left g (T f)

theorem walks [Fintype A] (tag : A → G) : Homogeneous (walk tag) := by
  intro g f
  funext x
  simp only [left_apply,walk_apply,mul_assoc]

theorem Homogeneous.power {T : Action G} (h : Homogeneous T) (n : ℕ) : Homogeneous (T^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ _ => rfl
  | succ n ih =>
    intro g f
    rw [pow_succ',Module.End.mul_apply,ih,h,Module.End.mul_apply]

section
variable {X' : Type} [Fintype X']

def energy (f : X' → ℚ) := f ⬝ᵥ f

theorem nonneg (f : X' → ℚ) : 0 ≤ energy f :=
  Finset.sum_nonneg (fun x _ => mul_self_nonneg (f x))

@[simp] theorem energy_zero : energy (0 : X' → ℚ) = 0 := by simp [energy]

theorem positive {f : X' → ℚ} (h : f ≠ 0) : 0 < energy f := by
  by_contra! e
  have z := le_antisymm e (nonneg f)
  apply h
  funext x
  have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (f i)).mp z x
    (Finset.mem_univ x)
  exact mul_self_eq_zero.mp a

theorem cauchy (f g : X' → ℚ) : (f ⬝ᵥ g)^2 ≤ energy f * energy g := by
  simpa only [energy,dotProduct,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g

theorem energy_smul (c : ℚ) (f : X' → ℚ) : energy (c • f) = c^2 * energy f := by
  rw [energy,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,energy,mul_assoc]

theorem energy_pair (v w : X' → ℚ) :
    energy (v+w) + energy (v-w) = 2 * (energy v + energy w) := by
  simp only [energy,add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub]
  ring

theorem energy_add (v w : X' → ℚ) :
    energy (v+w) ≤ 2 * (energy v + energy w) := by
  rw [← energy_pair]
  exact le_add_of_nonneg_right (nonneg _)

theorem energy_sub (v w : X' → ℚ) :
    energy (v-w) ≤ 2 * (energy v + energy w) := by
  rw [← energy_pair]
  exact le_add_of_nonneg_left (nonneg _)

end

variable [Fintype G]

theorem isometry (a : G) (v w : G → ℚ) :
    left a v ⬝ᵥ left a w = v ⬝ᵥ w :=
  Equiv.sum_comp (Equiv.mulLeft a⁻¹) (fun x => v x * w x)

@[simp] theorem translate (a : G) (v : G → ℚ) : energy (left a v) = energy v :=
  isometry a v v

def Symmetric (T : Action G) : Prop := ∀ f g, T f ⬝ᵥ g = f ⬝ᵥ T g

theorem symmetry [Fintype A] (tag : A → G) (back : A → A)
    (hinv : Function.Involutive back) (inv : ∀ a, tag a * tag (back a) = 1) :
    Symmetric (walk tag) := by
  intro f g
  simp only [dotProduct,walk_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset A))]
  apply Fintype.sum_bijective back hinv.bijective
  intro a
  apply Fintype.sum_equiv (Equiv.mulRight (tag a))
  intro x
  simp only [Equiv.coe_mulRight,mul_assoc,inv,mul_one]

omit [Group G] in
theorem Symmetric.power {T : Action G} (h : Symmetric T) (n : ℕ) : Symmetric (T^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ _ => rfl
  | succ n ih =>
    intro f g
    rw [pow_succ',Module.End.mul_apply,h,ih,← Module.End.mul_apply,← pow_succ,← pow_succ']

omit [Group G] in
theorem Symmetric.iterate {T : Action G} (h : Symmetric T)
    {v : G → ℚ} {z : ℚ} (hz : 0 < z) (hv : v ≠ 0)
    (he : z * energy v ≤ energy (T v)) (n : ℕ) :
    z^n * energy v ≤ energy ((T^n) v) := by
  let y (k : ℕ) := energy ((T^k) v)
  have c (k : ℕ) : (y (k+1))^2 ≤ y k * y (k+2) := by
    have u := cauchy ((T^k) v) ((T^(k+2)) v)
    have e : (T^k) v ⬝ᵥ (T^(k+2)) v = y (k+1) := by
      rw [pow_succ' T (k+1),Module.End.mul_apply,← h]
      change _ = _ ⬝ᵥ _
      rw [← Module.End.mul_apply,← pow_succ']
    rw [e] at u
    exact u
  have key (k : ℕ) : z^k * energy v ≤ y k ∧ z * y k ≤ y (k+1) := by
    induction k with
    | zero =>
      simp only [y,pow_zero,Module.End.one_apply,one_mul]
      exact ⟨le_rfl,he⟩
    | succ k ih =>
      have hy := lt_of_lt_of_le (mul_pos (pow_pos hz k) (positive hv)) ih.1
      constructor
      · rw [pow_succ',mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left ih.1 hz.le) ih.2
      apply le_of_mul_le_mul_left _ hy
      rw [← mul_assoc,mul_comm (y k)]
      exact (mul_le_mul_of_nonneg_right ih.2 (nonneg _)).trans (by rw [← sq]; exact c k)
  exact (key n).1

omit [Group G] in
theorem bessel {I : Type} [Fintype I] {u : I → G → ℚ} {e : ℚ} (he : 0 < e)
    (norm : ∀ i, energy (u i) = e) (orth : ∀ i j, i ≠ j → u i ⬝ᵥ u j = 0)
    (g : G → ℚ) : (∑ i, (u i ⬝ᵥ g)^2) ≤ e * energy g := by
  classical
  let p := ∑ i, (u i ⬝ᵥ g) • u i
  have h (i : I) : u i ⬝ᵥ p = (u i ⬝ᵥ g) * e := by
    rw [show p = ∑ i, (u i ⬝ᵥ g) • u i from rfl,dotProduct_sum,Finset.sum_eq_single i]
    · rw [dotProduct_smul,smul_eq_mul,← energy,norm]
    · intro j _ hji
      rw [dotProduct_smul,orth _ _ (Ne.symm hji),smul_zero]
    simp
  have a : p ⬝ᵥ g = ∑ i, (u i ⬝ᵥ g)^2 := by
    simp only [p,sum_dotProduct,smul_dotProduct,smul_eq_mul,sq]
  have b : p ⬝ᵥ p = (∑ i, (u i ⬝ᵥ g)^2) * e := by
    conv_lhs => lhs; unfold p
    simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul,h,Finset.sum_mul,sq,mul_assoc]
  have z := nonneg (e • g - p)
  rw [energy,sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_dotProduct,dotProduct_smul,dotProduct_comm g p,a,b,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at z
  apply le_of_mul_le_mul_left _ he
  rw [energy]
  linarith only [z]

def paths [Fintype A] [DecidableEq A] : ℕ → Finset (List A)
  | 0 => {[]}
  | n+1 => (Finset.univ ×ˢ paths n).image (fun x : A × List A => x.1 :: x.2)

theorem paths_len [Fintype A] [DecidableEq A] {n : ℕ} {l : List A} (h : l ∈ paths n) :
    l.length = n := by
  induction n generalizing l with
  | zero => simp [paths] at h; rw [h]; rfl
  | succ n ih =>
    rw [paths] at h
    obtain ⟨⟨a,l⟩,hl,rfl⟩ := Finset.mem_image.mp h
    exact congrArg Nat.succ (ih (Finset.mem_product.mp hl).2)

omit [Fintype G] in
theorem path_sum [Fintype A] [DecidableEq A] (tag : A → G)
    (f : G → ℚ) (x : G) (n : ℕ) :
    (walk tag ^ n) f x = ∑ l ∈ paths n, f (x * (l.map tag).prod) := by
  induction n generalizing x with
  | zero => simp [paths]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,walk_apply,paths,Finset.sum_image,Finset.sum_product]
    · simp only [ih,List.map_cons,List.prod_cons,mul_assoc]
    rintro ⟨a,l⟩ _ ⟨b,m⟩ _ e
    simp at e
    exact Prod.ext e.1 e.2

def returning [Fintype A] [DecidableEq A] [DecidableEq G] (tag : A → G) (n : ℕ) :=
  (paths n).filter fun l => (l.map tag).prod = 1

theorem trace [Fintype A] [DecidableEq A] [DecidableEq G] (tag : A → G)
    (h : Symmetric (walk tag)) (x : G) (n : ℕ) :
    energy ((walk tag ^ n) (Pi.single x 1)) = ((returning tag (n+n)).card : ℚ) := by
  rw [energy,h.power n,← Module.End.mul_apply,← pow_add,dotProduct_comm,dotProduct_single,
    mul_one,path_sum]
  simp only [Pi.single_apply,mul_eq_left,returning,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one]

theorem orbit [Fintype A] [DecidableEq A] [DecidableEq G] (tag : A → G)
    (h : Symmetric (walk tag)) (n : ℕ) {I : Type} [Fintype I] (v : G → ℚ)
    (hv : v ≠ 0) (d : I → G) (o : ∀ i j, i ≠ j → left (d i) v ⬝ᵥ left (d j) v = 0) :
    (Fintype.card I : ℚ) * energy ((walk tag ^ n) v) ≤
      energy v * (returning tag (n+n)).card * Fintype.card G := by
  let T := walk tag ^ n
  have bound (x : G) : (∑ i, (T (left (d i) v) x)^2) ≤
      energy v * (returning tag (n+n)).card := by
    have e := bessel (positive hv) (fun i => translate (d i) v) o (T (Pi.single x 1))
    rw [trace tag h x n] at e
    simpa only [T,← h.power n _ _,dotProduct_single,mul_one] using e
  have eq (f : G → ℚ) : (∑ x, (f x)^2) = energy f := by simp only [energy,dotProduct,sq]
  have b := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  rw [Finset.sum_comm] at b
  simp only [eq,T,(walks tag).power n _ _,translate,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at b
  rwa [mul_comm _ (Fintype.card G : ℚ)]

/-- A nonzero test vector for a lower bound on the squared norm ratio.
The multiplier c permits an explicit bounded loss per factor. -/
structure Witness (T : Action G) (z c : ℚ) (v : G → ℚ) : Prop where
  nz : v ≠ 0
  lower : z * energy v ≤ c * energy (T v)

variable {T : Action G} {v : G → ℚ} {z c : ℚ}

omit [Group G] in
theorem Witness.select (h : Witness T z c v) (a b : G → ℚ) {m : ℚ} (hm : 0 < m)
    (e : energy a + energy b = m * energy v)
    (e' : energy (T a) + energy (T b) = m * energy (T v)) :
    Witness T z c a ∨ Witness T z c b := by
  have p : 0 < energy a + energy b := e.symm ▸ mul_pos hm (positive h.nz)
  have le : z * energy a + z * energy b ≤ c * energy (T a) + c * energy (T b) := by
    rw [← mul_add,← mul_add,e,e',mul_left_comm _ m,mul_left_comm c m]
    exact mul_le_mul_of_nonneg_left h.lower hm.le
  by_cases ha : a = 0
  · subst a
    simp only [energy_zero,map_zero,mul_zero,zero_add] at le p
    exact Or.inr ⟨by intro hb; simp [hb] at p,le⟩
  by_cases hb : b = 0
  · subst b
    simp only [energy_zero,map_zero,mul_zero,add_zero] at le
    exact Or.inl ⟨ha,le⟩
  by_cases h₁ : z * energy a ≤ c * energy (T a)
  · exact Or.inl ⟨ha,h₁⟩
  exact Or.inr ⟨hb,by linarith only [le,h₁]⟩

theorem Witness.bisect (h : Witness T z c v) (t : Homogeneous T) (g : G) :
    Witness T z c (v + left g v) ∨ Witness T z c (v - left g v) := by
  apply h.select _ _ (show (0 : ℚ) < 4 by decide)
  · rw [energy_pair,translate]; ring
  rw [map_add,map_sub,t,energy_pair,translate]; ring

def Sign (g : G) (v : G → ℚ) := left g v = v ∨ left g v = -v

omit [Fintype G] in
theorem sign_add {g h : G} (comm : g*h = h*g) (sg : Sign g v) :
    Sign g (v + left h v) ∧ Sign g (v - left h v) := by
  unfold Sign
  rw [map_add,map_sub,left_left,comm,← left_left]
  rcases sg with e|e
  · simp [e]
  simp only [e,map_neg,neg_add,neg_sub]
  constructor
  · exact Or.inr True.intro
  right; abel

theorem refine_signs {P : (G → ℚ) → Prop} (t : Homogeneous T) (U : Finset G)
    (comm : ∀ g ∈ U, ∀ h ∈ U, g*h = h*g) (inv : ∀ g ∈ U, g*g = 1)
    (stable : ∀ g ∈ U, ∀ f, P f → P (f + left g f) ∧ P (f - left g f))
    (h : Witness T z c v) (hv : P v) :
    ∃ w, Witness T z c w ∧ P w ∧ ∀ g ∈ U, Sign g w := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨v,h,hv,by simp⟩
  | @insert a U _ ih =>
    obtain ⟨w,hw,pw,sw⟩ := ih
      (fun g hg b hb => comm g (Finset.mem_insert_of_mem hg) b (Finset.mem_insert_of_mem hb))
      (fun g hg => inv g (Finset.mem_insert_of_mem hg))
      (fun g hg => stable g (Finset.mem_insert_of_mem hg))
    have ha : a ∈ insert a U := Finset.mem_insert_self _ _
    have one : left a (left a w) = w := by rw [left_left,inv a ha,map_one]; rfl
    have both (g) (hg : g ∈ U) :=
      sign_add (comm g (Finset.mem_insert_of_mem hg) a ha) (sw g hg)
    rcases hw.bisect t a with f|f
    · refine ⟨_,f,(stable a ha _ pw).1,?_⟩
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl|e
      · exact Or.inl (by rw [map_add,one,add_comm])
      exact (both g e).1
    refine ⟨_,f,(stable a ha _ pw).2,?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|e
    · exact Or.inr (by rw [map_sub,one,neg_sub])
    exact (both g e).2


/-- Vanishing of the sum along one entire coordinate. -/
def Dark {K : Type} [Group K] [Fintype K] (σ : K →* G) (f : G → ℚ) :=
  ∑ g : K, left (σ g) f = 0

def Preserves {K : Type} [Group K] (σ : K →* G) (P : (G → ℚ) → Prop) : Prop :=
  ∀ g f, P f → P (left (σ g) f) ∧ P (f + left (σ g) f) ∧ P (f - left (σ g) f)

section
variable {K J : Type} [Group K] [Group J] {σ : K →* G} {ρ : J →* G}
  {P Q : (G → ℚ) → Prop}

omit [Fintype G] in
theorem Preserves.and (p : Preserves σ P) (q : Preserves σ Q) :
    Preserves σ (fun f => P f ∧ Q f) := by
  intro g f h
  have a := p g f h.1
  have b := q g f h.2
  exact ⟨⟨a.1,b.1⟩,⟨a.2.1,b.2.1⟩,a.2.2,b.2.2⟩

omit [Fintype G] in
theorem preserves_anti {a : G} (comm : ∀ g, a * σ g = σ g * a) :
    Preserves σ (fun f => left a f = -f) := by
  intro g f e
  have u : left a (left (σ g) f) = -left (σ g) f := by
    rw [left_left,comm,← left_left,e,map_neg]
  refine ⟨u,by dsimp only; rw [map_add,e,u,neg_add],?_⟩
  dsimp only
  rw [map_sub,e,u,neg_sub]
  abel

omit [Fintype G] in
theorem preserves_sign {a : G} (comm : ∀ g, a * σ g = σ g * a) :
    Preserves σ (Sign a) := by
  intro g f e
  refine ⟨?_,sign_add (comm g) e⟩
  unfold Sign
  rw [left_left,comm,← left_left]
  rcases e with e|e <;> simp [e]

variable [Fintype J]

omit [Fintype G] in
theorem preserves_dark (comm : ∀ b g, ρ b * σ g = σ g * ρ b) :
    Preserves σ (Dark ρ) := by
  intro g f e
  unfold Dark at *
  have u : ∑ b : J, left (ρ b) (left (σ g) f) = 0 := by
    simp only [left_left,comm]
    simp only [← left_left,← map_sum,e,map_zero]
  exact ⟨u,by simp only [map_add,Finset.sum_add_distrib,u,e,add_zero],
    by simp only [map_sub,Finset.sum_sub_distrib,u,e,sub_zero]⟩

omit [Fintype G] in
theorem Dark.via (t : Homogeneous T) (h : Dark ρ v) : Dark ρ (T v) := by
  unfold Dark at *
  simp only [← t _ _,← map_sum,h,map_zero]

theorem Dark.moves (h : Dark ρ v) : ∃ g, energy v ≤ energy (v - left (ρ g) v) := by
  have b : ∃ g, v ⬝ᵥ left (ρ g) v ≤ 0 := by
    by_contra! e
    have u := Finset.sum_pos (s := Finset.univ) (fun g _ => e g) Finset.univ_nonempty
    rw [← dotProduct_sum,h,dotProduct_zero] at u
    exact lt_irrefl _ u
  obtain ⟨g,hg⟩ := b
  use g
  rw [energy,energy,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_comm (left (ρ g) v) v,isometry]
  linarith only [hg,show 0 ≤ v ⬝ᵥ v from nonneg v]

def movement (v : G → ℚ) (a : G) := energy (v - left a v)

theorem movement_mul (v : G → ℚ) (a b : G) :
    movement v (a*b) ≤ 2 * (movement v a + movement v b) := by
  have e : v - left (a*b) v = (v - left a v) + left a (v - left b v) := by
    rw [map_sub,left_left,sub_add_sub_cancel]
  unfold movement
  rw [e]
  exact (energy_add _ _).trans_eq (by rw [translate])

end

open Norm

section
variable {K : Type} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem up_mul (x y : K) : up x * up y = up (x+y) := by
  apply Subtype.ext
  change !![(↑(1 : Kˣ) : K),x;0,↑(1 : Kˣ)⁻¹] *
    !![(↑(1 : Kˣ) : K),y;0,↑(1 : Kˣ)⁻¹] =
    !![(↑(1 : Kˣ) : K),x+y;0,↑(1 : Kˣ)⁻¹]
  simp [add_comm]

theorem up_inv (x : K) : up x * up x = 1 := by
  rw [up_mul,CharTwo.add_self_eq_zero,up_zero]

omit [CharP K 2] in
theorem scale (u : Kˣ) (x : K) : up ((u:K)^2*x) * diag u = diag u * up x := by
  rw [up_diag]
  apply Subtype.ext
  change !![(u:K),(u:K)^2*x*↑u⁻¹;0,↑u⁻¹] =
    !![(u:K),0;0,↑u⁻¹] * !![(↑(1 : Kˣ) : K),x;0,↑(1 : Kˣ)⁻¹]
  simp [sq,mul_right_comm]

theorem triangle (u : Kˣ) :
    up (u:K) * Frame.basis (some (↑u⁻¹:K)) * up (u:K) = diag u * flip K := by
  apply Subtype.ext
  change !![(↑(1 : Kˣ) : K),(u:K);0,↑(1 : Kˣ)⁻¹] * !![(1:K),0;↑u⁻¹,1] *
      !![(↑(1 : Kˣ) : K),(u:K);0,↑(1 : Kˣ)⁻¹] =
    !![(u:K),0;0,↑u⁻¹] * !![(0:K),-1;1,0]
  simp [CharTwo.neg_eq,CharTwo.add_self_eq_zero]

theorem opposite (x : K) : Frame.basis (some x) = flip K * up x * (flip K)⁻¹ := by
  have h : flip K * flip K = 1 := Norm.flip_sq
  apply mul_left_cancel (a := flip K)
  rw [Norm.cell,← mul_assoc,← mul_assoc,h,one_mul,inv_eq_of_mul_eq_one_right h]

theorem detects {σ : SL K →* G} [Fintype (SL K)] (hv : Dark σ v) (ne : v ≠ 0) :
    ∃ (g : SL K) (x : K), energy v ≤ 256 * movement v (σ (g * up x * g⁻¹)) := by
  by_contra! no
  let a (g : SL K) := movement v (σ g)
  let b := energy v / 256
  have bp : 0 < b := div_pos (positive ne) (by decide)
  have u (x : K) : a (up x) < b := by
    have h := no 1 x
    rw [one_mul,inv_one,mul_one] at h
    exact (lt_div_iff₀ (by decide : (0:ℚ) < 256)).mpr (by rw [mul_comm]; exact h)
  have l (x : K) : a (Frame.basis (some x)) < b := by
    rw [opposite]
    exact (lt_div_iff₀ (by decide : (0:ℚ) < 256)).mpr (by rw [mul_comm]; exact no _ _)
  have m (x y : SL K) : a (x*y) ≤ 2 * (a x + a y) := by
    unfold a
    rw [map_mul]
    exact movement_mul _ _ _
  have tr (r : Kˣ) : a (diag r * flip K) < 10*b := by
    rw [← triangle]
    linarith only [m (up (r:K) * Frame.basis (some (↑r⁻¹:K))) (up (r:K)),
      m (up (r:K)) (Frame.basis (some (↑r⁻¹:K))),u (r:K),l (↑r⁻¹:K)]
  have f : a (flip K) < 10*b := by simpa using tr 1
  have d (r : Kˣ) : a (diag r) < 40*b := by
    have e := m (diag r * flip K) (flip K)
    rw [mul_assoc,show flip K * flip K = 1 from Norm.flip_sq,mul_one] at e
    linarith only [e,tr r,f]
  obtain ⟨g,hg⟩ := hv.moves
  obtain ⟨⟨o,r,t⟩,rfl⟩ := Frame.surjective g
  have base : a (Frame.basis o) < 10*b := by
    cases o with
    | none => exact f
    | some x => linarith only [l x,bp]
  have hu : a (Frame.upper r t) < 82*b := by
    have e := m (up (t*r)) (diag r)
    rw [up_diag,mul_assoc,Units.mul_inv, mul_one] at e
    linarith only [e,u (t*r),d r]
  change energy v ≤ a (Frame.basis o * Frame.upper r t) at hg
  have e : energy v = 256*b := by unfold b; ring
  linarith only [m (Frame.basis o) (Frame.upper r t),bp,base,hu,hg,e]

def Active (σ : SL K →* G) (f : G → ℚ) :=
  (∀ x, Sign (σ (up x)) f) ∧ ∃ x, left (σ (up x)) f = -f

omit [CharP K 2] [Fintype G] in
theorem preserves_active {J : Type} [Group J] {σ : J →* G} {ρ : SL K →* G}
    (comm : ∀ b g, ρ b * σ g = σ g * ρ b) : Preserves σ (Active ρ) := by
  intro g f h
  obtain ⟨hs,x,hx⟩ := h
  have d (y : K) := preserves_sign (comm (up y)) g f (hs y)
  have a := preserves_anti (comm (up x)) g f hx
  exact ⟨⟨fun y => (d y).1,x,a.1⟩,⟨fun y => (d y).2.1,x,a.2.1⟩,fun y => (d y).2.2,x,a.2.2⟩

theorem detect_signs [Fintype K] [Fintype (SL K)] {σ : SL K →* G}
    {P : (G → ℚ) → Prop} (t : Homogeneous T) (hz : 0 < z) (hc : 0 < c)
    (stable : Preserves σ P) (h : Witness T z c v) (hv : P v) (d : Dark σ v) :
    ∃ f, Witness T z (1024*c) f ∧ P f ∧ Active σ f := by
  classical
  have yne : T v ≠ 0 := by
    intro e
    have low := (mul_pos hz (positive h.nz)).trans_le h.lower
    simp [e] at low
  obtain ⟨g,x,hm⟩ := detects (d.via t) yne
  let a := g * up x * g⁻¹
  let w := v - left (σ a) v
  let f := left (σ g⁻¹) w
  have p : P f := (stable _ _ (stable a v hv).2.2).1
  have m : energy (T v) ≤ 256 * energy (T f) := by
    unfold f w
    rw [t,translate,map_sub,t]
    exact hm
  have win : Witness T z (1024*c) f := by
    constructor
    · intro e
      have := (positive yne).trans_le m
      simp [e] at this
    have e : energy f ≤ 4 * energy v := by
      rw [show f = left (σ g⁻¹) w from rfl,translate]
      exact (energy_sub v (left (σ a) v)).trans_eq (by rw [translate]; ring)
    calc
      _ ≤ z * (4 * energy v) := mul_le_mul_of_nonneg_left e hz.le
      _ = 4 * (z * energy v) := by ring
      _ ≤ 4 * (c * (256 * energy (T f))) := by
        exact mul_le_mul_of_nonneg_left (h.lower.trans (mul_le_mul_of_nonneg_left m hc.le)) (by decide)
      _ = _ := by ring
  have anti : left (σ (up x)) f = -f := by
    have e : σ (up x) * σ g⁻¹ = σ g⁻¹ * σ a := by
      rw [← map_mul,← map_mul]
      congr 1
      unfold a
      group
    have inv : a*a = 1 := by
      unfold a
      calc
        _ = g * (up x * up x) * g⁻¹ := by group
        _ = 1 := by rw [up_inv,mul_one,mul_inv_cancel]
    have e' : left (σ a) w = -w := by
      unfold w
      rw [map_sub,left_left,← map_mul,inv,map_one,map_one,Module.End.one_apply,neg_sub]
    unfold f
    rw [left_left,e,← left_left,e',map_neg]
  let U := Finset.univ.image (fun b : K => σ (up b))
  have cm (a) (ha : a ∈ U) (b) (hb : b ∈ U) : a*b = b*a := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
    rw [← map_mul,← map_mul,up_mul,up_mul,add_comm]
  have iv (a) (ha : a ∈ U) : a*a = 1 := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    rw [← map_mul,up_inv,map_one]
  have st : ∀ b ∈ U, ∀ y, P y ∧ left (σ (up x)) y = -y →
      (P (y + left b y) ∧ left (σ (up x)) (y + left b y) = -(y + left b y)) ∧
      (P (y - left b y) ∧ left (σ (up x)) (y - left b y) = -(y - left b y)) := by
    intro b hb y hy
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hb
    have e := cm _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    have u : left (σ (up x)) (left (σ (up r)) y) = -left (σ (up r)) y := by
      rw [left_left,e,← left_left,hy.2,map_neg]
    have s' := (stable (up r) y hy.1).2
    exact ⟨⟨s'.1,by rw [map_add,hy.2,u,neg_add]⟩,s'.2,by rw [map_sub,hy.2,u,neg_sub]; abel⟩
  obtain ⟨y,hy,⟨py,ay⟩,sy⟩ := refine_signs (P := fun y => P y ∧ left (σ (up x)) y = -y)
    t U cm iv st win ⟨p,anti⟩
  exact ⟨y,hy,py,fun b => sy _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)),x,ay⟩

theorem Active.separates {σ : SL K →* G} (h : Active σ v)
    (a b : G) {u w : Kˣ} (ne : u ≠ w)
    (su : ∀ x, σ (up ((u:K)^2*x)) * a = a * σ (up x))
    (sw : ∀ x, σ (up ((w:K)^2*x)) * b = b * σ (up x)) :
    left a v ⬝ᵥ left b v = 0 := by
  obtain ⟨hs,d,hd⟩ := h
  have e : (w:K)^2 + (u:K)^2 ≠ 0 := by
    rw [← CharTwo.sub_eq_add,sub_ne_zero]
    exact fun eq => ne (Units.ext ((frobenius K 2).injective eq.symm))
  let r := d / ((w:K)^2 + (u:K)^2)
  let x := (w:K)^2*r
  let y := (u:K)^2*r
  have xy : x+y = d := by
    unfold x y r
    rw [← add_mul,mul_div_cancel₀ _ e]
  have sy : left (σ (up y)) v = - left (σ (up x)) v := by
    rw [← map_neg,← hd,left_left,← map_mul,up_mul,← xy,← add_assoc,
      CharTwo.add_self_eq_zero,zero_add]
  have o := isometry (σ (up ((u:K)^2*x))) (left a v) (left b v)
  rw [left_left,su,← left_left,left_left _ b,
    show (u:K)^2*x = (w:K)^2*y by unfold x y; ring,sw,← left_left b,sy,map_neg] at o
  rcases hs x with f|f
  · rw [f,dotProduct_neg] at o
    linarith
  rw [f,map_neg,map_neg,neg_neg,neg_dotProduct] at o
  linarith

end


omit [Fintype G] in
theorem Preserves.all {K J : Type} [Group K] {σ : K →* G}
    {P : J → (G → ℚ) → Prop} {R : J → Prop}
    (h : ∀ j, R j → Preserves σ (P j)) :
    Preserves σ (fun f => ∀ j, R j → P j f) := by
  intro g f p
  have d (j : J) (hj : R j) := h j hj g f (p j hj)
  exact ⟨fun j hj => (d j hj).1,fun j hj => (d j hj).2.1,fun j hj => (d j hj).2.2⟩

section

variable {J : Type} [DecidableEq J] [Fintype J] {k : J → Type}
  [∀ j, Field (k j)] [∀ j, CharP (k j) 2] [∀ j, Fintype (k j)]
  [∀ j, Fintype (SL (k j))]

abbrev Double (k : J → Type) [∀ j, Field (k j)] := ∀ j, SL (k j)
abbrev Torus (k : J → Type) [∀ j, Field (k j)] := ∀ j, (k j)ˣ
abbrev axis (k : J → Type) [∀ j, Field (k j)] := MonoidHom.mulSingle (fun j => SL (k j))

variable {U : Action (Double k)} {f : Double k → ℚ}

/-- One step for each nonconstant matrix coordinate. -/
theorem activate (h : Homogeneous U) (hz : 0 < z) (w : Witness U z 1 f)
    (hf : ∀ j, Dark (axis k j) f) (u : Finset J) :
    ∃ g, Witness U z (1024^u.card) g ∧
      (∀ j ∈ u, Active (axis k j) g) ∧ (∀ j ∉ u, Dark (axis k j) g) := by
  induction u using Finset.induction_on with
  | empty => exact ⟨f,by simpa using w,by simp,fun j _ => hf j⟩
  | @insert i u hi ih =>
    obtain ⟨g,hg,h₁,h₂⟩ := ih
    have cm (j) (hj : j ≠ i) (a b) : axis k j a * axis k i b = axis k i b * axis k j a :=
      (Pi.mulSingle_commute (f := fun j => SL (k j)) hj a b).eq
    have p : Preserves (axis k i) (fun v => ∀ j ∈ u, Active (axis k j) v) :=
      Preserves.all (fun j hj => preserves_active (cm j (ne_of_mem_of_not_mem hj hi)))
    have d : Preserves (axis k i) (fun v => ∀ j ∉ insert i u, Dark (axis k j) v) :=
      Preserves.all (fun j hj => preserves_dark (cm j (fun e => hj (e.symm ▸ Finset.mem_insert_self _ _))))
    obtain ⟨y,hy,⟨py,dy⟩,ay⟩ := detect_signs h hz (by positivity)
      (p.and d) hg ⟨h₁,fun j hj => h₂ j (fun e => hj (Finset.mem_insert_of_mem e))⟩ (h₂ i hi)
    refine ⟨y,by rwa [Finset.card_insert_of_notMem hi,pow_succ'],?_,dy⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ay
    exact py j hj

omit [∀ j, Fintype (k j)] in
theorem multiplicity [Fintype A] [DecidableEq A] [DecidableEq (Double k)]
    [Fintype (Torus k)] {tag : A → Double k} (h : Symmetric (walk tag)) (n : ℕ)
    {g : Double k → ℚ} (hg : g ≠ 0) (ha : ∀ j, Active (axis k j) g) :
    (Fintype.card (Torus k) : ℚ) * energy ((walk tag ^ n) g) ≤
    energy g * (returning tag (n+n)).card * Fintype.card (Double k) := by
  let d (u : Torus k) : Double k := fun j => diag (u j)
  apply orbit tag h n g hg d
  intro u w ne
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ w j := by
    by_contra! e
    exact ne (_root_.funext e)
  have eq (u : Torus k) (x : k j) :
      axis k j (up ((u j : k j)^2*x)) * d u = d u * axis k j (up x) := by
    funext i
    change Pi.mulSingle (M := fun j => SL (k j)) j _ i * diag (u i) =
      diag (u i) * Pi.mulSingle (M := fun j => SL (k j)) j (up x) i
    by_cases e : i = j
    · subst i
      rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same,scale]
    rw [Pi.mulSingle_eq_of_ne e,Pi.mulSingle_eq_of_ne e,one_mul,mul_one]
  exact (ha j).separates _ _ hj (eq u) (eq w)

private theorem combine {z c e u o r g : ℚ} (he : 0 < e) (hc : 0 ≤ c) (ho : 0 ≤ o)
    (h : z * e ≤ c * u) (b : o * u ≤ e * r * g) : o * z ≤ c * r * g := by
  apply le_of_mul_le_mul_right _ he
  calc
    _ = o * (z * e) := by ring
    _ ≤ o * (c * u) := mul_le_mul_of_nonneg_left h ho
    _ = c * (o * u) := by ring
    _ ≤ c * (e * r * g) := mul_le_mul_of_nonneg_left b hc
    _ = _ := by ring

private theorem moment {z : ℚ} {Q O R B M n d : ℕ} (hn : 0 < n) (ho : 0 < O)
    (hz : 0 < z)
    (le : (O:ℚ) * z^n ≤ 1024^d * (R:ℚ) * (B:ℚ))
    (h : (1024^d * R * B)^8 * Q^n ≤ (O * M^(n+n))^8) :
    z^8 * Q ≤ (M:ℚ)^16 := by
  have hn' : (1024^d * (R:ℚ) * (B:ℚ))^8 * (Q:ℚ)^n ≤ ((O:ℚ) * (M:ℚ)^(n+n))^8 := by
    exact_mod_cast h
  have a := le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) le 8)
    (show 0 ≤ (Q:ℚ)^n by positivity)) hn'
  rw [mul_pow,mul_pow (O:ℚ),mul_assoc] at a
  have u := le_of_mul_le_mul_left a (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne').mp
  rw [mul_pow,← pow_mul,mul_comm 8 n,pow_mul]
  exact u.trans_eq (by rw [← pow_mul,← pow_mul,show (n+n)*8 = 16*n by omega])

/-- The estimate on the actual conductor. The hypothesis is a count of
literal products, so it applies to the same list of tagged letters. -/
theorem conductor [Fintype A] {tag : A → Double k} (h : Symmetric (walk tag))
    (hz : 0 < z) (v : Witness (walk tag) z 1 f) (hf : ∀ j, Dark (axis k j) f)
    {n Q : ℕ} (hn : 0 < n)
    (count : ∀ u : Finset (List A), (∀ l ∈ u, l.length = n+n ∧ (l.map tag).prod = 1) →
      (1024^Fintype.card J * u.card * Nat.card (Double k))^8 * Q^n ≤
        (Nat.card (Torus k) * (Fintype.card A)^(n+n))^8) :
    z^8 * Q ≤ (Fintype.card A : ℚ)^16 := by
  classical
  have test : Witness (walk tag ^ n) (z^n) 1 f := by
    refine ⟨v.nz,?_⟩
    rw [one_mul]
    exact h.iterate hz v.nz (v.lower.trans_eq (one_mul _)) n
  obtain ⟨g,hg,ha,_⟩ := activate ((walks tag).power n) (pow_pos hz _) test hf Finset.univ
  rw [Finset.card_univ] at hg
  have b := multiplicity h n hg.nz (fun j => ha j (Finset.mem_univ j))
  have e := combine (positive hg.nz) (by positivity) (by positivity) hg.lower b
  have r := count (returning tag (n+n)) fun l hl =>
    ⟨paths_len (Finset.mem_filter.mp hl).1,(Finset.mem_filter.mp hl).2⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at r
  exact moment hn Fintype.card_pos hz e r

end


section Projection
variable {K J : Type} [Group K] [Group J] [Fintype K] [Fintype J] (σ : K →* G)

def Calm (f : G → ℚ) := ∀ g : K, left (σ g) f = f
def total : Action G := ∑ g, left (σ g)
def rest : Action G := (Fintype.card K : ℚ) • 1 - total σ

omit [Fintype G] in
theorem total_apply (f : G → ℚ) : total σ f = ∑ g, left (σ g) f :=
  LinearMap.sum_apply _ _ _

omit [Fintype G] in
theorem rest_apply (f : G → ℚ) :
    rest σ f = (Fintype.card K : ℚ) • f - total σ f := rfl

omit [Fintype G] in
theorem total_via (h : Homogeneous T) (f : G → ℚ) : T (total σ f) = total σ (T f) := by
  simp only [total_apply,map_sum,h _ _]

omit [Fintype G] in
theorem rest_via (h : Homogeneous T) (f : G → ℚ) : T (rest σ f) = rest σ (T f) := by
  rw [rest_apply,map_sub,map_smul,total_via σ h,rest_apply]

omit [Fintype G] in
theorem calm_total (f : G → ℚ) : Calm σ (total σ f) := by
  intro g
  simp only [total_apply,map_sum,left_left,← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun b => left (σ b) f)

omit [Fintype G] in
theorem dark_rest (f : G → ℚ) : Dark σ (rest σ f) := by
  have e : total σ (total σ f) = (Fintype.card K : ℚ) • total σ f := by
    conv_lhs => rw [total_apply]
    simp only [calm_total σ f _,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  rw [Dark,← total_apply,rest_apply,map_sub,map_smul,e,sub_self]

theorem perpendicular {f u : G → ℚ} (h : Calm σ f) (e : Dark σ u) : f ⬝ᵥ u = 0 := by
  have a (g : K) : f ⬝ᵥ left (σ g) u = f ⬝ᵥ u := by
    have b := isometry (σ g) f u
    rwa [h g] at b
  have b := congrArg (fun v => f ⬝ᵥ v) e
  simp only [dotProduct_sum,a,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,dotProduct_zero] at b
  exact (mul_eq_zero.mp b).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

theorem total_energy (f : G → ℚ) :
    energy (total σ f) + energy (rest σ f) = (Fintype.card K : ℚ)^2 * energy f := by
  have eq : total σ f + rest σ f = (Fintype.card K : ℚ) • f := by rw [rest_apply,add_sub_cancel]
  have e := perpendicular σ (calm_total σ f) (dark_rest σ f)
  rw [← energy_smul,← eq]
  simp only [energy,add_dotProduct,dotProduct_add,e,dotProduct_comm (rest σ f) (total σ f),
    zero_add,add_zero]

theorem select_coordinate (t : Homogeneous T) (h : Witness T z c v) :
    Witness T z c (total σ v) ∨ Witness T z c (rest σ v) :=
  h.select _ _ (by positivity : 0 < (Fintype.card K : ℚ)^2)
    (total_energy σ v) (by rw [total_via σ t,rest_via σ t,total_energy])

theorem centered_parts (h : ∑ x, v x = 0) :
    (∑ x, total σ v x) = 0 ∧ (∑ x, rest σ v x) = 0 := by
  have e : ∑ x, total σ v x = 0 := by
    have a (g) : ∑ x, v ((σ g)⁻¹ * x) = 0 := (Equiv.sum_comp (Equiv.mulLeft (σ g)⁻¹) v).trans h
    simp only [total_apply,Finset.sum_apply,left_apply]
    rw [Finset.sum_comm]
    simp [a]
  exact ⟨e,by simp only [rest_apply,Pi.sub_apply,Finset.sum_sub_distrib,Pi.smul_apply,
    ← Finset.smul_sum,e,h,smul_zero,sub_zero]⟩

omit [Fintype G] in
theorem keep {ρ : J →* G} (cm : ∀ a b, ρ a * σ b = σ b * ρ a)
    (h : Calm ρ v ∨ Dark ρ v) :
    (Calm ρ (total σ v) ∨ Dark ρ (total σ v)) ∧ (Calm ρ (rest σ v) ∨ Dark ρ (rest σ v)) := by
  have e (a) (f : G → ℚ) : left (ρ a) (total σ f) = total σ (left (ρ a) f) := by
    simp only [total_apply,map_sum,left_left,cm]
  have d (a) (f : G → ℚ) : left (ρ a) (rest σ f) = rest σ (left (ρ a) f) := by
    rw [rest_apply,map_sub,map_smul,e,rest_apply]
  rcases h with h|h
  · exact ⟨Or.inl (fun a => by rw [e,h a]),Or.inl (fun a => by rw [d,h a])⟩
  unfold Dark at h
  exact ⟨Or.inr (by rw [Dark]; simp only [e,← map_sum,h,map_zero]),
    Or.inr (by rw [Dark]; simp only [d,← map_sum,h,map_zero])⟩
end Projection

section Reduction
variable {I : Type} [Fintype I] [DecidableEq I]
  (M : I → Type) [∀ i, Group (M i)] [∀ i, Fintype (M i)]

theorem resolve {U : Action (∀ i, M i)} (t : Homogeneous U)
    {f : (∀ i, M i) → ℚ} (w : Witness U z c f) (mean : ∑ x, f x = 0)
    (s : Finset I) :
    ∃ g, Witness U z c g ∧ (∑ x, g x = 0) ∧
      ∀ i ∈ s, Calm (MonoidHom.mulSingle M i) g ∨ Dark (MonoidHom.mulSingle M i) g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f,w,mean,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,eg,pg⟩ := ih
    let σ := MonoidHom.mulSingle M
    have a (j : I) (hj : j ∈ s) := keep (σ i) (ρ := σ j)
      (fun a b => (Pi.mulSingle_commute (f := M) (ne_of_mem_of_not_mem hj hi) a b).eq) (pg j hj)
    rcases select_coordinate (σ i) t hg with e|e
    · refine ⟨_,e,(centered_parts (σ i) eg).1,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact Or.inl (calm_total _ _)
      exact (a _ h).1
    refine ⟨_,e,(centered_parts (σ i) eg).2,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact Or.inr (dark_rest _ _)
    exact (a _ h).2

abbrev Section (p : I → Prop) := ∀ i : Subtype p, M i.val

def project (p : I → Prop) (x : ∀ i, M i) : Section M p := fun i => x i.val

omit [∀ i, Fintype (M i)] in
theorem pin (p : I → Prop) {g : (∀ i, M i) → ℚ}
    (calm : ∀ i, ¬p i → Calm (MonoidHom.mulSingle M i) g)
    (x y : ∀ i, M i) (e : project M p x = project M p y) : g x = g y := by
  suffices h : ∀ u : Finset I, ∀ a b : ∀ i, M i,
      (∀ i, i ∉ u ∨ p i → a i = b i) → g a = g b by
    apply h Finset.univ
    intro i hi
    exact congrFun e ⟨i,hi.resolve_left (by simp)⟩
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro a b hab
    exact congrArg g (_root_.funext fun i => hab i (Or.inl (by simp)))
  | @insert i u hi ih =>
    intro a b hab
    by_cases h : p i
    · apply ih
      intro j hj
      by_cases he : j = i
      · subst j; exact hab i (Or.inr h)
      exact hab j (hj.imp_left (fun h' => by simp [he,h']))
    let d := MonoidHom.mulSingle M i (a i * (b i)⁻¹)
    have eq : g (d⁻¹ * a) = g a := congrFun (calm i h (a i * (b i)⁻¹)) a
    rw [← eq]
    apply ih
    intro j hj
    by_cases he : j = i
    · subst j
      simp [d]
    simpa [d,Pi.mulSingle_eq_of_ne he] using hab j
      (hj.imp_left (fun h' => by simp [he,h']))

variable (p : I → Prop) [DecidablePred p]

def extend (a : Section M p) : ∀ i, M i :=
  (Equiv.piEquivPiSubtypeProd p M).symm (a,1)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (M i)] in
theorem proj_ext (a : Section M p) : project M p (extend M p a) = a :=
  congrArg Prod.fst ((Equiv.piEquivPiSubtypeProd p M).apply_symm_apply (a,1))

omit [∀ i, Group (M i)] in
theorem energy_pull (g : Section M p → ℚ) :
    energy (fun x => g (project M p x)) =
      (Fintype.card (Section M (fun i => ¬p i)) : ℚ) * energy g := by
  let b := Equiv.piEquivPiSubtypeProd p M
  have e := Equiv.sum_comp b (fun x => g x.1 * g x.1)
  rw [Fintype.sum_prod_type] at e
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at e
  exact e

omit [Fintype I] [∀ i, Fintype (M i)] [DecidablePred p] in
theorem proj_single (j : Subtype p) (a : M j.val) :
    project M p (MonoidHom.mulSingle M j.val a) =
      MonoidHom.mulSingle (fun j : Subtype p => M j.val) j a := by
  funext k
  by_cases h : k = j
  · subst k
    simp [project]
  have he : k.val ≠ j.val := fun e => h (Subtype.ext e)
  simp [project,Pi.mulSingle_eq_of_ne he,Pi.mulSingle_eq_of_ne h]

theorem lower_to_section [Fintype A] (tag : A → ∀ i, M i)
    (f : (∀ i, M i) → ℚ) (w : Witness (walk tag) z c f)
    (calm : ∀ i, ¬p i → Calm (MonoidHom.mulSingle M i) f)
    (dark : ∀ i, p i → Dark (MonoidHom.mulSingle M i) f) :
    ∃ g, Witness (walk (fun a => project M p (tag a))) z c g ∧
      ∀ j : Subtype p, Dark (MonoidHom.mulSingle (fun j : Subtype p => M j.val) j) g := by
  let g (a : Section M p) := f (extend M p a)
  have eq (x : ∀ i, M i) : f x = g (project M p x) :=
    pin M p calm x _ (proj_ext M p _).symm
  have e : f = fun x => g (project M p x) := _root_.funext eq
  have step : walk tag f = fun x =>
      walk (fun a => project M p (tag a)) g (project M p x) := by
    funext x
    rw [walk_apply,walk_apply]
    exact Finset.sum_congr rfl fun a _ => eq _
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · exact fun h => w.nz (by rw [e,h]; rfl)
  · have low := w.lower
    rw [step,e,energy_pull,energy_pull,mul_left_comm z,mul_left_comm c] at low
    exact le_of_mul_le_mul_left low (by positivity)
  intro j
  have h := dark j.val j.property
  funext x
  have y := congrFun h (extend M p x)
  rw [Finset.sum_apply,Pi.zero_apply] at y ⊢
  apply Eq.trans _ y
  apply Finset.sum_congr rfl
  intro a _
  rw [left_apply,left_apply,eq]
  change _ = g ((project M p (MonoidHom.mulSingle M j.val a))⁻¹ * project M p (extend M p x))
  rw [proj_ext,proj_single M p j a]

theorem restrict [Fintype A] (tag : A → ∀ i, M i)
    {f : (∀ i, M i) → ℚ} (w : Witness (walk tag) z c f) (mean : ∑ x, f x = 0) :
    ∃ u : Finset I, u.Nonempty ∧
      ∃ g, Witness (walk (fun a => project M (· ∈ u) (tag a))) z c g ∧
        ∀ j : u, Dark (MonoidHom.mulSingle (fun j : u => M j.val) j) g := by
  classical
  obtain ⟨y,hy,my,e⟩ := resolve M (walks tag) w mean Finset.univ
  let u := Finset.univ.filter fun j => Dark (MonoidHom.mulSingle M j) y
  have calm (j) (hj : j ∉ u) := (e j (Finset.mem_univ j)).resolve_right
    (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩))
  have a := lower_to_section M (· ∈ u) tag y hy calm
    (fun j hj => (Finset.mem_filter.mp hj).2)
  rw [Subsingleton.elim (Subtype.fintype (fun j => j ∈ u)) (Finset.Subtype.fintype u)] at a
  refine ⟨u,?_,a⟩
  by_contra h
  have eq (x) : y x = y 1 := pin M (· ∈ u) calm _ _
    (_root_.funext fun j => False.elim (h ⟨j.val,j.property⟩))
  have a : ∑ x : (∀ i, M i), y 1 = 0 :=
    (Finset.sum_congr rfl (fun x _ => (eq x).symm)).trans my
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at a
  have b := (mul_eq_zero.mp a).resolve_left (by positivity)
  exact hy.nz (_root_.funext fun x => (eq x).trans b)

end Reduction


/-- With the counting measure and the *sum* of the right translates.
This is exactly the sixteenth power of the desired norm inequality. -/
def Mixes [Fintype A] (tag : A → G) (Q : ℕ) :=
  ∀ f : G → ℚ, (∑ x, f x) = 0 →
    energy (walk tag f)^8 * Q ≤ (Fintype.card A : ℚ)^16 * energy f^8

theorem of_witness [Fintype A] {tag : A → G} {Q : ℕ}
    (b : ∀ (f : G → ℚ), (∑ x, f x) = 0 → ∀ z : ℚ, 0 < z →
      Witness (walk tag) z 1 f → z^8 * Q ≤ (Fintype.card A : ℚ)^16) : Mixes tag Q := by
  intro f h
  by_cases nz : f = 0
  · simp [nz]
  by_cases yz : walk tag f = 0
  · rw [yz,energy_zero,zero_pow (by decide : (8:ℕ) ≠ 0),zero_mul]
    exact mul_nonneg (by positivity) (pow_nonneg (nonneg f) _)
  have p := positive nz
  have e := b f h _ (div_pos (positive yz) p)
    ⟨nz,by rw [div_mul_cancel₀ _ p.ne',one_mul]⟩
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos p _)] at e
  exact e

end Counting

open Counting

omit [Fintype F] [Four F] in
theorem lower_degree {i : D} [Nonempty S]
    (degree : ∀ j, (w i).width ≤ 2 * (s j).width) :
    (w i).width ≤ 2 * height s := by
  obtain ⟨j⟩ := ‹Nonempty S›
  exact (degree j).trans (Nat.mul_le_mul_left _ (Finset.single_le_sum
    (f := fun k => (s k).width) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))

/-- W1 for the same tags used in the finite cube. The list s may be
empty, may include transverse places, and its degrees have no upper bound.
The threshold is independent of the levels. -/
theorem mixing [DecidableEq S] [∀ j, Fintype (Norm.SL (s j).k)] {i : D}
    [Fintype ((alphabet w inj).Letter i)]
    (distinct : Function.Injective fun j => (s j).p)
    (degree : ∀ j, (w i).width ≤ 2 * (s j).width)
    (q : threshold 1024 (Fintype.card S) ≤ (w i).size) :
    Mixes (G := Direct s) ((levels w inj s sep).tag (i := i)) (w i).size := by
  classical
  let M (j : S) := Norm.SL (s j).k
  let a := alphabet w inj
  let tag : a.Letter i → ∀ j, M j := (levels w inj s sep).tag
  apply of_witness
  intro f h z hz e
  obtain ⟨u,hu,g,hg,dark⟩ := Counting.restrict M tag e h
  let r (j : u) := s j.val
  let : Nonempty u := hu.to_subtype
  have dr : Function.Injective (fun j => (r j).p) := fun _ _ e => Subtype.ext (distinct e)
  have qr : threshold 1024 (Fintype.card u) ≤ (w i).size := by
    apply le_trans _ q
    apply Nat.pow_le_pow_left
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by decide)
    rw [Fintype.card_coe]
    exact u.card_le_univ
  let τ := levels w inj r (fun i j => sep i j.val)
  have t : Counting.Symmetric (G := Direct r) (walk (G := Direct r) (τ.tag (i := i))) :=
    symmetry (G := Direct r) _ a.back a.back_back (fun x => τ.step_back x)
  obtain ⟨n,hn,hn'⟩ := trace_numerator w inj r (fun i j => sep i j.val) dr qr
    (lower_degree w r fun j => degree j.val)
  have card : Fintype.card (a.Letter i) = (w i).size + 1 :=
    Fintype.card_eq_nat_card.trans (directions_card w inj i)
  apply conductor (k := fun j : u => (r j).k) t hz hg dark hn
  intro b hb
  rw [card]
  exact hn' b hb


namespace Counting

variable {A G X E : Type} [Fintype A] [Fintype G] [Group G] [Fintype X] [Fintype E]

def Contracts (step : A → X → X) (Q : ℕ) :=
  ∀ f : X → ℚ, (∑ x, f x) = 0 →
    energy (fun x => ∑ a, f (step a x))^8 * Q ≤ (Fintype.card A : ℚ)^16 * energy f^8

omit [Group G] in
theorem sum_pull (e : G ≃ X × E) (f : X → ℚ) :
    ∑ g, f (e g).1 = (Fintype.card E : ℚ) * ∑ x, f x := by
  rw [Equiv.sum_comp e (fun z => f z.1),Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]

omit [Group G] in
theorem square_pull (e : G ≃ X × E) (f : X → ℚ) :
    energy (fun g => f (e g).1) = (Fintype.card E : ℚ) * energy f :=
  sum_pull e (fun x => f x * f x)

theorem Mixes.quotient [Nonempty E] (e : G ≃ X × E) {tag : A → G} {Q : ℕ}
    (h : Mixes tag Q) (step : A → X → X)
    (eq : ∀ a g, (e (g*tag a)).1 = step a (e g).1) :
    Contracts step Q := by
  intro f hf
  have b := h (fun g => f (e g).1) (by rw [sum_pull,hf,mul_zero])
  have he : walk tag (fun g => f (e g).1) =
      fun g => ∑ a, f (step a (e g).1) := by
    funext g
    simp only [walk_apply,eq]
  rw [he,square_pull e (fun x => ∑ a, f (step a x)),square_pull,mul_pow,mul_pow,
    mul_assoc,mul_left_comm _ ((Fintype.card E : ℚ)^8)] at b
  exact le_of_mul_le_mul_left b (by positivity)

end Counting

namespace Transverse
variable {R : Type} [CommRing R] (P : Alphabet D R) (j : D)

abbrev Extra := (P.k j)ˣ × P.k j

def read : Norm.SL (P.k j) ≃ P.Letter j × Extra P j :=
  (Equiv.inv _).trans (Frame.split.symm.trans
    (Equiv.prodCongr (P.directions j) (Equiv.refl _)))

theorem first {K : Type} [Field K] (z : Option K) (u : Kˣ) (r : K) :
    Same ((Frame.assemble (z,u,r)).val * column (some 0)) (column z) := by
  refine ⟨⟨!![(u:K),0;0,0],?_⟩,⟨!![(↑u⁻¹:K),0;0,0],?_⟩⟩
  · cases z <;> simp [Frame.infinity,Frame.affine,column]
  cases z <;> simp [Frame.infinity,Frame.affine,column]

theorem line (g : Norm.SL (P.k j)) :
    Same (P.atPrime j (read P j g).1.val) ((g⁻¹).val * column (some 0)) := by
  obtain ⟨⟨z,u,r⟩,e⟩ := Frame.split.surjective g⁻¹
  have a : (read P j g).1 = P.letter j z := by
    change P.letter j (Frame.split.symm g⁻¹).1 = _
    rw [← e,Equiv.symm_apply_apply]
  rw [a,← e]
  exact (P.line j z).trans (first z u r).symm

theorem multiplied {i : D} (h : i ≠ j) (a : P.Letter i)
    (g x : Norm.SL (P.k j)) (r : P.k j) (hr : r ≠ 0)
    (e : x.val = r⁻¹ • P.atPrime j a.val) :
    (read P j (g*x)).1 = P.move a (read P j g).1 := by
  apply P.line_unique
  have p := (line P j (g*x)).left x.val
  rw [← Matrix.mul_assoc,← SpecialLinearGroup.coe_mul,
    _root_.mul_inv_rev, mul_inv_cancel_left] at p
  have s := P.moved h a (read P j g).1
  rw [map_mul] at s
  have m := p.trans ((line P j g).symm.trans s.symm)
  rw [e,Matrix.smul_mul] at m
  have sc (Y : Two (P.k j)) : Same Y (r⁻¹ • Y) := by
    refine ⟨⟨r • 1,?_⟩,⟨r⁻¹ • 1,?_⟩⟩
    · rw [Matrix.mul_smul,Matrix.mul_one,smul_smul,mul_inv_cancel₀ hr,one_smul]
    rw [Matrix.mul_smul,Matrix.mul_one]
  exact ((sc _).trans m).cancel (Matrix.nonsing_inv_mul _ (P.invertible h a))

variable {P} (T : Levels P S) (I : Set D)

abbrev State := T.Group × (∀ j : I, P.Letter j.val)

def step {i : D} (a : P.Letter i) (x : State T I) : State T I :=
  (x.1 * T.tag a,fun j => P.move a (x.2 j))

omit [Fintype S] in
theorem through {i : D} [DecidableEq D] (a : P.Letter i) (t : D → Bool)
    (x : Point.Fibre T I t) (y : Point T (insert i I))
    (h : Point.forget (Set.subset_insert i I) y = x.val)
    (ha : y.letter ⟨i,Set.mem_insert _ _⟩ = a) :
    let v := Point.forget (Set.subset_insert i I)
      (Point.flip ⟨i,Set.mem_insert _ _⟩ y)
    (v.level,v.letter) = step T I a (Point.describe t x) := by
  change (y.level * T.tag (y.letter ⟨i,Set.mem_insert _ _⟩), fun j : I =>
    P.move (y.letter ⟨i,Set.mem_insert _ _⟩) (y.letter ⟨j.val,Set.mem_insert_of_mem i j.property⟩)) =
    (x.val.level * T.tag a,fun j : I => P.move a (x.val.letter j))
  rw [ha,← h]
  rfl

end Transverse

variable (I : Set D)

/-- Add exactly the active transverse places to the given product. -/
def joint : S ⊕ I → Place F := Sum.elim s (fun j => w j.val)

def view : Direct (joint w s I) ≃
    Transverse.State (levels w inj s sep) I ×
      (∀ j : I, Transverse.Extra (alphabet w inj) j.val) where
  toFun x := ((fun j => x (.inl j),fun j =>
    (Transverse.read (alphabet w inj) j.val (x (.inr j))).1),fun j =>
    (Transverse.read (alphabet w inj) j.val (x (.inr j))).2)
  invFun z := fun l => match l with
    | .inl j => z.1.1 j
    | .inr j => (Transverse.read (alphabet w inj) j.val).symm (z.1.2 j,z.2 j)
  left_inv x := by
    funext j
    cases j with
    | inl j => rfl
    | inr j => exact (Transverse.read (alphabet w inj) j.val).symm_apply_apply _
  right_inv z := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      funext j
      exact congrArg Prod.fst ((Transverse.read (alphabet w inj) j.val).apply_symm_apply _)
    funext j
    exact congrArg Prod.snd ((Transverse.read (alphabet w inj) j.val).apply_symm_apply _)


omit [Fintype F] [Four F] [Fintype S] in
theorem joint_distinct (hi : Function.Injective fun i => (w i).p)
    (ds : Function.Injective fun j => (s j).p) (apart : ∀ i j, (s j).p ≠ (w i).p) :
    Function.Injective (fun j => (joint w s I j).p) := by
  rintro (j|j) (k|k) h
  · exact congrArg Sum.inl (ds h)
  · exact False.elim (apart k.val j h)
  · exact False.elim (apart j.val k h.symm)
  exact congrArg Sum.inr (Subtype.ext (hi h))

variable {i : D}

omit [Fintype F] [Four F] [Fintype S] in
theorem crossed (hi : i ∉ I) (j : S ⊕ I)
    (apart : ∀ i j, (s j).p ≠ (w i).p) (unique : Function.Injective fun i => (w i).p) :
    (joint w s I j).p ≠ (w i).p := by
  cases j with
  | inl j => exact apart i j
  | inr j => exact fun h => hi (unique h ▸ j.property)

abbrev one_axis (x : Place F) (_ : Unit) := x

omit [Fintype F] [Four F] in
theorem one_inj (x : Place F) : Function.Injective fun j => (one_axis x j).p :=
  fun _ _ _ => Subsingleton.elim _ _

def joint_levels (hi : i ∉ I) :=
  levels (one_axis (w i)) (one_inj _) (joint w s I)
    (fun _ j => crossed w s I hi j sep inj)

def joint_tag (hi : i ∉ I) (a : (alphabet w inj).Letter i) : Direct (joint w s I) :=
  (joint_levels w inj s sep I hi).tag (i := ()) a

omit [Fintype S] in
theorem quotient_step (hi : i ∉ I) (a : (alphabet w inj).Letter i)
    (g : Direct (joint w s I)) :
    (view w inj s sep I (g * joint_tag w inj s sep I hi a)).1 =
      Transverse.step (levels w inj s sep) I a (view w inj s sep I g).1 := by
  apply Prod.ext
  · rfl
  funext j
  let T := joint_levels w inj s sep I hi
  have ne : i ≠ j.val := by rintro rfl; exact hi j.property
  exact Transverse.multiplied (alphabet w inj) j.val ne a (g (.inr j))
    (T.tag (i := ()) a (.inr j)) (T.root () (.inr j)) (T.nz _ _) rfl

/-- C3 on the same incidence system. No assumption of a walk on
an independent graph, or a new transitivity hypothesis. -/
theorem transverse [Fintype I] [Fintype ((alphabet w inj).Letter i)]
    [Fintype (Transverse.State (levels w inj s sep) I)]
    (hi : i ∉ I) (ds : Function.Injective fun j => (s j).p)
    (degree : ∀ j, (w i).width ≤ 2*(s j).width)
    (across : ∀ j : I, (w i).width ≤ 2*(w j.val).width)
    (q : threshold 1024 (Fintype.card S + Fintype.card I) ≤ (w i).size) :
    Contracts (Transverse.step (levels w inj s sep) I (i := i)) (w i).size := by
  classical
  let r := joint w s I
  let : ∀ j, Fintype (Norm.SL (r j).k) := fun _ => Fintype.ofFinite _
  let : ∀ j, Fintype ((alphabet w inj).k j) := fun j => (w j).finite
  let : Fintype ((alphabet (one_axis (w i)) (one_inj _)).Letter ()) :=
    inferInstanceAs (Fintype ((alphabet w inj).Letter i))
  have dj : ∀ j, (w i).width ≤ 2 * (r j).width := by
    rintro (j|j)
    · exact degree j
    exact across j
  have q' : threshold 1024 (Fintype.card (S ⊕ I)) ≤ (w i).size := by
    rwa [Fintype.card_sum]
  have h := mixing (one_axis (w i)) (one_inj _) r
    (fun _ j => crossed w s I hi j sep inj) (i := ()) (joint_distinct w s I inj ds sep) dj q'
  exact h.quotient (view w inj s sep I) _ (quotient_step w inj s sep I hi)


namespace Counting
variable {A G : Type} [Fintype A] [Group G] [Fintype G] {tag : A → G} {Q : ℕ}

theorem Mixes.strict [Nonempty A] (h : Mixes tag Q) (q : 1 < Q)
    {f : G → ℚ} (h0 : ∑ x, f x = 0) (hf : f ≠ 0) :
    energy (walk tag f) < (Fintype.card A : ℚ)^2 * energy f := by
  by_contra! e
  have b := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (by positivity) (nonneg _)) e 8)
    (show (0 : ℚ) ≤ Q by positivity)).trans (h _ h0)
  rw [mul_pow,← pow_mul,show 2*8 = (16:ℕ) by decide] at b
  have := positive hf
  have le := le_of_mul_le_mul_left (b.trans_eq (mul_one _).symm) (by positivity)
  exact (show (1 : ℚ) < Q by exact_mod_cast q).not_ge le

theorem walk_mean (tag : A → G) (f : G → ℚ) :
    ∑ x, walk tag f x = (Fintype.card A : ℚ) * ∑ x, f x := by
  simp only [walk_apply]
  rw [Finset.sum_comm]
  have e (a) : ∑ x, f (x * tag a) = ∑ x, f x := Equiv.sum_comp (Equiv.mulRight (tag a)) f
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- Strict contraction rules out a proper even-word orbit. -/
theorem Mixes.reach [Nonempty A] (h : Mixes tag Q) (q : 1 < Q)
    (back : A → A) (inv : ∀ a, tag a * tag (back a) = 1) (x : G) :
    ∃ (l : List A) (n : ℕ), l.length = n+n ∧ (l.map tag).prod = x := by
  classical
  let p (x : G) := ∃ (l : List A) (n : ℕ), l.length = n+n ∧ (l.map tag).prod = x
  have step (y) (a b) (hy : p y) : p (y * tag a * tag b) := by
    obtain ⟨l,n,hn,hl⟩ := hy
    exact ⟨l ++ [a,b],n+1,by simp; omega,by simp [hl,mul_assoc]⟩
  have flip (y) (a b) : p (y * tag a * tag b) ↔ p y := by
    refine ⟨fun e => ?_,step y a b⟩
    have r := step _ (back b) (back a) e
    rwa [mul_assoc _ (tag b),inv,mul_one,mul_assoc,inv,mul_one] at r
  let b (x : G) : ℚ := if p x then 1 else 0
  let f (y : G) := (Fintype.card G : ℚ) * b y - ∑ g, b g
  have hf : ∑ x, f x = 0 := by
    simp only [f,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,sub_self]
  have st (y) (a b') : f (y * tag a * tag b') = f y := by simp only [f,b,flip]
  have eq : walk tag (walk tag f) = (Fintype.card A : ℚ)^2 • f := by
    funext y
    simp only [walk_apply,st,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Pi.smul_apply,smul_eq_mul,sq]
    rw [mul_assoc]
  have ne : f = 0 := by
    by_contra e
    have n : walk tag f ≠ 0 := by
      intro r
      rw [r,map_zero] at eq
      exact (smul_ne_zero (by positivity) e) eq.symm
    have t := h.strict q (show ∑ x, walk tag f x = 0 by rw [walk_mean,hf,mul_zero]) n
    have k := t.trans (mul_lt_mul_of_pos_left (h.strict q hf e) (by positivity))
    rw [eq,energy_smul,sq ((Fintype.card A : ℚ)^2),mul_assoc] at k
    exact lt_irrefl _ k
  have e : f x = f 1 := by rw [ne]; rfl
  have init : p 1 := ⟨[],0,rfl,rfl⟩
  by_contra hx
  have hnx : ¬p x := hx
  simp only [f,b,ite_eq_right hnx,ite_eq_left init,mul_zero,mul_one,sub_left_inj] at e
  exact (show (0 : ℚ) < Fintype.card G by positivity).ne e

end Counting

theorem connected (ds : Function.Injective fun j => (s j).p)
    (degree : ∀ j, (w i).width ≤ 2*(s j).width)
    (q : threshold 1024 (Fintype.card S) ≤ (w i).size)
    (x : Direct s) :
    ∃ (l : List ((alphabet w inj).Letter i)) (n : ℕ), l.length = n+n ∧
      (l.map (levels w inj s sep).tag).prod = x := by
  classical
  let : ∀ j, Fintype (Norm.SL (s j).k) := fun _ => Fintype.ofFinite _
  let : Fintype ((alphabet w inj).Letter i) := Fintype.ofFinite _
  let : Nonempty ((alphabet w inj).Letter i) := ⟨(alphabet w inj).letter i none⟩
  have a : 1 < (w i).size :=
    Nat.one_lt_pow (by have := (w i).pos; unfold Place.width; omega) (by decide)
  exact (mixing w inj s sep ds degree q).reach a (alphabet w inj).back
    (fun t => (levels w inj s sep).step_back t) x

omit [Fintype S] in
theorem Transverse.reverse {R : Type} [CommRing R] [IsDomain R]
    {P : Alphabet D R} (T : Levels P S) (I : Set D)
    (a : P.Letter i) (x : State T I) : step T I (P.back a) (step T I a x) = x := by
  simp only [step,mul_assoc,T.step_back,mul_one,P.reverse]

namespace Counting
variable {A X : Type} [Fintype A] [Fintype X] {step : A → X → X} {Q : ℕ}

theorem Contracts.scale (h : Contracts step Q) {f : X → ℚ} (hf : ∑ x, f x = 0)
    {r : ℚ} (hQ : 1 ≤ r^16 * Q) :
    energy (fun x => ∑ a, f (step a x)) ≤ ((Fintype.card A : ℚ)*r)^2 * energy f := by
  have hp := nonneg f
  have hq : (0 : ℚ) < Q := by
    rcases (Nat.cast_nonneg (α := ℚ) Q).eq_or_lt with e|e
    · rw [← e,mul_zero] at hQ
      exact False.elim (by norm_num at hQ)
    exact e
  apply (pow_le_pow_iff_left₀ (nonneg _) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  apply le_of_mul_le_mul_right _ hq
  apply (h f hf).trans
  rw [mul_pow _ (energy f),← pow_mul,show 2*8 = (16:ℕ) by decide,mul_pow]
  calc
    _ ≤ ((Fintype.card A : ℚ)^16 * energy f^8) * (r^16 * Q) :=
      le_mul_of_one_le_right (by positivity) hQ
    _ = _ := by ring

theorem probability_energy {f : X → ℚ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    energy f ≤ ∑ x, f x := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_of_le_one_right (hf x).1 (hf x).2

/-- The two end indicators may be arbitrary conditional probabilities.
The statement keeps the product of their masses before taking a square
root. This avoids an unnecessary loss for unequal types. -/
theorem Contracts.correlation [Nonempty X] (h : Contracts step Q)
    {f g : X → ℚ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    {r : ℚ} (hQ : 1 ≤ r^16 * Q) :
    ((∑ x, f x * ∑ a, g (step a x)) -
        (∑ x, f x) * (Fintype.card A * ((∑ x, g x) / Fintype.card X)))^2 ≤
      (∑ x, f x) * ((Fintype.card A * r)^2 * ∑ x, g x) := by
  let m := (∑ x, g x) / (Fintype.card X : ℚ)
  have em : (Fintype.card X : ℚ) * m = ∑ x, g x := mul_div_cancel₀ _ (by positivity)
  let y (x : X) := g x - m
  have hy : ∑ x, y x = 0 := by
    simp only [y,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,em,sub_self]
  have ey : energy y ≤ energy g := by
    have e : energy y = energy g - ((Fintype.card X : ℚ) * m) * m := by
      simp only [energy,dotProduct,y,sub_mul,mul_sub,Finset.sum_sub_distrib,
        ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [em]
      ring
    rw [e,mul_assoc]
    exact sub_le_self _ (mul_nonneg (by positivity) (mul_self_nonneg _))
  let k (x : X) := ∑ a, y (step a x)
  have ke : f ⬝ᵥ k = (∑ x, f x * ∑ a, g (step a x)) -
      (∑ x, f x) * (Fintype.card A * m) := by
    simp only [dotProduct,k,y,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_sub,Finset.sum_mul]
  rw [← ke]
  apply (cauchy f k).trans
  exact mul_le_mul (probability_energy hf)
    ((h.scale hy hQ).trans (mul_le_mul_of_nonneg_left
      (ey.trans (probability_energy hg)) (sq_nonneg _))) (nonneg _)
      ((nonneg f).trans (probability_energy hf))

end Counting


/-! ### The arithmetic family

Choose the walking data just once. Later levels need distinct minimal
polynomials and the degree lower bound, with no condition that their
degrees be distinct. This leaves the residue generators free for the
two-column specialization.
-/
structure Base (n m M ν : ℕ) where
  w : Fin n → Place Coef
  spacing : ∀ i, (w i).d = ν * (M+2*(i.val+1))
  gap : 2*n ≤ M
  pos : 0 < ν
  cutoff : threshold 1024 (m+n) ≤ 2^ν

namespace Base
variable {n m M ν : ℕ}

theorem make (n m M ν : ℕ) (g : 2*n ≤ M) (p : 0 < ν)
    (b : threshold 1024 (m+n) ≤ 2^ν) : Nonempty (Base n m M ν) := by
  let d (i : Fin n) := ν * (M+2*(i.val+1))
  have hi : Function.Injective d := by
    intro i j h
    have e := Nat.eq_of_mul_eq_mul_left p h
    exact Fin.ext (by omega)
  obtain ⟨w,hw,_⟩ := install (F := Coef) d (fun i => by unfold d; positivity) hi
  exact ⟨⟨w,hw,g,p,b⟩⟩

variable (B : Base n m M ν)

theorem unique : Function.Injective (fun i => (B.w i).p) := by
  intro i j h
  have e := Place.inj_degree h
  rw [B.spacing,B.spacing] at e
  have := Nat.eq_of_mul_eq_mul_left B.pos e
  exact Fin.ext (by omega)

def model := alphabet B.w B.unique

theorem comparable (i j : Fin n) : (B.w i).width ≤ 2 * (B.w j).width := by
  have e : (B.w i).d ≤ 2 * (B.w j).d := by
    rw [B.spacing,B.spacing,mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by have := B.gap; omega)
  unfold Place.width
  omega

theorem large (i : Fin n) {r : ℕ} (h : r ≤ m+n) :
    threshold 1024 r ≤ (B.w i).size := by
  have hv : ν ≤ (B.w i).d := by
    rw [B.spacing]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have d : ν ≤ (B.w i).width := by unfold Place.width; omega
  apply le_trans _ (B.cutoff.trans (Nat.pow_le_pow_right (by decide) d))
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) h)) _

/-- The rational bound used in (5.6). In particular, choose M ≥ 8(e+1)
before picking ν to get one power of slack above exponent e. -/
theorem decay (i : Fin n) {e : ℕ} (h : 8*e ≤ M) :
    1 ≤ (((2:ℚ)^(ν*e))⁻¹)^16 * (B.w i).size := by
  rw [inv_pow,← pow_mul,inv_mul_eq_div,one_le_div (by positivity)]
  have he : ν*e*16 ≤ (B.w i).width := by
    rw [Place.width,B.spacing,← mul_add,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he

structure Cover (B : Base n m M ν) where
  s : Fin m → Place Coef
  distinct : Function.Injective fun j => (s j).p
  high : ∀ j, (∑ i, (B.w i).d) < (s j).d

namespace Cover

theorem at_degrees (d : Fin m → ℕ) (hd : Function.Injective d)
    (high : ∀ j, (∑ i, (B.w i).d) < d j) :
    ∃ c : B.Cover, ∀ j, (c.s j).d = d j := by
  obtain ⟨s,hs,inj⟩ := install (F := Coef) d
    (fun j => (Nat.zero_le _).trans_lt (high j)) hd
  exact ⟨⟨s,inj,fun j => by rw [hs]; exact high j⟩,hs⟩

variable {B} (c : B.Cover)

theorem beyond (i : Fin n) (j : Fin m) : (B.w i).d < (c.s j).d :=
  (Finset.single_le_sum (f := fun i => (B.w i).d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans_lt (c.high j)

theorem apart (i : Fin n) (j : Fin m) : (c.s j).p ≠ (B.w i).p :=
  fun h => (c.beyond i j).ne (Place.inj_degree h.symm)

def labels : Levels B.model (Fin m) := levels B.w B.unique c.s c.apart

theorem separation (j : Fin m) : Point.Separates c.labels j :=
  separates B.w B.unique c.s c.apart j ((c.high j).trans_le (Nat.le_add_right _ _))

theorem even (i : Fin n) (x : c.labels.Group) :
    ∃ (l : List (B.model.Letter i)) (k : ℕ), l.length = k+k ∧
      (l.map c.labels.tag).prod = x :=
  connected B.w B.unique c.s c.apart (i := i) c.distinct
    (fun j => by have := c.beyond i j; unfold Place.width; omega)
    (B.large i (by simp)) x

theorem contraction {i : Fin n} (I : Set (Fin n)) [Fintype I] (hi : i ∉ I)
    [Fintype (B.model.Letter i)] [Fintype (Transverse.State c.labels I)] :
    Contracts (Transverse.step c.labels I (i := i)) (B.w i).size := by
  let : Fintype ((alphabet B.w B.unique).Letter i) := inferInstanceAs (Fintype (B.model.Letter i))
  let : Fintype (Transverse.State (levels B.w B.unique c.s c.apart) I) :=
    inferInstanceAs (Fintype (Transverse.State c.labels I))
  exact transverse B.w B.unique c.s c.apart I hi c.distinct
    (fun j => by have := c.beyond i j; unfold Place.width; omega) (fun j => B.comparable i j.val)
    (B.large i (by
      have h : Fintype.card I ≤ Fintype.card (Fin n) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      simpa using Nat.add_le_add_left h m))


theorem finite_letters (i : Fin n) : Finite (B.model.Letter i) :=
  letterFinite B.w B.unique

theorem letter_count (i : Fin n) :
    Nat.card (B.model.Letter i) = 2^(2*ν*(M+2*(i.val+1))) + 1 := by
  rw [show B.model = alphabet B.w B.unique from rfl,directions_card,Place.size,Place.width,
    B.spacing,← two_mul,← mul_assoc]

theorem finite_state (I : Set (Fin n)) : Finite (Transverse.State c.labels I) := by
  classical
  let e := view B.w B.unique c.s c.apart I
  have h : ∀ j, Finite (Norm.SL ((joint B.w c.s I) j).k) := fun _ => inferInstance
  let : Finite (Direct (joint B.w c.s I)) := by unfold Direct; infer_instance
  apply Finite.of_surjective (fun g => (e g).1)
  intro x
  let y : ∀ j : I, Transverse.Extra B.model j.val := fun _ => (1,0)
  exact ⟨e.symm (x,y),congrArg Prod.fst (e.apply_symm_apply (x,y))⟩

theorem mixing_mass {i : Fin n} (I : Set (Fin n)) [Fintype I] (hi : i ∉ I)
    [Fintype (B.model.Letter i)] [Fintype (Transverse.State c.labels I)]
    {f g : Transverse.State c.labels I → ℚ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    {e : ℕ} (h : 8 * e ≤ M) :
    let N : ℚ := 2^(2*ν*(M+2*(i.val+1))) + 1
    let r := ((2:ℚ)^(ν*e))⁻¹
    ((∑ x, f x * ∑ a : B.model.Letter i, g (Transverse.step c.labels I a x)) -
        (∑ x, f x) * (N * ((∑ x, g x) / Fintype.card (Transverse.State c.labels I))))^2 ≤
      (∑ x, f x) * ((N * r)^2 * ∑ x, g x) := by
  let : Nonempty (Transverse.State c.labels I) :=
    ⟨1,fun j => B.model.letter j.val none⟩
  have b := (c.contraction I hi).correlation hf hg (B.decay i h)
  rw [Fintype.card_eq_nat_card,letter_count,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at b
  exact b

end Cover

theorem unbounded (n m M k : ℕ) (gap : 2*n ≤ M) :
    ∃ ν : ℕ, k ≤ ν ∧ 4 ∣ ν ∧ Nonempty (Base n m M ν) := by
  let ν := 4*(threshold 1024 (m+n)+k+1)
  have p : k ≤ ν := by unfold ν; omega
  refine ⟨ν,p,dvd_mul_right _ _,make n m M ν gap (by unfold ν; positivity) ?_⟩
  exact le_trans (by unfold ν; omega : threshold 1024 (m+n) ≤ ν) Nat.lt_two_pow_self.le

theorem extend (b : Base n m M ν) (k : ℕ) :
    ∃ c : b.Cover, ∀ j, (c.s j).d = (∑ i, (b.w i).d) + k + j.val + 1 := by
  apply Cover.at_degrees
  · intro i j e
    apply Fin.ext
    dsimp only at e
    omega
  intro j
  omega

end Base
end Walk

/-! ### Expansion with all incident letters retained

Work at a corner, retaining independent letters even in inactive directions.
Each face then has integral weight, proportional to the reciprocal of the
product of its active alphabet sizes. We count occurrences in the specified
cube. No reconstruction of that cube from two intersecting faces is used.
-/
namespace Shadow
open Walk Walk.Counting

section
variable {A X : Type} [Fintype A] [Nonempty A] [Fintype X] [Nonempty X]
    {step : A → X → X} {Q : ℕ}

theorem pair (h : Contracts step Q) {r : ℚ} (hr : 0 < r) (hQ : 1 ≤ r^16 * Q)
    (f g : X → ℚ) :
    2 * (∑ x, f x * ∑ a, g (step a x)) ≤ (Fintype.card A : ℚ) *
      (((∑ x, f x)^2 / Fintype.card X + r * energy f) +
       ((∑ x, g x)^2 / Fintype.card X + r * energy g)) := by
  let m := (∑ x, g x) / (Fintype.card X : ℚ)
  have em : (Fintype.card X : ℚ) * m = ∑ x, g x := mul_div_cancel₀ _ (by positivity)
  let y (x : X) := g x - m
  have hy : ∑ x, y x = 0 := by
    simp only [y,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,em,sub_self]
  have ey : energy y ≤ energy g := by
    have e : energy y = energy g - ((Fintype.card X : ℚ) * m) * m := by
      simp only [energy,dotProduct,y,sub_mul,mul_sub,Finset.sum_sub_distrib,
        ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [em]
      ring
    rw [e,mul_assoc]
    exact sub_le_self _ (mul_nonneg (by positivity) (mul_self_nonneg _))
  let k (x : X) := ∑ a, y (step a x)
  let b : ℚ := Fintype.card A
  have ke : f ⬝ᵥ k = (∑ x, f x * ∑ a, g (step a x)) - (∑ x, f x) * (b * m) := by
    simp only [dotProduct,k,y,b,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_sub,Finset.sum_mul]
  have bpos : 0 < b := by unfold b; positivity
  have cross : 2 * (f ⬝ᵥ k) ≤ (b*r)*(energy f + energy g) := by
    have a := nonneg ((b*r) • f - k)
    rw [energy,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm k ((b*r) • f),
      ← energy,← energy,energy_smul,smul_dotProduct,smul_eq_mul] at a
    have z : energy k ≤ (b*r)^2 * energy g :=
      (h.scale hy hQ).trans (mul_le_mul_of_nonneg_left ey (sq_nonneg _))
    apply le_of_mul_le_mul_left _ (mul_pos bpos hr)
    linarith only [a,z]
  rw [ke] at cross
  have mean := mul_nonneg bpos.le (div_nonneg
    (sq_nonneg ((∑ x, f x) - (∑ x, g x))) (Nat.cast_nonneg (α := ℚ) (Fintype.card X)))
  unfold m b at *
  simp only [div_eq_mul_inv] at *
  linarith only [cross,mean]

theorem paired {U : Type} [Fintype U] (e : U ≃ U)
    (h : Contracts step Q) {r : ℚ} (hr : 0 < r) (hQ : 1 ≤ r^16 * Q)
    (f : U → X → ℚ) (hf : ∀ t x, 0 ≤ f t x) :
    (∑ t, ∑ x, f t x * ∑ a, f (e t) (step a x)) ≤ (Fintype.card A : ℚ) *
      ((∑ t, ∑ x, f t x)^2 / Fintype.card X + r * ∑ t, energy (f t)) := by
  let p t := (∑ x, f t x)^2 / Fintype.card X + r * energy (f t)
  have z : ∑ t, 2 * (∑ x, f t x * ∑ a, f (e t) (step a x)) ≤
      ∑ t, (Fintype.card A : ℚ) * (p t + p (e t)) :=
    Finset.sum_le_sum (fun t _ => pair h hr hQ _ _)
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,Equiv.sum_comp e p] at z
  have m : (∑ t, (∑ x, f t x)^2) ≤ (∑ t, ∑ x, f t x)^2 := by
    rw [sq (∑ t, ∑ x, f t x),Finset.sum_mul]
    apply Finset.sum_le_sum
    intro t _
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun t => ∑ x, f t x)
        (fun t _ => Finset.sum_nonneg fun x _ => hf t x) (Finset.mem_univ t))
      (Finset.sum_nonneg fun x _ => hf t x)
  apply le_trans (b := (Fintype.card A : ℚ) * ∑ t, p t) (by linarith only [z])
  simp only [p,Finset.sum_add_distrib,div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right m (by positivity)) _) (by positivity)

end

variable {S : Type} {P : Alphabet D R} {T : Levels P S} [DecidableEq D]
abbrev Flag (T : Levels P S) := (D → Bool) × T.Group × (∀ i, P.Letter i)

def flip (i : D) (z : Flag T) : Flag T :=
  (Point.toggle i z.1,z.2.1 * T.tag (z.2.2 i),fun j => P.move (z.2.2 i) (z.2.2 j))

def bits (i : D) : (D → Bool) ≃ (D → Bool) :=
  Function.Involutive.toPerm (Point.toggle i) (by
    intro t; funext j; by_cases e : j = i <;> simp [Point.toggle,e])

theorem flip_flip [IsDomain R] (i : D) (z : Flag T) : flip i (flip i z) = z := by
  have b : Point.toggle i (Point.toggle i z.1) = z.1 := (bits i).symm_apply_apply _
  simp only [flip,b,P.own,mul_assoc,T.step_back,mul_one,P.reverse]

def key (I : Finset D) (z : Flag T) : (D → Bool) × Transverse.State T I :=
  (z.1,z.2.1,fun j => z.2.2 j.val)

def Reads (I : Finset D) (f : Flag T → ℚ) : Prop :=
  ∀ x y, key I x = key I y → f x = f y

omit [DecidableEq D] in
theorem agree {I : Finset D} {z w : Flag T} :
    key I z = key I w ↔ z.1 = w.1 ∧ z.2.1 = w.2.1 ∧ ∀ j ∈ I, z.2.2 j = w.2.2 j := by
  simp only [key,Prod.mk.injEq,funext_iff,Subtype.forall,Finset.mem_coe]

omit [DecidableEq D] in
theorem Reads.more {I J : Finset D} {f : Flag T → ℚ} (h : Reads I f)
    (e : I ⊆ J) : Reads J f := by
  intro x y g
  obtain ⟨a,b,c⟩ := agree.mp g
  exact h _ _ (agree.mpr ⟨a,b,fun j hj => c j (e hj)⟩)

theorem Reads.step {I : Finset D} {f : Flag T → ℚ} (h : Reads I f)
    (i : D) : Reads (insert i I) (fun x => f (flip i x)) := by
  intro x y g
  obtain ⟨a,b,c⟩ := agree.mp g
  have e := c i (Finset.mem_insert_self i I)
  apply h
  apply agree.mpr
  simp only [flip,a,b,e,true_and]
  intro j hj
  rw [c j (Finset.mem_insert_of_mem hj)]

def pack (T : Levels P S) (I : Finset D) {i : D} (hi : i ∉ I) :
    Flag T ≃ (((D → Bool) × Transverse.State T I) × P.Letter i) ×
      (∀ j : {k : {d // d ∉ I} // k ≠ ⟨i,hi⟩}, P.Letter j.val.val) :=
  let e := Equiv.piEquivPiSubtypeProd (· ∈ I) P.Letter
  let u := Equiv.piSplitAt (⟨i,hi⟩ : {d // d ∉ I}) (fun k => P.Letter k.val)
  ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr
    (e.trans ((Equiv.refl _).prodCongr u)))).trans
    (((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodAssoc _ _ _).symm))


section
variable {A X U E Z : Type} [Fintype A] [Nonempty A] [Fintype X] [Nonempty X]
  [Fintype U] [Fintype E] [Nonempty E] [Fintype Z] {step : A → X → X} {Q : ℕ}

/-- Include arbitrary spectator coordinates. No equidistribution between
the bit fibres is required. -/
theorem lift (e : U ≃ U) (p : Z ≃ ((U × X) × A) × E)
    (h : Contracts step Q) {r n : ℚ} (hr : 0 < r) (hQ : 1 ≤ r^16 * Q)
    (hn : 0 < n) (size : n ≤ Fintype.card X)
    (f : U → X → ℚ) (hf : ∀ t x, 0 ≤ f t x)
    (g : Z → ℚ) (u : Z → Z)
    (a : ∀ z, g z = f (p z).1.1.1 (p z).1.1.2)
    (b : ∀ z, g (u z) = f (e (p z).1.1.1) (step (p z).1.2 (p z).1.1.2)) :
    (∑ z, g z * g (u z)) ≤ (∑ z, g z)^2 / n + r * energy g := by
  let m : ℚ := Fintype.card E
  let k : ℚ := Fintype.card A
  have mk : 1 ≤ m*k := by
    unfold m k
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      Fintype.card_pos.ne' Fintype.card_pos.ne')
  have transfer (v : U → X → A → ℚ) :
      (∑ z, v (p z).1.1.1 (p z).1.1.2 (p z).1.2) =
        m * ∑ t, ∑ x, ∑ a, v t x a := by
    rw [sum_pull p (fun y => v y.1.1 y.1.2 y.2),Fintype.sum_prod_type,Fintype.sum_prod_type]
  have mass : (∑ z, g z) = (m*k) * ∑ t, ∑ x, f t x := by
    simp_rw [a]
    rw [transfer (fun t x _ => f t x)]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,k,mul_assoc]
  have sqs : energy g = (m*k) * ∑ t, energy (f t) := by
    simp only [energy,dotProduct,a]
    rw [transfer (fun t x _ => f t x * f t x)]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,k,mul_assoc]
  rw [mass,sqs]
  conv_lhs =>
    arg 2; ext z
    rw [b,a]
  rw [transfer (fun t x y => f t x * f (e t) (step y x))]
  simp only [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (paired e h hr hQ f hf) (show 0 ≤ m by unfold m; positivity))
  rw [← mul_assoc,mul_add,mul_left_comm (m*k) r]
  apply add_le_add_left
  rw [← mul_div_assoc,mul_pow]
  apply le_trans (div_le_div_of_nonneg_left
    (mul_nonneg (zero_le_one.trans mk) (sq_nonneg _)) hn size)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith only [mk])
    (sq_nonneg _)) hn.le

end

variable [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)]

def Mixing (T : Levels P S) [Fintype T.Group] (r : ℚ) : Prop :=
  ∀ (I : Finset D) (i : D), i ∉ I → ∀ f : Flag T → ℚ, Reads I f → (∀ z, 0 ≤ f z) →
    (∑ z, f z * f (flip i z)) ≤ (∑ z, f z)^2 / Fintype.card T.Group + r * energy f

theorem mixing {r : ℚ} (hr : 0 < r)
    (step : ∀ (I : Finset D) (i : D), i ∉ I → ∃ Q : ℕ,
      Contracts (Transverse.step T (I : Set D) (i := i)) Q ∧ 1 ≤ r^16 * Q) :
    Mixing T r := by
  intro I i hi g h hg
  let : ∀ j, Nonempty (P.Letter j) := fun j => ⟨P.letter j none⟩
  obtain ⟨Q,hw,hQ⟩ := step I i hi
  let p := pack T I hi
  let f (t : D → Bool) (x : Transverse.State T I) :=
    g (p.symm (((t,x),P.letter i none),fun j => P.letter j.val.val none))
  have a (z : Flag T) : g z = f (key I z).1 (key I z).2 := by
    apply h
    change key I z = (p (p.symm ((key I z,P.letter i none),_))).1.1
    rw [Equiv.apply_symm_apply]
  refine lift (bits i) p hw hr hQ (by positivity) ?_ f (fun _ _ => hg _) g (flip i) a (fun z => a (flip i z))
  · have hj : Function.Injective (fun t : T.Group =>
        ((t,fun j => P.letter j.val none) : Transverse.State T I)) :=
      fun _ _ e => congrArg Prod.fst e
    exact_mod_cast Fintype.card_le_of_injective _ hj

theorem covers {n m M ν : ℕ} {B : Base n m M ν} (c : B.Cover)
    [Fintype c.labels.Group] [∀ i, Fintype (B.model.Letter i)]
    {e : ℕ} (h : 8*e ≤ M) : Mixing c.labels ((2:ℚ)^(ν*e))⁻¹ :=
  mixing (by positivity) fun I i hi => ⟨_,c.contraction I hi,B.decay i h⟩

def blend (I : Finset D) (z w : Flag T) : Flag T :=
  (z.1,z.2.1,fun j => if j ∈ I then z.2.2 j else w.2.2 j)

def aver (I : Finset D) (f : Flag T → ℚ) (z : Flag T) :=
  (∑ w : Flag T, f (blend I z w)) / Fintype.card (Flag T)

theorem volume : (0:ℚ) < Fintype.card (Flag T) := by
  let : Nonempty (Flag T) := ⟨(fun _ => false),1,fun i => P.letter i none⟩
  positivity

theorem read_aver (I : Finset D) (f : Flag T → ℚ) : Reads I (aver I f) := by
  intro z w h
  obtain ⟨a,b,c⟩ := agree.mp h
  have e (x : Flag T) : blend I z x = blend I w x := by
    simp only [blend,a,b,Prod.mk.injEq,true_and]
    funext j
    split
    · exact c j ‹_›
    · rfl
  simp only [aver,e]

theorem aver_bound (I : Finset D) (f : Flag T → ℚ) {k : ℚ} (h : ∀ z, f z ≤ k)
    (z : Flag T) : aver I f z ≤ k := by
  apply (div_le_iff₀ volume).mpr
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun w _ => h (blend I z w)))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm,le_refl]

theorem aver_nonneg (I : Finset D) (f : Flag T → ℚ) (h : ∀ z, 0 ≤ f z)
    (z : Flag T) : 0 ≤ aver I f z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => h _) (by positivity)

theorem aver_fix {I : Finset D} {f : Flag T → ℚ} (h : Reads I f) : aver I f = f := by
  funext z
  have e (w : Flag T) : f (blend I z w) = f z :=
    h _ _ (agree.mpr ⟨rfl,rfl,fun j hj => by simp [blend,hj]⟩)
  simp only [aver,e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _
    (ne_of_gt (volume (T := T)))]

theorem integrate {I : Finset D} {g : Flag T → ℚ} (h : Reads I g) (f : Flag T → ℚ) :
    (∑ z, g z * aver I f z) = ∑ z, g z * f z := by
  let swap (p : Flag T × Flag T) := (blend I p.1 p.2,blend I p.2 p.1)
  have e (z w : Flag T) : blend I (blend I z w) (blend I w z) = z := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    by_cases a : j ∈ I <;> simp [blend,a]
  have s : Function.Involutive swap := fun p => Prod.ext (e _ _) (e _ _)
  have t := Equiv.sum_comp (s.toPerm swap) (fun p => g p.1 * f p.1)
  change (∑ p : Flag T × Flag T, g (blend I p.1 p.2) * f (blend I p.1 p.2)) = _ at t
  have a (z w : Flag T) : g (blend I z w) = g z :=
    h _ _ (agree.mpr ⟨rfl,rfl,fun j hj => by simp [blend,hj]⟩)
  simp only [Fintype.sum_prod_type (α₁ := Flag T) (α₂ := Flag T),a,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum] at t
  simp only [aver,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  rw [t,mul_div_cancel_left₀ _ (ne_of_gt (volume (T := T)))]

abbrev Pattern (T : Levels P S) := Finset D → Flag T → ℚ

structure Support (j : ℕ) (f : Pattern T) : Prop where
  pure : ∀ J, J.card ≠ j → ∀ z, f J z = 0
  values : ∀ J z, f J z = 0 ∨ f J z = 1
  localize : ∀ J, Reads J (f J)
  stable : ∀ J, ∀ i ∈ J, ∀ z, f J (flip i z) = f J z

def above (f : Pattern T) (I : Finset D) (z : Flag T) :=
  ∑ J : Finset D with I ⊆ J, f J z

def free (f : Pattern T) (I : Finset D) (i : D) (z : Flag T) :=
  ∑ J : Finset D with I.erase i ⊆ J ∧ i ∉ J, f J z

def external (f : Pattern T) (I : Finset D) (i : D) (z : Flag T) :=
  free f I i (flip i z) + if i ∈ I then free f I i z else 0

def high (f : Pattern T) (I : Finset D) := aver I (above f I)

def mass (f : Pattern T) := ∑ z, above f ∅ z

def types (D : Type) [Fintype D] : ℚ := Fintype.card (Finset D)

namespace Support
variable {j : ℕ} {f : Pattern T} (s : Support j f)
include s

omit [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem pos (J : Finset D) (z : Flag T) : 0 ≤ f J z := by
  rcases s.values J z with e|e <;> norm_num [e]

omit [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem above_pos (I : Finset D) (z : Flag T) : 0 ≤ above f I z :=
  Finset.sum_nonneg fun J _ => s.pos J z

omit [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem compare {I J : Finset D} (h : I ⊆ J) (z : Flag T) :
    above f J z ≤ above f I z := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun K _ _ => s.pos K z)
  intro K hK
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans (Finset.mem_filter.mp hK).2⟩

theorem high_pos (I : Finset D) (z : Flag T) : 0 ≤ high f I z :=
  aver_nonneg _ _ (s.above_pos I) z

theorem high_bound (I : Finset D) (z : Flag T) : high f I z ≤ types D := by
  apply aver_bound
  intro y
  apply le_trans (s.compare (Finset.empty_subset I) y)
  simp only [above,Finset.empty_subset,Finset.filter_true,types]
  have e : (∑ J : Finset D, f J y) ≤ ∑ _ : Finset D, (1:ℚ) :=
    Finset.sum_le_sum fun J _ => by rcases s.values J y with h|h <;> norm_num [h]
  simpa using e

theorem high_mass (I : Finset D) : (∑ z, high f I z) ≤ mass f := by
  have t : Reads I (fun _ : Flag T => 1) := fun _ _ _ => rfl
  have h : (∑ z, high f I z) = ∑ z, above f I z := by simpa [high] using integrate t (above f I)
  rw [h]
  exact Finset.sum_le_sum fun _ _ => s.compare (Finset.empty_subset I) _

omit [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem above_flip {I : Finset D} {i : D} (hi : i ∈ I) (z : Flag T) :
    above f I (flip i z) = above f I z :=
  Finset.sum_congr rfl fun J hJ => s.stable J i ((Finset.mem_filter.mp hJ).2 hi) _

theorem high_flip [IsDomain R] {I : Finset D} {i : D} (hi : i ∈ I) (z : Flag T) :
    high f I (flip i z) = high f I z := by
  let a := z.2.2 i
  let e : Flag T ≃ Flag T :=
    { toFun := fun y => (y.1,y.2.1,fun j => P.move a (y.2.2 j))
      invFun := fun y => (y.1,y.2.1,fun j => P.move (P.back a) (y.2.2 j))
      left_inv := fun y => by simp only [P.reverse]
      right_inv := fun y => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        funext j
        exact (congrArg (fun b => P.move b (P.move (P.back a) (y.2.2 j)))
          (P.back_back a)).symm.trans (P.reverse (P.back a) (y.2.2 j)) }
  have eq (y : Flag T) : blend I (flip i z) (e y) = flip i (blend I z y) := by
    simp only [blend,flip,hi,ite_true,Prod.mk.injEq,true_and]
    funext j
    by_cases h : j ∈ I <;> simp only [h,ite_true,ite_false]; rfl
  unfold high aver
  rw [← Equiv.sum_comp e (fun y => above f I (blend I (flip i z) y))]
  simp only [eq,s.above_flip hi]

theorem full {I : Finset D} (h : I.card = j) : high f I = f I := by
  have a : above f I = f I := by
    funext z
    unfold above
    rw [Finset.sum_eq_single I]
    · intro J hJ ne
      exact s.pure J (fun e => ne (Finset.eq_of_subset_of_card_le
        (Finset.mem_filter.mp hJ).2 (by omega)).symm) z
    simp
  rw [high,a,aver_fix (s.localize I)]

/-- A facet missing i does not see the i-letter. This remains true
before the opposite-corner change even if other letters are read. -/
theorem charge (I : Finset D) (i : D) (g : Flag T → ℚ)
    (hg : Reads (insert i I) g) (pg : ∀ z, 0 ≤ g z) :
    (∑ z, g z * free f I i z) ≤ ∑ z, g z * high f (I.erase i) z := by
  rw [← integrate hg]
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (pg z)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro y _
  unfold free above
  apply le_trans (b := ∑ J : Finset D with I.erase i ⊆ J ∧ i ∉ J,
    f J (blend (I.erase i) z y))
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro J a
    have h := (Finset.mem_filter.mp a).2.2
    apply s.localize J
    apply agree.mpr
    refine ⟨rfl,rfl,fun k hk => ?_⟩
    have n : k ≠ i := by rintro rfl; contradiction
    simp [blend,n]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun J _ _ => s.pos J _)
  intro J a
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp a).2.1⟩

theorem cross {I J : Finset D} (h : I ⊆ J) :
    (∑ z, high f J z * high f I z) ≤ energy (high f I) := by
  have a := read_aver I (above f I)
  change Reads I (high f I) at a
  calc
    _ = ∑ z, high f I z * high f J z := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ z, high f I z * above f J z := integrate (a.more h) _
    _ ≤ ∑ z, high f I z * above f I z := Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (s.compare h z) (s.high_pos _ _)
    _ = _ := (integrate a (above f I)).symm

theorem boundary [IsDomain R] {r : ℚ} (mix : Mixing T r) (I : Finset D) (i : D) :
    (∑ z, high f I z * external f I i z) ≤
      if i ∈ I then 2 * energy (high f (I.erase i))
      else mass f ^ 2 / Fintype.card T.Group + r * energy (high f I) := by
  have b : Reads I (high f I) := read_aver _ _
  let e : Flag T ≃ Flag T := Function.Involutive.toPerm (flip i) (flip_flip i)
  have a : (∑ z, high f I z * free f I i (flip i z)) =
      ∑ z, high f I (flip i z) * free f I i z := by
    rw [← Equiv.sum_comp e (fun z => high f I z * free f I i (flip i z))]
    exact Finset.sum_congr rfl fun z _ => by
      change high f I (flip i z) * free f I i (flip i (flip i z)) = _
      rw [flip_flip]
  by_cases hi : i ∈ I
  · have u := (s.charge I i _ (b.more (Finset.subset_insert i I)) (s.high_pos I)).trans
      (s.cross (Finset.erase_subset i I))
    simp only [external,hi,ite_true,mul_add,Finset.sum_add_distrib,a,s.high_flip hi,two_mul]
    exact add_le_add u u
  simp only [external,hi,ite_false,add_zero,a]
  apply le_trans (s.charge I i _ (b.step i) (fun z => s.high_pos _ _))
  rw [Finset.erase_eq_of_notMem hi]
  have m := mix I i hi _ b (s.high_pos I)
  simp_rw [mul_comm (high f I (flip i _)) (high f I _)]
  exact m.trans (add_le_add_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg fun z _ => s.high_pos I z) (s.high_mass I) 2)
      (by positivity)) _)

end Support

/-- This is the local comparison, including the actual syndrome. Both
external occurrences count the same missing direction on their own side. -/
def StarBound (j : ℕ) (f : Pattern T) (k : ℚ) (v : Flag T → ℚ) :=
  ∀ I : Finset D, I.card ≤ j → ∀ z,
    high f I z ≤ k * aver I (fun w => v w + ∑ i, external f I i w) z

def factor (D : Type) [Fintype D] (k : ℚ) := 8 * (Fintype.card D + 1 : ℚ) * k
def loss (D : Type) [Fintype D] (k : ℚ) := types D * factor D k ^ (Fintype.card D + 1)

section
variable {d k r : ℚ}

theorem absorb (hd : 0 ≤ d) (hk : 1 ≤ k) (small : 2*k*d*r ≤ 1)
    {x p y : ℚ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hy : 0 ≤ y)
    (e : x ≤ k * (y + d * (2*p + y + r*x))) :
    x ≤ 4 * (d+1) * k * (p+y) := by
  have hk' : 0 ≤ k := zero_le_one.trans hk
  linarith only [e,mul_le_mul_of_nonneg_right small hx,
    mul_nonneg (mul_nonneg hd hk') hy, mul_nonneg hk' hp, mul_nonneg hk' hy]

end

theorem factor_one (D : Type) [Fintype D] {k : ℚ} (hk : 1 ≤ k) : 1 ≤ factor D k := by
  unfold factor
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
    (le_add_of_nonneg_left (Nat.cast_nonneg _))) hk

namespace Support
variable [IsDomain R] {j : ℕ} {f : Pattern T} {v : Flag T → ℚ} {k r : ℚ}
  (s : Support j f) (localBound : StarBound j f k v)
  (hv : ∀ z, 0 ≤ v z) (hk : 1 ≤ k) (hr : 0 ≤ r) (mix : Mixing T r)
  (small : 2*k*Fintype.card D*r ≤ 1)

include s localBound hv hk hr mix small

theorem descend (I : Finset D) (hI : I.card ≤ j) :
    energy (high f I) ≤ factor D k ^ (I.card+1) *
      (mass f ^ 2 / Fintype.card T.Group + types D * ∑ z, v z) := by
  let Y := mass f ^ 2 / Fintype.card T.Group + types D * ∑ z, v z
  have tn : 0 ≤ types D := by unfold types; positivity
  have vn := Finset.sum_nonneg (s := Finset.univ) (fun z _ => hv z)
  have yn : 0 ≤ Y := by unfold Y; positivity
  have hk' := zero_le_one.trans hk
  have one := factor_one D hk
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    let p := factor D k ^ I.card * Y
    have py : Y ≤ p := le_mul_of_one_le_left yn (one_le_pow₀ one)
    have pn := yn.trans py
    let H := high f I
    have hn := nonneg H
    have each (i : D) : (∑ z, H z * external f I i z) ≤ 2*p + Y + r*energy H := by
      apply (s.boundary mix I i).trans
      split
      · rename_i hi
        have a : energy (high f (I.erase i)) ≤ p := by
          have t := ih (I.erase i) (Finset.erase_ssubset hi)
            ((Finset.card_le_card (Finset.erase_subset i I)).trans hI)
          rw [Finset.card_erase_add_one hi] at t
          exact t
        linarith only [a,yn,mul_nonneg hr hn]
      have b : mass f ^ 2 / Fintype.card T.Group ≤ Y :=
        le_add_of_nonneg_right (mul_nonneg tn vn)
      exact add_le_add_left (b.trans (le_add_of_nonneg_left (by positivity))) _
    have w : (∑ z, H z * v z) ≤ Y := by
      apply le_trans _ (le_add_of_nonneg_left (by positivity))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (s.high_bound _ _) (hv z))
    have est : energy H ≤ k * (Y + Fintype.card D * (2*p + Y + r*energy H)) := by
      calc
        energy H ≤ ∑ z, H z * (k * aver I (fun w => v w + ∑ i, external f I i w) z) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            (localBound I hI z) (s.high_pos _ _)
        _ = k * ∑ z, H z * (v z + ∑ i, external f I i z) := by
          simp_rw [mul_left_comm (H _) k]
          rw [← Finset.mul_sum,integrate (g := H) (read_aver I (above f I))]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hk'
          simp only [mul_add (H _),Finset.sum_add_distrib,Finset.mul_sum]
          apply add_le_add w
          rw [Finset.sum_comm]
          simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
            Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
    apply (absorb (Nat.cast_nonneg _) hk small hn pn yn est).trans
    apply le_trans (b := 4 * (Fintype.card D + 1 : ℚ) * k * (p+p))
      (mul_le_mul_of_nonneg_left (add_le_add_right py p) (by positivity))
    change _ ≤ factor D k ^ (I.card+1) * Y
    rw [pow_succ]
    unfold p factor
    exact le_of_eq (by ring)

theorem expansion : mass f ≤ loss D k *
    (mass f ^ 2 / Fintype.card T.Group + types D * ∑ z, v z) := by
  let Y := mass f ^ 2 / Fintype.card T.Group + types D * ∑ z, v z
  have vn := Finset.sum_nonneg (s := Finset.univ) (fun z _ => hv z)
  have yn : 0 ≤ Y := by unfold Y types; positivity
  have one := factor_one D hk
  have a (I : Finset D) : (∑ z, f I z) ≤ factor D k ^ (Fintype.card D + 1) * Y := by
    by_cases hI : I.card = j
    · have m : energy (high f I) = ∑ z, f I z := by
        rw [s.full hI]
        exact Finset.sum_congr rfl fun z _ => by rcases s.values I z with e|e <;> simp [e]
      rw [← m]
      exact (s.descend localBound hv hk hr mix small I hI.le).trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one (Nat.add_le_add_right (Finset.card_le_univ I) 1)) yn)
    simp only [s.pure I hI,Finset.sum_const_zero]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans one) _) yn
  conv_lhs => simp only [mass,above,Finset.empty_subset,Finset.filter_true]
  conv_lhs => rw [Finset.sum_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,loss,types,mul_assoc,Y] using
    Finset.sum_le_sum (s := Finset.univ) (fun I _ => a I)

end Support

/-! #### Counting the same blocks in global and corner coordinates -/

abbrev Faces (T : Levels P S) := Σ J : Finset D, Point.Face T J

def point (J : Finset D) (z : Flag T) : Point T J := ⟨z.1,z.2.1,fun i => z.2.2 i.val⟩

def addr (J : Finset D) (z : Flag T) : Faces T := ⟨J,Point.base (point J z)⟩

def Star (I : Finset D) (z : Flag T) (a : Faces T) :=
  I ⊆ a.1 ∧ ∃ w, key I w = key I z ∧ addr a.1 w = a

omit [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem addr_eq {J : Finset D} {z w : Flag T} (h : key J z = key J w) : addr J z = addr J w := by
  obtain ⟨a,b,c⟩ := agree.mp h
  have e : point J z = point J w := Point.ext a b (funext fun j => c j.val j.property)
  rw [addr,addr,e]

variable [IsDomain R]

omit [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem addr_flip {J : Finset D} {i : D} (hi : i ∈ J) (z : Flag T) :
    addr J (flip i z) = addr J z :=
  congrArg (Sigma.mk J) (Point.base_flip (I := (J : Set D)) ⟨i,hi⟩ (point J z))

omit [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem specified {J : Finset D} {z w : Flag T} (h : addr J z = addr J w)
    (a : ∀ i ∈ J, z.1 i = w.1 i) : key J z = key J w := by
  have e : point J z = point J w :=
    Point.unique_corner (eq_of_heq (Sigma.mk.inj h).2) (fun j => a j.val j.property)
  exact congrArg (fun p : Point T J => (p.bit,p.level,p.letter)) e

omit [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem at_corner {I J : Finset D} {z w : Flag T} (hs : Star I z (addr J w)) :
    (∀ i ∈ J, w.1 i = z.1 i) ↔ key I w = key I z := by
  constructor
  · intro a
    obtain ⟨h,u,g,e⟩ := hs
    have b := (agree.mp g).1
    have m := agree.mp (specified (J := J) (z := w) (w := u) e.symm
      (fun i hi => (a i hi).trans (congrFun b.symm i)))
    exact (agree.mpr ⟨m.1,m.2.1,fun i hi => m.2.2 i (h hi)⟩).trans g
  exact fun e i _ => congrFun (agree.mp e).1 i

omit [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [IsDomain R] in
theorem onto : Function.Surjective (fun x : Finset D × Flag T => addr x.1 x.2) := by
  rintro ⟨J,x⟩
  let z : Flag T := (x.val.bit,x.val.level,fun i =>
    if h : i ∈ J then x.val.letter ⟨i,h⟩ else P.letter i none)
  have e : point J z = x.val := by
    refine Point.ext rfl rfl ?_
    funext j
    simp only [point,z]
    split
    · rfl
    · rename_i hj
      exact False.elim (hj j.property)
  refine ⟨(J,z),?_⟩
  change addr J z = Sigma.mk J x
  rw [addr,e]
  exact congrArg (Sigma.mk J) (Subtype.ext (Point.seek_match _ _ _ x.property))

omit [IsDomain R] in
theorem finite : Finite (Faces T) := Finite.of_surjective _ onto

open scoped Classical

theorem parity (g : Flag T → ℚ) (t : D → Bool) (J : Finset D)
    (inv : ∀ i ∈ J, ∀ w, g (flip i w) = g w) :
    (∑ w, g w) = (2:ℚ)^J.card * ∑ w, if ∀ i ∈ J, w.1 i = t i then g w else 0 := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    let a (z : Flag T) : ℚ := if ∀ j ∈ J, z.1 j = t j then g z else 0
    let b (z : Flag T) : ℚ := if ∀ j ∈ insert i J, z.1 j = t j then g z else 0
    have e (z : Flag T) : a z = b z + b (flip i z) := by
      have c : (∀ j ∈ J, (flip i z).1 j = t j) ↔ (∀ j ∈ J, z.1 j = t j) := by
        have r (j) (hj : j ∈ J) : (flip i z).1 j = z.1 j := by
          have n : j ≠ i := by rintro rfl; contradiction
          simp [flip,Point.toggle,n]
        exact ⟨fun h j hj => (r j hj).symm.trans (h j hj),fun h j hj => (r j hj).trans (h j hj)⟩
      have d : (flip i z).1 i = !z.1 i := by simp [flip,Point.toggle]
      simp only [a,b,Finset.forall_mem_insert,c,d,inv i (Finset.mem_insert_self _ _)]
      cases z.1 i <;> cases t i <;> simp
    let p : Flag T ≃ Flag T := Function.Involutive.toPerm (flip i) (flip_flip i)
    rw [ih (fun j hj => inv j (Finset.mem_insert_of_mem hj)),Finset.card_insert_of_notMem hi,pow_succ]
    change (2:ℚ)^J.card * ∑ z, a z = _ * ∑ z, b z
    simp_rw [e]
    rw [Finset.sum_add_distrib,show (∑ z, b (flip i z)) = ∑ z, b z from Equiv.sum_comp p b]
    ring

def mark (I : Finset D) (z w : Flag T) : ℚ := if key I w = key I z then 1 else 0

def fibre (I : Finset D) (z : Flag T) := ∑ w, mark I z w

omit [IsDomain R] in
theorem fibre_pos (I : Finset D) (z : Flag T) : 0 < fibre I z :=
  Finset.sum_pos' (fun w _ => by unfold mark; split <;> norm_num)
    ⟨z,Finset.mem_univ _,by simp [mark]⟩

omit [IsDomain R] in
theorem fibre_sum (I : Finset D) (z : Flag T) (g : Flag T → ℚ) :
    (∑ w, mark I z w * g w) = fibre I z * aver I g z := by
  have h : Reads I (mark I z) := by intro x y e; simp only [mark,e]
  rw [← integrate h,fibre,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  by_cases e : key I w = key I z
  · rw [read_aver I g w z e]
  simp [mark,e]

namespace Support
variable {j : ℕ} {f : Pattern T} (s : Support j f)
include s

/-- On a fixed upper star, changing from flag weights to the local
weights in the corner costs exactly one common factor in each degree. -/
theorem supported (I : Finset D) (z : Flag T)
    (h : ∀ J w, f J w ≠ 0 → Star I z (addr J w)) :
    mass f = (2:ℚ)^j * (fibre I z * high f I z) := by
  unfold high
  rw [← fibre_sum]
  simp only [mass,above,Finset.sum_filter,Finset.empty_subset,ite_true,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  by_cases hj : J.card = j
  · rw [parity (f J) z.1 J (s.stable J),hj,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases e : f J w = 0
    · simp [e]
    have a := h J w e
    have b : I ⊆ J := a.1
    simp only [mark,at_corner a,b,ite_true]
    split <;> simp
  simp [s.pure J hj]

end Support

open Transfer

variable {A : Type} [AddCommGroup A]

/-- Inactive letters and corner bits give a bound before choosing any
covering levels. -/
def copies (P : Alphabet D R) [∀ i, Fintype (P.Letter i)] :=
  Fintype.card ((D → Bool) × (∀ i, P.Letter i))

def cap (P : Alphabet D R) [∀ i, Fintype (P.Letter i)] :=
  Fintype.card (Finset D) * copies P

def occ (B : Blocks (Faces T) A) (x : A) : Pattern T :=
  fun J z => if x ∈ B.off (addr J z) then 0 else 1

def weight (B : Blocks (Faces T) A) (x : A) :=
  (Finset.univ.filter (fun p : Finset D × Flag T => x ∉ B.off (addr p.1 p.2))).card

def Over (B : Blocks (Faces T) A) (I : Finset D) (z : Flag T) (x : A) :=
  ∀ a, x ∉ B.off a → Star I z a

def Away (B : Blocks (Faces T) A) (I : Finset D) (z : Flag T) (x : A) :=
  ∀ a, Star I z a → x ∈ B.off a

def Grade (B : Blocks (Faces T) A) (j : ℕ) (x : A) :=
  ∀ a, x ∉ B.off a → a.1.card = j

variable {B : Blocks (Faces T) A} {j : ℕ} {x y : A}

omit [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem Grade.pattern (h : Grade B j x) : Support j (occ B x) where
  pure J hj w := by
    have a : x ∈ B.off (addr J w) := by by_contra e; exact hj (h _ e)
    simp [occ,a]
  values J w := by unfold occ; split <;> simp
  localize J z w e := by simp only [occ,addr_eq e]
  stable J i hi w := by simp only [occ,addr_flip hi]

omit [IsDomain R] in
theorem counted (B : Blocks (Faces T) A) (x : A) :
    mass (occ B x) = (weight B x : ℚ) := by
  simp only [mass,above,Finset.empty_subset,Finset.filter_true,weight,Finset.card_filter,
    Nat.cast_sum,Fintype.sum_prod_type (α₁ := Finset D) (α₂ := Flag T),occ]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun z _ => by
    by_cases h : x ∈ B.off (addr J z) <;> simp [h]

omit [IsDomain R] in
theorem weight_add (B : Blocks (Faces T) A) (x y : A) :
    weight B (x+y) ≤ weight B x + weight B y := by
  unfold weight
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro p hp
  simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and] at *
  by_contra! h
  exact hp ((B.off _).add_mem h.1 h.2)

omit [IsDomain R] in
theorem weight_split {I : Finset D} {z : Flag T} (a : Over B I z x) (b : Away B I z y) :
    weight B (x+y) = weight B x + weight B y := by
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_add,← counted,← counted,← counted]
  unfold mass above
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  unfold occ
  let U := B.off (addr J w)
  by_cases hx : x ∈ U
  · have h : x+y ∈ U ↔ y ∈ U := by
      constructor
      · intro e
        simpa using U.sub_mem e hx
      exact U.add_mem hx
    simp only [← show U = B.off (addr J w) from rfl,h,hx,ite_true,zero_add]
  have hy := b _ (a _ hx)
  have h : x+y ∉ U := fun e => hx (by simpa using U.sub_mem e hy)
  change y ∈ U at hy
  simp only [← show U = B.off (addr J w) from rfl,h,hx,hy,ite_true,ite_false,add_zero]

omit [IsDomain R] in
theorem cover_bound (B : Blocks (Faces T) A) (x : A) :
    weight B x ≤ cap P * Fintype.card T.Group := by
  apply le_trans (Finset.card_filter_le _ _)
  simp only [Finset.card_univ,Fintype.card_prod,cap,copies,Flag]
  exact le_of_eq (by ring)

variable [Fintype (Faces T)]

theorem conversion (B : Blocks (Faces T) A) (x : A) :
    B.count x ≤ weight B x ∧ weight B x ≤ copies P * B.count x := by
  let U := Finset.univ.filter (fun p : Finset D × Flag T => x ∉ B.off (addr p.1 p.2))
  let f (p : Finset D × Flag T) := addr p.1 p.2
  have e : ∀ p, p ∈ U ↔ f p ∈ B.support x := by
    intro p
    simp only [U,f,Finset.mem_filter,Finset.mem_univ,true_and,B.live]
  have a : B.support x ⊆ U.image f := by
    intro y hy
    obtain ⟨p,rfl⟩ := onto y
    exact Finset.mem_image.mpr ⟨p,(e p).mpr hy,rfl⟩
  refine ⟨(Finset.card_le_card a).trans Finset.card_image_le,?_⟩
  let g (p : Finset D × Flag T) := ((p.2.1,p.2.2.2),f p)
  have h : Function.Injective g := by
    rintro ⟨J,b,l,c⟩ ⟨K,d,m,u⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    change (b,c) = (d,u) at h₁
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
    have jk : J = K := congrArg Sigma.fst h₂
    subst K
    have hl : l = m := (agree.mp (specified (J := J) (z := (b,l,c)) (w := (b,m,c))
      h₂ (fun _ _ => rfl))).2.1
    rw [hl]
  have u : Set.MapsTo g ↑U ↑((Finset.univ : Finset ((D → Bool) × ∀ i, P.Letter i)) ×ˢ B.support x) :=
    fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ _,(e p).mp hp⟩
  simpa only [Finset.card_product,Finset.card_univ,copies,Blocks.count,U,weight] using
    Finset.card_le_card_of_injOn g u h.injOn

omit [IsDomain R] [Fintype T.Group] in
theorem Over.size {I : Finset D} {z : Flag T} (h : Over B I z x) : B.count x ≤ cap P := by
  let a (p : Finset D × (∀ i, P.Letter i)) := addr p.1 (z.1,z.2.1,p.2)
  have s : B.support x ⊆ Finset.univ.image a := by
    intro y hy
    obtain ⟨_,w,e,rfl'⟩ := h y ((B.live _ _).mp hy)
    obtain ⟨b,l,_⟩ := agree.mp e
    refine Finset.mem_image.mpr ⟨(y.1,w.2.2),Finset.mem_univ _,?_⟩
    exact (congrArg (addr y.1) (show (z.1,z.2.1,w.2.2) = w by rw [← b,← l])).trans rfl'
  apply le_trans ((Finset.card_le_card s).trans Finset.card_image_le)
  simp only [Finset.card_univ,Fintype.card_prod,cap,copies]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ Fintype.card_pos)


omit [Fintype D] [IsDomain R] [Fintype (Faces T)] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem occ_nonneg (B : Blocks (Faces T) A) (x : A) (J : Finset D) (z : Flag T) :
    0 ≤ occ B x J z := by unfold occ; split <;> norm_num

def Incident (B : Blocks (Faces T) A) (δ : A →+ A) :=
  ∀ x J z, δ x ∉ B.off (addr J z) → ∃ i ∈ J,
    x ∉ B.off (addr (J.erase i) z) ∨ x ∉ B.off (addr (J.erase i) (flip i z))

def bill (f : Pattern T) (I J : Finset D) (i : D) (z : Flag T) : ℚ :=
  if i ∈ J then
    f (J.erase i) (flip i z) + if i ∈ I then f (J.erase i) z else 0
  else 0

section
variable {I : Finset D} {z : Flag T} {δ : A →+ A}
omit [Fintype D] [IsDomain R] [Fintype (Faces T)] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem terms (B : Blocks (Faces T) A) (x : A) (I J : Finset D) (i : D) (z : Flag T) :
    0 ≤ bill (occ B x) I J i z := by
  unfold bill
  split
  · refine add_nonneg (occ_nonneg _ _ _ _) ?_
    split
    · exact occ_nonneg _ _ _ _
    · exact le_rfl
  · exact le_rfl

omit [IsDomain R] [Fintype (Faces T)] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem charge_sum (x : A) (I : Finset D) (i : D) (w : Flag T) :
    (∑ J : Finset D with I ⊆ J, bill (occ B x) I J i w) ≤ external (occ B x) I i w := by
  let f := occ B x
  let g (J : Finset D) := f J (flip i w) + if i ∈ I then f J w else 0
  have rhs : external f I i w = ∑ J : Finset D with I.erase i ⊆ J ∧ i ∉ J, g J := by
    simp only [external,free,g,Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero]
  rw [rhs]
  change (∑ J : Finset D with I ⊆ J, if i ∈ J then g (J.erase i) else 0) ≤ _
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_injOn (fun J => J.erase i) ?_ ?_ (fun _ _ => le_rfl) ?_
  · intro J hj K hk h
    have a := congrArg (insert i) h
    rwa [Finset.insert_erase (Finset.mem_filter.mp hj).2,
      Finset.insert_erase (Finset.mem_filter.mp hk).2] at a
  · intro J hj
    obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.erase_subset_erase i
      (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).2, Finset.notMem_erase _ _⟩
  · intro J _ _
    unfold g f
    split
    · exact add_nonneg (occ_nonneg _ _ _ _) (occ_nonneg _ _ _ _)
    · exact add_nonneg (occ_nonneg _ _ _ _) le_rfl

omit [IsDomain R] [Fintype (Faces T)] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem remaining (a : Over B I z x) (b : Away B I z y)
    (h : Incident B δ) (w : Flag T) (e : key I w = key I z) :
    above (occ B (δ x)) I w ≤ above (occ B (δ (x+y))) ∅ w +
      ∑ i, external (occ B (x+y)) I i w := by
  have c (J : Finset D) (hJ : I ⊆ J) : occ B (δ x) J w ≤
      occ B (δ (x+y)) J w + ∑ i, bill (occ B (x+y)) I J i w := by
    have t (i : D) := terms B (x+y) I J i w
    have p := Finset.sum_nonneg (s := Finset.univ) (fun i _ => t i)
    by_cases hx : δ x ∈ B.off (addr J w)
    · rw [occ,ite_eq_left hx]
      exact add_nonneg (occ_nonneg _ _ _ _) p
    by_cases hy : δ (x+y) ∈ B.off (addr J w)
    · have ny : δ y ∉ B.off (addr J w) := by
        intro m
        rw [map_add] at hy
        exact hx (by simpa using (B.off _).sub_mem hy m)
      have live (L : Faces T) (n : y ∉ B.off L) : x+y ∉ B.off L := by
        have hx' : x ∈ B.off L := by by_contra q; exact n (b L (a L q))
        intro q
        exact n (by simpa using (B.off L).sub_mem q hx')
      obtain ⟨i,hi,u⟩ := h y J w ny
      rw [occ,ite_eq_right hx,occ,ite_eq_left hy,zero_add]
      apply le_trans _ (Finset.single_le_sum (fun i _ => t i) (Finset.mem_univ i))
      rw [bill,ite_eq_left hi]
      rcases u with u|u
      · have m : i ∈ I := by
          by_contra q
          exact u (b _ ⟨Finset.subset_erase.mpr ⟨hJ,q⟩,w,e,rfl⟩)
        rw [ite_eq_left m]
        apply le_add_of_nonneg_of_le (occ_nonneg _ _ _ _)
        simp [occ,live _ u]
      rw [occ,ite_eq_right (live _ u)]
      apply le_add_of_nonneg_right
      split
      · exact occ_nonneg _ _ _ _
      · exact le_rfl
    rw [occ,ite_eq_right hx,occ,ite_eq_right hy]
    exact le_add_of_nonneg_right p
  have q := Finset.sum_le_sum (s := Finset.univ.filter (fun J => I ⊆ J))
    (fun J hJ => c J (Finset.mem_filter.mp hJ).2)
  rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun J i => bill (occ B (x+y)) I J i w)] at q
  apply q.trans
  apply add_le_add _ (Finset.sum_le_sum fun i _ => charge_sum _ I i w)
  simp only [above,Finset.empty_subset,Finset.filter_true]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun J _ _ => occ_nonneg _ _ _ _)

end

/-- One graded row on the same faces. In the transpose construction
the ambient group can be the entire incidence space and the degrees
are the horizontal degrees in the vertical kernel. -/
structure Row (T : Levels P S) (A : Type) [AddCommGroup A] where
  blocks : Blocks (Faces T) A
  grade : ℕ → AddSubgroup A
  δ : A →+ A
  square : ∀ x, δ (δ x) = 0
  pure : ∀ {j x}, x ∈ grade j → Grade blocks j x
  up : ∀ {j x}, x ∈ grade j → δ x ∈ grade (j+1)
  incident : Incident blocks δ
  restrict : ∀ {j x}, x ∈ grade j → ∀ I z, ∃ u ∈ grade j, ∃ v ∈ grade j,
    Over blocks I z u ∧ Away blocks I z v ∧ x = u + v

namespace Row
variable (C : Row T A)

def Before (j : ℕ) := if j = 0 then (⊥ : AddSubgroup A) else C.grade (j-1)

/-- The only local input. Both conditions refer to the actual
restriction and the actual global differential. -/
structure Local (k : ℚ) : Prop where
  exactBelow : ∀ {j}, j < Fintype.card D → ∀ I : Finset D, I.card ≤ j → ∀ z x,
    x ∈ C.grade j → Over C.blocks I z x → C.δ x = 0 →
    ∃ y ∈ C.Before j, Over C.blocks I z y ∧ C.δ y = x
  filling : ∀ {j}, j < Fintype.card D → ∀ I : Finset D, I.card ≤ j → ∀ z x,
    x ∈ C.grade j → Over C.blocks I z x →
    ∃ y ∈ C.grade j, Over C.blocks I z y ∧ C.δ y = C.δ x ∧
      high (occ C.blocks y) I z ≤ k * high (occ C.blocks (C.δ x)) I z

def Minimum (j : ℕ) (x : A) : Prop :=
  ∀ y ∈ C.Before j, C.blocks.count y ≤ cap P →
    weight C.blocks x ≤ weight C.blocks (x - C.δ y)

variable {C} {k r : ℚ}

omit [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)]
    [Fintype (Faces T)] [IsDomain R] in
theorem prev (C : Row T A) (j : ℕ) {y : A} (hy : y ∈ C.Before j) :
    C.δ y ∈ C.grade j := by
  cases j with
  | zero =>
    have e : y = 0 := by simpa [Before] using hy
    rw [e,map_zero]
    exact (C.grade _).zero_mem
  | succ j =>
    apply C.up
    simpa [Before] using hy

theorem local_estimate (a : C.Local k) (hk : 1 ≤ k)
    (hj : j < Fintype.card D) (hx : x ∈ C.grade j) (hm : C.Minimum j x) :
    StarBound j (occ C.blocks x) k (above (occ C.blocks (C.δ x)) ∅) := by
  intro I hI z
  obtain ⟨u,hu,v,_,h,b,rfl⟩ := C.restrict hx I z
  obtain ⟨y,hy,o,dy,size⟩ := a.filling hj I hI z u hu h
  have st : Over C.blocks I z (u-y) := by
    intro d hd
    by_contra e
    exact hd ((C.blocks.off d).sub_mem (by by_contra w; exact e (h d w))
      (by by_contra w; exact e (o d w)))
  obtain ⟨t,ht,p,dt⟩ := a.exactBelow hj I hI z _ ((C.grade j).sub_mem hu hy) st
    (by rw [map_sub,dy,sub_self])
  have q := hm t ht p.size
  rw [dt,show u+v-(u-y) = y+v by abel,weight_split h b,weight_split o b] at q
  have main : high (occ C.blocks u) I z ≤ high (occ C.blocks y) I z := by
    have m : mass (occ C.blocks u) ≤ mass (occ C.blocks y) := by
      rw [counted,counted]
      exact_mod_cast Nat.le_of_add_le_add_right q
    rw [(C.pure hu).pattern.supported I z (fun J w g =>
      h _ (by intro e; simp [occ,e] at g)),(C.pure hy).pattern.supported I z (fun J w g =>
      o _ (by intro e; simp [occ,e] at g))] at m
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left m (by positivity)) (fibre_pos _ _)
  have ek (w : Flag T) : key I (blend I z w) = key I z :=
    agree.mpr ⟨rfl,rfl,fun i hi => by simp [blend,hi]⟩
  have same : high (occ C.blocks (u+v)) I z = high (occ C.blocks u) I z := by
    unfold high aver
    congr 1
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun J hJ => ?_
    let U := C.blocks.off (addr J (blend I z w))
    have hv : v ∈ U := b _ ⟨(Finset.mem_filter.mp hJ).2,_,ek w,rfl⟩
    have e : u+v ∈ U ↔ u ∈ U :=
      ⟨fun m => by simpa using U.sub_mem m hv,fun m => U.add_mem m hv⟩
    unfold occ
    exact if_congr e rfl rfl
  rw [same]
  apply (main.trans size).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hk)
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun w _ => remaining h b C.incident _ (ek w)) (by positivity)

theorem estimate (a : C.Local k) (hk : 1 ≤ k)
    (hr : 0 ≤ r) (mix : Mixing T r) (small : 2*k*Fintype.card D*r ≤ 1)
    (hj : j < Fintype.card D) (hx : x ∈ C.grade j) (hm : C.Minimum j x) :
    (weight C.blocks x : ℚ) ≤ loss D k * ((weight C.blocks x : ℚ)^2 /
      Fintype.card T.Group + types D * weight C.blocks (C.δ x)) := by
  rw [← counted,← counted]
  exact (C.pure hx).pattern.expansion (local_estimate a hk hj hx hm)
    ((C.pure (C.up hx)).pattern.above_pos _) hk hr mix small

/-- k is fixed on the base alphabet. The variable cover size enters
only in the denominator of the quadratic error. -/
structure Valid (C : Row T A) (k : ℕ) : Prop where
  one : 1 ≤ k
  localData : C.Local k
  gap : ∃ r : ℚ, 0 ≤ r ∧ Mixing T r ∧ 2*k*Fintype.card D*r ≤ 1

def twice (D : Type) [Fintype D] (k : ℕ) :=
  2 * (Fintype.card (Finset D) * (8 * (Fintype.card D + 1) * k) ^ (Fintype.card D + 1))

def scale (P : Alphabet D R) [∀ i, Fintype (P.Letter i)] (k : ℕ) :=
  twice D k * copies P

def bound (P : Alphabet D R) [∀ i, Fintype (P.Letter i)] (k : ℕ) :=
  (cap P + 1) * copies P + cap P * scale P k

def promised (P : Alphabet D R) [∀ i, Fintype (P.Letter i)] (k : ℕ) :=
  twice D k * Fintype.card (Finset D) * copies P

variable {K : ℕ}

theorem Valid.linear (a : C.Valid K) (hj : j < Fintype.card D) (hx : x ∈ C.grade j)
    (hm : C.Minimum j x) (hl : twice D K * weight C.blocks x ≤ Fintype.card T.Group) :
    weight C.blocks x ≤ twice D K * Fintype.card (Finset D) * weight C.blocks (C.δ x) := by
  obtain ⟨r,hr,mix,small⟩ := a.gap
  have e := estimate a.localData (by exact_mod_cast a.one) hr mix small hj hx hm
  have t : (twice D K : ℚ) = 2 * loss D K := by
    simp only [twice,loss,types,factor,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat]
  have h : (2 * loss D K) * weight C.blocks x ≤ (Fintype.card T.Group : ℚ) := by
    rw [← t]
    exact_mod_cast hl
  have m : (2 * loss D K) * ((weight C.blocks x : ℚ)^2 / Fintype.card T.Group) ≤
      weight C.blocks x := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),sq,← mul_assoc,mul_comm (weight C.blocks x : ℚ)]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  apply (Nat.cast_le (α := ℚ)).mp
  rw [Nat.cast_mul,Nat.cast_mul,t]
  unfold types at e
  linarith only [e,m]

omit [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)]
    [Fintype (Faces T)] [IsDomain R] [DecidableEq D] in
theorem minimize {U : Type} (p : U → Prop) (w : U → ℕ) (e : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → w x ≤ w y := by
  have h : ∃ n, ∃ x, p x ∧ w x = n := by obtain ⟨x,hx⟩ := e; exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,eq⟩ := Nat.find_spec h
  exact ⟨x,hx,fun y hy => eq.le.trans (Nat.find_min' h ⟨y,hy,rfl⟩)⟩

/-- Pay for the primitive and penalize each unit of residual weight
by more than the support of an entire star. No algorithmic assumption
or finiteness of the symbol group is needed. -/
theorem Valid.cycles (a : C.Valid K) (hj : j < Fintype.card D)
    (hx : x ∈ C.grade j) (hz : C.δ x = 0)
    (hl : scale P K * C.blocks.count x ≤ Fintype.card T.Group) :
    ∃ y ∈ C.Before j, C.δ y = x ∧
      C.blocks.count y ≤ (cap P + 1) * copies P * C.blocks.count x := by
  let b := cap P + 1
  let cost (y : A) := b * weight C.blocks (x - C.δ y) + C.blocks.count y
  obtain ⟨y,hy,miny⟩ := minimize (· ∈ C.Before j) cost ⟨0,(C.Before j).zero_mem⟩
  have e0 : C.blocks.count 0 = 0 := (C.blocks.empty _).mpr rfl
  have le : b * weight C.blocks (x - C.δ y) + C.blocks.count y ≤ b * weight C.blocks x := by
    simpa only [cost,map_zero,sub_zero,e0,add_zero] using miny 0 (C.Before j).zero_mem
  have m : C.Minimum j (x - C.δ y) := by
    intro t ht ht'
    have g := miny (y+t) ((C.Before j).add_mem hy ht)
    simp only [cost,map_add,← sub_sub] at g
    by_contra! w
    have z := Nat.mul_le_mul_left b (Nat.succ_le_of_lt w)
    rw [Nat.mul_succ] at z
    have c := C.blocks.add y t
    unfold b at *
    omega
  have u : weight C.blocks (x - C.δ y) ≤ weight C.blocks x :=
    Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans le) (by unfold b; omega)
  have w : twice D K * weight C.blocks (x - C.δ y) ≤ Fintype.card T.Group := by
    refine le_trans (Nat.mul_le_mul_left _ (u.trans (conversion C.blocks x).2)) ?_
    rwa [← mul_assoc]
  have r := a.linear hj ((C.grade j).sub_mem hx (C.prev j hy)) m w
  rw [map_sub,hz,C.square,sub_zero] at r
  have z : weight C.blocks 0 = 0 := Nat.eq_zero_of_le_zero
    ((conversion C.blocks 0).2.trans_eq (by rw [e0,mul_zero]))
  rw [z,mul_zero] at r
  have er := (C.blocks.empty _).mp
    (Nat.eq_zero_of_le_zero ((conversion C.blocks _).1.trans r))
  refine ⟨y,hy,(sub_eq_zero.mp er).symm,(Nat.le_add_left _ _).trans (le.trans ?_)⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (conversion C.blocks x).2

/-- All attainable inputs into a degree strictly below the top. -/
theorem Valid.fills (a : C.Valid K) (hj : j+1 < Fintype.card D)
    (hx : x ∈ C.grade j) :
    ∃ y ∈ C.grade j, C.δ y = C.δ x ∧ C.blocks.count y ≤ bound P K * C.blocks.count (C.δ x) := by
  rw [bound,add_mul]
  by_cases hl : scale P K * C.blocks.count (C.δ x) ≤ Fintype.card T.Group
  · obtain ⟨y,hy,e,s⟩ := a.cycles hj (C.up hx) (C.square x) hl
    exact ⟨y,by simpa [Before] using hy,e,s.trans (Nat.le_add_right _ _)⟩
  refine ⟨x,hx,rfl,le_trans ?_ (Nat.le_add_left _ _)⟩
  rw [mul_assoc]
  exact (conversion C.blocks x).1.trans
    ((cover_bound C.blocks x).trans (Nat.mul_le_mul_left _ (le_of_not_ge hl)))

/-- A single total selector for the syndrome. Its guarantee includes
the last arrow, subject to the small preimage promise. -/
theorem Valid.trial (a : C.Valid K) (hj : j < Fintype.card D) :
    ∃ select : A → A, ∀ x ∈ C.grade j,
      scale P K * C.blocks.count x ≤ Fintype.card T.Group →
      select (C.δ x) ∈ C.grade j ∧ C.δ (select (C.δ x)) = C.δ x ∧
      C.blocks.count (select (C.δ x)) ≤ promised P K * C.blocks.count (C.δ x) := by
  have choose (s : A) : ∃ y, ∀ x ∈ C.grade j, C.δ x = s →
      y ∈ C.grade j ∧ C.δ y = s ∧ weight C.blocks y ≤ weight C.blocks x := by
    by_cases e : ∃ x ∈ C.grade j, C.δ x = s
    · obtain ⟨y,⟨hy,dy⟩,m⟩ := minimize (fun x => x ∈ C.grade j ∧ C.δ x = s) (weight C.blocks) e
      exact ⟨y,fun x hx he => ⟨hy,dy,m x ⟨hx,he⟩⟩⟩
    exact ⟨0,fun x hx he => False.elim (e ⟨x,hx,he⟩)⟩
  choose select h using choose
  refine ⟨select,?_⟩
  intro x hx hl
  let y := select (C.δ x)
  obtain ⟨hy,dy,le⟩ := h (C.δ x) x hx rfl
  have m : C.Minimum j y := by
    intro t ht _
    exact (h (C.δ x) (y-C.δ t) ((C.grade j).sub_mem hy (C.prev j ht))
      (by rw [map_sub,C.square,sub_zero]; exact dy)).2.2
  have w : twice D K * weight C.blocks y ≤ Fintype.card T.Group := by
    refine le_trans (Nat.mul_le_mul_left _ (le.trans (conversion C.blocks x).2)) ?_
    rwa [← mul_assoc]
  have g := a.linear hj hy m w
  rw [dy] at g
  refine ⟨hy,dy,(conversion C.blocks _).1.trans (g.trans ?_)⟩
  rw [promised,mul_assoc _ (copies P)]
  exact Nat.mul_le_mul_left _ (conversion C.blocks _).2

end Row

/-! The transpose row is the vertical kernel in the same list space
that appeared in E6. Its differential, grades and zero tests are fixed
before asking for the local corner data. -/
namespace Kernel
variable {X : Type} [AddCommGroup X] (L : Stair (Faces T) X A)

structure Charts : Prop where
  dim : L.dim = Fintype.card D
  pure : ∀ {j x}, L.Top j x → Grade L.lists j x
  incident : Incident L.lists L.H
  restrict : ∀ {j x}, L.Top j x → ∀ I z, ∃ u, L.Top j u ∧ ∃ v, L.Top j v ∧
    Over L.lists I z u ∧ Away L.lists I z v ∧ x = u + v

def row (c : Charts L) : Row T A where
  blocks := L.lists
  grade j := L.cell j L.dim ⊓ L.V.ker
  δ := L.H
  square := L.hh
  pure h := c.pure h
  up h := ⟨L.right h.1,by
    change L.V (L.H _) = 0
    rw [L.vh,show L.V _ = 0 from h.2,map_zero]⟩
  incident := c.incident
  restrict := c.restrict

variable {L} {d K : ℕ} {c : Charts L}

/-- These four conclusions are consumed together by the two adjacent
syndrome calls and the distance step of the same transfer. -/
theorem supply {p : ℕ} (hd : p+1+d+1 = L.dim) (h : (row L c).Valid K)
    {R₀ : ℕ} (r : Row.scale P K * R₀ ≤ Fintype.card T.Group) :
    (∀ b, L.Top d b → ∃ y, L.Top d y ∧ L.H y = L.H b ∧
       L.lists.count y ≤ Row.bound P K * L.lists.count (L.H b)) ∧
    (∀ z, L.Top (d+1) z → L.H z = 0 → L.lists.count z ≤ R₀ →
       ∃ y, L.Top d y ∧ L.H y = z) ∧
    (∃ g, L.Small d R₀ (Row.promised P K) g) ∧
    (∃ g, L.Small (d+1) R₀ (Row.promised P K) g) := by
  have e := c.dim
  have m : d+1 < Fintype.card D := by omega
  refine ⟨fun _ hb => h.fills m hb,?_,?_,?_⟩
  · intro z hz he hw
    obtain ⟨y,hy,p,_⟩ := h.cycles m hz he ((Nat.mul_le_mul_left _ hw).trans r)
    rw [Row.Before,ite_eq_right (by omega),Nat.add_sub_cancel] at hy
    exact ⟨y,hy,p⟩
  · obtain ⟨g,hg⟩ := h.trial (show d < Fintype.card D by omega)
    exact ⟨g,fun _ hx hw => hg _ hx ((Nat.mul_le_mul_left _ hw).trans r)⟩
  · obtain ⟨g,hg⟩ := h.trial m
    exact ⟨g,fun _ hx hw => hg _ hx ((Nat.mul_le_mul_left _ hw).trans r)⟩

end Kernel

section
variable {n m M ν : ℕ} {b : Base n m M ν} (c : b.Cover)
    [Fintype c.labels.Group] [∀ i, Fintype (b.model.Letter i)]

theorem on_cover (C : Row c.labels A) {K e : ℕ} (a : C.Local K) (h : 1 ≤ K)
    (he : 8*e ≤ M) (size : 2*K*n ≤ 2^(ν*e)) : C.Valid K := by
  refine ⟨h,a,_,by positivity,covers c he,?_⟩
  rw [Fintype.card_fin,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast size

end

theorem Incident.spread {δ : A →+ A} (h : Incident B δ) (x : A) :
    B.count (δ x) ≤ (2*Fintype.card D*copies P) * B.count x := by
  let u (x : A) := Finset.univ.filter (fun p : Finset D × Flag T =>
    x ∉ B.off (addr p.1 p.2))
  let f (i : D) (p : Finset D × Flag T) := (insert i p.1,p.2)
  let g (i : D) (p : Finset D × Flag T) := (insert i p.1,flip i p.2)
  let neigh (i : D) := (u x).image (f i) ∪ (u x).image (g i)
  have e : u (δ x) ⊆ Finset.univ.biUnion neigh := by
    rintro ⟨J,z⟩ hj
    obtain ⟨i,hi,a⟩ := h x J z (Finset.mem_filter.mp hj).2
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_union.mpr ?_⟩
    rcases a with a|a
    · exact Or.inl (Finset.mem_image.mpr ⟨(J.erase i,z),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,by simp [f,Finset.insert_erase hi]⟩)
    exact Or.inr (Finset.mem_image.mpr ⟨(J.erase i,flip i z),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,by simp [g,Finset.insert_erase hi,flip_flip]⟩)
  have t (i : D) : (neigh i).card ≤ weight B x + weight B x :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  apply (conversion B _).1.trans
  apply le_trans ((Finset.card_le_card e).trans Finset.card_biUnion_le)
  apply le_trans (Finset.sum_le_sum (fun i _ => t i))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,← two_mul]
  rw [mul_left_comm,mul_assoc 2]
  apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (conversion B x).2))
  exact le_of_eq (by ring)

namespace Binary

variable {B' X U V I J W : Type} [AddCommGroup B'] [AddCommGroup X]
    [Fintype I] [Fintype J] [Fintype W] [DecidableEq (Faces T)]
    {L : Stair (Faces T) X B'} {C : Row T A} {d K : ℕ}

/-- Primal coordinates and the dual coordinates of E6 use the same
physical positions, face assignment and width. -/
structure Dual (C : Row T A) (Z : Coordinates L d I) where
  put : (I → ZMod 2) →+ A
  grade : ∀ x, put x ∈ C.grade d
  onto : ∀ y ∈ C.grade d, ∃ x, put x = y
  live : ∀ x f, put x ∉ C.blocks.off f ↔ ∃ i, Z.atFace i = f ∧ x i ≠ 0

namespace Dual
variable {Z : Coordinates L d I} {Y : Coordinates L (d+1) J}
    (z : Dual C Z) (y : Dual C Y)

omit [IsDomain R] [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem packed (x : I → ZMod 2) :
    C.blocks.count (z.put x) ≤ Coordinates.bits x ∧ Coordinates.bits x ≤ Z.width * C.blocks.count (z.put x) := by
  have eq : C.blocks.support (z.put x) = L.faces.support (Z.put x) := by
    ext a
    rw [Blocks.live,Blocks.live,z.live,Z.live]
  unfold Blocks.count
  rw [eq]
  exact Z.packed _

def Link (M : (I → ZMod 2) →ₗ[ZMod 2] J → ZMod 2) :=
  ∀ x, y.put (M x) = C.δ (z.put x)

variable {M : (I → ZMod 2) →ₗ[ZMod 2] J → ZMod 2}
  {z y}

omit [IsDomain R] [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem inject : Function.Injective z.put := by
  intro x w h
  have m : z.put (x-w) = 0 := by rw [map_sub,h,sub_self]
  have a := (z.packed (x-w)).2
  rw [(C.blocks.empty _).mpr m,mul_zero] at a
  have t := (Z.packed (x-w)).1.trans a
  have e := (L.faces.empty _).mp (Nat.eq_zero_of_le_zero t)
  exact sub_eq_zero.mp ((Z.left _).symm.trans (by rw [e,map_zero]))

theorem Link.spread (l : z.Link y M) (x : I → ZMod 2) :
    Coordinates.bits (M x) ≤ Y.width * (2*Fintype.card D*copies P) * Coordinates.bits x := by
  apply (y.packed _).2.trans
  rw [l x,mul_assoc Y.width]
  exact Nat.mul_le_mul_left _ ((C.incident.spread _).trans (Nat.mul_le_mul_left _ (z.packed x).1))

theorem Link.fills (l : z.Link y M) (h : C.Valid K) (hd : d+1 < Fintype.card D)
    (x : I → ZMod 2) :
    ∃ w, M w = M x ∧ Coordinates.bits w ≤ Z.width * Row.bound P K * Coordinates.bits (M x) := by
  obtain ⟨u,hu,e,t⟩ := h.fills hd (z.grade x)
  obtain ⟨w,rfl⟩ := z.onto u hu
  refine ⟨w,inject (z := y) (by rw [l w,l x,e]),(z.packed _).2.trans ?_⟩
  rw [← l x] at t
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (t.trans (Nat.mul_le_mul_left _ (y.packed _).1))

theorem Link.cycles (l : z.Link y M) {O : Coordinates L (d+1+1) W} {o : Dual C O}
    {N : (J → ZMod 2) →ₗ[ZMod 2] W → ZMod 2} (b : y.Link o N)
    (h : C.Valid K) (hd : d+1 < Fintype.card D) (x : J → ZMod 2)
    (e : N x = 0) (hl : Row.scale P K * Coordinates.bits x ≤ Fintype.card T.Group) :
    ∃ w, M w = x := by
  have a : C.δ (y.put x) = 0 := by rw [← b x,e,map_zero]
  obtain ⟨u,hu,hu',_⟩ := h.cycles hd (y.grade x) a
    ((Nat.mul_le_mul_left _ (y.packed _).1).trans hl)
  rw [Row.Before,ite_eq_right (by omega),Nat.add_sub_cancel] at hu
  obtain ⟨w,rfl⟩ := z.onto u hu
  exact ⟨w,inject (z := y) (by rw [l w,hu'])⟩

end Dual
end Binary
end Shadow


/-! ### Finite interpolation on the unequal grids

Use the square exponents of FiniteGrid on the original progression.
Successive even and odd splits replace mixed Hasse derivatives. A
successful axis needs only a first derivative on the current grid.
-/
namespace Grid
open MvPolynomial
open scoped Classical

abbrev Poly (D K : Type) [CommRing K] := MvPolynomial D K
variable {K : Type} [Field K]

def Box (b : D → ℕ) (p : Poly D K) := ∀ i, p.degreeOf i ≤ b i


namespace Box
variable {p q : Poly D K} {a b : D → ℕ}

theorem mono (hp : Box a p) (h : ∀ i, a i ≤ b i) : Box b p := fun i => (hp i).trans (h i)

theorem zero : Box b (0 : Poly D K) := fun i => by simp

theorem one : Box b (1 : Poly D K) := fun i => by simp

theorem const (x : K) : Box b (C x) := fun i => by simp

theorem add (hp : Box b p) (hq : Box b q) : Box b (p+q) := fun i =>
  (degreeOf_add_le _ _ _).trans (max_le (hp i) (hq i))

theorem mul (hp : Box a p) (hq : Box b q) : Box (fun i => a i + b i) (p*q) :=
  fun i => (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hp i) (hq i))

theorem sum {U : Type} (s : Finset U) (f : U → Poly D K)
    (h : ∀ i ∈ s, Box b (f i)) : Box b (∑ i ∈ s, f i) := fun d =>
  (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => h i hi d)

theorem prod {U : Type} (s : Finset U) (f : U → Poly D K)
    (h : ∀ i ∈ s, Box b (f i)) : Box (fun i => s.card * b i) (∏ i ∈ s, f i) := by
  intro i
  exact (degreeOf_prod_le _ _ _).trans
    ((Finset.sum_le_sum fun j hj => h j hj i).trans_eq (by simp))

theorem det {U : Type} [Fintype U] [DecidableEq U] (M : Matrix U U (Poly D K))
    (h : ∀ i j, Box b (M i j)) : Box (fun i => Fintype.card U * b i) M.det := by
  rw [Matrix.det_apply]
  apply sum
  intro σ _
  have a := prod Finset.univ (fun i => M (σ i) i) (b := b) (fun i _ => h _ _)
  rw [Finset.card_univ] at a
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with w|w
  · rwa [w,one_smul]
  rw [w,Units.neg_smul,one_smul]
  intro i
  rw [degreeOf_neg]
  exact a i

theorem total [Fintype D] (hp : Box b p) : p.totalDegree ≤ ∑ j, b j := by
  rw [totalDegree_eq]
  apply Finset.sup_le
  intro m hm
  rw [Finsupp.card_toMultiset,Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_le_sum fun j _ => (monomial_le_degreeOf j hm).trans (hp j)

variable [DecidableEq D]

def raise (i : D) (b : D → ℕ) (j : D) := b j + if j = i then 1 else 0

theorem grow (i : D) (hp : Box b p) : Box (raise i b) (p*X i) := by
  intro j
  exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hp _) (degreeOf_X j i).le)

theorem wider (i : D) (hp : Box b p) : Box (raise i b) p :=
  hp.mono fun _ => Nat.le_add_right _ _

/-- The two summands keep their individual bounds. In the product step
the bound for the specified variable is smaller by exactly one. -/
theorem induction {P : (D → ℕ) → Poly D K → Prop}
    (c : ∀ b x, P b (C x))
    (add : ∀ b p q, P b p → P b q → P b (p+q))
    (step : ∀ b p i, Box b p → P b p → P (raise i b) (p*X i)) (h : Box b p) : P b p := by
  induction p using MvPolynomial.induction_on'' generalizing b with
  | C => exact c _ _
  | monomial_add a u q ha _ iq ia =>
    have m : q.coeff a = 0 := notMem_support_iff.mp ha
    apply add
    · apply ia
      intro i
      apply degreeOf_le_iff.mpr
      intro e he
      obtain rfl := Finset.mem_singleton.mp (support_monomial_subset he)
      apply (degreeOf_le_iff.mp (h i)) _
      rw [mem_support_iff,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,m,add_zero]
      exact mem_support_iff.mp he
    apply iq
    intro i
    apply degreeOf_le_iff.mpr
    intro e he
    have u : e ≠ a := fun eq => ha (eq ▸ he)
    apply (degreeOf_le_iff.mp (h i)) _
    rw [mem_support_iff,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_monomial,ite_eq_right u.symm,zero_add]
    exact mem_support_iff.mp he
  | mul_X p i ih =>
    by_cases w : p = 0
    · rw [w,zero_mul,← map_zero (C : K →+* Poly D K)]
      exact c _ _
    have hi := h i
    rw [(degreeOf_mul_X_eq_degreeOf_add_one_iff i p).mpr w] at hi
    let a (j : D) := b j - if j = i then 1 else 0
    have eq : b = raise i a := by
      funext j
      by_cases e : j = i
      · subst j
        simp only [raise,a,ite_true]
        omega
      simp [raise,a,e]
    have r : Box a p := by
      intro j
      by_cases e : j = i
      · subst j; simp only [a,ite_true]; omega
      simpa only [a,e,ite_false,Nat.sub_zero,degreeOf_mul_X_of_ne _ e] using h j
    rw [eq]
    exact step _ _ _ r (ih r)

end Box

variable [DecidableEq D]

def line (i : D) (t : D → K) : Poly D K →+* Polynomial K :=
  eval₂Hom Polynomial.C (fun j => Polynomial.C (t j) + if i = j then Polynomial.X else 0)

def dir (i : D) (t : D → K) (p : Poly D K) : K := (line i t p).coeff 1

@[simp] theorem dir_const (i : D) (t : D → K) (a : K) : dir i t (C a) = 0 := by
  simp [dir,line]

@[simp] theorem dir_var (i : D) (t : D → K) (j : D) :
    dir i t (X j) = if i = j then 1 else 0 := by
  by_cases e : i = j <;> simp [dir,line,e]

theorem dir_add (i : D) (t : D → K) (p q : Poly D K) :
    dir i t (p+q) = dir i t p + dir i t q := by simp [dir]

theorem line_const (i : D) (t : D → K) (p : Poly D K) :
    (line i t p).coeff 0 = eval t p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [line]
  | add p q h e => simp [h,e]
  | mul_X p j ih =>
    have a (f g : Polynomial K) : (f*g).coeff 0 = f.coeff 0 * g.coeff 0 := by
      rw [Polynomial.coeff_mul]; simp
    rw [map_mul,a,ih,map_mul,eval_X,line,eval₂Hom_X']
    by_cases e : i = j <;> simp [e]

theorem dir_mul (i : D) (t : D → K) (p q : Poly D K) :
    dir i t (p*q) = dir i t p * eval t q + eval t p * dir i t q := by
  unfold dir
  rw [map_mul,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (line i t p).coeff a * (line i t q).coeff b)]
  simp [Finset.sum_range_succ,line_const,add_comm]


def warp (σ : K →+* K) (m : D → ℕ) : Poly D K →+* Poly D K :=
  eval₂Hom (C.comp σ) (fun i => X i ^ m i)

omit [DecidableEq D] in
@[simp] theorem warp_X (σ : K →+* K) (m : D → ℕ) (i : D) :
    warp σ m (X i) = X i ^ m i := eval₂Hom_X' _ _ _

omit [DecidableEq D] in
@[simp] theorem warp_C (σ : K →+* K) (m : D → ℕ) (a : K) :
    warp σ m (C a) = C (σ a) := eval₂Hom_C _ _ _

omit [DecidableEq D] in
theorem eval_warp (σ : K →+* K) (m : D → ℕ) {z t : D → K}
    (h : ∀ i, z i ^ m i = σ (t i)) (p : Poly D K) :
    eval z (warp σ m p) = σ (eval t p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp,h]

theorem Box.warped (σ : K →+* K) (m : D → ℕ) {b : D → ℕ} {p : Poly D K}
    (h : Box b p) : Box (fun i => b i * m i) (warp σ m p) := by
  apply Box.induction (P := fun b p => Box (fun i => b i * m i) (warp σ m p)) _ _ _ h
  · intro b x; rw [warp_C]; exact Box.const _
  · intro b p q hp hq; rw [map_add]; exact hp.add hq
  intro b p i _ hp j
  rw [map_mul,warp_X]
  apply (degreeOf_mul_le _ _ _).trans
  by_cases e : j = i
  · subst j
    simp only [degreeOf_X_self_pow,Box.raise,ite_true,add_mul,one_mul]
    exact Nat.add_le_add_right (hp i) _
  simpa only [degreeOf_X_pow_of_ne _ e,Box.raise,e,ite_false,add_zero] using hp j

theorem warped_dir [CharP K 2] (σ : K →+* K) (m : D → ℕ) {z t : D → K}
    (h : ∀ i, z i ^ m i = σ (t i)) (i : D) (hi : m i = 1 ∨ Even (m i)) (p : Poly D K) :
    dir i z (warp σ m p) = if m i = 1 then σ (dir i t p) else 0 := by
  have a (j : D) : dir i z (warp σ m (X j)) =
      if m i = 1 then σ (dir i t (X j)) else 0 := by
    rw [warp_X]
    by_cases e : i = j
    · subst j
      by_cases f : m i = 1
      · simp [f]
      obtain ⟨n,hn⟩ := hi.resolve_left f
      rw [ite_eq_right f,hn,pow_add,dir_mul,mul_comm (dir _ _ _),CharTwo.add_self_eq_zero]
    have g (n : ℕ) : dir i z (X j ^ n) = 0 := by
      induction n with
      | zero => rw [pow_zero,← map_one (C : K →+* Poly D K),dir_const]
      | succ n ih => rw [pow_succ,dir_mul,ih,dir_var,ite_eq_right e]; ring
    simp [g,e]
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq =>
    rw [map_add,dir_add,hp,hq,dir_add,map_add]
    split <;> simp
  | mul_X p j ih =>
    rw [map_mul,dir_mul,ih,a,eval_warp σ m h,eval_warp σ m h,dir_mul,map_add,map_mul,map_mul]
    split <;> simp

def twiceAt (i j : D) : ℕ := if j = i then 2 else 1
def squareAt (i : D) (z : D → K) (j : D) := z j ^ twiceAt i j

def Part (i : D) (b : D → ℕ) (p : Poly D K) :=
  ∀ j, p.degreeOf j * twiceAt i j ≤ b j

def Split (i : D) (p a c : Poly D K) :=
  p = warp (RingHom.id K) (twiceAt i) a + warp (RingHom.id K) (twiceAt i) c * X i

theorem split_axis (i : D) {b : D → ℕ} {p : Poly D K} (hp : Box b p) :
    ∃ a c, Split i p a c ∧ Part i b a ∧ Part i b c ∧
      (c ≠ 0 → 2 * c.degreeOf i + 1 ≤ b i) := by
  apply Box.induction (P := fun b p => ∃ a c, Split i p a c ∧ Part i b a ∧
    Part i b c ∧ (c ≠ 0 → 2 * c.degreeOf i + 1 ≤ b i)) _ _ _ hp
  · intro b x
    exact ⟨C x,0,by simp [Split],fun _ => by simp,fun _ => by simp,by simp⟩
  · rintro b p q ⟨a,c,ep,ap,cp,ac⟩ ⟨d,f,eq,dp,fp,df⟩
    have plus {u v : Poly D K} (s : Part i b u) (t : Part i b v) : Part i b (u+v) := by
      intro j
      apply (Nat.mul_le_mul_right _ (degreeOf_add_le _ _ _)).trans
      rw [max_mul]
      exact max_le (s _) (t _)
    refine ⟨a+d,c+f,?_,plus ap dp,plus cp fp,?_⟩
    · unfold Split at *
      rw [ep,eq,map_add,map_add,add_mul]
      ring
    intro h
    by_cases ec : c = 0
    · rw [ec,zero_add] at h ⊢; exact df h
    by_cases ef : f = 0
    · rw [ef,add_zero]; exact ac ec
    have := degreeOf_add_le i c f
    specialize ac ec
    specialize df ef
    omega
  rintro b p j _ ⟨a,c,e,ha,hc,h⟩
  by_cases eq : j = i
  · subst j
    refine ⟨c * X i,a,?_,?_,fun j => (ha j).trans (Nat.le_add_right _ _),?_⟩
    · unfold Split at *
      rw [e,map_mul,warp_X]
      simp only [twiceAt,ite_true]
      ring
    · intro j
      by_cases n : j = i
      · subst j
        by_cases w : c = 0
        · simp [w]
        specialize h w
        have m := degreeOf_mul_X_self i c
        simp only [twiceAt,Box.raise,ite_true]
        omega
      simpa only [degreeOf_mul_X_of_ne _ n,Box.raise,n,ite_false,add_zero] using hc j
    intro _
    specialize ha i
    simp only [twiceAt,Box.raise,ite_true] at *
    omega
  have other {u : Poly D K} (s : Part i b u) : Part i (Box.raise j b) (u*X j) := by
    intro k
    by_cases r : k = j
    · subst k
      have l := degreeOf_mul_X_self j u
      specialize s j
      simp only [twiceAt,Box.raise,eq,ite_true,ite_false,mul_one] at *
      omega
    simpa only [degreeOf_mul_X_of_ne _ r,Box.raise,r,ite_false,add_zero] using s k
  refine ⟨a*X j,c*X j,?_,other ha,other hc,?_⟩
  · unfold Split at *
    rw [e,map_mul,map_mul,warp_X,twiceAt,ite_eq_right eq,pow_one]
    ring
  intro f
  rw [degreeOf_mul_X_of_ne _ (Ne.symm eq),Box.raise,ite_eq_right (Ne.symm eq),add_zero]
  exact h (left_ne_zero_of_mul f)

variable {b : D → ℕ} {p a c : Poly D K} {i : D}

theorem Split.atPoint (e : Split i p a c) (w : D → K) :
    eval w p = eval (squareAt i w) a + eval (squareAt i w) c * w i := by
  rw [e,map_add,map_mul,eval_X,eval_warp _ _ (t := squareAt i w) (fun j => rfl),
    eval_warp _ _ (t := squareAt i w) (fun j => rfl)]
  rfl

variable [CharP K 2]

theorem Split.tangent (e : Split i p a c) (w : D → K) (j : D) :
    dir j w p = if j = i then eval (squareAt i w) c
      else dir j (squareAt i w) a + dir j (squareAt i w) c * w i := by
  have o : twiceAt i j = 1 ∨ Even (twiceAt i j) := by
    by_cases f : j = i <;> simp [twiceAt,f]
  rw [e,dir_add,dir_mul,dir_var,eval_X,warped_dir _ _ (t := squareAt i w) (fun _ => rfl) j o,
    warped_dir _ _ (t := squareAt i w) (fun _ => rfl) j o,eval_warp _ _ (t := squareAt i w)
      (fun _ => rfl)]
  by_cases f : j = i <;> simp [twiceAt,f]

theorem square_inj (i : D) : Function.Injective (squareAt i (K := K)) := by
  intro w z h
  funext j
  have e := congrFun h j
  by_cases q : j = i
  · apply (frobenius K 2).injective
    simpa only [squareAt,twiceAt,q,ite_true,frobenius_def] using e
  simpa [squareAt,twiceAt,q] using e

def coord (m : D → ℕ) (x : D → K) (j : D) := x j ^ m j

def Alive (W : Set (D → K)) (g : Poly D K) := {w | w ∈ W ∧ eval w g ≠ 0}

def Eqn (W : Set (D → K)) (g : Poly D K) (m b : D → ℕ) (p : Poly D K) :=
  Box b p ∧ ∀ w ∈ Alive W g, eval (coord m w) p = 0

def Changes (z : D → K) (i : D) (p : Poly D K) :=
  ∃ u : D → K, (∀ j, j ≠ i → u j = z j) ∧ eval u p ≠ 0

structure Stage (W : Set (D → K)) (l : D → ℕ) (J : Finset D) where
  g : Poly D K
  cost : Box (fun j => J.card * l j) g
  live : (Alive W g).Nonempty
  m : D → ℕ
  inj : Function.Injective (coord m (K := K))
  b : D → ℕ
  bound : ∀ j, b j * m j ≤ l j
  cuts : ∀ w ∈ Alive W g, ∀ i, ∃ p, Eqn W g m b p ∧ Changes (coord m w) i p
  good : ∀ w ∈ Alive W g, ∀ i ∈ J, ∃ p, Eqn W g m b p ∧ dir i (coord m w) p ≠ 0


variable {W : Set (D → K)} {l : D → ℕ} {J : Finset D}


omit [CharP K 2] in
theorem Changes.positive {z : D → K} (h : Changes z i p) (hp : Box b p)
    (e : eval z p = 0) : 0 < b i := by
  obtain ⟨u,hu,hn⟩ := h
  by_contra! f
  apply hn
  refine Eq.trans ?_ e
  have t : b i = 0 → eval u p = eval z p := by
    apply Box.induction (P := fun b p => b i = 0 → eval u p = eval z p) _ _ _ hp
    · intros; simp
    · intro b p q hp hq g; rw [map_add,map_add,hp g,hq g]
    intro b p j _ ih g
    have n : j ≠ i := by rintro rfl; simp [Box.raise] at g
    simp only [Box.raise,Ne.symm n,ite_false,add_zero] at g
    rw [map_mul,map_mul,ih g,eval_X,eval_X,hu _ n]
  exact t (Nat.eq_zero_of_le_zero f)

namespace Stage
variable (s : Stage W l J)

theorem bisect (i : D) (hi : i ∉ J)
    (miss : ∀ w ∈ Alive W s.g, ∀ p, Eqn W s.g s.m s.b p → dir i (coord s.m w) p = 0) :
    ∃ v : Stage W l J, v.b i < s.b i := by
  let u := twiceAt i
  let d (j : D) := s.b j / u j
  let m (j : D) := s.m j * u j
  have pos (j) : 0 < u j := by unfold u twiceAt; split <;> decide
  have e (w : D → K) : coord m w = squareAt i (coord s.m w) :=
    funext fun j => pow_mul _ _ _
  have split (p : Poly D K) (hp : Eqn W s.g s.m s.b p) :
      ∃ a c, Split i p a c ∧ Eqn W s.g m d a ∧ Eqn W s.g m d c := by
    obtain ⟨a,c,t,ha,hc,_⟩ := split_axis i hp.1
    have r (w) (hw : w ∈ Alive W s.g) : eval (coord m w) c = 0 := by
      have z := miss w hw p hp
      rwa [t.tangent,ite_eq_left (Eq.refl i),← e] at z
    refine ⟨a,c,t,⟨fun j => (Nat.le_div_iff_mul_le (pos j)).mpr (ha j),?_⟩,
      fun j => (Nat.le_div_iff_mul_le (pos j)).mpr (hc j),r⟩
    intro w hw
    have z := hp.2 w hw
    rwa [t.atPoint,← e,r w hw,zero_mul,add_zero] at z

  obtain ⟨z,hz⟩ := s.live
  obtain ⟨p,hp,cp⟩ := s.cuts z hz i
  have lt : d i < s.b i := by
    have b := cp.positive hp.1 (hp.2 _ hz)
    simp only [d,u,twiceAt,ite_true]
    omega
  refine ⟨⟨s.g,s.cost,s.live,m,?_,d,?_,?_,?_⟩,lt⟩
  · intro w z eq
    rw [e,e] at eq
    exact s.inj (square_inj i eq)
  · intro j
    unfold m d
    rw [mul_comm (s.m j),← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (s.bound j)
  · intro w hw j
    obtain ⟨q,hq,v,hv,hv'⟩ := s.cuts w hw j
    obtain ⟨a,c,t,ha,hc⟩ := split q hq
    have qv (k) (hk : k ≠ j) : squareAt i v k = coord m w k := by rw [e]; simp only [squareAt,hv k hk]
    by_cases f : eval (squareAt i v) a = 0
    · refine ⟨c,hc,_,qv,?_⟩
      intro g
      exact hv' (by rw [t.atPoint,f,g,zero_mul,add_zero])
    exact ⟨a,ha,_,qv,f⟩
  intro w hw j hj
  have n : j ≠ i := by rintro rfl; contradiction
  obtain ⟨q,hq,u⟩ := s.good w hw j hj
  obtain ⟨a,c,t,ha,hc⟩ := split q hq
  by_cases f : dir j (coord m w) a = 0
  · refine ⟨c,hc,?_⟩
    intro g
    exact u (by rw [t.tangent,ite_eq_right n,← e,f,g,zero_mul,add_zero])
  exact ⟨a,ha,f⟩

theorem advance (i : D) (hi : i ∉ J) (s : Stage W l J) :
    Nonempty (Stage W l (insert i J)) := by
  by_cases ok : ∃ w ∈ Alive W s.g, ∃ p, Eqn W s.g s.m s.b p ∧ dir i (coord s.m w) p ≠ 0
  · obtain ⟨w,hw,p,hp,h⟩ := ok
    obtain ⟨a,c,t,_,hc,_⟩ := split_axis i hp.1
    let test := warp (RingHom.id K) s.m (warp (RingHom.id K) (twiceAt i) c)
    have eq (u : D → K) : eval u test = dir i (coord s.m u) p := by
      rw [t.tangent,ite_eq_left (Eq.refl i)]
      unfold test
      rw [eval_warp _ _ (t := coord s.m u) (fun _ => rfl),RingHom.id_apply,
        eval_warp _ _ (t := squareAt i (coord s.m u)) (fun _ => rfl),RingHom.id_apply]
    have box : Box l test := by
      have f : Box (fun j => c.degreeOf j) c := fun _ => le_rfl
      exact ((f.warped _ (twiceAt i)).warped _ s.m).mono fun j =>
        (Nat.mul_le_mul_right _ (hc j)).trans (s.bound j)
    have u (v) (a : v ∈ Alive W (s.g * test)) : v ∈ Alive W s.g ∧ dir i (coord s.m v) p ≠ 0 := by
      simpa only [Alive,Set.mem_ofPred_eq,map_mul,eq,mul_ne_zero_iff,and_assoc] using a
    have keep {q} (r : Eqn W s.g s.m s.b q) : Eqn W (s.g * test) s.m s.b q :=
      ⟨r.1,fun v hv => r.2 _ (u v hv).1⟩
    refine ⟨s.g * test,?_,⟨w,hw.1,by rw [map_mul,eq]; exact mul_ne_zero hw.2 h⟩,
      s.m,s.inj,s.b,s.bound,?_,?_⟩
    · exact (s.cost.mul box).mono fun j => by rw [Finset.card_insert_of_notMem hi,add_mul,one_mul]
    · intro v hv j
      obtain ⟨q,r,o⟩ := s.cuts v (u v hv).1 j
      exact ⟨q,keep r,o⟩
    intro v hv j hj
    rcases Finset.mem_insert.mp hj with rfl|k
    · exact ⟨p,keep hp,(u v hv).2⟩
    obtain ⟨q,r,o⟩ := s.good v (u v hv).1 j k
    exact ⟨q,keep r,o⟩
  push Not at ok
  obtain ⟨v,hv⟩ := s.bisect i hi ok
  exact advance i hi v
termination_by s.b i

end Stage

/-- Every retained point admits, in each direction, an equation with
nonzero ordinary partial. All the cuts together cost one original box
per direction, irrespective of the number of square steps. -/
theorem stages (W : Set (D → K)) (hw : W.Nonempty) (l : D → ℕ)
    (cut : ∀ w ∈ W, ∀ i, ∃ p, Box l p ∧ (∀ v ∈ W, eval v p = 0) ∧ Changes w i p)
    (J : Finset D) : Nonempty (Stage W l J) := by
  induction J using Finset.induction_on with
  | empty =>
    have a : Alive W 1 = W := by ext; simp [Alive]
    refine ⟨1,Box.one,a.symm ▸ hw,fun _ => 1,?_,l,by simp,?_,by simp⟩
    · intro x y h
      simpa [coord,funext_iff] using h
    intro w h i
    obtain ⟨p,b,v,c⟩ := cut w (a ▸ h) i
    refine ⟨p,⟨b,?_⟩,?_⟩
    · intro x hx
      rw [show coord (fun _ => 1) x = x from funext (fun _ => pow_one _)]
      exact v _ (a ▸ hx)
    rw [show coord (fun _ => 1) w = w from funext (fun _ => pow_one _)]
    exact c
  | @insert i J hi ih => exact ih.elim (Stage.advance i hi)

variable [Fintype D]

omit [CharP K 2] in
theorem difference (t : D → K) (h : Box b p) :
    ∃ v : D → Poly D K, (∀ j, Box b (v j)) ∧ (∀ j, eval t (v j) = dir j t p) ∧
      ∀ x, (∑ j, eval x (v j) * (x j - t j)) = eval x p - eval t p := by
  apply Box.induction (P := fun b p => ∃ v : D → Poly D K, (∀ j, Box b (v j)) ∧
    (∀ j, eval t (v j) = dir j t p) ∧
    ∀ x, (∑ j, eval x (v j) * (x j - t j)) = eval x p - eval t p) _ _ _ h
  · intro b a
    exact ⟨0,fun _ => Box.zero,by simp,by simp⟩
  · rintro b p q ⟨u,hu,du,eu⟩ ⟨v,hv,dv,ev⟩
    refine ⟨u+v,fun j => (hu j).add (hv j),?_,?_⟩
    · simp [du,dv,dir_add]
    intro x
    simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,eu,ev]
    ring
  rintro b p i _ ⟨u,hu,du,eu⟩
  refine ⟨fun j => u j * X i + if j = i then C (eval t p) else 0,?_,?_,?_⟩
  · intro j
    apply (Box.grow i (hu j)).add
    split
    · exact Box.const _
    · exact Box.zero
  · intro j
    by_cases e : j = i <;> simp [e,du,dir_mul]
  intro x
  simp only [map_add,map_mul,apply_ite (eval x),eval_X,eval_C,map_zero,add_mul,ite_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [mul_right_comm (eval x (u _)) (x i)]
  rw [← Finset.sum_mul,eu]
  ring

/-- The only arithmetic requirement on the point set. -/
structure Twists (W : Set (D → K)) (A : ℕ) where
  σ : D → K →+* K
  e : D → D → ℕ
  fixed : ∀ i, e i i = 1
  other : ∀ i j, i ≠ j → Even (e i j) ∧ e i j ≠ 1
  cost : ∀ i j, e i j ≤ A
  point : ∀ i, ∀ w ∈ W, ∀ j, w j ^ e i j = σ i (w j)

namespace Twists
variable {A : ℕ} (t : Twists W A)

def restrict {U : Set (D → K)} (h : U ⊆ W) : Twists U A :=
  { t with point := fun i w hw => t.point i w (h hw) }

include t

theorem sharpen (s : Stage W l Finset.univ) (w : D → K) (hw : w ∈ Alive W s.g) (i : D) :
    ∃ q, Box (fun j => A * s.b j) q ∧
      (∀ v ∈ Alive W s.g, eval (coord s.m v) q = 0) ∧
      dir i (coord s.m w) q ≠ 0 ∧ ∀ j, i ≠ j → dir j (coord s.m w) q = 0 := by
  obtain ⟨p,hp,h⟩ := s.good w hw i (Finset.mem_univ _)
  have g (v : D → K) (hv : v ∈ Alive W s.g) (j : D) :
      coord s.m v j ^ t.e i j = t.σ i (coord s.m v j) := by
    rw [coord,map_pow,← pow_mul,mul_comm,pow_mul,t.point i v hv.1]
  refine ⟨warp (t.σ i) (t.e i) p,?_,?_,?_,?_⟩
  · apply (hp.1.warped _ _).mono
    intro j
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (t.cost i j)
  · intro v hv
    rw [eval_warp _ _ (g v hv),hp.2 v hv,map_zero]
  · rw [warped_dir _ _ (g w hw) i (.inl (t.fixed i)),ite_eq_left (t.fixed i)]
    exact (map_ne_zero (t.σ i)).mpr h
  · intro j hj
    rw [warped_dir _ _ (g w hw) j (.inr (t.other _ _ hj).1),ite_eq_right (t.other _ _ hj).2]

/-- A single determinant separates a retained point. The multiplier
s.g removes exactly the points lost in earlier successful cuts. -/
theorem single (s : Stage W l Finset.univ) (w : D → K) (hw : w ∈ Alive W s.g) :
    ∃ p, Box (fun j => (Fintype.card D * (1+A)) * l j) p ∧ eval w p ≠ 0 ∧
      ∀ x ∈ W, x ≠ w → eval x p = 0 := by
  choose q hq eq dg off using fun i => t.sharpen s w hw i
  let z := coord s.m w
  choose v width val dif using fun i => difference z (hq i)
  let B := Matrix.of v
  let M (u : D → K) := (eval u).mapMatrix B
  have entry (u : D → K) (i j : D) : M u i j = eval u (v i j) := rfl
  have good : (M z).det ≠ 0 := by
    have a : M z = diagonal (fun i => dir i z (q i)) := by
      ext i j
      rw [entry,val,diagonal_apply]
      split
      · subst j; rfl
      · exact off i j ‹_›
    rw [a,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => dg i
  have vanish (x) (hx : x ∈ Alive W s.g) (n : x ≠ w) :
      (M (coord s.m x)).det = 0 := by
    let u := coord s.m x
    have e : M u *ᵥ (u-z) = 0 := by
      funext i
      change (∑ j, eval u (v i j) * (u j - z j)) = 0
      rw [dif]
      exact sub_eq_zero.mpr ((eq i x hx).trans (eq i w hw).symm)
    by_contra h
    have r : IsUnit (M u) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    exact n (s.inj (sub_eq_zero.mp ((Matrix.mulVec_injective_of_isUnit r)
      (e.trans (mulVec_zero _).symm))))
  let r := warp (RingHom.id K) s.m B.det
  have spec (x : D → K) : eval x r = (M (coord s.m x)).det := by
    unfold r M
    rw [eval_warp _ _ (t := coord s.m x) (fun _ => rfl),RingHom.id_apply,RingHom.map_det]
  refine ⟨s.g * r,?_,by rw [map_mul,spec]; exact mul_ne_zero hw.2 good,?_⟩
  · have widthB : Box (fun j => Fintype.card D * (A * s.b j)) B.det :=
      Box.det B (fun i j => width i j)
    apply (s.cost.mul (widthB.warped _ _)).mono
    intro j
    rw [Finset.card_univ]
    have b := Nat.mul_le_mul_left (Fintype.card D * A) (s.bound j)
    nlinarith only [b]
  intro x hx ne
  rw [map_mul,spec]
  by_cases h : eval x s.g = 0
  · rw [h,zero_mul]
  rw [vanish x ⟨hx,h⟩ ne,mul_zero]

theorem interpolate (fin : W.Finite) (l : D → ℕ)
    (cut : ∀ w ∈ W, ∀ i, ∃ p, Box l p ∧ (∀ v ∈ W, eval v p = 0) ∧ Changes w i p)
    (f : (D → K) → K) :
    ∃ p, Box (fun j => (Fintype.card D * (1+A)) * l j) p ∧ ∀ x ∈ W, eval x p = f x := by
  suffices ∀ U : Finset (D → K), (U : Set (D → K)) ⊆ W →
      ∃ p, Box (fun j => (Fintype.card D * (1+A)) * l j) p ∧ ∀ x ∈ U, eval x p = f x from
    by simpa only [fin.coe_toFinset,fin.mem_toFinset] using this fin.toFinset (by rw [fin.coe_toFinset])
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro e
    by_cases h : U.Nonempty
    · obtain ⟨s⟩ := stages (U : Set (D → K)) h l (fun w hw i => by
        obtain ⟨p,a,b,c⟩ := cut w (e hw) i
        exact ⟨p,a,fun v hv => b v (e hv),c⟩) Finset.univ
      obtain ⟨w,hw⟩ := s.live
      obtain ⟨p,hp,a,b⟩ := (t.restrict e).single s w hw
      obtain ⟨q,hq,c⟩ := ih (U.erase w) (Finset.erase_ssubset hw.1)
        (fun _ hz => e (Finset.mem_of_mem_erase hz))
      let u := (f w - eval w q) / eval w p
      refine ⟨q+C u*p,hq.add (fun j => (degreeOf_C_mul_le p j u).trans (hp j)),?_⟩
      intro x hx
      rw [map_add,map_mul,eval_C]
      by_cases n : x = w
      · subst x; rw [show u * eval w p = _ from div_mul_cancel₀ _ a]; ring
      rw [b x hx n,mul_zero,add_zero,c x (Finset.mem_erase.mpr ⟨n,hx⟩)]
    exact ⟨0,Box.zero,fun x hx => False.elim (h ⟨x,hx⟩)⟩

end Twists

def delta (u v : ℕ) := u-v+(v-u)

omit [DecidableEq D] [Fintype D] [CharP K 2] in
theorem periods (P u v k : ℕ) (e : P = v*(2*k+1)) :
    (P+u)^2 = delta u v ^ 2 + 4*v*((k+1)*(k*v+u)) := by
  rw [e]
  unfold delta
  rcases le_total u v with q|q
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le q
    rw [Nat.sub_eq_zero_of_le (Nat.le_add_right _ _),zero_add,Nat.add_sub_cancel_left]
    ring
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le q
  rw [Nat.sub_eq_zero_of_le (Nat.le_add_right _ _),add_zero,Nat.add_sub_cancel_left]
  ring

omit [DecidableEq D] [Fintype D] [CharP K 2] in
theorem rotate {x : K} {X v : ℕ} (hx : x ^ (X^(2*v)+1) = 1) (p : 0 < X) (a b : ℕ) :
    x ^ X^(a+4*v*b) = x ^ X^a := by
  have e : x ^ X^(4*v) = x := by
    let q := X^(2*v)
    have hq : 0 < q := pow_pos p _
    have h : q^2 = (q+1)*(q-1)+1 := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hq
      rw [ht,Nat.add_sub_cancel_left]
      ring
    rw [show 4*v = 2*v*2 by ring,pow_mul,h,pow_succ,pow_mul,
      show x^(q+1) = 1 from hx,one_pow,one_mul]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [mul_add,mul_one,← add_assoc,pow_add _ _ (4*v),mul_comm _ (X^(4*v)),pow_mul,e,ih]

omit [DecidableEq D] [Fintype D] [CharP K 2] in
theorem exponent_even {a : ℕ} (h : 0 < a) : Even (2^a) ∧ (2:ℕ)^a ≠ 1 := by
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le h
  rw [e,pow_add,pow_one]
  exact ⟨even_two.mul_right _,by omega⟩

/-- One coefficient Frobenius per row, of unrestricted order. The
substitutions cost only the square of the difference of the exponents. -/
def squares (W : Set (D → K)) (u : D → ℕ) (odd : ∀ i, Odd (u i))
    (inj : Function.Injective u) (ν : ℕ) (hν : 0 < ν) (L : ℕ)
    (spread : ∀ i j, delta (u i) (u j) ≤ L)
    (roots : ∀ w ∈ W, ∀ j, w j ^ ((2^ν : ℕ)^(2*u j)+1) = 1) :
    Twists W ((2^ν : ℕ)^(L^2)) where
  σ i := iterateFrobenius K 2 (ν*((∏ j, u j)+u i)^2)
  e i j := 2^(ν*delta (u i) (u j)^2)
  fixed i := by simp [delta]
  other i j ne := by
    have d : 0 < delta (u i) (u j) := by
      have := mt (@inj i j) ne
      unfold delta
      omega
    exact exponent_even (by positivity)
  cost i j := by
    rw [pow_mul]
    exact Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left (spread i j) _)
  point i w hw j := by
    have e : (∏ l, u l) = u j * ∏ l ∈ Finset.univ.erase j, u l :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have a : Odd (∏ l ∈ Finset.univ.erase j, u l) := by
      exact Finset.prod_induction u Odd (fun _ _ => Odd.mul) odd_one (fun k _ => odd k)
    obtain ⟨k,hk⟩ := a
    rw [iterateFrobenius_def,pow_mul,pow_mul,periods _ _ _ k (e.trans (by rw [hk]))]
    exact (rotate (roots w hw j) (by positivity) _ _).symm

/-- The same walking data work on every subtuple, including a
singleton. -/
def subgrid {n m M ν : ℕ} (b : Walk.Base n m M ν)
    (odd : Odd M) (e : D ↪ Fin n) (W : Set (D → K))
    (roots : ∀ w ∈ W, ∀ j, w j ^ ((b.w (e j)).size+1) = 1) :
    Twists W ((2^ν : ℕ)^((2*(n-1))^2)) := by
  let u (i : D) := M+2*((e i).val+1)
  refine squares W u ?_ ?_ ν b.pos (2*(n-1)) ?_ ?_
  · intro i
    obtain ⟨t,ht⟩ := odd
    exact ⟨t + ((e i).val+1),by unfold u; omega⟩
  · intro i j h
    apply e.injective
    apply Fin.ext
    unfold u at h
    omega
  · intro i j
    have := (e i).isLt
    have := (e j).isLt
    unfold delta u
    omega
  · intro w hw j
    have z := roots w hw j
    rw [Walk.Place.size,Walk.Place.width,b.spacing,← two_mul,
      show 2*(ν * (M+2*((e j).val+1))) = ν*(2*u j) by unfold u; ring,pow_mul] at z
    exact z



/-! #### From the interiors of the flats to extension on a closed set -/

end Grid

namespace Grid
open MvPolynomial
open scoped Classical

variable {K : Type} [Field K] [DecidableEq D]

def hold (J : Finset D) (v x : D → K) (i : D) := if i ∈ J then v i else x i

def freeze (J : Finset D) (v : D → K) : Poly D K →+* Poly D K :=
  eval₂Hom C (fun i => if i ∈ J then C (v i) else X i)

theorem eval_freeze (J : Finset D) (v x : D → K) (p : Poly D K) :
    eval x (freeze J v p) = eval (hold J v x) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [freeze]
  | add p q h e => simp [h,e]
  | mul_X p i h =>
    rw [map_mul,map_mul,h,map_mul,eval_X]
    by_cases w : i ∈ J <;> simp [hold,freeze,w]

theorem Box.freeze {b : D → ℕ} {p : Poly D K} (hp : Box b p) (J : Finset D) (v : D → K) :
    Box b (Grid.freeze J v p) := by
  apply Box.induction (P := fun b p => Box b (Grid.freeze J v p)) _ _ _ hp
  · intro b x
    rw [Grid.freeze,eval₂Hom_C]
    exact Box.const _
  · intro b p q h g
    rw [map_add]; exact h.add g
  intro b p i _ h
  rw [map_mul]
  have a : Grid.freeze J v (X i) = _ := eval₂Hom_X' _ _ _
  rw [a]
  split
  · exact fun j => (degreeOf_mul_C_le _ _ _).trans (h.wider i j)
  exact Box.grow i h

def space (E : D → Finset K) : Set (D → K) := {x | ∀ i, x i ∈ E i}

def Flat (E : D → Finset K) (T : Set (D → K)) (J : Finset D) (x : D → K) :=
  ∀ v ∈ space E, hold J v x ∈ T

def Ends (E : D → Finset K) (T : Set (D → K)) (J : Finset D) (x : D → K) :=
  Flat E T J x ∧ ∀ i ∉ J, ¬Flat E T (insert i J) x

def Closed (E : D → Finset K) (T : Set (D → K)) (l : D → ℕ) :=
  T ⊆ space E ∧ ∀ x ∈ space E, x ∉ T → ∃ p, Box l p ∧ (∀ t ∈ T, eval t p = 0) ∧ eval x p ≠ 0

variable {E : D → Finset K} {T : Set (D → K)} {l : D → ℕ} {J : Finset D} {v x : D → K}

omit [Field K] in
theorem hold_mem (J : Finset D) (hv : v ∈ space E) (hx : x ∈ space E) :
    hold J v x ∈ space E := by
  intro i
  unfold hold
  split
  · exact hv _
  exact hx _

omit [Field K] in
theorem Flat.sub {I : Finset D} (h : Flat E T J x) (hx : x ∈ space E)
    (e : I ⊆ J) : Flat E T I x := by
  intro v hv
  have a : hold I v x = hold J (hold I v x) x := by
    funext i
    by_cases b : i ∈ I
    · simp [hold,b,e b]
    simp [hold,b]
  rw [a]
  exact h _ (hold_mem I hv hx)

variable [Fintype D]

omit [DecidableEq D] [Field K] in
theorem space_finite (E : D → Finset K) : (space E).Finite := by
  have e : space E ⊆ Set.range (fun v : ∀ i, E i => fun i => (v i).val) :=
    fun x hx => ⟨fun i => ⟨x i,hx i⟩,rfl⟩
  exact (Set.finite_range _).subset e

theorem maximal (_cl : Closed E T l) (h : x ∈ T) : ∃ J, Ends E T J x := by
  let S := Finset.univ.filter fun J => Flat E T J x
  have a : Flat E T ∅ x := by
    intro v _
    rwa [show hold ∅ v x = x by funext j; simp [hold]]
  obtain ⟨J,hJ,m⟩ := Finset.exists_max_image S Finset.card
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩
  refine ⟨J,(Finset.mem_filter.mp hJ).2,?_⟩
  intro i hi p
  have b := m _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩)
  rw [Finset.card_insert_of_notMem hi] at b
  omega

def endSet (E : D → Finset K) (T : Set (D → K)) (J : Finset D) (v : D → K) :=
  hold J v '' {x | x ∈ T ∧ Ends E T J x}

omit [Fintype D] in
theorem Closed.cuts (cl : Closed E T l) (pos : ∀ i, 0 < l i)
    (J : Finset D) (v : D → K) :
    ∀ w ∈ endSet E T J v, ∀ i, ∃ p, Box l p ∧ (∀ u ∈ endSet E T J v, eval u p = 0) ∧
      Changes w i p := by
  rintro _ ⟨x,⟨hx,h,f⟩,rfl⟩ i
  by_cases hi : i ∈ J
  · refine ⟨X i - C (v i),?_,?_,?_⟩
    · intro j
      rw [sub_eq_add_neg]
      apply (degreeOf_add_le _ _ _).trans
      rw [degreeOf_neg,degreeOf_C,degreeOf_X]
      split <;> have := pos j <;> omega
    · rintro _ ⟨y,_,rfl⟩
      simp [hold,hi]
    exact ⟨Function.update (hold J v x) i (v i+1),fun j hj => Function.update_of_ne hj _ _,
      by simp⟩
  have e := f i hi
  unfold Flat at e
  push Not at e
  obtain ⟨u,hu,he⟩ := e
  obtain ⟨p,hp,zp,np⟩ := cl.2 _ (hold_mem _ hu (cl.1 hx)) he
  refine ⟨freeze J u p,hp.freeze _ _,?_,Function.update (hold J v x) i (u i),
    fun j hj => Function.update_of_ne hj _ _,?_⟩
  · rintro _ ⟨y,⟨_,a,_⟩,rfl⟩
    rw [eval_freeze,show hold J u (hold J v y) = hold J u y by
      funext j; by_cases e : j ∈ J <;> simp [hold,e]]
    exact zp _ (a u hu)
  rw [eval_freeze]
  convert np using 2
  apply congrArg eval
  funext j
  by_cases e : j = i <;> by_cases b : j ∈ J <;> simp [hold,e,b,hi]

variable [CharP K 2] {A : ℕ}

def budget (D : Type) [Fintype D] (A l : ℕ) :=
  Fintype.card D * (1+A) * l * Fintype.card D + 1

theorem interior (t : Twists (space E) A) (l : ℕ) (pos : 0 < l)
    (cl : Closed E T (fun _ => l)) (v : D → K) (hv : v ∈ space E)
    (J : Finset D) (i : D) (hi : i ∉ J) :
    ∃ q : Poly D K, q.totalDegree < budget D A l ∧
      ∀ x ∈ T, Ends E T J x → eval x q = x i ^ budget D A l := by
  have e : endSet E T J v ⊆ space E := by
    rintro _ ⟨x,⟨hx,_⟩,rfl⟩
    exact hold_mem _ hv (cl.1 hx)
  obtain ⟨q,hq,p⟩ := (t.restrict e).interpolate ((space_finite E).subset e) _
    (cl.cuts (fun _ => pos) J v) (fun w => w i ^ budget D A l)
  refine ⟨freeze J v q,?_,?_⟩
  · apply Nat.lt_succ_of_le
    apply (hq.freeze J v).total.trans
    simp [mul_comm]
  intro x hx h
  rw [eval_freeze,p _ ⟨x,⟨hx,h⟩,rfl⟩,hold,ite_eq_right hi]

def threshold (D : Type) [Fintype D] (A l : ℕ) :=
  (Fintype.card (Finset D) + 1) * budget D A l

/-- One relation for each axis. The extra factor X^budget makes the
empty product a genuine positive-degree reduction as well. -/
theorem reduce (t : Twists (space E) A) (l : ℕ) (pos : 0 < l)
    (cl : Closed E T (fun _ => l)) (v : D → K) (hv : v ∈ space E) (i : D) :
    ∃ q : Poly D K, q.totalDegree < threshold D A l ∧ ∀ x ∈ T, ¬Flat E T {i} x →
      eval x q = x i ^ threshold D A l := by
  let b := budget D A l
  have pb : 0 < b := Nat.succ_pos _
  have all (S : Finset (Finset D)) :
      ∃ q : Poly D K, q.totalDegree < (S.card+1)*b ∧
        ∀ x ∈ T, ∀ J ∈ S, i ∉ J → Ends E T J x → eval x q = x i ^ ((S.card+1)*b) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simpa using pb,by simp⟩
    | @insert J S h ih =>
      obtain ⟨q,dq,eq⟩ := ih
      have a : ∃ p : Poly D K, p.totalDegree < b ∧
          ∀ x ∈ T, i ∉ J → Ends E T J x → eval x p = x i ^ b := by
        by_cases hi : i ∈ J
        · exact ⟨0,by simpa using pb,fun _ _ n => (n hi).elim⟩
        obtain ⟨p,d,h⟩ := interior t l pos cl v hv J i hi
        exact ⟨p,d,fun x hx _ => h x hx⟩
      obtain ⟨p,dp,ep⟩ := a
      let n := (S.card+1)*b
      rw [Finset.card_insert_of_notMem h,add_mul (S.card+1) 1,one_mul]
      refine ⟨q * X i ^ b + p * X i ^ n - q*p,?_,?_⟩
      · change _ < n+b
        apply lt_of_le_of_lt (totalDegree_sub _ _)
        refine max_lt (lt_of_le_of_lt (totalDegree_add _ _) (max_lt ?_ ?_)) ?_
        · apply lt_of_le_of_lt (totalDegree_mul _ _)
          rw [totalDegree_X_pow]
          exact Nat.add_lt_add_right dq _
        · apply lt_of_le_of_lt (totalDegree_mul _ _)
          rw [totalDegree_X_pow,add_comm n]
          exact Nat.add_lt_add_right dp _
        exact lt_of_le_of_lt (totalDegree_mul _ _) (Nat.add_lt_add dq dp)
      intro x hx K' hk hi w
      simp only [map_sub,map_add,map_mul,map_pow,eval_X,pow_add]
      rcases Finset.mem_insert.mp hk with rfl|f
      · rw [ep _ hx hi w]
        unfold n
        ring
      rw [eq _ hx _ f hi w]
      unfold n
      ring
  obtain ⟨p,d,e⟩ := all Finset.univ
  rw [Finset.card_univ] at d e
  refine ⟨p,d,?_⟩
  intro x hx a
  obtain ⟨J,hJ⟩ := maximal cl hx
  exact e _ hx J (Finset.mem_univ _) (fun hi =>
    a (hJ.1.sub (cl.1 hx) (Finset.singleton_subset_iff.mpr hi))) hJ


end Grid

namespace Grid
open MvPolynomial
open scoped Classical
variable {K : Type} [Field K]

namespace Reduction
def cost (N : ℕ) (p : Poly D K) := ∑ a ∈ p.support, N ^ Finsupp.degree a

variable {N : ℕ} {p q : Poly D K}

theorem add (p q : Poly D K) : cost N (p+q) ≤ cost N p + cost N q := by
  unfold cost
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (support_add (p := p) (q := q)) (fun _ _ _ => Nat.zero_le _))
  exact (Nat.le_add_right _ _).trans_eq Finset.sum_union_inter

theorem sum {U : Type} (s : Finset U) (f : U → Poly D K) :
    cost N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cost N (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [cost]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (add _ _).trans (Nat.add_le_add_left ih _)

theorem atom (a : D →₀ ℕ) (u : K) : cost N (monomial a u) ≤ N ^ Finsupp.degree a :=
  (Finset.sum_le_sum_of_subset_of_nonneg support_monomial_subset
    (fun _ _ _ => Nat.zero_le _)).trans_eq (Finset.sum_singleton _ _)

theorem shrink (i : D) (m : ℕ) (q : Poly D K) (hq : q.totalDegree < m)
    (small : q.support.card < N) (a : D →₀ ℕ) (h : m ≤ a i) (u : K) :
    cost N (monomial (a - Finsupp.single i m) u * q) < N ^ Finsupp.degree a := by
  let b := a - Finsupp.single i m
  have e : b + Finsupp.single i m = a := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)
  have g : Finsupp.degree b + m = Finsupp.degree a := by
    simpa only [map_add,Finsupp.degree_single] using congrArg Finsupp.degree e
  have pos : 0 < N := (Nat.zero_le _).trans_lt small
  conv_lhs => arg 2; rhs; rw [q.as_sum]
  rw [Finset.mul_sum]
  apply lt_of_le_of_lt (sum _ _)
  apply lt_of_le_of_lt (b := ∑ _ ∈ q.support, N^(Finsupp.degree b + (m-1)))
  · refine Finset.sum_le_sum fun d hd => ?_
    rw [monomial_mul_monomial]
    apply (atom _ _).trans
    rw [map_add]
    have k : Finsupp.degree d ≤ q.totalDegree := le_totalDegree hd
    exact Nat.pow_le_pow_right pos (Nat.add_le_add_left (by omega) _)
  rw [Finset.sum_const,smul_eq_mul]
  apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right small (pow_pos pos _))
  rw [← pow_succ',show Finsupp.degree b + (m-1)+1 = Finsupp.degree a by omega]

def Slice (p : Poly D K) (i : D) (k : ℕ) :=
  ∑ a ∈ p.support with a i = k, monomial a (p.coeff a)

/-- Reduce the *whole* coefficient of a given power. On an internal
line the reduction is legitimate because that coefficient vanishes.
At other points the relation suffices. -/
theorem cheaper (T : Set (D → K)) (p : Poly D K) (i : D) (k m : ℕ)
    (q : Poly D K) (hq : q.totalDegree < m) (small : q.support.card < N)
    (le : m ≤ k) (there : ∃ a ∈ p.support, a i = k)
    (ok : ∀ x ∈ T, x i ^ m = eval x q ∨ (x i ≠ 0 ∧ eval x (Slice p i k) = 0)) :
    ∃ f, (∀ x ∈ T, eval x f = eval x p) ∧ cost N f < cost N p := by
  let s := p.support.filter fun a => a i = k
  let t := p.support.filter fun a => ¬a i = k
  let g (a : D →₀ ℕ) := monomial (a - Finsupp.single i m) (p.coeff a)
  let r (a : D →₀ ℕ) := monomial a (p.coeff a)
  have sr : Slice p i k + (∑ a ∈ t, r a) = p :=
    (Finset.sum_filter_add_sum_filter_not _ _ r).trans p.as_sum.symm
  have er : (∑ a ∈ s, g a) * X i ^ m = Slice p i k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hm : m ≤ a i := le.trans_eq (Finset.mem_filter.mp ha).2.symm
    unfold g
    rw [← monomial_add_single,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hm)]
  refine ⟨(∑ a ∈ s, g a * q) + ∑ a ∈ t, r a,?_,?_⟩
  · intro x hx
    apply Eq.trans _ (congrArg (eval x) sr)
    rw [map_add,map_add,← Finset.sum_mul,map_mul]
    have z := congrArg (eval x) er
    rw [map_mul,map_pow,eval_X] at z
    congr 1
    rcases ok x hx with e|⟨n,h⟩
    · rwa [← e]
    have b := (mul_eq_zero.mp (z.trans h)).resolve_right (pow_ne_zero m n)
    rw [b,zero_mul,h]
  apply lt_of_le_of_lt (add _ _)
  unfold cost
  conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not p.support (fun a => a i = k)]
  apply Nat.add_lt_add_of_lt_of_le
  · apply lt_of_le_of_lt (sum _ _)
    apply Finset.sum_lt_sum_of_nonempty
    · obtain ⟨a,ha,e⟩ := there
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,e⟩⟩
    intro a ha
    exact shrink i m q hq small a (le.trans_eq (Finset.mem_filter.mp ha).2.symm) _
  exact (sum _ _).trans (Finset.sum_le_sum fun a _ => atom _ _)

end Reduction


variable [DecidableEq D] [Fintype D]

namespace Reduction
def passive (p : Poly D K) (x : D → K) (i : D) (a : D →₀ ℕ) :=
  p.coeff a * ∏ j ∈ Finset.univ.erase i, x j ^ a j

theorem at_value (p : Poly D K) (x : D → K) (i : D) (a : D →₀ ℕ) (r : K) :
    eval (Function.update x i r) (monomial a (p.coeff a)) =
      passive p x i a * r ^ a i := by
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    Function.update_self,passive,mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

def along (p : Poly D K) (x : D → K) (i : D) :=
  ∑ a ∈ p.support, Polynomial.C (passive p x i a) * Polynomial.X ^ a i

theorem line_spec (p : Poly D K) (x : D → K) (i : D) (r : K) :
    Polynomial.eval r (along p x i) = eval (Function.update x i r) p := by
  conv_rhs => rhs; rw [p.as_sum]
  simp only [along,Polynomial.eval_finsetSum,map_sum,at_value,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]

theorem line_degree (p : Poly D K) (x : D → K) (i : D) :
    (along p x i).natDegree ≤ p.degreeOf i :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ (fun _ ha =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (monomial_le_degreeOf _ ha))

theorem at_slice (p : Poly D K) (x : D → K) (i : D) (k : ℕ) :
    eval x (Slice p i k) = (along p x i).coeff k * x i ^ k := by
  rw [Slice,map_sum,along,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow,← Finset.sum_filter,Finset.sum_mul]
  rw [show {a ∈ p.support | k = a i} = {a ∈ p.support | a i = k} by ext; simp [eq_comm]]
  apply Finset.sum_congr rfl
  intro a ha
  have h := at_value p x i a (x i)
  rwa [Function.update_eq_self,(Finset.mem_filter.mp ha).2] at h

end Reduction

variable {E : D → Finset K} {T : Set (D → K)}

/-- A cardinal polynomial on a rectangular subgrid. -/
def deltaAt (E : D → Finset K) (x : D → K) : Poly D K :=
  ∏ i, ∏ r ∈ (E i).erase (x i), C ((x i - r)⁻¹) * (X i - C r)

theorem delta_box (E : D → Finset K) (x : D → K) (hx : x ∈ space E) :
    Box (fun j => (E j).card - 1) (deltaAt E x) := by
  intro j
  apply (degreeOf_prod_le _ _ _).trans
  apply le_trans (b := ∑ i : D, if j = i then (E j).card - 1 else 0)
  · refine Finset.sum_le_sum fun i _ => (degreeOf_prod_le _ _ _).trans ?_
    have a (r : K) : degreeOf j (C ((x i-r)⁻¹) * (X i - C r)) ≤ if j = i then 1 else 0 := by
      apply (degreeOf_C_mul_le _ _ _).trans
      rw [sub_eq_add_neg]
      apply (degreeOf_add_le _ _ _).trans
      simp [degreeOf_neg,degreeOf_X]
    apply le_trans (Finset.sum_le_sum fun r _ => a r)
    by_cases e : j = i
    · subst i
      simp only [ite_true,Finset.sum_const,smul_eq_mul,mul_one]
      exact (Finset.card_erase_of_mem (hx j)).le
    simp [e]
  simp

omit [DecidableEq D] in
theorem eval_delta {x y : D → K} (_hx : x ∈ space E) (hy : y ∈ space E) :
    eval y (deltaAt E x) = if x = y then 1 else 0 := by
  simp only [deltaAt,map_prod,map_mul,eval_C,map_sub,eval_X]
  split
  · rename_i e
    subst y
    exact Finset.prod_eq_one (fun i _ => Finset.prod_eq_one fun r hr =>
      inv_mul_cancel₀ (sub_ne_zero.mpr (Finset.mem_erase.mp hr).1.symm))
  rename_i n
  obtain ⟨i,hi⟩ := Function.ne_iff.mp n
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero
    (Finset.mem_erase.mpr ⟨hi.symm,hy i⟩) (by simp))

theorem interpolate_box (E : D → Finset K) (f : (D → K) → K) :
    ∃ p, Box (fun i => (E i).card-1) p ∧ ∀ x ∈ space E, eval x p = f x := by
  let s := Fintype.piFinset E
  refine ⟨∑ y ∈ s, C (f y) * deltaAt E y,Box.sum _ _ (fun y hy j =>
    (degreeOf_C_mul_le _ _ _).trans (delta_box E y (Fintype.mem_piFinset.mp hy) j)),?_⟩
  intro x hx
  rw [map_sum,Finset.sum_eq_single_of_mem x (Fintype.mem_piFinset.mpr hx)]
  · simp [eval_delta hx hx]
  intro y hy n
  rw [map_mul,eval_delta (Fintype.mem_piFinset.mp hy) hx,ite_eq_right n,mul_zero]


/-- Scalar line conditions, expressed in the fixed original orientation. -/
def Lines (E : D → Finset K) (T : Set (D → K)) (v : D → ℕ)
    (f : (D → K) → K) := ∀ x ∈ T, ∀ i, Flat E T {i} x →
    ∃ p : Polynomial K, p.natDegree < v i ∧ ∀ a ∈ E i,
      p.eval a = f (Function.update x i a)

omit [Fintype D] [Field K] in
theorem update_in {x : D → K} {i : D} {a : K} (hx : x ∈ space E) (ha : a ∈ E i) :
    Function.update x i a ∈ space E := by
  intro j
  by_cases e : j = i
  · subst j; rwa [Function.update_self]
  rw [Function.update_of_ne e]
  exact hx _

omit [Fintype D] [Field K] in
theorem Flat.update {x : D → K} {i : D} {a : K} (h : Flat E T {i} x)
    (hx : x ∈ space E) (ha : a ∈ E i) : Function.update x i a ∈ T := by
  have e := h _ (update_in hx ha)
  rw [show hold {i} (Function.update x i a) x = Function.update x i a by
    funext j; by_cases w : j = i <;> simp [hold,w]] at e
  exact e

open Reduction in
/-- Use a finite penalty for the leading terms. Reducing one power
of one variable at a time strictly lowers it even at intersecting
internal lines. -/
theorem extension [CharP K 2] {A l : ℕ} (t : Twists (space E) A)
    (cl : Closed E T (fun _ => l)) (hl : 0 < l)
    (roots : ∀ i, ∀ a ∈ E i, a ^ (E i).card = 1)
    (v : D → ℕ) (hv : ∀ i, threshold D A l ≤ v i) (len : ∀ i, v i ≤ (E i).card)
    (f : (D → K) → K) (h : Lines E T v f) :
    ∃ p, Box (fun i => v i - 1) p ∧ ∀ x ∈ T, eval x p = f x := by
  by_cases empty : T = ∅
  · exact ⟨0,Box.zero,by simp [empty]⟩
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
  choose q dq eq using reduce t l hl cl x (cl.1 hx)
  let N := (∑ i, (q i).support.card)+2
  have large (i) : (q i).support.card < N :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun i => (q i).support.card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (by unfold N; omega)

  let ok (p : Poly D K) := ∀ x ∈ T, eval x p = f x
  obtain ⟨u,_,hu⟩ := interpolate_box E f
  obtain ⟨p,hp,m⟩ := Shadow.Row.minimize ok (cost N) ⟨u,fun y hy => hu y (cl.1 hy)⟩
  have impossible : ¬∃ u, (∀ y ∈ T, eval y u = eval y p) ∧ cost N u < cost N p := by
    rintro ⟨u,he,t⟩
    exact t.not_ge (m u (fun y hy => (he y hy).trans (hp _ hy)))
  have pv (i) : 0 < v i := (Nat.zero_le _).trans_lt ((dq i).trans_le (hv i))
  have pe (i) := (pv i).trans_le (len i)
  have bounded (i : D) : p.degreeOf i < (E i).card := by
    refine lt_of_le_of_lt ?_ (Nat.sub_lt (pe i) Nat.one_pos)
    apply degreeOf_le_iff.mpr
    intro a ha
    by_contra! g
    have l : (E i).card ≤ a i := by omega
    exact impossible (cheaper T p i (a i) (E i).card 1 (by simpa using pe i)
      (by simp [N]) l ⟨a,ha,rfl⟩ (fun y hy => Or.inl
        (by rw [roots _ _ (cl.1 hy i),map_one])))
  refine ⟨p,?_,hp⟩
  intro i
  apply degreeOf_le_iff.mpr
  intro a ha
  by_contra! g
  have ha' : v i ≤ a i := by omega
  apply impossible
  apply cheaper T p i (a i) _ (q i) (dq i) (large i) ((hv i).trans ha') ⟨a,ha,rfl⟩
  intro y hy
  by_cases line : Flat E T {i} y
  · obtain ⟨r,hr,er⟩ := h _ hy i line
    have eqn : along p y i = r := by
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ (E i)
      · intro c hc
        rw [line_spec,er c hc,hp _ (line.update (cl.1 hy) hc)]
      exact max_lt ((line_degree p y i).trans_lt (bounded i)) (hr.trans_le (len i))
    right
    constructor
    · intro z
      have u := roots i _ (cl.1 hy i)
      rw [z,zero_pow (pe i).ne'] at u
      exact zero_ne_one u
    rw [at_slice,eqn,Polynomial.coeff_eq_zero_of_natDegree_lt (hr.trans_le ha'),zero_mul]
  exact Or.inl (eq i y hy line).symm


/-- The face closure is taken in the given grid, in a box of
individual degrees. -/
def hull (E : D → Finset K) (l : D → ℕ) (W : Finset (D → K)) :=
  (Fintype.piFinset E).filter
    (fun x => ∀ p, Box l p → (∀ w ∈ W, eval w p = 0) → eval x p = 0)

namespace hull
variable {l : D → ℕ} {W : Finset (D → K)}

theorem member {x} : x ∈ hull E l W ↔ x ∈ space E ∧
    ∀ p, Box l p → (∀ w ∈ W, eval w p = 0) → eval x p = 0 := by
  simp only [hull,Finset.mem_filter,Fintype.mem_piFinset,space,Set.mem_ofPred_eq]

theorem le (w : (W : Set (D → K)) ⊆ space E) : W ⊆ hull E l W :=
  fun _ h => member.mpr ⟨w h,fun _ _ e => e _ h⟩

theorem closed (E : D → Finset K) (l : D → ℕ) (W : Finset (D → K)) :
    Closed E (hull E l W) l := by
  refine ⟨fun _ h => (member.mp h).1,?_⟩
  intro x hx n
  have h : ¬∀ p, Box l p → (∀ w ∈ W, eval w p = 0) → eval x p = 0 :=
    fun u => n (member.mpr ⟨hx,u⟩)
  push Not at h
  obtain ⟨p,hp,zp,u⟩ := h
  exact ⟨p,hp,fun _ h => (member.mp h).2 _ hp zp,u⟩

theorem rectangular (U : D → Finset K) (small : ∀ i, (U i).card ≤ l i + 1) :
    (hull E l W ∩ Fintype.piFinset U).card ≤ W.card := by
  let S := hull E l W ∩ Fintype.piFinset U
  let f (x : S) (w : W) := eval w.val (deltaAt U x.val)
  have a (x : S) : x.val ∈ space U :=
    Fintype.mem_piFinset.mp (Finset.mem_inter.mp x.property).2
  have u : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro g zero x
    let p : Poly D K := ∑ y : S, C (g y) * deltaAt U y.val
    have hp : Box l p := by
      apply Box.sum
      intro y _ i
      apply (degreeOf_C_mul_le _ _ _).trans
      exact (delta_box U _ (a y) i).trans (by dsimp; have := small i; omega)
    have hw (w) (h : w ∈ W) : eval w p = 0 := by
      have e := congrFun zero (⟨w,h⟩ : W)
      simpa only [p,map_sum,map_mul,eval_C,Finset.sum_apply,Pi.smul_apply,f,
        smul_eq_mul,Pi.zero_apply] using e
    have h := (member.mp (Finset.mem_inter.mp x.property).1).2 p hp hw
    unfold p at h
    rw [map_sum,Finset.sum_eq_single x] at h
    · simpa [eval_delta (a x) (a x)] using h
    · intro y _ n
      rw [map_mul,eval_delta (a y) (a x),ite_eq_right (fun e => n (Subtype.ext e)),mul_zero]
    simp
  simpa only [S,Fintype.card_coe,Module.finrank_pi] using u.fintype_card_le_finrank

omit [Fintype D] [DecidableEq D] [Field K] in
theorem partition (V : Finset K) (l k : ℕ) (size : V.card ≤ k*(l+1)) :
    ∃ P : Fin k → Finset K, (∀ i, (P i).card ≤ l+1) ∧ ∀ x ∈ V, ∃ i, x ∈ P i := by
  classical
  let index (x : V) := (Fintype.equivFin V x).val
  let g (i : Fin k) := V.attach.filter fun x => index x / (l+1) = i.val
  refine ⟨fun i => (g i).image Subtype.val,?_,?_⟩
  · intro i
    apply Finset.card_image_le.trans
    have m : Set.MapsTo (fun x => index x % (l+1)) (g i) (Finset.range (l+1)) :=
      fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have h : Set.InjOn (fun x => index x % (l+1)) (g i) := by
      intro x hx y hy e
      have a := Nat.mod_add_div (index x) (l+1)
      have b := Nat.mod_add_div (index y) (l+1)
      change index x % (l+1) = index y % (l+1) at e
      rw [(Finset.mem_filter.mp hx).2,e] at a
      rw [(Finset.mem_filter.mp hy).2] at b
      exact (Fintype.equivFin V).injective (Fin.ext (a.symm.trans b))
    exact (Finset.card_le_card_of_injOn _ m h).trans_eq (Finset.card_range _)
  intro x hx
  let w : V := ⟨x,hx⟩
  have l' : index w < V.card := by simpa only [Fintype.card_coe] using (Fintype.equivFin V w).isLt
  refine ⟨⟨_,(Nat.div_lt_iff_lt_mul (by omega : 0 < l+1)).mpr (l'.trans_le size)⟩,?_⟩
  exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,rfl⟩,rfl⟩

/-- Partitioning the axes into interpolation boxes costs a ceiling per
axis. This is sufficient with the slack in the walking degree. -/
theorem volume {k : ℕ} (size : ∀ i, (E i).card ≤ k*(l i+1)) (W : Finset (D → K)) :
    (hull E l W).card ≤ k^Fintype.card D * W.card := by
  choose P bound cover using fun i => partition (E i) (l i) k (size i)
  let part (c : D → Fin k) := hull E l W ∩ Fintype.piFinset (fun i => P i (c i))
  have h : hull E l W ⊆ Finset.univ.biUnion part := by
    intro x hx
    choose c hc using fun i => cover i (x i) ((member.mp hx).1 i)
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,
      Finset.mem_inter.mpr ⟨hx,Fintype.mem_piFinset.mpr hc⟩⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  have a (c : D → Fin k) : (part c).card ≤ W.card :=
    rectangular _ fun i => bound i (c i)
  apply le_trans (Finset.sum_le_sum fun c _ => a c)
  simp

end hull

/-- The part of T consisting of whole J-flats. Keeping it in the
original grid lets other axes remain spectators. -/
def inside (E : D → Finset K) (T : Set (D → K)) (J : Finset D) :=
  {x | x ∈ space E ∧ Flat E T J x}

omit [Fintype D] in
theorem Closed.inside {l : D → ℕ} (cl : Closed E T l) (J : Finset D) :
    Closed E (Grid.inside E T J) l := by
  refine ⟨fun _ h => h.1,?_⟩
  intro x hx hn
  have a : ¬Flat E T J x := fun e => hn ⟨hx,e⟩
  unfold Flat at a
  push Not at a
  obtain ⟨v,hv,h⟩ := a
  obtain ⟨p,b,z,e⟩ := cl.2 _ (hold_mem _ hv hx) h
  exact ⟨freeze J v p,b.freeze _ _,fun w hw => (eval_freeze J v w p).trans
    (z _ (hw.2 v hv)),(eval_freeze J v x p).symm ▸ e⟩

omit [Fintype D] [Field K] in
theorem inside_le (E : D → Finset K) (T : Set (D → K)) (J : Finset D) :
    inside E T J ⊆ T := by
  intro x hx
  have h := hx.2 x hx.1
  rwa [show hold J x x = x by funext; simp [hold]] at h

omit [Fintype D] [Field K] in
theorem inside_empty (E : D → Finset K) (hT : T ⊆ space E) :
    inside E T ∅ = T := by
  refine Set.Subset.antisymm (inside_le _ _ _) fun x hx => ⟨hT hx,?_⟩
  intro v _
  rwa [show hold ∅ v x = x by funext; simp [hold]]

omit [Fintype D] [Field K] in
theorem inside_twice (E : D → Finset K) (T : Set (D → K)) (I J : Finset D) :
    inside E (inside E T I) J = inside E T (I ∪ J) := by
  ext x
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun v hv => ?_⟩
    have e := (h v hv).2 v hv
    rwa [show hold I v (hold J v x) = hold (I ∪ J) v x by
      funext j; by_cases u : j ∈ I <;> simp [hold,u]] at e
  rintro ⟨hx,h⟩
  refine ⟨hx,fun v hv => ⟨hold_mem _ hv hx,fun w hw => ?_⟩⟩
  have e := h _ (hold_mem I hw hv)
  rwa [show hold (I ∪ J) (hold I w v) x = hold I w (hold J v x) by
    funext j; by_cases u : j ∈ I <;> simp [hold,u]] at e

end Grid

/-! ## Internal row decompositions and lower primitives

Arrays use the same complete flags in every degree. A lost axis means
that the message has been evaluated on its whole line. Thus one occupied
face under this description occupies its full complementary flat, even
when some evaluations happen to vanish. -/
namespace Grid
open MvPolynomial
open scoped Classical
variable [Fintype D] [DecidableEq D] {K U : Type} [Field K]

abbrev Site (E : D → Finset K) := ↥(Fintype.piFinset E)
abbrev Stack (E : D → Finset K) (U : Type) := Site E × U → K

variable {E : D → Finset K} {T T' : Set (D → K)}

omit [Field K] in
theorem site_in (x : Site E) : x.val ∈ space E := Fintype.mem_piFinset.mp x.property

def On (E : D → Finset K) (U : Type) (T : Set (D → K)) :
    Submodule K (Stack E U) where
  carrier := {f | ∀ x : Site E, x.val ∉ T → ∀ u, f (x,u) = 0}
  add_mem' a b x h u := by rw [Pi.add_apply,a x h u,b x h u,add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ a x h u := by rw [Pi.smul_apply,a x h u,smul_zero]

theorem On.mono (h : T ⊆ T') : On E U T ≤ On E U T' :=
  fun _ a x n => a x (fun e => n (h e))

omit [Field K] [Fintype D] in
theorem inside_mono (h : T ⊆ T') (J : Finset D) : inside E T J ⊆ inside E T' J :=
  fun _ a => ⟨a.1,fun _ e => h (a.2 _ e)⟩

def Top (C : D → Submodule K (Stack E U)) (S : Finset D) (T : Set (D → K)) :=
  (⨆ i ∈ S, C i) ⊓ On E U T ≤ ⨆ i ∈ S, C i ⊓ On E U (inside E T {i})

def point (E : D → Finset K) (x : D → K) (u : U) : Stack E U :=
  if h : x ∈ space E then Pi.single (⟨x,Fintype.mem_piFinset.mpr h⟩,u) 1 else 0

theorem point_on {x : D → K} (hx : x ∈ T) (u : U) : point E x u ∈ On E U T := by
  intro y hy v
  unfold point
  split
  · rename_i h
    apply Pi.single_eq_of_ne
    intro e
    have a : y.val = x := congrArg (fun r : Site E × U => r.1.val) e
    exact hy (a.symm ▸ hx)
  exact rfl

variable [Fintype U]

def test (E : D → Finset K) (p : U → Poly D K) : Stack E U →ₗ[K] K :=
  ∑ t : Site E × U, eval t.1.val (p t.2) • LinearMap.proj t

theorem at_point (p : U → Poly D K) {x} (h : x ∈ space E) (u : U) :
    test E p (point E x u) = eval x (p u) := by
  let t : Site E × U := (⟨x,Fintype.mem_piFinset.mpr h⟩,u)
  rw [test,LinearMap.sum_apply,Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · simp [point,h,t]
  intro w _ e
  change eval w.1.val (p w.2) • point E x u w = 0
  rw [point,dite_eq_left h,Pi.single_eq_of_ne e,smul_zero]

/-- Ambient row written with dual polynomial tests. The allowance is
common to all labels on one axis, so it may be decreased uniformly. -/
def ambient (E : D → Finset K) (U : Type) [Fintype U] (v : D → ℕ) (i : D) :
    Submodule K (Stack E U) where
  carrier := {f | ∀ p : U → Poly D K, (∀ u, degreeOf i (p u) < v i) → test E p f = 0}
  add_mem' a b p h := by rw [map_add,a p h,b p h,add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' c _ a p h := by rw [map_smul,a p h,smul_zero]

def rs (s : Finset K) (n : ℕ) : Submodule K (↥s → K) where
  carrier := {f | ∃ p : Polynomial K, p.natDegree ≤ n ∧ ∀ a : s, p.eval a.val = f a}
  add_mem' := by
    rintro _ _ ⟨p,h,e⟩ ⟨q,k,b⟩
    exact ⟨p+q,(Polynomial.natDegree_add_le _ _).trans (max_le h k),
      fun a => by rw [Polynomial.eval_add,e,b,Pi.add_apply]⟩
  zero_mem' := ⟨0,by simp,by simp⟩
  smul_mem' := by
    rintro c _ ⟨p,h,e⟩
    exact ⟨Polynomial.C c * p,(Polynomial.natDegree_C_mul_le c p).trans h,
      fun a => by rw [Polynomial.eval_mul,Polynomial.eval_C,e,Pi.smul_apply,smul_eq_mul]⟩

theorem duality {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : (ι → K) →ₗ[K] K)
    (f : ι → K) : (∑ i, ψ (Pi.single i 1) * f i) = ψ f := by
  have h (i : ι) : f i • (Pi.single i 1 : ι → K) = Pi.single i (f i) := by
    ext j
    by_cases e : j = i <;> simp [e]
  conv => rhs; rw [← Finset.univ_sum_single f,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← h,map_smul,smul_eq_mul,mul_comm]

open Reduction

theorem read_line {i : D} {v : D → ℕ} (ψ : Stack E U →ₗ[K] K)
    (kills : ambient E U v i ⊓ On E U (inside E T {i}) ≤ LinearMap.ker ψ)
    (u : U) {x : D → K} (hx : x ∈ space E) (h : Flat E T {i} x) :
    (fun a : E i => ψ (point E (Function.update x i a.val) u)) ∈ rs (E i) (v i - 1) := by
  by_contra n
  obtain ⟨φ,ne,le⟩ := Submodule.exists_le_ker_of_notMem n
  let y (a : E i) := Function.update x i a.val
  let z := ∑ a : E i, φ (Pi.single a 1) • point E (y a) u
  have key (f : Stack E U →ₗ[K] K) :
      f z = φ (fun a => f (point E (y a) u)) := by
    simp only [z,map_sum,map_smul,smul_eq_mul]
    exact duality φ (fun a => f (point E (y a) u))
  apply ne
  rw [← show ψ z = _ from key ψ]
  apply kills
  constructor
  · intro p b
    rw [key]
    apply le
    refine ⟨along (p u) x i,(line_degree _ _ _).trans (by have := b u; omega),?_⟩
    intro a
    exact (line_spec _ _ _ _).trans (at_point _ (update_in hx a.property) u).symm
  apply Submodule.sum_mem
  intro a _
  apply Submodule.smul_mem
  apply point_on
  refine ⟨update_in hx a.property,fun w hw => ?_⟩
  have e : hold {i} w (y a) = Function.update x i (w i) := by
    funext j
    by_cases k : j = i <;> simp [hold,y,k]
  rw [e]
  exact h.update hx (hw i)


theorem ambient_top [CharP K 2] {A l : ℕ} (t : Twists (space E) A)
    (cl : Closed E T (fun _ => l)) (hl : 0 < l)
    (roots : ∀ i, ∀ a ∈ E i, a ^ (E i).card = 1)
    (v : D → ℕ) (hv : ∀ i, threshold D A l ≤ v i) (len : ∀ i, v i ≤ (E i).card)
    (S : Finset D) : Top (ambient E U v) S T := by
  intro z hz
  by_contra n
  obtain ⟨ψ,ne,le⟩ := Submodule.exists_le_ker_of_notMem n
  let w (i : D) := if i ∈ S then v i else (E i).card
  have low (i : D) : threshold D A l ≤ w i := by
    unfold w; split
    · exact hv _
    exact (hv _).trans (len _)
  have high (i : D) : w i ≤ (E i).card := by
    unfold w; split
    · exact len _
    exact le_rfl
  have pos (i) : 0 < w i := lt_of_lt_of_le (by unfold threshold budget; positivity) (low i)
  let f (u : U) (x : D → K) := ψ (point E x u)
  have lines (u : U) : Lines E T w (f u) := by
    intro x hx i h
    have a := pos i
    by_cases hi : i ∈ S
    · rw [show w i = v i from ite_eq_left hi] at a ⊢
      obtain ⟨q,b,e⟩ := read_line (i:=i) (v:=v) ψ
        ((le_iSup₂_of_le i hi le_rfl).trans le) u (cl.1 hx) h
      exact ⟨q,by omega,fun r hr => e ⟨r,hr⟩⟩
    rw [show w i = (E i).card from ite_eq_right hi] at a ⊢
    obtain ⟨q,b,e⟩ := interpolate_box E (f u)
    exact ⟨along q x i,lt_of_le_of_lt ((line_degree _ _ _).trans (b i)) (Nat.sub_lt a (by decide)),
      fun r hr => (line_spec _ _ _ _).trans (e _ (update_in (cl.1 hx) hr))⟩
  choose p hp ep using fun u => extension t cl hl roots w low high (f u) (lines u)
  have kills : (⨆ i ∈ S, ambient E U v i) ≤ LinearMap.ker (test E p) := by
    refine iSup₂_le fun i hi y hy => hy p fun u => ?_
    have h : degreeOf i (p u) ≤ w i - 1 := hp u i
    have a := pos i
    rw [show w i = v i from ite_eq_left hi] at h a
    omega
  apply ne
  have eq : ψ z = test E p z := by
    rw [← duality ψ z,← duality (test E p) z]
    refine Finset.sum_congr rfl ?_
    rintro ⟨x,u⟩ _
    by_cases hx : x.val ∈ T
    · have e := (ep u _ hx).symm.trans (at_point (E:=E) p (site_in x) u).symm
      simp only [f,point,dite_eq_left (site_in x)] at e
      exact congrArg (· * z (x,u)) e
    simp [hz.2 x hx u]
  exact eq.trans (kills hz.1)

/-- A row projection acts within each line including all labels. It
preserves support on every union of whole lines of that direction. -/
structure Projections (C : D → Submodule K (Stack E U)) where
  P : D → Stack E U →ₗ[K] Stack E U
  into : ∀ i z, P i z ∈ C i
  fixes : ∀ i z, z ∈ C i → P i z = z
  other : ∀ i j, j ≠ i → ∀ z, z ∈ C j → P i z ∈ C j
  localize : ∀ i T, inside E T {i} = T → ∀ z, z ∈ On E U T → P i z ∈ On E U T

omit [Fintype U] in
/-- Replace one row in an internal decomposition. The discarded piece
is a sum on the remaining axes and is confined to the full i-lines. -/
theorem shrink {C B : D → Submodule K (Stack E U)} {i : D} {l : D → ℕ}
    (sub : B i ≤ C i) (same : ∀ j, j ≠ i → B j = C j)
    (P : Stack E U →ₗ[K] Stack E U)
    (into : ∀ z, P z ∈ B i) (fix : ∀ z, z ∈ B i → P z = z)
    (other : ∀ j, j ≠ i → ∀ z, z ∈ C j → P z ∈ C j)
    (loc : ∀ T, inside E T {i} = T → ∀ z, z ∈ On E U T → P z ∈ On E U T)
    (prev : ∀ S W, Closed E W l → Top C S W)
    (S : Finset D) (cl : Closed E T l) : Top B S T := by
  have eq (L : Finset D) (hn : i ∉ L) :
      (⨆ j ∈ L, B j) = (⨆ j ∈ L, C j) ∧
      (⨆ j ∈ L, B j ⊓ On E U (inside E T {j})) =
        ⨆ j ∈ L, C j ⊓ On E U (inside E T {j}) := by
    have a (j) (hj : j ∈ L) := same j (fun h => hn (h ▸ hj))
    exact ⟨iSup_congr fun j => iSup_congr (a j),iSup_congr fun j =>
      iSup_congr fun hj => by rw [a j hj]⟩
  by_cases hi : i ∈ S
  · let L := S.erase i
    have hn : i ∉ L := Finset.notMem_erase _ _
    have s : S = insert i L := (Finset.insert_erase hi).symm
    have h := prev S T cl
    rw [s,Top,Finset.iSup_insert,Finset.iSup_insert] at h ⊢
    rw [(eq L hn).1,(eq L hn).2]
    intro z hz
    obtain ⟨r,hr,v,hv,rv⟩ := Submodule.mem_sup.mp hz.1
    have hc := h (show z ∈ (C i ⊔ ⨆ j ∈ L, C j) ⊓ On E U T from
      ⟨Submodule.mem_sup.mpr ⟨r,sub hr,v,hv,rv⟩,hz.2⟩)
    obtain ⟨a,ha,u,hu,au⟩ := Submodule.mem_sup.mp hc
    have on : P a ∈ On E U (inside E T {i}) :=
      loc _ (by rw [inside_twice,Finset.union_idempotent]) a ha.2
    let V := ⨆ j ∈ L, C j
    have uv : u ∈ V := (show (⨆ j ∈ L, C j ⊓ On E U (inside E T {j})) ≤ V from
      iSup₂_le fun j hj => le_iSup₂_of_le j hj inf_le_left) hu
    have d : a - r ∈ V := by
      rw [show a-r = v-u from sub_eq_sub_iff_add_eq_add.mpr (by rw [au,add_comm v,rv])]
      exact V.sub_mem hv uv
    have g : V ≤ V.comap P := iSup₂_le fun j hj _ hy =>
      (show C j ≤ V from le_iSup₂_of_le j hj le_rfl) (other j (fun e => hn (e ▸ hj)) _ hy)
    have w : a - P a ∈ V := by
      have t : P (a-r) ∈ V := g d
      rw [map_sub,fix _ hr] at t
      simpa only [sub_sub_sub_cancel_right] using V.sub_mem d t
    have k := prev L _ (cl.inside {i}) (show a - P a ∈ V ⊓ On E U (inside E T {i})
      from ⟨w,(On E U (inside E T {i})).sub_mem ha.2 on⟩)
    let W := ⨆ j ∈ L, C j ⊓ On E U (inside E T {j})
    have wk : a - P a ∈ W := (show
        (⨆ j ∈ L, C j ⊓ On E U (inside E (inside E T {i}) {j})) ≤ W from
      iSup₂_le fun j hj => le_iSup₂_of_le j hj (inf_le_inf_left _
        (On.mono (inside_mono (inside_le E T {i}) {j})))) k
    exact Submodule.mem_sup.mpr ⟨P a,⟨into _,on⟩,_,W.add_mem wk hu,by
      rw [← add_assoc,add_sub_cancel,au]⟩
  rw [Top,(eq S hi).1,(eq S hi).2]
  exact prev S T cl


omit [Fintype U] in
theorem Projections.transfer {C B : D → Submodule K (Stack E U)} {l : D → ℕ}
    (p : Projections B) (sub : ∀ i, B i ≤ C i)
    (keep : ∀ i j, j ≠ i → ∀ z, z ∈ C j → p.P i z ∈ C j)
    (start : ∀ S W, Closed E W l → Top C S W) (S : Finset D) (cl : Closed E T l) :
    Top B S T := by
  let R (J : Finset D) (i : D) := if i ∈ J then B i else C i
  suffices ∀ J S W, Closed E W l → Top (R J) S W by
    simpa [show R Finset.univ = B by funext; simp [R]] using this Finset.univ S T cl
  intro J
  induction J using Finset.induction_on with
  | empty => simpa [show R ∅ = C by funext; simp [R]] using start
  | @insert i J hi ih =>
    intro L W h
    have a : R (insert i J) i = B i := by simp [R]
    refine shrink (i:=i) (C:=R J) ?_ ?_ (p.P i) ?_ ?_ ?_ (p.localize i) ih L h
    · rw [a,show R J i = C i from ite_eq_right hi]; exact sub _
    · intro j e
      simp [R,e]
    · rw [a]; exact p.into _
    · rw [a]; exact p.fixes _
    intro j hj
    unfold R
    split
    · exact p.other i j hj
    exact keep i j hj

end Grid

namespace Grid
open scoped Classical
variable [Fintype D] [DecidableEq D] {K U : Type} [Field K]
  {E : D → Finset K} {T T' : Set (D → K)} {S J : Finset D} {i : D} {r : ℕ}

abbrev Sheets (E : D → Finset K) (U : Type) := Finset D → Stack E U

/-- The degree is the number of inactive axes. We read a family only
on the indicated subsets, with values elsewhere unconstrained. -/
def Family (C : D → Submodule K (Stack E U)) (S : Finset D)
    (T : Set (D → K)) (r : ℕ) (x : Sheets E U) :=
  ∀ J : Finset D, J ⊆ S → J.card = r →
    x J ∈ On E U (inside E T J) ∧ ∀ i ∈ J, x J ∈ C i

def bd (S : Finset D) (x : Sheets E U) (J : Finset D) : Stack E U :=
  ∑ j ∈ S \ J, x (insert j J)

def Rel (S : Finset D) (r : ℕ) (x y : Sheets E U) :=
  ∀ J : Finset D, J ⊆ S → J.card = r → x J = y J

def Cycle (S : Finset D) (r : ℕ) (x : Sheets E U) :=
  ∀ J : Finset D, J ⊆ S → J.card + 1 = r → bd S x J = 0

def takeAxis (i : D) (x : Sheets E U) : Sheets E U := fun J => x (insert i J)

def joinAxis (i : D) (a b : Sheets E U) : Sheets E U := fun J =>
  if i ∈ J then b (J.erase i) else a J

variable {C : D → Submodule K (Stack E U)} {x y : Sheets E U}

theorem bd_take (hi : i ∉ S) (x : Sheets E U) (J : Finset D) :
    bd (insert i S) x (insert i J) = bd S (takeAxis i x) J := by
  rw [bd,Finset.insert_sdiff_insert,Finset.sdiff_insert_of_notMem hi]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.insert_comm]; rfl

theorem bd_split (hi : i ∉ S) (x : Sheets E U) (h : J ⊆ S) :
    bd (insert i S) x J = x (insert i J) + bd S x J := by
  have a : i ∉ J := fun e => hi (h e)
  rw [bd,Finset.insert_sdiff_of_notMem _ a,Finset.sum_insert
    (fun e => hi (Finset.mem_sdiff.mp e).1)]
  rfl

theorem bd_rows (hx : Family C S T (r+1) x) (h : J ⊆ S) (e : J.card = r) :
    bd S x J ∈ ⨆ j ∈ S, C j := by
  apply Submodule.sum_mem
  intro j hj
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hj
  apply (show C j ≤ ⨆ j ∈ S, C j from le_iSup₂_of_le j a le_rfl)
  exact (hx _ (Finset.insert_subset a h) (by rw [Finset.card_insert_of_notMem b,e])).2 _
    (Finset.mem_insert_self _ _)

theorem Family.mono (hx : Family C S T r x) (h : T ⊆ T') : Family C S T' r x :=
  fun J u e => ⟨On.mono (inside_mono h J) (hx J u e).1,(hx J u e).2⟩

theorem Family.add (hx : Family C S T r x) (hy : Family C S T r y) :
    Family C S T r (x+y) := fun J h e =>
  ⟨(On E U (inside E T J)).add_mem (hx J h e).1 (hy J h e).1,
   fun j hj => (C j).add_mem ((hx J h e).2 j hj) ((hy J h e).2 j hj)⟩

theorem Family.take (hi : i ∉ S) (hx : Family C (insert i S) T (r+1) x) :
    Family C S (inside E T {i}) r (takeAxis i x) := by
  intro J h e
  have a := hx (insert i J) (Finset.insert_subset_insert i h)
    (by rw [Finset.card_insert_of_notMem (fun u => hi (h u)),e])
  rw [inside_twice,Finset.singleton_union]
  exact ⟨a.1,fun j hj => a.2 _ (Finset.mem_insert_of_mem hj)⟩

theorem Family.drop (hx : Family C (insert i S) T r x) : Family C S T r x :=
  fun J h => hx J (h.trans (Finset.subset_insert _ _))

theorem Family.proj (p : Projections C) (hx : Family C S (inside E T {i}) r x) :
    Family C S (inside E T {i}) r (fun J => p.P i (x J)) := by
  intro J h e
  refine ⟨p.localize i _ ?_ _ (hx J h e).1,fun j hj => ?_⟩
  · rw [inside_twice,inside_twice,Finset.union_singleton,Finset.singleton_union,
      Finset.insert_idem,inside_twice,Finset.singleton_union]
  by_cases u : j = i
  · subst j; exact p.into _ _
  exact p.other _ _ u _ ((hx J h e).2 j hj)


omit [Fintype D] in
theorem erase_sub (h : J ⊆ insert i S) : J.erase i ⊆ S :=
  fun _ a => (Finset.mem_insert.mp (h (Finset.mem_erase.mp a).2)).resolve_left
    (Finset.mem_erase.mp a).1

theorem bd_congr (e : Rel S (r+1) x y) (h : J ⊆ S) (k : J.card = r) :
    bd S x J = bd S y J := by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hi
  exact e _ (Finset.insert_subset a h) (by rw [Finset.card_insert_of_notMem b,k])

omit [Field K] in
theorem join_away (hi : i ∉ S) (x y : Sheets E U) (r : ℕ) :
    Rel S r (joinAxis i x y) x ∧ Rel S r (takeAxis i (joinAxis i x y)) y := by
  constructor
  · exact fun J h _ => ite_eq_right (fun a => hi (h a))
  intro J h _
  simp [takeAxis,joinAxis,Finset.erase_insert (show i ∉ J from fun a => hi (h a))]

theorem Family.join (hx : Family C S T (r+1) x)
    (hy : Family C S (inside E T {i}) r y)
    (row : ∀ J, y J ∈ C i) : Family C (insert i S) T (r+1) (joinAxis i x y) := by
  intro J h e
  unfold joinAxis
  split
  · rename_i a
    have b := hy (J.erase i) (erase_sub h)
      (by rw [Finset.card_erase_of_mem a,e,Nat.add_sub_cancel])
    rw [inside_twice,Finset.singleton_union,Finset.insert_erase a] at b
    refine ⟨b.1,fun j hj => ?_⟩
    by_cases k : j = i
    · subst j; exact row _
    exact b.2 _ (Finset.mem_erase.mpr ⟨k,hj⟩)
  rename_i a
  exact hx J (fun j hj => (Finset.mem_insert.mp (h hj)).resolve_left
    (fun b => a (b ▸ hj))) e


theorem at_zero (top : Top C S T) (hx : Family C S T 0 x) (e : x ∅ ∈ ⨆ j ∈ S, C j) :
    ∃ y, Family C S T 1 y ∧ Rel S 0 (bd S y) x := by
  have a := top (show x ∅ ∈ (⨆ j ∈ S, C j) ⊓ On E U T from
    ⟨e,On.mono (inside_le _ _ _) (hx _ (Finset.empty_subset _) rfl).1⟩)
  obtain ⟨μ,hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum
    (fun j => C j ⊓ On E U (inside E T {j})) (x ∅)).mp a
  let y : Sheets E U := fun J => ∑ j ∈ J, (μ j).val
  refine ⟨y,?_,?_⟩
  · intro J _ hj
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp hj
    simpa [y] using And.intro (μ j).property.2 (μ j).property.1
  intro J _ hj
  obtain rfl := Finset.card_eq_zero.mp hj
  simpa [bd,y] using hμ

theorem double [CharP K 2] (a : Stack E U) : a + a = 0 :=
  funext fun _ => CharTwo.add_self_eq_zero _

theorem cycle_split [CharP K 2] (hi : i ∉ S) (h : Cycle (insert i S) (r+1) x) :
    Cycle S r (takeAxis i x) ∧ Rel S r (bd S x) (takeAxis i x) := by
  constructor
  · intro J u e
    rw [← bd_take hi]
    exact h _ (Finset.insert_subset_insert i u) (by
      rw [Finset.card_insert_of_notMem (fun a => hi (u a)),e])
  intro J u e
  have t := h J (u.trans (Finset.subset_insert _ _)) (by rw [e])
  rw [bd_split hi x u] at t
  exact add_left_cancel (t.trans (double _).symm)

theorem rejoin [CharP K 2] {w : Sheets E U} (hi : i ∉ S)
    (a : Rel S r (bd S y) (takeAxis i x))
    (b : Rel S (r+1) (bd S w) (x+y)) :
    Rel (insert i S) (r+1) (bd (insert i S) (joinAxis i w y)) x := by
  intro J h e
  by_cases k : i ∈ J
  · have t := erase_sub h
    have n : (J.erase i).card = r := by rw [Finset.card_erase_of_mem k,e,Nat.add_sub_cancel]
    have u := bd_take hi (joinAxis i w y) (J.erase i)
    rw [Finset.insert_erase k,bd_congr (join_away hi w y (r+1)).2 t n,a _ t n,
      takeAxis,Finset.insert_erase k] at u
    exact u
  have s : J ⊆ S := fun j hj => (Finset.mem_insert.mp (h hj)).resolve_left
    (fun e => k (e ▸ hj))
  rw [bd_split hi _ s,bd_congr (join_away hi w y (r+1+1)).1 s e,b _ s e,
    Pi.add_apply,add_left_comm,show joinAxis i w y (insert i J) = y J from
      (join_away hi w y (r+1)).2 J s e,double,add_zero]


/-- The same closed set suffices for every arrow, with no increase
when symbols, spectator spaces, or additional axes enter. At degree
zero (all axes active), exactness must be supplied. In positive
complementary degree it follows from the cycle equation alone. -/
theorem Projections.fill [CharP K 2] {l : D → ℕ} (p : Projections C)
    (top : ∀ S T, Closed E T l → Top C S T)
    (cl : Closed E T l) (hx : Family C S T r x) (h : Cycle S r x)
    (z : r = 0 → x ∅ ∈ ⨆ j ∈ S, C j) :
    ∃ y, Family C S T (r+1) y ∧ Rel S r (bd S y) x := by
  induction S using Finset.induction_on generalizing r T x with
  | empty =>
    cases r with
    | zero => exact at_zero (top _ _ cl) hx (z rfl)
    | succ r =>
      refine ⟨0,?_,?_⟩ <;> intro J t e <;> obtain rfl := Finset.subset_empty.mp t <;>
        simp at e
  | @insert i S hi ih =>
    cases r with
    | zero => exact at_zero (top _ _ cl) hx (z rfl)
    | succ r =>
      obtain ⟨cycle,rel⟩ := cycle_split hi h
      have init : r = 0 → takeAxis i x ∅ ∈ ⨆ j ∈ S, C j := by
        rintro rfl
        rw [← rel _ (Finset.empty_subset _) rfl]
        exact bd_rows hx.drop (Finset.empty_subset _) rfl
      obtain ⟨a,ha,ea⟩ := ih (cl.inside {i}) (hx.take hi) cycle init
      let y : Sheets E U := fun J => p.P i (a J)
      have fy : Family C S (inside E T {i}) (r+1) y := ha.proj p
      have ey : Rel S r (bd S y) (takeAxis i x) := by
        intro J t e
        rw [show bd S y J = p.P i (bd S a J) by simp [bd,y],ea J t e]
        apply p.fixes
        exact (hx _ (Finset.insert_subset_insert i t)
          (by rw [Finset.card_insert_of_notMem (fun k => hi (t k)),e])).2 i
            (Finset.mem_insert_self _ _)
      have c : Cycle S (r+1) (x+y) := by
        intro J t e
        have n := Nat.succ.inj e
        rw [show bd S (x+y) J = bd S x J + bd S y J by simp [bd,Finset.sum_add_distrib],
          rel _ t n,ey _ t n,double]
      obtain ⟨w,hw,ew⟩ := ih cl (hx.drop.add (fy.mono (inside_le _ _ _))) c (by simp)
      exact ⟨joinAxis i w y,hw.join fy (fun _ => p.into _ _),rejoin hi ey ew⟩


/-- Count the complete flags lying above occupied blocks. A whole
J-flat counts once at each of its grid points. -/
def footprint (x : Sheets E U) (J : Finset D) : Finset (D → K) :=
  (Fintype.piFinset E).filter fun w => ∃ z : Site E,
    (∀ i ∉ J, z.val i = w i) ∧ ∃ u, x J (z,u) ≠ 0

def shadow (S : Finset D) (r : ℕ) (x : Sheets E U) : Finset (D → K) :=
  (S.powersetCard r).biUnion (footprint x)

def cost (S : Finset D) (r : ℕ) (x : Sheets E U) :=
  ∑ J ∈ S.powersetCard r, (footprint x J).card

theorem footprint_zero (x : Sheets E U) (J : Finset D) :
    footprint x J = ∅ ↔ x J = 0 := by
  constructor
  · intro e
    funext ⟨z,u⟩
    by_contra a
    exact Finset.notMem_empty z.val (e ▸ (show z.val ∈ footprint x J from
      Finset.mem_filter.mpr ⟨z.property,z,fun _ _ => rfl,u,a⟩))
  intro e
  simp [footprint,e]

theorem footprint_iff (x : Sheets E U) (J : Finset D) :
    (footprint x J : Set (D → K)) ⊆ T ↔ x J ∈ On E U (inside E T J) := by
  constructor
  · intro h z n u
    by_contra e
    refine n ⟨site_in z,fun v hv => h ?_⟩
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (hold_mem _ hv (site_in z)),
      z,fun i hi => (ite_eq_right hi).symm,u,e⟩
  intro h w hw
  obtain ⟨a,z,b,u,e⟩ := Finset.mem_filter.mp hw
  have t : z.val ∈ inside E T J := by
    by_contra n
    exact e (h z n u)
  have c := t.2 w (Fintype.mem_piFinset.mp a)
  rwa [show hold J w z.val = w by
    funext i; by_cases hi : i ∈ J
    · exact ite_eq_left hi
    exact (ite_eq_right hi).trans (b i hi)] at c

theorem shadow_space (S : Finset D) (r : ℕ) (x : Sheets E U) :
    (shadow S r x : Set (D → K)) ⊆ space E := by
  intro w hw
  obtain ⟨J,_,a⟩ := Finset.mem_biUnion.mp hw
  exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp a).1

theorem Family.exact_support (h : Family C S T r x) :
    Family C S (shadow S r x) r x := by
  intro J t e
  exact ⟨(footprint_iff x J).mp (Finset.subset_biUnion_of_mem (footprint x)
    (Finset.mem_powersetCard.mpr ⟨t,e⟩)),(h J t e).2⟩

theorem Family.cost {W : Finset (D → K)} (hx : Family C S W r x) :
    Grid.cost S r x ≤ 2^Fintype.card D * W.card := by
  have e (J) (hj : J ∈ S.powersetCard r) : (footprint x J).card ≤ W.card := by
    obtain ⟨u,t⟩ := Finset.mem_powersetCard.mp hj
    exact Finset.card_le_card ((footprint_iff _ _).mpr (hx J u t).1)
  refine (Finset.sum_le_sum e).trans ?_
  rw [Finset.sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  simpa only [Fintype.card_coe,Fintype.card_finset] using Fintype.card_le_of_injective
    (fun J : S.powersetCard r => J.val) Subtype.val_injective

/-- One choice of field, grid and linear projections. The hypotheses
include no filling or support inequality. -/
structure Data (E : D → Finset K) (C : D → Submodule K (Stack E U))
    [Fintype U] (k : ℕ) extends Projections C where
  A : ℕ
  l : ℕ
  v : D → ℕ
  twists : Twists (space E) A
  pos : 0 < l
  roots : ∀ i, ∀ a ∈ E i, a ^ (E i).card = 1
  low : ∀ i, threshold D A l ≤ v i
  high : ∀ i, v i ≤ (E i).card
  boxes : ∀ i, (E i).card ≤ k*(l+1)
  sub : ∀ i, C i ≤ ambient E U v i
  keep : ∀ i j, j ≠ i → ∀ z, z ∈ ambient E U v j → P i z ∈ ambient E U v j

def factor (D : Type) [Fintype D] (k : ℕ) := 2^Fintype.card D * k^Fintype.card D

variable [Fintype U] [CharP K 2] {k : ℕ}

/-- Both the below-top exactness and the normalized filling estimate
in the original blocks follow for every subtuple. -/
theorem Data.primitive (d : Data E C k) (hx : Family C S (space E) r x)
    (h : Cycle S r x) (z : r = 0 → x ∅ ∈ ⨆ j ∈ S, C j) :
    ∃ y, Family C S (space E) (r+1) y ∧ Rel S r (bd S y) x ∧
      cost S (r+1) y ≤ factor D k * cost S r x := by
  let L := fun _ : D => d.l
  let W := hull E L (shadow S r x)
  have cl : Closed E W L := hull.closed _ _ _
  have base (S T) (a : Closed E T L) : Top (ambient E U d.v) S T :=
    ambient_top d.twists a d.pos d.roots d.v d.low d.high S
  have top (S T) (a : Closed E T L) : Top C S T :=
    d.toProjections.transfer d.sub d.keep base S a
  have f : Family C S W r x :=
    hx.exact_support.mono (hull.le (shadow_space _ _ _))
  obtain ⟨y,hy,e⟩ := d.toProjections.fill top cl f h z
  refine ⟨y,hy.mono cl.1,e,hy.cost.trans ?_⟩
  rw [factor,mul_assoc]
  apply Nat.mul_le_mul_left
  exact (hull.volume (l:=L) d.boxes (shadow S r x)).trans
    (Nat.mul_le_mul_left _ Finset.card_biUnion_le)


/-- When the input is a differential its top-degree promise follows
from that same input representative. -/
theorem Data.same_image (d : Data E C k) (hx : Family C S (space E) (r+1) x)
    (hy : Family C S (space E) r y) (cycle : Cycle S r y)
    (e : Rel S r (bd S x) y) :
    ∃ w, Family C S (space E) (r+1) w ∧ Rel S r (bd S w) y ∧
      cost S (r+1) w ≤ factor D k * cost S r y := by
  apply d.primitive hy cycle
  rintro rfl
  rw [← e _ (Finset.empty_subset _) rfl]
  exact bd_rows hx (Finset.empty_subset _) rfl

end Grid

namespace Grid
variable [Fintype D] [DecidableEq D] {K U : Type} [Field K]
  {E : D → Finset K} {S : Finset D} {r : ℕ}
  {C : D → Submodule K (Stack E U)} {x : Sheets E U}

theorem Family.bd (hx : Family C S (space E) (r+1) x) :
    Family C S (space E) r (Grid.bd S x) := by
  intro J h e
  constructor
  · intro z n
    exact (n ⟨site_in z,fun _ a => hold_mem _ a (site_in z)⟩).elim
  intro i hi
  apply Submodule.sum_mem
  intro j hj
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hj
  exact (hx _ (Finset.insert_subset a h) (by rw [Finset.card_insert_of_notMem b,e])).2 i
    (Finset.mem_insert_of_mem hi)

end Grid

/-! ## From local line coordinates to the weighted star inequality

The complementary degrees use the original list of axes. The already
specified coordinates are held on one slice, rather than introducing a
multiplicity that depends on the face type. -/
namespace Shadow
open Transfer Grid
open scoped Classical
variable [Fintype D] [DecidableEq D] {S : Type} {P : Alphabet D R} {T : Levels P S}
  {A K U : Type} [AddCommGroup A] [Field K] {E : D → Finset K}
  {I : Finset D} {z : Flag T}

/-- A choice of coordinates on complete flags of the given corner.
Only flags with the prescribed key are used. -/
structure Coordinates (E : D → Finset K) (I : Finset D) (z : Flag T) where
  atGrid : (D → K) → Flag T
  inj : Set.InjOn atGrid (space E)
  cover : ∀ w, key I w = key I z → ∃ v ∈ space E, atGrid v = w

namespace Coordinates
variable (c : Coordinates E I z) (B : Blocks (Faces T) A) (x : A)

def seen (J : Finset D) : Finset (D → K) :=
  (Fintype.piFinset E).filter fun v =>
    key I (c.atGrid v) = key I z ∧ x ∉ B.off (addr Jᶜ (c.atGrid v))

def total (r : ℕ) := ∑ J ∈ (Iᶜ).powersetCard r, (c.seen B x J).card

variable [Fintype T.Group] [∀ i, Fintype (P.Letter i)]

omit [Field K] in
theorem tally (J : Finset D) :
    ((c.seen B x J).card : ℚ) =
    ∑ w : Flag T, mark I z w * occ B x Jᶜ w := by
  let W := Finset.univ.filter fun w : Flag T =>
    key I w = key I z ∧ x ∉ B.off (addr Jᶜ w)
  have a : (c.seen B x J).card = W.card := by
    refine Finset.card_bij (fun v _ => c.atGrid v) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
    · exact fun _ hu _ hv => c.inj (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1)
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1)
    intro w hw
    obtain ⟨v,hv,rfl⟩ := c.cover w (Finset.mem_filter.mp hw).2.1
    exact ⟨v,Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hv,
      (Finset.mem_filter.mp hw).2⟩,rfl⟩
  rw [a,show (W.card : ℚ) = ∑ _ ∈ W, (1:ℚ) by simp]
  unfold W
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : key I w = key I z <;> by_cases b : x ∈ B.off (addr Jᶜ w) <;>
    simp [mark,occ,h,b]

omit [Field K] in
theorem total_eq {j r : ℕ} (h : Grade B j x) (e : j+r = Fintype.card D) :
    (c.total B x r : ℚ) = fibre I z * high (occ B x) I z := by
  rw [high,← fibre_sum,total,Nat.cast_sum]
  simp_rw [tally,above,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  let F (J) := mark I z w * occ B x J w
  let Y := Finset.univ.filter fun J : Finset D => I ⊆ J
  have s : ∑ J ∈ Y, F J = ∑ J ∈ Y.filter (fun J => J.card = j), F J := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro J hj a
    have b : J.card ≠ j := fun k => a (Finset.mem_filter.mpr ⟨hj,k⟩)
    have a : x ∈ B.off (addr J w) := by by_contra n; exact b (h _ n)
    simp [F,occ,a]
  change _ = ∑ J ∈ Y, F J
  rw [s]
  refine Finset.sum_bij (fun J _ => Jᶜ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro J hj
    obtain ⟨a,b⟩ := Finset.mem_powersetCard.mp hj
    have v := Finset.compl_subset_compl.mpr a
    rw [compl_compl] at v
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩,
      by rw [Finset.card_compl]; omega⟩
  · exact fun _ _ _ _ a => compl_injective a
  intro J hj
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hj
  exact ⟨Jᶜ,Finset.mem_powersetCard.mpr ⟨Finset.compl_subset_compl.mpr
    (Finset.mem_filter.mp a).2,by rw [Finset.card_compl]; omega⟩,compl_compl _⟩

end Coordinates

namespace Row
variable (C : Row T A)

/-- Coordinates for the differential and a retraction, including
descent from an extension field. Only equations, grade membership
and blockwise support are required here. -/
structure Chart (C : Row T A) (I : Finset D) (z : Flag T) (E : D → Finset K)
    (L : D → Submodule K (Stack E U)) extends Coordinates E I z where
  send : A → Sheets E U
  back : ℕ → Sheets E U → A
  send_zero : send 0 = 0
  back_zero : ∀ r, back r 0 = 0
  ext : ∀ {r y w}, Rel Iᶜ r y w → back r y = back r w
  encode : ∀ {j r x}, j+r = Fintype.card D → x ∈ C.grade j → Over C.blocks I z x →
    Family L Iᶜ (space E) r (send x)
  decode : ∀ {j r y}, j+r = Fintype.card D → Family L Iᶜ (space E) r y →
    back r y ∈ C.grade j ∧ Over C.blocks I z (back r y)
  retract : ∀ {j r x}, j+r = Fintype.card D → x ∈ C.grade j → Over C.blocks I z x →
    back r (send x) = x
  forward : ∀ {j r x}, j+(r+1) = Fintype.card D → x ∈ C.grade j → Over C.blocks I z x →
    Rel Iᶜ r (bd Iᶜ (send x)) (send (C.δ x))
  reverse : ∀ {r y}, r ≤ Fintype.card D → Family L Iᶜ (space E) (r+1) y →
    C.δ (back (r+1) y) = back r (bd Iᶜ y)
  upper : ∀ {j r x}, j+r = Fintype.card D → x ∈ C.grade j → Over C.blocks I z x →
    ∀ J ∈ (Iᶜ).powersetCard r, footprint (send x) J ⊆ toCoordinates.seen C.blocks x J
  lower : ∀ {j r y}, j+r = Fintype.card D → Family L Iᶜ (space E) r y →
    ∀ J ∈ (Iᶜ).powersetCard r, toCoordinates.seen C.blocks (back r y) J ⊆ footprint y J


variable {C} {L : D → Submodule K (Stack E U)}
  {k j r : ℕ} {x : A}

namespace Chart

theorem cycle (c : Chart C I z E L)
    (e : j+r = Fintype.card D) (a : x ∈ C.grade j) (b : Over C.blocks I z x)
    (d : C.δ x = 0) : Cycle Iᶜ r (c.send x) := by
  intro J u t
  rw [← t] at e
  rw [c.forward e a b J u rfl,d,c.send_zero,Pi.zero_apply]

theorem over (c : Chart C I z E L)
    (e : j+(r+1) = Fintype.card D) (a : x ∈ C.grade j) (b : Over C.blocks I z x) :
    Over C.blocks I z (C.δ x) := by
  have h := c.encode e a b
  have g := c.decode (j:=j+1) (r:=r) (by omega) h.bd
  rw [← c.retract e a b,c.reverse (by omega) h]
  exact g.2

theorem previous (c : Chart C I z E L)
    (e : j+r = Fintype.card D) {y : Sheets E U}
    (hy : Family L Iᶜ (space E) (r+1) y) :
    c.back (r+1) y ∈ C.Before j ∧ Over C.blocks I z (c.back (r+1) y) := by
  cases j with
  | zero =>
    have g : Rel Iᶜ (r+1) y 0 := by
      intro J _ t
      have := Finset.card_le_univ J
      omega
    rw [c.ext g,c.back_zero]
    exact ⟨(C.Before 0).zero_mem,fun a u => (u ((C.blocks.off a).zero_mem)).elim⟩
  | succ j =>
    rw [Before,ite_eq_right (by omega),Nat.add_sub_cancel]
    exact c.decode (by omega) hy

variable [Fintype U] [CharP K 2]

theorem exactBelow (c : Chart C I z E L) (d : Data E L k) (hj : j < Fintype.card D)
    (a : x ∈ C.grade j) (b : Over C.blocks I z x) (h : C.δ x = 0) :
    ∃ y ∈ C.Before j, Over C.blocks I z y ∧ C.δ y = x := by
  have e : j+(Fintype.card D-j) = Fintype.card D := by omega
  obtain ⟨y,hy,g,_⟩ := d.primitive (c.encode e a b) (c.cycle e a b h) (by intro; omega)
  obtain ⟨v,w⟩ := c.previous e hy
  exact ⟨_,v,w,(c.reverse (by omega) hy).trans ((c.ext g).trans (c.retract e a b))⟩

variable [Fintype T.Group] [∀ i, Fintype (P.Letter i)]

theorem filling (c : Chart C I z E L) (d : Data E L k) (hj : j < Fintype.card D)
    (a : x ∈ C.grade j) (b : Over C.blocks I z x) :
    ∃ y ∈ C.grade j, Over C.blocks I z y ∧ C.δ y = C.δ x ∧
      high (occ C.blocks y) I z ≤ (Grid.factor D k : ℚ) * high (occ C.blocks (C.δ x)) I z := by
  let r := Fintype.card D - (j+1)
  have e : j+(r+1) = Fintype.card D := by unfold r; omega
  have t : j+1+r = Fintype.card D := by omega
  have o := c.over e a b
  obtain ⟨y,hy,g,u⟩ := d.same_image (c.encode e a b) (c.encode t (C.up a) o)
    (c.cycle t (C.up a) o (C.square x)) (c.forward e a b)
  obtain ⟨v,w⟩ := c.decode e hy
  refine ⟨_,v,w,(c.reverse (by omega) hy).trans
    ((c.ext g).trans (c.retract t (C.up a) o)),?_⟩
  have l : c.toCoordinates.total C.blocks (c.back (r+1) y) (r+1) ≤ cost Iᶜ (r+1) y :=
    Finset.sum_le_sum fun _ m => Finset.card_le_card (c.lower e hy _ m)
  have m : cost Iᶜ r (c.send (C.δ x)) ≤ c.toCoordinates.total C.blocks (C.δ x) r :=
    Finset.sum_le_sum fun _ n => Finset.card_le_card (c.upper t (C.up a) o _ n)
  apply le_of_mul_le_mul_left _ (fibre_pos I z)
  rw [mul_left_comm (fibre _ _) (Grid.factor D k : ℚ),← c.toCoordinates.total_eq _ _ (C.pure v) e,
    ← c.toCoordinates.total_eq _ _ (C.pure (C.up a)) t]
  exact_mod_cast l.trans (u.trans (Nat.mul_le_mul_left _ m))

end Chart

variable [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [Fintype U] [CharP K 2]

/-- Concrete consumer of the graded charts. The symbol index type can
absorb arbitrary systems on the fixed axes and any spectator. -/
theorem from_charts
    (h : ∀ I z, ∃ L : D → Submodule K (Stack E U),
      Nonempty (Chart C I z E L) ∧ Nonempty (Data E L k)) :
    C.Local (Grid.factor D k) where
  exactBelow hj I _ z x a b u := by
    obtain ⟨_,⟨c⟩,⟨d⟩⟩ := h I z
    exact c.exactBelow d hj a b u
  filling hj I _ z x a b := by
    obtain ⟨_,⟨c⟩,⟨d⟩⟩ := h I z
    exact c.filling d hj a b

end Row
end Shadow

/-! ## Actual vector rows

Identify the ambient annihilator with scalar moment equations in each
label. This makes preservation under the other row projections a
two-axis calculation on arbitrary finite symbol spaces. -/
namespace Grid
open MvPolynomial Reduction
open scoped Classical
variable [Fintype D] [DecidableEq D] {K U : Type} [Field K]
  {E : D → Finset K}

def atAxis (z : Site E) (i : D) : E i := ⟨z.val i,site_in z i⟩

def put (z : Site E) (i : D) (a : E i) : Site E :=
  ⟨Function.update z.val i a.val,Fintype.mem_piFinset.mpr (update_in (site_in z) a.property)⟩

omit [Field K] in
@[simp] theorem put_val (z : Site E) (i : D) (a : E i) :
    (put z i a).val = Function.update z.val i a.val := rfl

omit [Field K] in
@[simp] theorem atAxis_put (z : Site E) (i : D) (a : E i) :
    atAxis (put z i a) i = a := Subtype.ext (Function.update_self _ _ _)

omit [Field K] in
@[simp] theorem put_same (z : Site E) (i : D) : put z i (atAxis z i) = z :=
  Subtype.ext (Function.update_eq_self _ _)

omit [Field K] in
@[simp] theorem put_twice (z : Site E) (i : D) (a b : E i) :
    put (put z i a) i b = put z i b :=
  Subtype.ext (Function.update_idem _ _ _)

omit [Field K] in
theorem put_comm (z : Site E) {i j : D} (n : j ≠ i) (a : E i) (b : E j) :
    put (put z i a) j b = put (put z j b) i a := by
  apply Subtype.ext
  funext t
  by_cases e : t = j
  · subst t; simp [n]
  simp [e]
  by_cases h : t = i <;> simp [h,e]

theorem line_sum (z : Site E) (i : D) (f : Site E → K) :
    (∑ w : Site E with put w i (atAxis z i) = z, f w) = ∑ a : E i, f (put z i a) := by
  symm
  refine Finset.sum_bij (fun a _ => put z i a) (by simp) ?_ ?_ (by simp)
  · exact fun _ _ _ _ h => by simpa only [atAxis_put] using congrArg (fun w => atAxis w i) h
  intro w hw
  exact ⟨atAxis w i,Finset.mem_univ _,by rw [← (Finset.mem_filter.mp hw).2,put_twice,put_same]⟩

omit [Fintype D] in
theorem cut_degree (p : Poly D K) (i : D) (z : D → K) :
    degreeOf i (freeze {i} z p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C => simp [freeze]
  | add p q h k =>
    apply Nat.eq_zero_of_le_zero
    rw [map_add]
    exact (degreeOf_add_le _ _ _).trans (by rw [h,k]; exact le_rfl)
  | mul_X p j h =>
    apply Nat.eq_zero_of_le_zero
    rw [map_mul]
    apply (degreeOf_mul_le _ _ _).trans
    rw [h,zero_add]
    by_cases e : i = j
    · subst j; simp [freeze]
    simp [freeze,Ne.symm e,degreeOf_X,e]

def Moments (E : D → Finset K) (i : D) (v : ℕ) (f : Stack E U) :=
  ∀ z : Site E, ∀ u n, n < v → ∑ a : E i, a.val ^ n * f (put z i a,u) = 0

variable [Fintype U]

theorem moments_of_ambient (v : D → ℕ) (i : D) {f : Stack E U}
    (h : f ∈ ambient E U v i) : Moments E i (v i) f := by
  intro z u n hn
  let δ := freeze {i} z.val (deltaAt E z.val)
  let p := fun t : U => if t = u then δ * X i ^ n else 0
  have b (t) : degreeOf i (p t) < v i := by
    unfold p
    split
    · apply lt_of_le_of_lt (degreeOf_mul_le _ _ _)
      simpa [δ,cut_degree] using hn
    simp; omega
  have a (w : Site E) : eval w.val δ = if put w i (atAxis z i) = z then 1 else 0 := by
    have e : hold {i} z.val w.val = (put w i (atAxis z i)).val := by
      funext j; by_cases m : j = i <;> simp [hold,m,atAxis]
    unfold δ
    rw [eval_freeze,e,eval_delta (site_in z) (site_in _)]
    simp only [Subtype.val_inj,eq_comm]
  have g := h p b
  rw [test,LinearMap.sum_apply,Fintype.sum_prod_type] at g
  have r (w : Site E) : (∑ t : U, (eval w.val (p t) •
      (LinearMap.proj (w,t) : Stack E U →ₗ[K] K)) f) =
      if put w i (atAxis z i) = z then (w.val i)^n * f (w,u) else 0 := by
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · by_cases h : put w i (atAxis z i) = z <;> simp [p,a,h]
    intro t _ e
    simp [p,e]
  change (∑ w : Site E, ∑ t : U, (eval w.val (p t) •
    (LinearMap.proj (w,t) : Stack E U →ₗ[K] K)) f) = 0 at g
  simp_rw [r] at g
  rw [← Finset.sum_filter,line_sum z] at g
  simpa only [put_val,Function.update_self] using g

theorem of_moments (v : D → ℕ) (i : D) {f : Stack E U}
    (h : Moments E i (v i) f) : f ∈ ambient E U v i := by
  intro p deg
  have a (z : Site E) (u : U) :
      (∑ b : E i, eval (put z i b).val (p u) * f (put z i b,u)) = 0 := by
    simp only [put_val,← line_spec,along,Polynomial.eval_finsetSum,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t ht => ?_
    simp only [mul_assoc,← Finset.mul_sum,h z u _ ((monomial_le_degreeOf _ ht).trans_lt (deg u)),
      mul_zero]
  rw [test,LinearMap.sum_apply,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  let g (w : Site E) := eval w.val (p u) * f (w,u)
  change ∑ w : Site E, g w = 0
  by_cases n : Nonempty (Site E)
  · obtain ⟨z⟩ := n
    rw [← Finset.sum_fiberwise Finset.univ (fun w => put w i (atAxis z i))]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases h : atAxis w i = atAxis z i
    · rw [← h,line_sum w]
      exact a w u
    apply Finset.sum_eq_zero
    intro y hy
    exact (h (by rw [← (Finset.mem_filter.mp hy).2,atAxis_put])).elim
  let : IsEmpty (Site E) := not_nonempty_iff.mp n
  exact Fintype.sum_empty _


end Grid

namespace Grid.Tensor
open scoped Classical
variable [Fintype D] [DecidableEq D] {K U : Type} [Field K]
    {E : D → Finset K} {V : D → Type}

abbrev Labels (V : D → Type) (U : Type) := (∀ i, V i) × U
abbrev Block (E : D → Finset K) (V : D → Type) (U : Type) := Site E × Labels V U
abbrev Words (E : D → Finset K) (V : D → Type) (i : D) := ↥(E i) × V i → K
abbrev Codes (E : D → Finset K) (V : D → Type) :=
  ∀ i, Submodule K (Words E V i)

def replace (w : Block E V U) (i : D) (b : ↥(E i) × V i) : Block E V U :=
  (put w.1 i b.1,Function.update w.2.1 i b.2,w.2.2)

def read (w : Block E V U) (i : D) : ↥(E i) × V i :=
  (atAxis w.1 i,w.2.1 i)

def line (w : Block E V U) (i : D) (f : Block E V U → K) : Words E V i :=
  fun b => f (replace w i b)

def rows (C : Codes E V) (U : Type) (i : D) : Submodule K (Stack E (Labels V U)) where
  carrier := {f | ∀ w, line w i f ∈ C i}
  zero_mem' _ := (C i).zero_mem
  add_mem' a b w := (C i).add_mem (a w) (b w)
  smul_mem' c _ a w := (C i).smul_mem c (a w)

def proj (C : Codes E V) (i : D) : Words E V i →ₗ[K] Words E V i :=
  (C i).projection (C i).exists_isCompl.choose (C i).exists_isCompl.choose_spec

def act (C : Codes E V) (U : Type) (i : D) :
    Stack E (Labels V U) →ₗ[K] Stack E (Labels V U) where
  toFun f w := proj C i (line w i f) (read w i)
  map_add' f g := by
    funext w
    change proj C i (line w i f + line w i g) _ = _
    rw [map_add,Pi.add_apply]
    rfl
  map_smul' c f := by
    funext w
    change proj C i (c • line w i f) _ = _
    rw [map_smul,Pi.smul_apply]
    rfl

variable (C : Codes E V)
omit [Field K] in
@[simp] theorem read_replace (w : Block E V U) (i : D) (b : ↥(E i) × V i) :
    read (replace w i b) i = b := by simp [replace,read]

omit [Field K] in
@[simp] theorem replace_read (w : Block E V U) (i : D) : replace w i (read w i) = w := by
  simp [replace,read]

omit [Field K] in
@[simp] theorem replace_replace (w : Block E V U) (i : D) (a b : ↥(E i) × V i) :
    replace (replace w i a) i b = replace w i b := by simp [replace]

omit [Field K] in
theorem replace_comm (w : Block E V U) {i j : D} (e : j ≠ i)
    (a : ↥(E i) × V i) (b : ↥(E j) × V j) :
    replace (replace w i a) j b = replace (replace w j b) i a := by
  simp only [replace,put_comm _ e,Function.update_comm e.symm]

omit [Field K] in
theorem read_other (w : Block E V U) {i j : D} (e : j ≠ i) (b : ↥(E j) × V j) :
    read (replace w j b) i = read w i := by
  apply Prod.ext
  · apply Subtype.ext
    exact Function.update_of_ne e.symm _ _
  exact Function.update_of_ne e.symm _ _

theorem output (i : D) (f : Stack E (Labels V U)) (w : Block E V U) :
    line w i (act C U i f) = proj C i (line w i f) := by
  funext b
  change proj C i (line (replace w i b) i f) (read (replace w i b) i) = _
  rw [read_replace,show line (replace w i b) i f = line w i f by
    funext a; simp [line]]

theorem fixed (i : D) (f : Stack E (Labels V U)) (h : f ∈ rows C U i) :
    act C U i f = f := by
  funext w
  change proj C i (line w i f) (read w i) = _
  rw [proj,Submodule.projection_apply_of_mem_left _ (h w),line,replace_read]

theorem localized (i : D) (T : Set (D → K)) (s : inside E T {i} = T)
    (f : Stack E (Labels V U)) (h : f ∈ On E (Labels V U) T) :
    act C U i f ∈ On E (Labels V U) T := by
  intro z n u
  have a : line (z,u) i f = 0 := by
    funext b
    apply h (put z i b.1)
    intro e
    have g : (put z i b.1).val ∈ inside E T {i} := s.symm ▸ e
    have k := g.2 z.val (site_in z)
    have t : hold {i} z.val (put z i b.1).val = z.val := by
      funext j; by_cases w : j = i <;> simp [hold,w]
    exact n (t ▸ k)
  change proj C i (line (z,u) i f) (read (z,u) i) = _
  rw [a,map_zero,Pi.zero_apply]

variable [∀ i, Fintype (V i)]

def coef (i : D) (w : Block E V U) (a : ↥(E i) × V i) :=
  proj C i (Pi.single a 1) (read w i)

theorem act_eq (i : D) (f : Stack E (Labels V U)) (w : Block E V U) :
    act C U i f w = ∑ a, coef C i w a * f (replace w i a) :=
  (duality ((LinearMap.proj (read w i)).comp (proj C i)) (line w i f)).symm

theorem other {i j : D} (e : j ≠ i) (f : Stack E (Labels V U))
    (h : f ∈ rows C U j) : act C U i f ∈ rows C U j := by
  intro w
  have a : line w j (act C U i f) =
      ∑ t, coef C i w t • line (replace w i t) j f := by
    funext b
    rw [line,act_eq,Finset.sum_apply]
    exact Finset.sum_congr rfl fun t _ => by
      rw [coef,read_other _ e,← replace_comm _ e]; rfl
  rw [a]
  exact Submodule.sum_mem _ fun t _ => (C j).smul_mem _ (h _)

def projections (U : Type) : Projections (rows C U) where
  P := act C U
  into i f w := by
    rw [output,proj,Submodule.projection_apply]
    exact Subtype.property _
  fixes := fixed C
  other _ _ e := other C e
  localize := localized C

def Entry (v : D → ℕ) : Prop :=
  ∀ i, ∀ f ∈ C i, ∀ u : V i, ∀ n < v i, ∑ a : E i, a.val ^ n * f (a,u) = 0

variable [Fintype U]

theorem sub {v : D → ℕ} (entry : Entry C v) (i : D) :
    rows C U i ≤ ambient E (Labels V U) v i := by
  intro f h
  apply of_moments
  intro z u n hn
  have g := entry i _ (h (z,u)) (u.1 i) n hn
  simpa only [line,replace,Function.update_eq_self,Prod.mk.eta] using g

theorem keep (v : D → ℕ) (i j : D) (e : j ≠ i)
    (f : Stack E (Labels V U)) (hf : f ∈ ambient E (Labels V U) v j) :
    act C U i f ∈ ambient E (Labels V U) v j := by
  have h := moments_of_ambient v j hf
  apply of_moments
  intro z u n hn
  simp_rw [act_eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  let w := replace (z,u) i a
  have t (b : E j) : coef C i (put z j b,u) a * f (replace (put z j b,u) i a) =
      coef C i (z,u) a * f (put w.1 j b,w.2) := by
    have g : read (put z j b,u) i = read (z,u) i :=
      Prod.ext (Subtype.ext (Function.update_of_ne (Ne.symm e) _ _)) rfl
    simp only [coef,g,w,replace,put_comm _ e]
  simp_rw [t,mul_left_comm _ (coef C i (z,u) a),← Finset.mul_sum,h _ _ _ hn,mul_zero]

/-- Build the entire linear part from single-axis checks. -/
def data (U : Type) [Fintype U] {v : D → ℕ} {A l k : ℕ}
    (t : Twists (space E) A) (hl : 0 < l)
    (roots : ∀ i, ∀ a ∈ E i, a ^ (E i).card = 1)
    (hv : ∀ i, threshold D A l ≤ v i) (len : ∀ i, v i ≤ (E i).card)
    (size : ∀ i, (E i).card ≤ k*(l+1)) (entry : Entry C v) :
    Data E (rows C U) k where
  toProjections := projections C U
  A := A
  l := l
  v := v
  twists := t
  pos := hl
  roots := roots
  low := hv
  high := len
  boxes := size
  sub := sub C entry
  keep := keep C v

end Grid.Tensor

namespace Grid.Scale
open Walk
variable {n m M ν : ℕ}

/-- Sufficient integer exponents, chosen before any covering level.
The margin of four powers absorbs the rate 1/(8X). -/
def a (n : ℕ) := (2*(n-1))^2
def reserve (n : ℕ) := 3*n+a n+7
def depth (n M : ℕ) := 2*(M+2)-reserve n
def width (n : ℕ) := 4*n+reserve n+1
def mixing (n : ℕ) := n*width n + width n + 2*n+1
def bins (n ν : ℕ) := (2^ν)^width n
def loss (n ν : ℕ) := factor (Fin n) (bins n ν)

theorem X {ν : ℕ} (h : 0 < ν) : 2 ≤ 2^ν :=
  le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) h)

theorem next {x b t : ℕ} (hx : 2 ≤ x) (h : t ≤ x^b) : t+1 ≤ x^(b+1) := by
  have a : 1 ≤ x^b := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ hx)
  omega

theorem enough {x : ℕ} (hx : 2 ≤ x) (n : ℕ) : n ≤ x^n :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hx _)

theorem limit {x : ℕ} (hx : 2 ≤ x) (n d : ℕ) :
    threshold (Fin n) (x^a n) (x^d) ≤ x^(3*n+a n+3+d) := by
  have left : Fintype.card (Finset (Fin n))+1 ≤ x^(n+1) := by
    rw [Fintype.card_finset,Fintype.card_fin]
    exact next hx (Nat.pow_le_pow_left hx _)
  have mid : 1+x^a n ≤ x^(a n+1) := by rw [add_comm]; exact next hx le_rfl
  have c := enough hx n
  have b : budget (Fin n) (x^a n) (x^d) ≤ x^(n+(a n+1)+d+n+1) := by
    unfold budget
    rw [Fintype.card_fin]
    apply next hx
    rw [pow_add,pow_add,pow_add x n]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul c mid)) c
  have e := Nat.mul_le_mul left b
  rw [← pow_add,show n+1+(n+(a n+1)+d+n+1) = 3*n+a n+3+d by omega] at e
  exact e

theorem size (b : Base n m M ν) (i : Fin n) :
    (b.w i).size = (2^ν)^(2*(M+2*(i.val+1))) := by
  rw [Place.size,Place.width,b.spacing,← two_mul,mul_left_comm, pow_mul]

theorem cap (b : Base n m M ν) (i : Fin n) (g : 8*mixing n ≤ M) :
    8 * 2^ν * threshold (Fin n) ((2^ν)^a n) ((2^ν)^depth n M) ≤ (b.w i).size := by
  have h := X b.pos
  have r : reserve n ≤ 2*(M+2) := by unfold mixing width at g; omega
  have t : 8*2^ν ≤ (2^ν)^4 := by
    rw [show (4:ℕ) = 3+1 by decide,pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 3)
  rw [size]
  apply (Nat.mul_le_mul t (limit h n (depth n M))).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by positivity)
  unfold depth
  unfold reserve at *
  omega

theorem cover (b : Base n m M ν) (i : Fin n) :
    (b.w i).size+1 ≤ bins n ν * ((2^ν)^depth n M+1) := by
  rw [size]
  apply (next (X b.pos) le_rfl).trans
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  unfold bins
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by positivity)
  unfold width depth
  have := i.isLt
  omega

theorem margin (h : 0 < ν) (n : ℕ) :
    2 * loss n ν * n ≤ 2^(ν*mixing n) := by
  have hx := X h
  have a : loss n ν ≤ (2^ν)^(n+n*width n) := by
    unfold loss factor bins
    rw [Fintype.card_fin,pow_add,Nat.mul_comm n (width n),pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)
  have t := Nat.mul_le_mul (Nat.mul_le_mul hx a) (enough hx n)
  refine t.trans ?_
  rw [pow_mul,← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right (by positivity)
  unfold mixing
  omega

theorem positive (n ν : ℕ) : 1 ≤ loss n ν := by
  unfold loss factor bins
  exact Nat.succ_le_of_lt (by positivity)


variable {K U : Type} [Field K] [CharP K 2] [Fintype U]
  {E : Fin n → Finset K} {V : Fin n → Type} [∀ i, Fintype (V i)]

def rate (b : Base n m M ν) (i : Fin n) := (b.w i).size / (8*2^ν)

/-- Raw grid, sizes and moments use the same walking places. -/
def realize (b : Base n m M ν) (odd : Odd M) (g : 8*mixing n ≤ M)
    (len : ∀ i, (E i).card = (b.w i).size+1)
    (roots : ∀ i, ∀ a ∈ E i, a ^ ((b.w i).size+1) = 1)
    (C : Tensor.Codes E V) (entry : Tensor.Entry C (rate b)) (U : Type) [Fintype U] :
    Data E (Tensor.rows C U) (bins n ν) := by
  have t := subgrid b odd (Function.Embedding.refl (Fin n)) (space E)
    (fun w hw j => roots j _ (hw j))
  apply Tensor.data C U (l:=(2^ν)^depth n M) t (by positivity) _ _ _ _ entry
  · intro i a ha; rw [len]; exact roots i _ ha
  · intro i
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 8*2^ν)).mpr
      (by rw [mul_comm]; exact cap b i g)
  · intro i; rw [len]
    exact (Nat.div_le_self _ _).trans (Nat.le_succ _)
  · intro i; rw [len]; exact cover b i

open Shadow in
theorem valid {b : Base n m M ν} (c : b.Cover) (odd : Odd M)
    (g : 8*mixing n ≤ M) [Fintype c.labels.Group] [∀ i, Fintype (b.model.Letter i)]
    (len : ∀ i, (E i).card = (b.w i).size+1)
    (roots : ∀ i, ∀ a ∈ E i, a ^ ((b.w i).size+1) = 1)
    {A : Type} [AddCommGroup A] (C : Row c.labels A)
    (h : ∀ I z, ∃ L : Tensor.Codes E V, Tensor.Entry L (rate b) ∧
      Nonempty (Row.Chart C I z E (Tensor.rows L U))) :
    C.Valid (loss n ν) := by
  refine on_cover c C (Row.from_charts (U:=Tensor.Labels V U) (E:=E) ?_)
    (positive _ _) g (margin b.pos n)
  intro I z
  obtain ⟨L,e,hL⟩ := h I z
  exact ⟨_,hL,⟨realize b odd g len roots L e U⟩⟩

end Grid.Scale

/-! ## Projective coordinates on the common root grids

For a field of Q elements use a root of c^Q = c + 1. The two
linear forms x+c and x+c+1 are interchanged by Q-Frobenius and
have determinant one. The point at infinity maps to one. -/
namespace Grid.Sphere
open Polynomial
open scoped Classical
variable {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [CharP K 2]

structure Chart (F K : Type) [Field F] [Fintype F] [Field K] where
  φ : F →+* K
  c : K
  step : c ^ Fintype.card F = c+1

theorem present (F K : Type) [Field F] [Fintype F] [CharP F 2]
    [Field K] [CharP K 2] [IsAlgClosed K] : Nonempty (Chart F K) := by
  let : Algebra (ZMod 2) F := ZMod.algebra _ _
  let : Algebra (ZMod 2) K := ZMod.algebra _ _
  let φ : F →ₐ[ZMod 2] K := IsAlgClosed.lift
  let p : Polynomial K := X^Fintype.card F - (X+1)
  have g : 1 < Fintype.card F := Fintype.one_lt_card
  have a : p.natDegree = Fintype.card F := by
    unfold p
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact (natDegree_add_le _ _).trans_lt (by simp [g])
  obtain ⟨c,h⟩ := IsAlgClosed.exists_root p fun e =>
    (ne_of_gt (by omega : 0 < Fintype.card F)) (a.symm.trans
      (natDegree_eq_zero_iff_degree_le_zero.mpr e.le))
  refine ⟨φ.toRingHom,c,?_⟩
  simpa [IsRoot,p,sub_eq_zero] using h

variable (t : Chart F K)

def top : Option F → K
  | none => 1
  | some x => t.φ x + t.c

def bottom : Option F → K
  | none => 1
  | some x => t.φ x + t.c + 1

def turn (x : Option F) := top t x / bottom t x

variable {d : ℕ} (size : Fintype.card F = 2^d)
include size

omit [CharP F 2] in
theorem swap (x : Option F) :
    top t x ^ Fintype.card F = bottom t x ∧ bottom t x ^ Fintype.card F = top t x := by
  cases x with
  | none => simp [top,bottom]
  | some x =>
    have add (a b : K) : (a+b)^Fintype.card F = a^Fintype.card F+b^Fintype.card F := by
      rw [size,← iterateFrobenius_def,← iterateFrobenius_def,← iterateFrobenius_def,map_add]
    simp only [top,bottom,add,← map_pow,FiniteField.pow_card,t.step,one_pow]
    rw [← add_assoc,add_assoc _ (1:K) 1,CharTwo.add_self_eq_zero,add_zero]
    exact ⟨rfl,rfl⟩

omit [CharP F 2] in
theorem nz (x : Option F) : top t x ≠ 0 ∧ bottom t x ≠ 0 := by
  obtain ⟨a,b⟩ := swap t size x
  have n : ¬(top t x = 0 ∧ bottom t x = 0) := by
    cases x <;> simp [top,bottom]
    intro h; simp [h]
  have p := Fintype.card_pos (α := F)
  exact ⟨fun e => n ⟨e,by rw [← a,e,zero_pow p.ne']⟩,
    fun e => n ⟨by rw [← b,e,zero_pow p.ne'],e⟩⟩

omit [CharP F 2] in
theorem root (x : Option F) : turn t x ^ (Fintype.card F+1) = 1 := by
  rw [turn,div_pow,pow_succ,pow_succ,(swap t size x).1,(swap t size x).2,
    mul_comm,div_self (mul_ne_zero (nz t size x).1 (nz t size x).2)]

omit [CharP F 2] in
theorem injective : Function.Injective (turn t) := by
  intro x y h
  have e := (div_eq_div_iff (nz t size x).2 (nz t size y).2).mp h
  cases x <;> cases y
  · rfl
  · simp [top,bottom] at e
  · simp [top,bottom] at e
  simp only [top,bottom,mul_add,mul_one] at e
  rename_i a b
  apply congrArg some
  apply t.φ.injective
  linear_combination e

def axis := Finset.univ.image (turn t)

omit [CharP F 2] in
theorem card : (axis t).card = Fintype.card F+1 := by
  rw [axis,Finset.card_image_of_injective _ (injective t size),Finset.card_univ,Fintype.card_option]

omit [CharP F 2] in
theorem roots (r) (h : r ∈ axis t) : r ^ (Fintype.card F+1) = 1 := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
  exact root t size x

omit [CharP F 2] in
def directions : Option F ≃ ↥(axis t) where
  toFun x := ⟨turn t x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  invFun y := (Finset.mem_image.mp y.property).choose
  left_inv x := injective t size (Finset.mem_image.mp
    (show turn t x ∈ axis t from Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)).choose_spec.2
  right_inv y := Subtype.ext (Finset.mem_image.mp y.property).choose_spec.2

end Grid.Sphere

namespace Grid
open Polynomial
open scoped Classical
variable {K : Type} [Field K]

theorem all_roots (s : Finset K) (p : 0 < s.card) (h : ∀ a ∈ s, a^s.card = 1) :
    s = nthRootsFinset s.card (1:K) :=
  Finset.eq_of_subset_of_card_le (fun a ha =>
    (mem_nthRootsFinset p _).mpr (h a ha))
    ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _))

theorem orthogonal (s : Finset K) (h : ∀ a ∈ s, a^s.card = 1)
    {n : ℕ} (p : 0 < n) (a : n < s.card) : ∑ x ∈ s, x^n = 0 := by
  have b : ∃ x ∈ s, x^n ≠ 1 := by
    by_contra u
    push Not at u
    have e : s ⊆ nthRootsFinset n (1:K) := fun x hx => (mem_nthRootsFinset p _).mpr (u x hx)
    exact a.not_ge ((Finset.card_le_card e).trans
      ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _)))
  obtain ⟨t,ht,ne⟩ := b
  have big := p.trans a
  have nz : t ≠ 0 := by
    intro e
    have r := h t ht
    rw [e,zero_pow big.ne'] at r
    exact zero_ne_one r
  have perm : ∑ x ∈ s, (t*x)^n = ∑ x ∈ s, x^n := by
    refine Finset.sum_bij (fun x _ => t*x) ?_ (fun _ _ _ _ e => mul_left_cancel₀ nz e) ?_
      (fun _ _ => rfl)
    · intro x hx
      rw [all_roots s big h,mem_nthRootsFinset big,mul_pow,h _ ht,h _ hx,one_mul]
    intro x hx
    refine ⟨x/t,?_,mul_div_cancel₀ _ nz⟩
    rw [all_roots s big h,mem_nthRootsFinset big,div_pow,h _ ht,h _ hx,div_one]
  simp_rw [mul_pow,← Finset.mul_sum] at perm
  exact (mul_eq_zero.mp (show (t^n-1)*(∑ x ∈ s, x^n) = 0 by
    rw [sub_mul,one_mul,perm,sub_self])).resolve_left (sub_ne_zero.mpr ne)

end Grid

namespace Grid
open scoped Classical
variable {K : Type} [Field K] [CharP K 2]

def twistAxis (s : Finset K) (p : 0 < s.card) (h : ∀ r ∈ s, r^s.card = 1)
    (e : ℕ) : ↥s ≃ ↥s := by
  let f (r : s) : ↥s := ⟨r.val^(2^e),by
    apply (show Polynomial.nthRootsFinset s.card (1:K) ⊆ s from
      (all_roots s p h).symm.subset)
    rw [Polynomial.mem_nthRootsFinset p,← pow_mul,mul_comm,pow_mul,h _ r.property,one_pow]⟩
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun _ _ a =>
    Subtype.ext ((iterateFrobenius K 2 e).injective (congrArg Subtype.val a)))

namespace Sphere
open Walk
variable {n m M ν : ℕ}

def fixed (b : Base n m M ν) (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (i : Fin n) :=
  Classical.choice (present (b.w i).k K)

variable (b : Base n m M ν) (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

def grid (i : Fin n) := axis (fixed b K i)

theorem length (i : Fin n) : (grid b K i).card = (b.w i).size+1 :=
  (card (fixed b K i) (b.w i).card).trans (congrArg (· + 1) (b.w i).card)

theorem unity (i : Fin n) (a) (ha : a ∈ grid b K i) : a ^ ((b.w i).size+1) = 1 := by
  have r := roots (fixed b K i) (b.w i).card a ha
  rw [(b.w i).card] at r
  exact r

def letters (i : Fin n) : b.model.Letter i ≃ ↥(grid b K i) :=
  (b.model.directions i).symm.trans (directions (fixed b K i) (b.w i).card)

def perm (i : Fin n) (e : ℕ) : ↥(grid b K i) ≃ ↥(grid b K i) :=
  twistAxis _ (by rw [length]; omega) (by rw [length]; exact unity b K i) e

theorem perm_val (i : Fin n) (e : ℕ) (a : grid b K i) :
    (perm b K i e a).val = a.val ^ (2^e) := rfl

end Sphere
end Grid

namespace Shadow
open Grid
open scoped Classical
variable [Fintype D] [DecidableEq D] {S : Type} {P : Alphabet D R} {T : Levels P S}
  {K : Type} {E : D → Finset K}

def Coordinates.ofLetters (I : Finset D) (z : Flag T)
    (a : ∀ i, P.Letter i ≃ ↥(E i)) : Coordinates E I z where
  atGrid w := if h : w ∈ space E then
    (z.1,z.2.1,fun i => (a i).symm ⟨w i,h i⟩) else z
  inj := by
    intro x hx y hy e
    simp only [dite_eq_left hx,dite_eq_left hy] at e
    funext i
    exact congrArg Subtype.val ((a i).symm.injective
      (congrFun (congrArg (fun w : Flag T => w.2.2) e) i))
  cover w h := by
    obtain ⟨p,q,_⟩ := agree.mp h
    let v := fun i => (a i (w.2.2 i)).val
    have b : v ∈ space E := fun i => (a i _).property
    refine ⟨v,b,?_⟩
    rw [dite_eq_left b,← p,← q]
    simp [v]

end Shadow

/-! ## E1 in affine jet coordinates

Use x and y as the affine variables after the projective change. At
the grid point z the truncated variable has x^b = z^b. The two
determinant factors have become powers of x+z and y+z. -/
namespace Grid.Jets
open scoped Classical
variable {K U : Type} [Field K] {s : Finset K}

abbrev Word (s : Finset K) (U : Type) := ↥s × U → K

def checks (s : Finset K) (U : Type) (v : ℕ) : Submodule K (Word s U) where
  carrier := {f | ∀ u, ∀ n < v, ∑ a : s, a.val^n * f (a,u) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro _ _ h g u n hn
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,h u n hn,g u n hn,add_zero]
  smul_mem' := by
    intro c _ h u n hn
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,h u n hn,mul_zero]

def scale (s : Finset K) (U : Type) : Word s U →ₗ[K] Word s U where
  toFun f p := p.1.val * f p
  map_add' := by intro f g; funext; simp [mul_add]
  map_smul' := by intro c f; funext; simp [mul_left_comm]

theorem scale_inj (h : ∀ r ∈ s, r^s.card = 1) : Function.Injective (scale s U) := by
  intro f g e
  funext p
  have ne : p.1.val ≠ 0 := by
    have b := h _ p.1.property
    intro k
    have a := Finset.card_pos.mpr (show s.Nonempty from ⟨_,p.1.property⟩)
    rw [k,zero_pow a.ne'] at b
    exact zero_ne_one b
  exact mul_left_cancel₀ ne (congrFun e p)

def relabel (e : ↥s ≃ ↥s) (U : Type) : Word s U ≃ₗ[K] Word s U where
  toFun f p := f (e.symm p.1,p.2)
  invFun f p := f (e p.1,p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := by intro f; funext; simp
  right_inv := by intro f; funext; simp

variable [Fintype U]

def orth (C : Submodule K (Word s U)) : Submodule K (Word s U) where
  carrier := {g | ∀ f ∈ C, ∑ a : s, ∑ u, f (a,u) * g (a,u) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro _ _ h g f hf
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,h f hf,g f hf,add_zero]
  smul_mem' := by
    intro c _ h f hf
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,h f hf,mul_zero]

/-- The full sector gives independent powers on the permuted grid
in each output coordinate. Dualization uses the indicated pairing. -/
theorem dual {C : Submodule K (Word s U)} {v : ℕ} (e : ↥s ≃ ↥s)
    (full : ∀ u : U, ∀ n < v, (fun p : ↥s × U => if p.2 = u then (e p.1).val^n else 0) ∈ C) :
    (orth C).map (relabel e U).toLinearMap ≤ checks s U v := by
  rintro _ ⟨g,hg,rfl⟩ u n hn
  rw [← Equiv.sum_comp e]
  simpa [relabel] using hg _ (full u n hn)

variable {Z L : Type} {b h w v : ℕ}

/-- Z indexes the opposite monomial. L is the label in the opposite
fibre. Only the constant functions of L are used at sector zero. -/
abbrev Output (Z L : Type) (b h w : ℕ) :=
  Z × L × Fin b × Fin (w*(b-h)+1)

def component (b k l a c j m : ℕ) (z : K) : K :=
  ∑ d ∈ Finset.range (k+1), ∑ e ∈ Finset.range (l+1),
    if (a+d)%b = j ∧ c+e = m then
      ((k.choose d : K) * (l.choose e : K)) * z^(k-d+(l-e)+(a+d)/b*b)
    else 0

def generator (s : Finset K) (b h w : ℕ) (u : Z) (f : L → K) (r a c : ℕ) :
    Word s (Output Z L b h w) := fun p =>
  if p.2.1 = u then f p.2.2.1 *
    component b ((w-r)*h) ((w-r)*(b-h)) a c p.2.2.2.1.val p.2.2.2.2.val p.1.val
  else 0

def row (s : Finset K) (L : Type) (b h w : ℕ) (d : Z → ℕ) :
    Submodule K (Word s (Output Z L b h w)) :=
  Submodule.span K {g | ∃ u f r a c, r ≤ w ∧ (r = 0 → ∀ i j, f i = f j) ∧
    a ≤ d u + r*(b+h) ∧ c ≤ r*(b-h) ∧ g = generator s b h w u f r a c}

theorem component_sum (roots : ∀ z ∈ s, z^s.card = 1)
    (b k l a c j m n : ℕ) (low : n+1+(k+l+a) < s.card) :
    ∑ z : s, z.val^n * (z.val * component b k l a c j m z.val) = 0 := by
  simp only [component,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he => ?_
  by_cases u : (a+d)%b = j ∧ c+e = m
  · let N := n+1+(k-d+(l-e)+(a+d)/b*b)
    have y : N < s.card := by
      have := Nat.div_mul_le_self (a+d) b
      have := Finset.mem_range.mp hd
      have := Finset.mem_range.mp he
      unfold N
      omega
    have z : ∑ r : s, r.val^N = 0 := by
      rw [Finset.univ_eq_attach,Finset.sum_attach s (fun u => u^N)]
      exact orthogonal _ roots (by unfold N; omega) y
    simp only [ite_eq_left u]
    apply Eq.trans (b := ((k.choose d : K)*(l.choose e : K)) * ∑ r : s, r.val ^ N)
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by unfold N; rw [pow_add _ (n+1),pow_succ]; ring
    rw [z,mul_zero]
  simp [u]

theorem primal (roots : ∀ z ∈ s, z^s.card = 1) (L : Type) (d : Z → ℕ)
    (hh : h ≤ b) (room : ∀ u, v + (d u + w*(b+h)) < s.card) :
    (row s L b h w d).map (scale s _) ≤ checks s _ v := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨u,f,r,a,c,t,_,ha,_,rfl⟩
  intro o n hn
  by_cases e : o.1 = u
  · have y : n+1+((w-r)*h+(w-r)*(b-h)+a) < s.card := by
      have z : (w-r)*h+(w-r)*(b-h) ≤ (w-r)*(b+h) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
      have q : (w-r)*(b+h)+r*(b+h) = w*(b+h) := by rw [← Nat.add_mul,Nat.sub_add_cancel t]
      have := room u
      omega
    have g := component_sum roots b _ _ _ c o.2.2.1.val o.2.2.2.val n y
    simp only [scale,LinearMap.coe_mk,AddHom.coe_mk,generator,ite_eq_left e,
      mul_left_comm _ (f o.2.1),← Finset.mul_sum,g,mul_zero]
  simp [scale,generator,e]


theorem full_component (z : K) {j : ℕ} (hj : j < b) (n c i m : ℕ) :
    component b 0 0 (j+b*n) c i m z =
      if i = j ∧ m = c then (z^b)^n else 0 := by
  have a : (j+b*n)/b*b = b*n := by
    have t := Nat.mod_add_div (j+b*n) b
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj] at t
    rw [Nat.mul_comm]; exact Nat.add_left_cancel t
  simp [component,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,a,← pow_mul,eq_comm]

theorem full (d : Z → ℕ) (hw : 0 < w) (room : ∀ u, b*v ≤ d u + w*(b+h))
    (o : Output Z L b h w) {n : ℕ} (hn : n < v) :
    (fun p : ↥s × Output Z L b h w => if p.2 = o then (p.1.val^b)^n else 0) ∈
      row s L b h w d := by
  obtain ⟨u,i,j,m⟩ := o
  let f (t : L) : K := if t = i then 1 else 0
  apply Submodule.subset_span
  refine ⟨u,f,w,j.val+b*n,m.val,le_rfl,by omega,?_,by have := m.isLt; omega,?_⟩
  · have a := Nat.mul_le_mul_left b hn
    rw [Nat.mul_succ] at a
    have := room u
    have := j.isLt
    omega
  funext ⟨z,u',i',j',m'⟩
  simp only [generator,Nat.sub_self,zero_mul,full_component _ j.isLt,f,Prod.mk.injEq,Fin.val_inj]
  by_cases a : u' = u <;> by_cases g : i' = i <;> simp [a,g]

variable [Fintype Z] [Fintype L]

theorem opposite (d : Z → ℕ) (hw : 0 < w) (room : ∀ u, b*v ≤ d u + w*(b+h))
    (e : ↥s ≃ ↥s) (eb : ∀ z : s, (e z).val = z.val^b) :
    (orth (row s L b h w d)).map (relabel e _).toLinearMap ≤ checks s _ v := by
  apply dual
  intro o n hn
  simpa only [eb] using (full (s:=s) d hw room o hn)

end Grid.Jets

namespace Grid.Jets
open Walk
variable {n m M ν : ℕ}

def baseDegree (w p e q r b : ℕ) := w*p*e+2*q*r-2*q*(w*b)

/-- The uniform degree inequalities use the full range of opposite
slots in both physical grades. -/
theorem room {w p e q r b h x v : ℕ} (hx : 2 ≤ x) (hq : 64*x ≤ q)
    (index : (x+1)*e+1 = q*q) (test : v*(8*x) ≤ q*q)
    (grade : 0 < w ∧ w ≤ 2) (prof : b ≤ p ∧ 4*p ≤ x)
    (hh : h ≤ b) (slot : r ≤ 3*b) :
    b*v ≤ baseDegree w p e q r b ∧
    v + (baseDegree w p e q r b + w*(b+h)) ≤ q*q ∧
    2*q*(w*b) ≤ w*p*e := by
  have h₁ : 64*x*q ≤ q*q := Nat.mul_le_mul_right q hq
  have h₂ : 8*v*x ≤ q*q := by rw [show 8*v*x = v*(8*x) by ring]; exact test
  have h₃ : e ≤ x*e := Nat.le_mul_of_pos_left e (by omega)
  rw [Nat.add_mul,one_mul] at index
  have n : v+4*q ≤ e := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x by omega)
    rw [mul_add,show x*v = v*x by ring,show x*(4*q) = 4*(x*q) by ring]
    rw [show 64*x*q = 64*(x*q) by ring] at h₁
    rw [show 8*v*x = 8*(v*x) by ring] at h₂
    omega
  have lower : b*v + 2*q*(w*b) ≤ w*p*e := by
    calc
      _ ≤ b*(v+4*q) := by
        rw [mul_add,show b*(4*q) = 2*q*(2*b) by ring]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right b grade.2)) _
      _ ≤ p*e := Nat.mul_le_mul prof.1 n
      _ ≤ w*p*e := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left p grade.1)
  have g : 2*(w*p) ≤ x := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right p grade.2))
    omega
  have main : 2*(w*p*e) ≤ x*e := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ g
  have r₁ : 2*q*r ≤ 6*(x*q) := by
    rw [show 6*(x*q) = 2*q*(3*x) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have r₂ : w*(b+h) ≤ 4*(x*q) := by
    have := Nat.le_mul_of_pos_right x (show 0 < q by omega)
    exact (Nat.mul_le_mul_right _ grade.2).trans (by omega)
  have t : 8*v ≤ q*q := (Nat.le_mul_of_pos_right (8*v) (by omega : 0 < x)).trans h₂
  rw [show 64*x*q = 64*(x*q) by ring] at h₁
  unfold baseDegree
  omega

def rootSize (b : Base n m M ν) (i : Fin n) := 2^(b.w i).d

def unitDegree (b : Base n m M ν) (i : Fin n) :=
  ((b.w i).size-1) / (2^ν+1)

variable (B : Base n m M ν)

theorem square (i : Fin n) : (B.w i).size = rootSize B i * rootSize B i := by
  rw [Place.size,Place.width,pow_add]; rfl

theorem progression (odd : Odd M) (i : Fin n) :
    2^ν+1 ∣ rootSize B i + 1 := by
  rw [rootSize,B.spacing,pow_mul]
  have h : Odd (M+2*(i.val+1)) := by
    obtain ⟨a,h⟩ := odd
    exact ⟨a+(i.val+1),by omega⟩
  simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (x:=2^ν) (y:=1) h

theorem index (odd : Odd M) (i : Fin n) :
    (2^ν+1)*unitDegree B i+1 = rootSize B i * rootSize B i := by
  let q := rootSize B i
  have p : 1 ≤ q := Nat.succ_le_of_lt (by unfold q rootSize; positivity)
  have a : q*q-1 = (q+1)*(q-1) := by
    rw [Nat.mul_sub,Nat.add_mul,mul_one,one_mul]
    omega
  have h : 2^ν+1 ∣ q*q-1 := a.symm ▸ dvd_mul_of_dvd_left (progression B odd i) (q-1)
  rw [unitDegree,square,Nat.mul_div_cancel' h]
  exact Nat.sub_add_cancel (Nat.mul_pos p p)

theorem wide (g : 8*Scale.mixing n ≤ M) (i : Fin n) : 64*2^ν ≤ rootSize B i := by
  have r : 6+ν ≤ ν*(M+2*(i.val+1)) := by
    have t := B.pos
    have h : 7 ≤ M+2*(i.val+1) := by unfold Scale.mixing at g; omega
    exact le_trans (by omega : 6+ν ≤ ν*7) (Nat.mul_le_mul_left _ h)
  rw [rootSize,B.spacing,show 64 = (2:ℕ)^6 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) r

abbrev Opposite (b h w : ℕ) := Fin b × Fin (w*(b-h)+1)

def profile (w p b h : ℕ) (i : Fin n) (u : Opposite b h w) :=
  baseDegree w p (unitDegree B i) (rootSize B i) (u.1.val+u.2.val) b

theorem margins (odd : Odd M) (g : 8*Scale.mixing n ≤ M) (i : Fin n)
    {w p b h : ℕ} (grade : 0 < w ∧ w ≤ 2)
    (prof : b ≤ p ∧ 4*p ≤ 2^ν) (hh : h ≤ b) (u : Opposite b h w) :
    b*Scale.rate B i ≤ profile B w p b h i u ∧
    Scale.rate B i + (profile B w p b h i u + w*(b+h)) < (B.w i).size+1 ∧
    2*rootSize B i*(w*b) ≤ w*p*unitDegree B i := by
  have slot : u.1.val+u.2.val ≤ 3*b := by
    have := u.1.isLt
    have := u.2.isLt
    have := Nat.mul_le_mul_right (b-h) grade.2
    omega
  obtain ⟨a,c,d⟩ := room (Scale.X B.pos) (wide B g i) (index B odd i)
    (v:=Scale.rate B i) (by rw [← square]; exact Nat.div_mul_le_self _ _) grade prof hh slot
  rw [square]
  exact ⟨a,Nat.lt_succ_of_le c,d⟩

abbrev Labels (L : Type) (b h w : ℕ) := Output (Opposite b h w) L b h w

variable (K L : Type) [Field K] [CharP K 2] [IsAlgClosed K] [Fintype L]

def localCode (w p b h : ℕ) (i : Fin n) :=
  row (Sphere.grid B K i) L b h w (profile B w p b h i)

def first (w p b h : ℕ) :
    Tensor.Codes (Sphere.grid B K) (fun _ => Labels L b h w) :=
  fun i => (localCode B K L w p b h i).map (scale _ _)

def last (w p e h : ℕ) :
    Tensor.Codes (Sphere.grid B K) (fun _ => Labels L (2^e) h w) :=
  fun i => (orth (localCode B K L w p (2^e) h i)).map
    (relabel (Sphere.perm B K i e) _).toLinearMap

theorem entries (odd : Odd M) (g : 8*Scale.mixing n ≤ M)
    {w p e h : ℕ} (grade : 0 < w ∧ w ≤ 2) (prof : 2^e ≤ p ∧ 4*p ≤ 2^ν)
    (hh : h ≤ 2^e) :
    Tensor.Entry (first B K L w p (2^e) h) (Scale.rate B) ∧
    Tensor.Entry (last B K L w p e h) (Scale.rate B) := by
  have a := fun i => margins B odd g i grade prof hh
  constructor
  · intro i f hf
    have u : ∀ z ∈ Sphere.grid B K i, z^(Sphere.grid B K i).card = 1 := by
      rw [Sphere.length]; exact Sphere.unity B K i
    exact primal u L (profile B w p (2^e) h i) hh (v:=Scale.rate B i)
      (fun j => by rw [Sphere.length]; exact (a i j).2.1) hf
  intro i f hf
  exact opposite (L:=L) (profile B w p (2^e) h i) grade.1 (v:=Scale.rate B i)
    (fun j => (a i j).1.trans (Nat.le_add_right _ _)) (Sphere.perm B K i e) (Sphere.perm_val B K i e) hf

open Shadow
variable {B K L}

def Aligned {V : Fin n → Type} (C : Tensor.Codes (Sphere.grid B K) V)
    {A : Type} [AddCommGroup A] {c : B.Cover} (R : Row c.labels A) (U : Type) :=
  ∀ I z, Nonempty (Row.Chart R I z (Sphere.grid B K) (Tensor.rows C U))

/-- Paired recovery rows for a single profile and cover. Each star
must identify its arrows with the jet code or its actual annihilator.
No line expansion, cohomology claim, or correction bound is assumed. -/
theorem both {U U' A A' : Type} [Fintype U] [Fintype U']
    [AddCommGroup A] [AddCommGroup A'] {c : B.Cover}
    [Fintype c.labels.Group] [∀ i, Fintype (B.model.Letter i)]
    (odd : Odd M) (g : 8*Scale.mixing n ≤ M)
    {w p e h : ℕ} (grade : 0 < w ∧ w ≤ 2) (prof : 2^e ≤ p ∧ 4*p ≤ 2^ν)
    (hh : h ≤ 2^e) {R : Row c.labels A} {R' : Row c.labels A'}
    (a : Aligned (first B K L w p (2^e) h) (c:=c) R U)
    (b : Aligned (last B K L w p e h) (c:=c) R' U') :
    R.Valid (Scale.loss n ν) ∧ R'.Valid (Scale.loss n ν) := by
  obtain ⟨f,z⟩ := entries B K L odd g grade prof hh
  exact ⟨Scale.valid (U:=U) c odd g (Sphere.length B K) (Sphere.unity B K) R
      (fun I t => ⟨_,f,a I t⟩),
    Scale.valid (U:=U') c odd g (Sphere.length B K) (Sphere.unity B K) R'
      (fun I t => ⟨_,z,b I t⟩)⟩

end Grid.Jets

/-! ## The incidence interval on the walking cover

Use the same flag and the same address as in the weighted argument.
Incidence only means that some complete flag contains both faces.
In particular the formulas below also allow a base with repeated
intersections. -/
namespace Shadow.Cube
open scoped Classical
variable [DecidableEq D] {S : Type} {P : Alphabet D R} {T : Levels P S}
  {f g y : Faces T} {I J : Finset D} {z w : Flag T} {i j : D}

def bits (y : Faces T) := y.2.val.bit

def Under (f y : Faces T) : Prop :=
  f.1 ⊆ y.1 ∧ ∃ w, addr f.1 w = f ∧ addr y.1 w = y

theorem along (h : I ⊆ J) (z : Flag T) : Under (addr I z) (addr J z) :=
  ⟨h,z,rfl,rfl⟩

theorem at_address (y : Faces T) : ∃ z, addr y.1 z = y := by
  obtain ⟨⟨I,z⟩,rfl⟩ := onto y
  exact ⟨z,rfl⟩

theorem Under.refl (y : Faces T) : Under y y := by
  obtain ⟨z,a⟩ := at_address y
  exact ⟨Finset.Subset.refl _,z,a,a⟩

theorem off (z : Flag T) (hi : i ∉ I) : bits (addr I z) i = z.1 i :=
  Point.seek_off _ _ _ hi

theorem erased (z : Flag T) (hi : i ∈ I) : bits (addr I z) i = false :=
  (addr I z).2.property ⟨i,hi⟩

theorem outside (a : addr y.1 z = y) (hi : i ∉ y.1) : bits y i = z.1 i :=
  (congrArg (fun w => bits w i) a).symm.trans (off z hi)

variable [IsDomain R]

/-- Select a corner by the active bits and extend its letters arbitrarily. -/
def corner (y : Faces T) (t : D → Bool) : Flag T :=
  let p := Point.setBits (fun i : ↥(y.1) => t i.val) y.2.val
  (p.bit,p.level,fun i => if h : i ∈ y.1 then p.letter ⟨i,h⟩ else P.letter i none)

omit [IsDomain R] in
theorem corner_bit (y : Faces T) (t : D → Bool) (hi : i ∈ y.1) :
    (corner y t).1 i = t i :=
  Point.set_bits _ _ ⟨i,hi⟩

theorem corner_addr (y : Faces T) (t : D → Bool) : addr y.1 (corner y t) = y := by
  let p := Point.setBits (fun i : ↥(y.1) => t i.val) y.2.val
  have a : point y.1 (corner y t) = p := by
    refine Point.ext rfl rfl ?_
    funext j
    simp [corner,point,p]
  rw [addr,a]
  exact congrArg (Sigma.mk y.1) (show Point.base p = y.2 from
    (congrArg Prod.fst (Point.splitPoint.apply_symm_apply (y.2,fun i => t i.val))))

def sub (y : Faces T) (J : Finset D) (t : D → Bool) : Faces T := addr J (corner y t)

omit [IsDomain R] in
@[simp] theorem sub_type (y : Faces T) (J : Finset D) (t : D → Bool) :
    (sub y J t).1 = J := rfl

theorem below (y : Faces T) {J : Finset D} (h : J ⊆ y.1) (t : D → Bool) :
    Under (sub y J t) y := ⟨h,corner y t,rfl,corner_addr y t⟩

theorem restrict_addr (h : I ⊆ J) (e : addr J z = addr J w)
    (a : ∀ i ∈ J, i ∉ I → z.1 i = w.1 i) : addr I z = addr I w := by
  exact congrArg (Sigma.mk I) ((Point.lower_iff (I:=(J : Set D)) (J:=(I : Set D))
    h (point J z) (point J w) (eq_of_heq (Sigma.mk.inj e).2)).mpr
      (fun i hi => a i.val i.property hi))

theorem sub_addr (h : J ⊆ y.1) (e : addr y.1 w = y) {t : D → Bool}
    (a : ∀ i ∈ y.1, i ∉ J → t i = w.1 i) : sub y J t = addr J w :=
  restrict_addr h ((corner_addr y t).trans e.symm) (fun i hi n =>
    (corner_bit y t hi).trans (a i hi n))

theorem Under.sub_eq (h : Under f y) : sub y f.1 (bits f) = f := by
  obtain ⟨u,w,a,b⟩ := h
  exact (sub_addr u b (fun _ _ n => outside a n)).trans a

theorem Under.lift (h : Under f y) (e : addr f.1 z = f) :
    ∃ w, key f.1 w = key f.1 z ∧ addr y.1 w = y := by
  let w := corner y z.1
  have g : addr f.1 w = f := by
    obtain ⟨u,t,a,b⟩ := h
    exact (sub_addr u b (t:=z.1) (fun _ _ n => (outside e n).symm.trans
      (outside a n))).trans a
  exact ⟨w,specified (g.trans e.symm) (fun _ hi => corner_bit y _ (h.1 hi)),corner_addr y _⟩

theorem star : Star I z y ↔ Under (addr I z) y := by
  constructor
  · rintro ⟨a,w,e,b⟩
    exact ⟨a,w,addr_eq e,b⟩
  intro h
  exact ⟨h.1,h.lift rfl⟩

theorem Under.trans (h : Under f g) (e : Under g y) : Under f y := by
  obtain ⟨u,z,a,b⟩ := h
  obtain ⟨w,d,c⟩ := e.lift b
  obtain ⟨r,s,t⟩ := agree.mp d
  exact ⟨u.trans e.1,w,(addr_eq (agree.mpr ⟨r,s,fun _ hi => t _ (u hi)⟩)).trans a,c⟩

omit [IsDomain R] in
theorem Under.eq_of_size (h : Under f y) (a : y.1.card ≤ f.1.card) : f = y := by
  obtain ⟨u,z,a',b⟩ := h
  exact a'.symm.trans ((congrArg (fun J => addr J z) (Finset.eq_of_subset_of_card_le u a)).trans b)

theorem sub_frozen (y : Faces T) (h : J ⊆ y.1) {t u : D → Bool}
    (a : ∀ i ∈ y.1, i ∉ J → t i = u i) : sub y J t = sub y J u :=
  sub_addr h (corner_addr y _) (fun _ hi n => (a _ hi n).trans (corner_bit y _ hi).symm)

omit [IsDomain R] in
theorem bit_sub (y : Faces T) (t : D → Bool) (a : i ∈ y.1) (b : i ∉ J) :
    bits (sub y J t) i = t i := (off _ b).trans (corner_bit y t a)

def side (f : Faces T) (i : D) (q : Bool) :=
  sub f (f.1.erase i) (Function.update (bits f) i q)

theorem side_le (f : Faces T) (i : D) (q : Bool) : Under (side f i q) f :=
  below _ (Finset.erase_subset _ _) _

theorem side_sub (y : Faces T) (h : J ⊆ y.1) (t : D → Bool) (hi : i ∈ J) (q : Bool) :
    side (sub y J t) i q = sub y (J.erase i) (Function.update t i q) := by
  let g := side (sub y J t) i q
  have b : Under g y := (side_le _ _ _).trans (below y h t)
  refine b.sub_eq.symm.trans (sub_frozen y b.1 ?_)
  intro j hj n
  change j ∉ J.erase i at n
  by_cases e : j = i
  · subst j
    exact (bit_sub (sub y J t) _ hi n).trans (by rw [Function.update_self,Function.update_self])
  have m : j ∉ J := fun a => n (Finset.mem_erase.mpr ⟨e,a⟩)
  refine (off _ n).trans ?_
  exact (outside (corner_addr (sub y J t) _) m).symm.trans
    ((bit_sub y t hj m).trans (Function.update_of_ne e _ _).symm)


/-- Sides can be read directly in any pointed chart. -/
theorem side_at (z : Flag T) (_hi : i ∈ I) :
    side (addr I z) i (z.1 i) = addr (I.erase i) z := by
  apply sub_addr (Finset.erase_subset _ _) rfl
  intro j hj n
  have e : j = i := by by_contra e; exact n (Finset.mem_erase.mpr ⟨e,hj⟩)
  subst j; rw [Function.update_self]

theorem side_pair (z : Flag T) (hi : i ∈ I) (q : Bool) :
    side (addr I z) i q = addr (I.erase i) z ∨
      side (addr I z) i q = addr (I.erase i) (flip i z) := by
  by_cases e : q = z.1 i
  · exact Or.inl (e.symm ▸ side_at z hi)
  have a : q = (flip i z).1 i := by
    simp only [flip,Point.toggle,ite_true]
    cases q <;> cases t : z.1 i <;> simp [t] at e ⊢
  have b := side_at (flip i z) hi
  rw [addr_flip hi,← a] at b
  exact Or.inr b

theorem side_comm (f : Faces T) (hi : i ∈ f.1) (hj : j ∈ f.1)
    (e : i ≠ j) (a b : Bool) :
    side (side f i a) j b = side (side f j b) i a := by
  change side (sub f (f.1.erase i) (Function.update (bits f) i a)) j b =
    side (sub f (f.1.erase j) (Function.update (bits f) j b)) i a
  rw [side_sub _ (Finset.erase_subset _ _) _
    (Finset.mem_erase.mpr ⟨Ne.symm e,hj⟩),side_sub _ (Finset.erase_subset _ _) _
    (Finset.mem_erase.mpr ⟨e,hi⟩),Finset.erase_right_comm,Function.update_comm e]

abbrev Bit := ZMod 2
abbrev Cochain (T : Levels P S) := Faces T → Bit

def term (i : D) : Cochain T →ₗ[Bit] Cochain T where
  toFun x f := if i ∈ f.1 then x (side f i false) + x (side f i true) else 0
  map_add' x y := by
    funext f
    by_cases h : i ∈ f.1 <;> simp [h,add_add_add_comm]
  map_smul' c x := by
    funext f
    by_cases h : i ∈ f.1 <;> simp [h,mul_add]

omit [IsDomain R] in
theorem term_apply (i : D) (x : Cochain T) (f : Faces T) :
    term i x f = if i ∈ f.1 then x (side f i false) + x (side f i true) else 0 := rfl

omit [IsDomain R] in
@[simp] theorem side_type (f : Faces T) (i : D) (b : Bool) :
    (side f i b).1 = f.1.erase i := rfl

omit [IsDomain R] in
theorem repeat_term (i : D) (x : Cochain T) : term i (term i x) = 0 := by
  funext f
  simp [term_apply]

theorem commute (i j : D) (x : Cochain T) : term i (term j x) = term j (term i x) := by
  by_cases e : i = j
  · rw [e]
  funext f
  by_cases a : i ∈ f.1
  · by_cases b : j ∈ f.1
    · have p (r : Bool) : i ∈ (side f j r).1 := Finset.mem_erase.mpr ⟨e,a⟩
      have q (r : Bool) : j ∈ (side f i r).1 := Finset.mem_erase.mpr ⟨Ne.symm e,b⟩
      simp only [term_apply,ite_eq_left a,ite_eq_left b,ite_eq_left (p false),ite_eq_left (p true),
        ite_eq_left (q false),ite_eq_left (q true),side_comm f a b e]
      rw [add_add_add_comm]
    simp [term_apply,b]
  simp [term_apply,a]

variable [Fintype D]

def δ : Cochain T →ₗ[Bit] Cochain T := ∑ i : D, term i

omit [IsDomain R] in
theorem delta_at (x : Cochain T) (f : Faces T) : δ x f =
    ∑ i ∈ f.1, (x (side f i false) + x (side f i true)) := by
  simp only [δ,LinearMap.sum_apply,Finset.sum_apply,term_apply,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem delta_delta (x : Cochain T) : δ (δ x) = 0 := by
  funext f
  simp only [δ,LinearMap.sum_apply,map_sum,Finset.sum_apply,Pi.zero_apply]
  rw [Finset.sum_comm]
  refine (Fintype.sum_prod_type (fun p : D × D => term p.1 (term p.2 x) f)).symm.trans ?_
  refine Finset.sum_involution (fun u _ => u.swap) ?_ ?_ (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
  · intro u _
    simp only [Prod.fst_swap,Prod.snd_swap,commute u.1 u.2 x,CharTwo.add_self_eq_zero]
  rintro ⟨i,j⟩ _ e h
  have a : j = i := congrArg Prod.fst h
  subst j
  exact e (by simp [repeat_term])


/-- Only the values in the interval below y enter the contraction. -/
def step (y : Faces T) (i : D) : Cochain T →ₗ[Bit] Cochain T where
  toFun x f := if i ∈ f.1 then 0 else
    if bits f i then x (sub y (insert i f.1) (bits f)) else 0
  map_add' u v := by funext f; split <;> simp [*,Pi.add_apply]; split <;> simp
  map_smul' c u := by funext f; split <;> simp [*]

def push (y : Faces T) (i : D) : Cochain T →ₗ[Bit] Cochain T where
  toFun x f := if i ∈ f.1 then 0 else x (sub y f.1 (Function.update (bits f) i false))
  map_add' u v := by funext f; by_cases a : i ∈ f.1 <;> simp [a]
  map_smul' c u := by funext f; by_cases a : i ∈ f.1 <;> simp [a]

omit [Fintype D] in
theorem step_at (hi : i ∈ y.1) (h : J ⊆ y.1) (x : Cochain T) (t : D → Bool) :
    step y i x (sub y J t) = if i ∈ J then 0 else
      if t i then x (sub y (insert i J) t) else 0 := by
  change (if i ∈ J then (0:Bit) else if bits (sub y J t) i then
    x (sub y (insert i J) (bits (sub y J t))) else 0) = _
  by_cases a : i ∈ J
  · rw [ite_eq_left a,ite_eq_left a]
  have e : sub y (insert i J) (bits (sub y J t)) = sub y (insert i J) t :=
    sub_frozen _ (Finset.insert_subset hi h) (fun _ hj m =>
      bit_sub _ _ hj (fun n => m (Finset.mem_insert_of_mem n)))
  rw [ite_eq_right a,ite_eq_right a,e,bit_sub _ _ hi a]

omit [Fintype D] in
theorem push_at (h : J ⊆ y.1) (i : D) (x : Cochain T) (t : D → Bool) :
    push y i x (sub y J t) =
      if i ∈ J then 0 else x (sub y J (Function.update t i false)) := by
  have e : sub y J (Function.update (bits (sub y J t)) i false) =
      sub y J (Function.update t i false) := by
    apply sub_frozen _ h
    intro j hj m
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,bit_sub _ _ hj m]
  simp [push,e]


omit [Fintype D] in
theorem step_own (hi : i ∈ y.1) (h : J ⊆ y.1) (x : Cochain T) (t : D → Bool) :
    term i (step y i x) (sub y J t) + step y i (term i x) (sub y J t) =
      x (sub y J t) + push y i x (sub y J t) := by
  rw [term_apply,sub_type,step_at hi h,push_at h]
  by_cases a : i ∈ J
  · have s := (Finset.erase_subset i J).trans h
    have u : sub y J (Function.update t i true) = sub y J t :=
      sub_frozen _ h fun j _ n => Function.update_of_ne (fun e : j = i => n (e.symm ▸ a)) _ _
    simp only [ite_eq_left a,side_sub y h t a,step_at hi s,Finset.notMem_erase,
      ite_false,Function.update_self,Finset.insert_erase a,u]
    simp
  rw [ite_eq_right a,ite_eq_right a,ite_eq_right a]
  cases e : t i
  · have r : Function.update t i false = t := by rw [← e,Function.update_eq_self]
    simp [r,CharTwo.add_self_eq_zero]
  have r : Function.update t i true = t := by rw [← e,Function.update_eq_self]
  simp [term_apply,side_sub y (Finset.insert_subset hi h) t (Finset.mem_insert_self i J),
    Finset.erase_insert a,r,add_comm]

omit [Fintype D] in
theorem step_other (hi : i ∈ y.1) (h : J ⊆ y.1) (e : j ≠ i) (x : Cochain T) (t : D → Bool) :
    term j (step y i x) (sub y J t) = step y i (term j x) (sub y J t) := by
  rw [term_apply,sub_type,step_at hi h]
  by_cases a : j ∈ J
  · have s := (Finset.erase_subset j J).trans h
    have b : j ∈ insert i J := Finset.mem_insert_of_mem a
    have er : i ∈ J.erase j ↔ i ∈ J :=
      ⟨fun b => (Finset.mem_erase.mp b).2,fun b => Finset.mem_erase.mpr ⟨e.symm,b⟩⟩
    simp only [ite_eq_left a,side_sub y h t a,step_at hi s,er,Function.update_of_ne (Ne.symm e)]
    by_cases c : i ∈ J
    · simp [c]
    cases q : t i
    · simp [c]
    simp only [ite_eq_right c,ite_true,term_apply,sub_type,ite_eq_left b,
      side_sub y (Finset.insert_subset hi h) t b,Finset.erase_insert_of_ne e.symm]
  simp [a,term_apply,e]

theorem homotopy (hi : i ∈ y.1) (h : Under f y) (x : Cochain T) :
    δ (step y i x) f + step y i (δ x) f = x f + push y i x f := by
  simp only [δ,LinearMap.sum_apply,map_sum,Finset.sum_apply,← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simpa only [h.sub_eq] using step_own hi h.1 x (bits f)
  intro j _ e
  have t := step_other hi h.1 e x (bits f)
  rw [h.sub_eq] at t
  rw [t,CharTwo.add_self_eq_zero]


variable {x u : Cochain T}

def Closed (y : Faces T) (x : Cochain T) := ∀ f, Under f y → δ x f = 0

omit [IsDomain R] in
theorem delta_congr (f : Faces T) (e : ∀ i ∈ f.1, ∀ q, x (side f i q) = u (side f i q)) :
    δ x f = δ u f := by
  rw [delta_at,delta_at]
  exact Finset.sum_congr rfl fun i hi => congrArg₂ (· + ·) (e i hi false) (e i hi true)

theorem Closed.step (h : Closed y x) (hi : i ∈ y.1) (a : Under f y) :
    δ (Cube.step y i x) f = x f + push y i x f := by
  have z : Cube.step y i (δ x) f = 0 := by
    have m := step_at hi a.1 (δ x) (bits f)
    rw [a.sub_eq,h _ (below y (Finset.insert_subset hi a.1) _)] at m
    simpa using m
  simpa only [z,add_zero] using homotopy hi a x

theorem Closed.push (h : Closed y x) (hi : i ∈ y.1) : Closed y (Cube.push y i x) := by
  intro f a
  have e (g) (b : Under g y) :
      Cube.push y i x g = (x + δ (Cube.step y i x)) g := by
    rw [Pi.add_apply,h.step hi b,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw [delta_congr (u:=x + δ (Cube.step y i x)) f
    (fun _ _ q => e _ ((side_le _ _ q).trans a)),map_add,Pi.add_apply,delta_delta,
      Pi.zero_apply,h _ a,add_zero]


def collapse (y : Faces T) : List D → Cochain T →ₗ[Bit] Cochain T
  | [] => LinearMap.id
  | i::l => (collapse y l).comp (push y i)

def contract (y : Faces T) : List D → Cochain T →ₗ[Bit] Cochain T
  | [] => 0
  | i::l => step y i + (contract y l).comp (push y i)

theorem Closed.contract (h : Closed y x) (a : Under f y)
    (l : List D) (e : ∀ i ∈ l, i ∈ y.1) :
    δ (Cube.contract y l x) f = x f + collapse y l x f := by
  induction l generalizing x with
  | nil => simp [Cube.contract,collapse,CharTwo.add_self_eq_zero]
  | cons i l ih =>
    have hi := e i (List.mem_cons_self ..)
    rw [Cube.contract,collapse,LinearMap.add_apply,map_add,Pi.add_apply,
      LinearMap.comp_apply,LinearMap.comp_apply,h.step hi a,
      ih (h.push hi) (fun j hj => e j (List.mem_cons_of_mem _ hj))]
    rw [add_assoc,← add_assoc (Cube.push y i x f),CharTwo.add_self_eq_zero,zero_add]

def clearBits (l : List D) (t : D → Bool) (i : D) := if i ∈ l then false else t i

theorem collapse_at (h : J ⊆ y.1) (l : List D) (x : Cochain T) (t : D → Bool) :
    collapse y l x (sub y J t) =
      if ∀ i ∈ J, i ∉ l then x (sub y J (clearBits l t)) else 0 := by
  induction l generalizing x with
  | nil =>
    have a : clearBits [] t = t := by funext; simp [clearBits]
    simp [collapse,a]
  | cons i l ih =>
    rw [collapse,LinearMap.comp_apply,ih,push_at h]
    have a : Function.update (clearBits l t) i false = clearBits (i::l) t := by
      funext j; by_cases k : j = i <;> simp [k,clearBits]
    have b : (∀ j ∈ J, j ∉ i::l) ↔ i ∉ J ∧ ∀ j ∈ J, j ∉ l := by
      simp only [List.mem_cons]; grind
    rw [a]
    simp only [b]
    by_cases m : i ∈ J <;> simp [m]


def origin (y : Faces T) := sub y ∅ (fun _ => false)

omit [Fintype D] in
theorem origin_le (y : Faces T) : Under (origin y) y := below _ (Finset.empty_subset _) _

def back (y : Faces T) := contract y y.1.toList

theorem identity (h : Closed y x) (a : Under f y) :
    δ (back y x) f = x f + if f.1 = ∅ then x (origin y) else 0 := by
  rw [back,h.contract a _ (by simp)]
  have v := collapse_at a.1 y.1.toList x (bits f)
  rw [a.sub_eq] at v
  rw [v]
  by_cases e : f.1 = ∅
  · have s : sub y ∅ (clearBits y.1.toList (bits f)) = origin y :=
      sub_frozen y (Finset.empty_subset _) (fun _ hi _ => by simp [clearBits,hi])
    simp [e,s]
  obtain ⟨i,b⟩ := Finset.nonempty_iff_ne_empty.mpr e
  have g : ¬∀ j ∈ f.1, j ∉ y.1.toList :=
    fun u => u i b (Finset.mem_toList.mpr (a.1 b))
  rw [ite_eq_right g,ite_eq_right e]

omit [Fintype D] in
theorem contract_vanish (l : List D) (e : ∀ i ∈ l, i ∈ y.1) (a : Under f y)
    (h : ∀ g, Under g y → g.1.card = f.1.card+1 → x g = 0) :
    contract y l x f = 0 := by
  induction l generalizing x with
  | nil => simp [contract]
  | cons i l ih =>
    have b := e i (List.mem_cons_self ..)
    rw [contract,LinearMap.add_apply,Pi.add_apply,LinearMap.comp_apply]
    have g : step y i x f = 0 := by
      by_cases n : i ∈ f.1
      · simp [step,n]
      have v := h _ (below y (Finset.insert_subset b a.1) (bits f))
        (Finset.card_insert_of_notMem n)
      simp [step,n,v]
    rw [g,zero_add]
    apply ih (fun j hj => e j (List.mem_cons_of_mem _ hj))
    intro t u m
    have v := h _ (below y u.1 (Function.update (bits t) i false)) m
    simp [push,v]

omit [Fintype D] in
theorem back_vanish (a : Under f y)
    (h : ∀ g, Under g y → g.1.card = f.1.card+1 → x g = 0) : back y x f = 0 :=
  contract_vanish _ (by simp) a h

theorem Closed.vertices (h : Closed y x) (a : Under f y) (e : f.1 = ∅) :
    x f = x (origin y) := by
  have g := identity h a
  rw [delta_at,e,Finset.sum_empty,ite_eq_left rfl] at g
  exact add_right_cancel (g.symm.trans (CharTwo.add_self_eq_zero _).symm)

section
variable [Fintype (Faces T)]

def upper (f : Faces T) := Finset.univ.filter (Under f)
def lower (y : Faces T) := Finset.univ.filter (fun f => Under f y)
def near (f : Faces T) := (upper f).biUnion lower

omit [IsDomain R] [Fintype D] in
theorem neighbor (a : Under f y) (b : Under g y) : g ∈ near f :=
  Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩⟩

theorem lower_bound (y : Faces T) :
    (lower y).card ≤ Fintype.card (Finset D × (D → Bool)) := by
  have a : lower y ⊆ Finset.univ.image (fun p : Finset D × (D → Bool) => sub y p.1 p.2) :=
    fun f h => Finset.mem_image.mpr ⟨(f.1,bits f),Finset.mem_univ _,(Finset.mem_filter.mp h).2.sub_eq⟩
  exact (Finset.card_le_card a).trans (Finset.card_image_le.trans_eq Finset.card_univ)

variable [∀ i, Fintype (P.Letter i)]

theorem upper_bound (f : Faces T) : (upper f).card ≤ cap P := by
  obtain ⟨z,e⟩ := at_address f
  let p := fun t : Finset D × (∀ i, P.Letter i) => addr t.1 (z.1,z.2.1,t.2)
  have a : upper f ⊆ Finset.univ.image p := by
    intro y hy
    obtain ⟨w,h,r⟩ := (Finset.mem_filter.mp hy).2.lift e
    obtain ⟨b,c,_⟩ := agree.mp h
    exact Finset.mem_image.mpr ⟨(y.1,w.2.2),Finset.mem_univ _,
      (congrArg (addr y.1) (show (z.1,z.2.1,w.2.2) = w by rw [← b,← c])).trans r⟩
  apply le_trans ((Finset.card_le_card a).trans Finset.card_image_le)
  simp only [Finset.card_univ,Fintype.card_prod,cap,copies]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ Fintype.card_pos)

def fan (P : Alphabet D R) [∀ i, Fintype (P.Letter i)] :=
  cap P * Fintype.card (Finset D × (D → Bool))

theorem near_bound (f : Faces T) : (near f).card ≤ fan P := by
  apply Finset.card_biUnion_le.trans
  apply le_trans (Finset.sum_le_sum fun y _ => lower_bound y)
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (upper_bound f)
end

/-! ## Binary coordinates for the two differentials

The matrix is the actual binary coboundary on all degrees, with a
face assigned to each bit. Adjacent matrices will be extracted by
restriction to one degree and its successor. -/
open Transfer

structure System (T : Levels P S) (A : Type) [Fintype A] where
  face : A → Faces T
  M : Matrix A A Bit
  square : M * M = 0
  entry : ∀ i j, M i j ≠ 0 → ∃ d ∈ (face i).1, ∃ q, face j = side (face i) d q

namespace System
variable {A : Type} [Fintype A] (C : System T A)
abbrev Vec (A : Type) := A → Bit
abbrev Lists (T : Levels P S) (A : Type) := Faces T → Vec A

def shape (i : A) := (C.face i).1.card

def faceBlocks : Blocks (Faces T) (Vec A) where
  off f := {
    carrier := {x | ∀ i, C.face i = f → x i = 0}
    add_mem' h g i e := by rw [Pi.add_apply,h i e,g i e,add_zero]
    zero_mem' _ _ := rfl
    neg_mem' h i e := by rw [Pi.neg_apply,h i e,neg_zero] }
  detects x h := funext fun i => h _ i rfl

def listBlocks (T : Levels P S) (A : Type) : Blocks (Faces T) (Lists T A) where
  off f := ((LinearMap.proj f : Lists T A →ₗ[Bit] Vec A).toAddMonoidHom).ker
  detects _ h := funext h

def grade (t : ℕ) : AddSubgroup (Vec A) where
  carrier := {x | ∀ i, C.shape i ≠ t → x i = 0}
  add_mem' h g i e := by rw [Pi.add_apply,h i e,g i e,add_zero]
  zero_mem' _ _ := rfl
  neg_mem' h i e := by rw [Pi.neg_apply,h i e,neg_zero]

def diff := C.M.mulVecLin
def down := C.M.transpose.mulVecLin

omit [Fintype D] [IsDomain R] in
theorem live (x : Vec A) (f : Faces T) :
    x ∉ C.faceBlocks.off f ↔ ∃ i, C.face i = f ∧ x i ≠ 0 := by
  change (¬∀ i, C.face i = f → x i = 0) ↔ _
  simp

omit [Fintype D] [IsDomain R] in
theorem pure {x : Vec A} {r : ℕ} (h : x ∈ C.grade r) :
    Grade C.faceBlocks r x := by
  intro f u
  obtain ⟨i,rfl,k⟩ := (C.live x f).mp u
  by_contra e
  exact k (h i e)

omit [Fintype D] [IsDomain R] in
theorem rise {i j : A} (a : C.M i j ≠ 0) : C.shape i = C.shape j + 1 := by
  obtain ⟨d,hd,q,e⟩ := C.entry _ _ a
  rw [shape,shape,e,side_type,Finset.card_erase_of_mem hd]
  have := Finset.card_pos.mpr (show (C.face i).1.Nonempty from ⟨d,hd⟩)
  omega

omit [Fintype D] in
theorem incidence {i j : A} (a : C.M i j ≠ 0) : Under (C.face j) (C.face i) := by
  obtain ⟨d,_,q,e⟩ := C.entry _ _ a
  rw [e]; exact side_le _ _ _

omit [Fintype D] [IsDomain R] in
theorem diff_at (x : Vec A) (i : A) : C.diff x i = ∑ j, C.M i j * x j := rfl

omit [Fintype D] [IsDomain R] in
theorem down_at (x : Vec A) (i : A) : C.down x i = ∑ j, C.M j i * x j := rfl

omit [Fintype D] [IsDomain R] in
theorem dd (x : Vec A) : C.diff (C.diff x) = 0 := by
  change C.M *ᵥ (C.M *ᵥ x) = _
  rw [Matrix.mulVec_mulVec,C.square,Matrix.zero_mulVec]

omit [Fintype D] [IsDomain R] in
theorem bb (x : Vec A) : C.down (C.down x) = 0 := by
  change C.M.transpose *ᵥ (C.M.transpose *ᵥ x) = _
  rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,C.square,Matrix.transpose_zero,
    Matrix.zero_mulVec]

omit [Fintype D] [IsDomain R] in
theorem moves {r : ℕ} {x : Vec A} (h : x ∈ C.grade r) : C.diff x ∈ C.grade (r+1) := by
  intro i a
  rw [C.diff_at]
  apply Finset.sum_eq_zero
  intro j _
  by_cases b : C.M i j = 0
  · rw [b,zero_mul]
  rw [h j (by have := C.rise b; omega),mul_zero]

omit [Fintype D] in
theorem incident : Incident C.faceBlocks C.diff.toAddMonoidHom := by
  intro x J w n
  obtain ⟨i,ei,a⟩ := (C.live _ _).mp n
  by_contra b
  apply a
  rw [LinearMap.toAddMonoidHom_coe,C.diff_at]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases c : C.M i j = 0
  · rw [c,zero_mul]
  obtain ⟨d,hd,q,e⟩ := C.entry i j c
  rw [ei] at hd e
  by_cases r : x j = 0
  · rw [r,mul_zero]
  exfalso
  refine b ⟨d,hd,?_⟩
  rcases side_pair w hd q with k|k
  · exact Or.inl ((C.live _ _).mpr ⟨j,e.trans k,r⟩)
  exact Or.inr ((C.live _ _).mpr ⟨j,e.trans k,r⟩)

def cut (p : A → Prop) : Vec A →ₗ[Bit] Vec A where
  toFun x i := if p i then x i else 0
  map_add' x y := by funext i; by_cases a : p i <;> simp [a]
  map_smul' c x := by funext i; by_cases a : p i <;> simp [a]

def above (f : Faces T) := cut (fun i => Under f (C.face i))
def part (r : ℕ) := cut (fun i => C.shape i = r)

omit [Fintype D] in
theorem over_iff {x : Vec A} {I : Finset D} {z : Flag T} :
    Over C.faceBlocks I z x ↔ C.above (addr I z) x = x := by
  constructor
  · intro h
    funext i
    by_cases e : x i = 0
    · simp [above,cut,e]
    have a := star.mp (h _ ((C.live _ _).mpr ⟨i,rfl,e⟩))
    exact ite_eq_left a
  intro e y a
  obtain ⟨i,rfl,n⟩ := (C.live _ _).mp a
  apply star.mpr
  by_contra u
  exact n ((congrFun e i).symm.trans (ite_eq_right u))

def row : Row T (Vec A) where
  blocks := C.faceBlocks
  grade := C.grade
  δ := C.diff.toAddMonoidHom
  square := C.dd
  pure := C.pure
  up := C.moves
  incident := C.incident
  restrict := by
    intro j x h I z
    let u := C.above (addr I z) x
    have a : u ∈ C.grade j := by
      intro i e; simp [u,above,cut,h i e]
    refine ⟨u,a,x-u,(C.grade j).sub_mem h a,C.over_iff.mpr ?_,?_,by abel⟩
    · funext i; by_cases t : Under (addr I z) (C.face i) <;> simp [u,above,cut,t]
    intro f b i e
    have t : Under (addr I z) (C.face i) := e.symm ▸ star.mp b
    rw [Pi.sub_apply,show u i = x i from ite_eq_left t,sub_self]


omit [IsDomain R] [Fintype D] in
theorem above_at (f : Faces T) (x : Vec A) (i : A) :
    C.above f x i = if Under f (C.face i) then x i else 0 := rfl

omit [Fintype D] [IsDomain R] in
theorem part_at (r : ℕ) (x : Vec A) (i : A) :
    C.part r x i = if C.shape i = r then x i else 0 := by
  by_cases h : C.shape i = r <;> simp [part,cut,h]

omit [Fintype D] [IsDomain R] in
theorem part_grade (r : ℕ) (x : Vec A) : C.part r x ∈ C.grade r :=
  fun _ a => ite_eq_right a

omit [Fintype D] [IsDomain R] in
theorem part_move (r : ℕ) (x : Vec A) :
    C.diff (C.part r x) = C.part (r+1) (C.diff x) := by
  funext i
  rw [C.diff_at,C.part_at,C.diff_at]
  by_cases a : C.shape i = r+1
  · rw [ite_eq_left a]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases g : C.M i j = 0
    · simp [g]
    rw [C.part_at,ite_eq_left (by have := C.rise g; omega)]
  rw [ite_eq_right a]
  exact Finset.sum_eq_zero fun j _ => by
    by_cases g : C.M i j = 0
    · simp [g]
    rw [C.part_at,ite_eq_right (by have := C.rise g; omega),mul_zero]

omit [Fintype D] [IsDomain R] in
theorem pair (x z : Vec A) : C.diff x ⬝ᵥ z = x ⬝ᵥ C.down z := by
  change (C.M *ᵥ x) ⬝ᵥ z = x ⬝ᵥ C.M.transpose *ᵥ z
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,dotProduct_comm]

omit [Fintype D] [IsDomain R] in
theorem adjoint (p : A → Prop) (x z : Vec A) :
    cut p x ⬝ᵥ z = x ⬝ᵥ cut p z := by
  exact Finset.sum_congr rfl fun i _ => by by_cases e : p i <;> simp [cut,e]

def vertical (f : Faces T) := (C.above f).comp C.down

omit [Fintype D] in
theorem v_local (f : Faces T) (x : Vec A) :
    C.vertical f (C.above f x) = C.vertical f x := by
  funext i
  simp only [vertical,LinearMap.comp_apply,above_at,down_at]
  by_cases h : Under f (C.face i)
  · rw [ite_eq_left h,ite_eq_left h]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases e : C.M j i = 0
      · simp [e]
      rw [ite_eq_left (h.trans (C.incidence e))]
  rw [ite_eq_right h,ite_eq_right h]

omit [Fintype D] in
theorem vv (f : Faces T) (x : Vec A) : C.vertical f (C.vertical f x) = 0 := by
  change C.vertical f (C.above f (C.down x)) = 0
  rw [C.v_local,vertical,LinearMap.comp_apply,C.bb,map_zero]

omit [IsDomain R] [Fintype D] in
theorem dot_zero {x : Vec A} (h : ∀ y, x ⬝ᵥ y = 0) : x = 0 := by
  funext i
  simpa using h (Pi.single i 1)

variable [Fintype T.Group] [∀ i, Fintype (P.Letter i)]

/-- Derive the localized vertical lift by separating from the image
and applying primal exactness to the separating functional. -/
theorem vertical_exact {k : ℚ} (h : C.row.Local k)
    (f : Faces T) {t : ℕ} (ht : t < Fintype.card D) {x : Vec A}
    (grade : x ∈ C.grade t) (supp : C.above f x = x)
    (cycle : C.vertical f x = 0) : x ∈ LinearMap.range (C.vertical f) := by
  by_contra n
  obtain ⟨φ,e,le⟩ := Submodule.exists_le_ker_of_notMem n
  let z : Vec A := fun i => φ (Pi.single i 1)
  have a (y : Vec A) : z ⬝ᵥ y = φ y := Grid.duality φ y
  have b : C.diff (C.above f z) = 0 := by
    apply dot_zero
    intro y
    rw [C.pair,above,adjoint]
    exact (a _).trans (le (LinearMap.mem_range_self (C.vertical f) y))
  let v := C.part t (C.above f z)
  have g : C.diff v = 0 := by rw [show v = C.part t _ from rfl,C.part_move,b,map_zero]
  have vf : C.above f v = v := by
    funext i
    by_cases u : Under f (C.face i) <;> simp [v,C.above_at,C.part_at,u]
  have nz : v ⬝ᵥ x ≠ 0 := by
    have tx : C.part t x = x := by
      funext i
      by_cases u : C.shape i = t
      · exact ite_eq_left u
      rw [C.part_at,ite_eq_right u,grade _ u]
    unfold v part
    rw [adjoint,show cut (fun i => C.shape i = t) x = x from tx]
    unfold above
    rw [adjoint,show cut (fun i => Under f (C.face i)) x = x from supp,a]
    exact e
  have m : f.1.card ≤ t := by
    by_contra n
    have r : x = 0 := by
      funext i
      by_cases u : Under f (C.face i)
      · have r := Finset.card_le_card u.1
        exact grade i (by unfold shape; omega)
      exact (congrFun supp i).symm.trans (ite_eq_right u)
    exact nz (by rw [r,dotProduct_zero])
  obtain ⟨w,fw⟩ := at_address f
  have o : Over C.faceBlocks f.1 w v := C.over_iff.mpr (by rw [fw,vf])
  obtain ⟨u,_,o',r⟩ := h.exactBelow ht f.1 m w v (C.part_grade _ _) o g
  have su := (C.over_iff (I:=f.1) (z:=w)).mp o'
  rw [fw] at su
  change C.diff u = v at r
  apply nz
  rw [← r,C.pair,← su,above,adjoint]
  change u ⬝ᵥ C.vertical f x = 0
  rw [cycle,dotProduct_zero]


omit [Fintype A] [IsDomain R] [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem split_map (d : Vec A →ₗ[Bit] Vec A) :
    ∃ g : Vec A →ₗ[Bit] Vec A, ∀ x ∈ LinearMap.range d, d (g x) = x := by
  obtain ⟨P,hP⟩ := (LinearMap.range d).exists_isCompl
  obtain ⟨g,hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  refine ⟨g.comp ((LinearMap.range d).projectionOnto P hP),fun x hx => ?_⟩
  rw [LinearMap.comp_apply,Submodule.projectionOnto_apply_of_mem_left _ hx]
  exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨x,hx⟩)

def lift (f : Faces T) : Vec A →ₗ[Bit] Vec A :=
  let g := (split_map (C.vertical f)).choose
  (C.above f).comp
    ({
      toFun := fun x i => if C.shape i = 0 then 0 else g (C.part (C.shape i-1) x) i
      map_add' := by
        intro x y; funext i
        by_cases h : C.shape i = 0 <;> simp [h]
      map_smul' := by
        intro c x; funext i
        by_cases h : C.shape i = 0 <;> simp [h] } : Vec A →ₗ[Bit] Vec A)

theorem lifted {k : ℚ} (h : C.row.Local k)
    (f : Faces T) {t : ℕ} (ht : t < Fintype.card D) {x : Vec A}
    (grade : x ∈ C.grade t) (supp : C.above f x = x)
    (cycle : C.vertical f x = 0) :
    C.lift f x ∈ C.grade (t+1) ∧ C.above f (C.lift f x) = C.lift f x ∧
      C.vertical f (C.lift f x) = x := by
  let g := (split_map (C.vertical f)).choose
  have e := (split_map (C.vertical f)).choose_spec x
    (C.vertical_exact h f ht grade supp cycle)
  change C.vertical f (g x) = x at e
  have a : C.lift f x = C.above f (C.part (t+1) (g x)) := by
    unfold lift
    rw [LinearMap.comp_apply]
    congr 1
    funext i
    change (if C.shape i = 0 then 0 else g (C.part (C.shape i-1) x) i) = _
    rw [C.part_at (t+1)]
    by_cases r : C.shape i = t+1
    · have u : C.part t x = x := by
        funext j
        by_cases b : C.shape j = t
        · exact ite_eq_left b
        rw [C.part_at,ite_eq_right b,grade j b]
      simp [r,u]
    rw [ite_eq_right r]
    split
    · rfl
    rename_i m
    have zero : C.part (C.shape i-1) x = 0 := by
      funext j
      rw [C.part_at]
      split
      · exact grade j (by omega)
      exact rfl
    rw [zero,map_zero,Pi.zero_apply]
  rw [a]
  refine ⟨?_,?_,?_⟩
  · intro i n
    simp [above_at,part_at,n]
  · funext i
    by_cases u : Under f (C.face i) <;> simp [above_at,u]
  rw [C.v_local]
  funext i
  by_cases u : C.shape i = t
  · refine Eq.trans ?_ (congrFun e i)
    simp only [vertical,LinearMap.comp_apply,above_at,down_at]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      by_cases b : C.M j i = 0
      · simp [b]
      rw [C.part_at,ite_eq_left (by have := C.rise b; omega)]
  rw [grade i u]
  simp only [vertical,LinearMap.comp_apply,above_at,down_at]
  split
  · exact Finset.sum_eq_zero fun j _ => by
      by_cases b : C.M j i = 0
      · simp [b]
      rw [C.part_at,ite_eq_right (by have := C.rise b; omega),mul_zero]
  rfl


end System
end Shadow.Cube

namespace Shadow.Cube.System
open Transfer
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [Fintype A] (C : System T A)

def cell (r t : ℕ) : AddSubgroup (Lists T A) where
  carrier := {x | ∀ f, (f.1.card ≠ r → x f = 0) ∧ x f ∈ C.grade t ∧ C.above f (x f) = x f}
  zero_mem' := fun _ => ⟨fun _ => rfl,(C.grade t).zero_mem,map_zero _⟩
  add_mem' := fun h g f => ⟨fun n => by rw [Pi.add_apply,(h f).1 n,(g f).1 n,add_zero],
    (C.grade t).add_mem (h f).2.1 (g f).2.1,
    by rw [Pi.add_apply,map_add,(h f).2.2,(g f).2.2]⟩
  neg_mem' := fun h f => ⟨fun n => by rw [Pi.neg_apply,(h f).1 n,neg_zero],
    (C.grade t).neg_mem (h f).2.1,by rw [Pi.neg_apply,map_neg,(h f).2.2]⟩

def V : Lists T A →ₗ[Bit] Lists T A where
  toFun x f := C.vertical f (x f)
  map_add' x y := by funext; simp
  map_smul' a x := by funext; simp

def up : Lists T A →ₗ[Bit] Lists T A where
  toFun x f := C.lift f (x f)
  map_add' x y := by funext; simp
  map_smul' a x := by funext; simp

def column (x : Lists T A) (i : A) : Cochain T := fun f => x f i

def horiz (L : A → Cochain T →ₗ[Bit] Cochain T) : Lists T A →ₗ[Bit] Lists T A where
  toFun x f := C.above f (fun i => L i (column x i) f)
  map_add' x y := by
    funext f
    rw [Pi.add_apply,← map_add]
    congr 1; funext i
    rw [show column (x+y) i = column x i + column y i from rfl,map_add]
    rfl
  map_smul' c x := by
    funext f
    change C.above f _ = c • C.above f _
    rw [← map_smul]
    congr 1; funext i
    rw [show column (c • x) i = c • column x i from rfl,map_smul]
    rfl

def H := C.horiz (fun _ => δ)
def back := C.horiz (fun i => Cube.back (C.face i))

def copy : Vec A →ₗ[Bit] Lists T A where
  toFun x f := if f.1 = ∅ then C.above f x else 0
  map_add' x y := by funext f; by_cases a : f.1 = ∅ <;> simp [a]
  map_smul' c x := by funext f; by_cases a : f.1 = ∅ <;> simp [a]

def read : Lists T A →ₗ[Bit] Vec A where
  toFun x i := x (origin (C.face i)) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {x : Lists T A} {r t : ℕ} {f : Faces T} {i : A}

omit [Fintype D] in
theorem V_at (x : Lists T A) (f : Faces T) (i : A) :
    C.V x f i = if Under f (C.face i) then ∑ j, C.M j i * x f j else 0 :=
  C.above_at f (C.down (x f)) i

theorem H_at (x : Lists T A) (f : Faces T) (i : A) :
    C.H x f i = if Under f (C.face i) then δ (column x i) f else 0 :=
  rfl

omit [Fintype D] in
theorem B_at (x : Lists T A) (f : Faces T) (i : A) :
    C.back x f i = if Under f (C.face i) then Cube.back (C.face i) (column x i) f else 0 :=
  rfl

omit [Fintype D] in
theorem copy_at (x : Vec A) (f : Faces T) (i : A) :
    C.copy x f i = if f.1 = ∅ ∧ Under f (C.face i) then x i else 0 := by
  by_cases h : f.1 = ∅ <;> simp [copy,h,above_at]

omit [Fintype D] in
theorem outside (h : x ∈ C.cell r t) (n : ¬Under f (C.face i)) : x f i = 0 :=
  (congrFun (h f).2.2 i).symm.trans (ite_eq_right n)

omit [Fintype D] in
theorem cell_entry (h : x ∈ C.cell r t) (a : x f i ≠ 0) :
    f.1.card = r ∧ C.shape i = t ∧ Under f (C.face i) :=
  ⟨by by_contra e; exact a (congrFun ((h f).1 e) i),
    by by_contra e; exact a ((h f).2.1 i e),by by_contra e; exact a (C.outside h e)⟩

variable [IsDomain R]

theorem hh (x : Lists T A) : C.H (C.H x) = 0 := by
  funext f i
  rw [H_at]
  split
  · rename_i a
    refine (delta_congr (u:=δ (column x i)) f ?_).trans (congrFun (delta_delta _) f)
    intro j _ q
    rw [column,H_at,ite_eq_left ((side_le _ _ _).trans a)]
  exact rfl

theorem vh (x : Lists T A) : C.V (C.H x) = C.H (C.V x) := by
  funext f i
  rw [V_at,H_at]
  split
  · rename_i a
    let y := fun j => C.M j i • column x j
    have g : ∀ k, Under k f → column (C.V x) i k = (∑ j, y j) k := by
      intro k h
      rw [column,V_at,ite_eq_left (h.trans a),Finset.sum_apply]
      rfl
    rw [delta_congr (u:=∑ j, y j) f (fun _ _ _ => g _ (side_le _ _ _)),map_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [H_at]
    unfold y
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    by_cases e : C.M j i = 0
    · simp [e]
    rw [ite_eq_left (a.trans (C.incidence e))]
  rfl


omit [Fintype D] [IsDomain R] in
theorem cell_of (h : ∀ f i, x f i ≠ 0 →
    f.1.card = r ∧ C.shape i = t ∧ Under f (C.face i)) : x ∈ C.cell r t := by
  intro f
  refine ⟨fun n => ?_,?_,?_⟩
  · funext i
    by_contra e; exact n (h f i e).1
  · intro i n; by_contra e; exact n (h f i e).2.1
  funext i
  by_cases e : x f i = 0
  · simp [C.above_at,e]
  exact ite_eq_left (h f i e).2.2

omit [Fintype D] [IsDomain R] in
theorem include_chain {x : Vec A} (h : x ∈ C.grade t) : C.copy x ∈ C.cell 0 t := by
  apply C.cell_of
  intro f i a
  rw [copy_at] at a
  split at a
  · rename_i e
    exact ⟨by rw [e.1]; rfl,by by_contra n; exact a (h i n),e.2⟩
  contradiction

omit [Fintype D] [IsDomain R] in
theorem down_cell (h : x ∈ C.cell r (t+1)) : C.V x ∈ C.cell r t := by
  apply C.cell_of
  intro f i a
  rw [V_at] at a
  split at a
  · rename_i b
    obtain ⟨j,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero a
    obtain ⟨u,v⟩ := mul_ne_zero_iff.mp e
    obtain ⟨p,q,_⟩ := C.cell_entry h v
    have := C.rise u
    exact ⟨p,by omega,b⟩
  contradiction

omit [IsDomain R] in
theorem side_live (a : C.H x f i ≠ 0) :
    Under f (C.face i) ∧ ∃ j ∈ f.1, ∃ b, x (side f j b) i ≠ 0 := by
  rw [H_at] at a
  split at a
  · rename_i e
    refine ⟨e,?_⟩
    rw [delta_at] at a
    obtain ⟨j,hj,t⟩ := Finset.exists_ne_zero_of_sum_ne_zero a
    by_cases k : x (side f j false) i = 0
    · exact ⟨j,hj,true,fun u => t (by simp [column,k,u])⟩
    exact ⟨j,hj,false,k⟩
  contradiction

omit [IsDomain R] in
theorem right_cell (h : x ∈ C.cell r t) : C.H x ∈ C.cell (r+1) t := by
  apply C.cell_of
  intro f i a
  obtain ⟨u,j,b,q,e⟩ := C.side_live a
  obtain ⟨g,t,_⟩ := C.cell_entry h e
  rw [side_type,Finset.card_erase_of_mem b] at g
  have := Finset.card_pos.mpr (show f.1.Nonempty from ⟨j,b⟩)
  exact ⟨by omega,t,u⟩

omit [Fintype D] in
theorem back_cell (h : x ∈ C.cell (r+1) t) : C.back x ∈ C.cell r t := by
  apply C.cell_of
  intro f i a
  rw [B_at] at a
  split at a
  · rename_i u
    have b : ∃ g, Under g (C.face i) ∧ g.1.card = f.1.card+1 ∧ x g i ≠ 0 := by
      by_contra n
      exact a (back_vanish u (fun g e v => by by_contra ne; exact n ⟨g,e,v,ne⟩))
    obtain ⟨g,_,v,n⟩ := b
    obtain ⟨s,t,_⟩ := C.cell_entry h n
    exact ⟨by omega,t,u⟩
  contradiction

omit [IsDomain R] in
theorem closed (e : C.H x = 0) (i : A) : Closed (C.face i) (column x i) := by
  intro f a
  exact (ite_eq_left a).symm.trans (show C.H x f i = 0 from congrFun (congrFun e f) i)

theorem local_H (h : x ∈ C.cell (r+1) t) (e : C.H x = 0) :
    C.back x ∈ C.cell r t ∧ C.H (C.back x) = x := by
  refine ⟨C.back_cell h,?_⟩
  funext f i
  rw [H_at]
  split
  · rename_i a
    rw [delta_congr (u:=Cube.back (C.face i) (column x i)) f
      (fun j _ q => (C.B_at x _ i).trans (ite_eq_left ((side_le f j q).trans a))),
      identity (C.closed e i) a]
    have r : x (origin (C.face i)) i = 0 := by
      rw [(h _).1 (by simp [origin]),Pi.zero_apply]
    simp [column,r]
  rename_i n
  exact (C.outside h n).symm

omit [Fintype D] in
theorem retract (x : Vec A) : C.read (C.copy x) = x := by
  funext i
  exact (C.copy_at x (origin (C.face i)) i).trans (ite_eq_left ⟨rfl,origin_le _⟩)

theorem vertices (h : x ∈ C.cell 0 t) (e : C.H x = 0) :
    C.read x ∈ C.grade t ∧ C.copy (C.read x) = x := by
  refine ⟨fun i n => (h (origin (C.face i))).2.1 i n,?_⟩
  funext f i
  rw [copy_at]
  split
  · rename_i u
    exact ((C.closed e i).vertices u.2 u.1).symm
  rename_i n
  symm
  by_contra a
  have b := C.cell_entry h a
  exact n ⟨Finset.card_eq_zero.mp b.1,b.2.2⟩


omit [Fintype D] in
theorem vc (x : Vec A) : C.V (C.copy x) = C.copy (C.down x) := by
  funext f
  change C.vertical f (C.copy x f) = _
  by_cases e : f.1 = ∅
  · rw [show C.copy x f = C.above f x from ite_eq_left e,C.v_local]
    exact (show C.copy (C.down x) f = C.above f (C.down x) from ite_eq_left e).symm
  rw [show C.copy x f = 0 from ite_eq_right e,map_zero]
  exact (show C.copy (C.down x) f = 0 from ite_eq_right e).symm

theorem hc (x : Vec A) : C.H (C.copy x) = 0 := by
  funext f i
  rw [H_at]
  split
  · rename_i a
    rw [delta_at]
    apply Finset.sum_eq_zero
    intro j _
    simp only [column,copy_at,side_type,(side_le f j false).trans a,
      (side_le f j true).trans a,and_true,CharTwo.add_self_eq_zero]
  rfl

variable [Fintype T.Group] [∀ i, Fintype (P.Letter i)] {k : ℚ}

theorem lift_cell (s : C.row.Local k) (ht : t < Fintype.card D)
    (h : x ∈ C.cell r t) (e : C.V x = 0) :
    C.up x ∈ C.cell r (t+1) ∧ C.V (C.up x) = x := by
  have a (f) := C.lifted s f ht (h f).2.1 (h f).2.2 (congrFun e f)
  exact ⟨fun f => ⟨fun n => by
    change C.lift f (x f) = 0
    rw [(h f).1 n,map_zero],(a f).1,(a f).2.1⟩,
    funext fun f => (a f).2.2⟩

variable [Fintype (Faces T)]

/-- Use the full common coface neighborhood for all seven maps.
Its cardinal bound depends on the base only. -/
def stair (s : C.row.Local k) : Stair (Faces T) (Vec A) (Lists T A) where
  dim := Fintype.card D
  fan := Cube.fan P
  faces := C.faceBlocks
  lists := listBlocks T A
  chain := C.grade
  cell := C.cell
  boundary := C.down.toAddMonoidHom
  V := C.V.toAddMonoidHom
  H := C.H.toAddMonoidHom
  copy := C.copy.toAddMonoidHom
  read := C.read.toAddMonoidHom
  up := C.up.toAddMonoidHom
  back := C.back.toAddMonoidHom
  double x := funext fun _ => funext fun _ => CharTwo.add_self_eq_zero _
  vv x := funext fun f => C.vv f (x f)
  hh := C.hh
  vh := C.vh
  vc := C.vc
  hc := C.hc
  retract := C.retract
  include_chain := C.include_chain
  down := C.down_cell
  right := C.right_cell
  local_V := C.lift_cell s
  local_H := C.local_H
  vertices := C.vertices
  b_cost := by
    apply Blocks.local_map _ _ C.down near near_bound
    intro x f h i r
    rw [C.down_at]
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : C.M j i = 0
    · simp [e]
    have a := C.incidence e
    rw [r] at a
    rw [h _ (neighbor (Under.refl _) a) j rfl,mul_zero]
  c_cost := by
    apply Blocks.local_map _ _ C.copy near near_bound
    intro x f h
    change C.copy x f = 0
    funext i
    rw [C.copy_at]
    split
    · rename_i e
      exact h _ (neighbor (Under.refl _) e.2) i rfl
    rfl
  r_cost := by
    apply Blocks.local_map _ _ C.read near near_bound
    intro x f h i r
    subst f
    exact congrFun (show x (origin (C.face i)) = 0 from
      h _ (neighbor (origin_le _) (Under.refl _))) i
  v_cost := by
    apply Blocks.local_map _ _ C.V near near_bound
    intro x f h
    change C.vertical f (x f) = 0
    rw [show x f = 0 from h f (neighbor (Under.refl _) (Under.refl _)),map_zero]
  h_cost := by
    apply Blocks.local_map _ _ C.H near near_bound
    intro x f h
    change C.H x f = 0
    funext i
    by_contra n
    obtain ⟨_,j,_,b,a⟩ := C.side_live n
    exact a (congrFun (show x (side f j b) = 0 from
      h _ (neighbor (side_le _ _ _) (Under.refl _))) i)
  u_cost := by
    apply Blocks.local_map _ _ C.up near near_bound
    intro x f h
    change C.lift f (x f) = 0
    rw [show x f = 0 from h f (neighbor (Under.refl _) (Under.refl _)),map_zero]
  a_cost := by
    apply Blocks.local_map _ _ C.back near near_bound
    intro x f h
    change C.back x f = 0
    funext i
    rw [C.B_at]
    split
    · rename_i a
      exact back_vanish a fun g b _ => congrFun (show x g = 0 from h _ (neighbor b a)) i
    rfl


theorem charts (s : C.row.Local k) : Kernel.Charts (C.stair s) where
  dim := rfl
  pure := by
    intro j x h f a
    by_contra n
    exact a ((show x ∈ C.cell j (Fintype.card D) from h.1) f |>.1 n)
  incident := by
    intro x J z n
    change C.H x (addr J z) ≠ 0 at n
    obtain ⟨i,hi⟩ := Function.ne_iff.mp n
    obtain ⟨_,d,a,q,b⟩ := C.side_live hi
    change d ∈ J at a
    refine ⟨d,a,?_⟩
    rcases side_pair z a q with e|e
    · left
      rw [e] at b
      exact fun h => b (congrFun (show x (addr (J.erase d) z) = 0 from h) i)
    right
    rw [e] at b
    exact fun h => b (congrFun (show x (addr (J.erase d) (flip d z)) = 0 from h) i)
  restrict := by
    intro j x hx I z
    change x ∈ C.cell j (Fintype.card D) ∧ C.V x = 0 at hx
    let u (f) := if Star I z f then x f else 0
    have a : u ∈ C.cell j (Fintype.card D) := by
      apply C.cell_of
      intro f i h
      by_cases b : Star I z f
      · rw [show u f = x f from ite_eq_left b] at h
        exact C.cell_entry hx.1 h
      exact (h (by simp [u,b])).elim
    have b : C.V u = 0 := by
      funext f
      change C.vertical f (u f) = 0
      unfold u
      split
      · exact congrFun hx.2 f
      exact map_zero _
    refine ⟨u,⟨a,b⟩,x-u,⟨(C.cell _ _).sub_mem hx.1 a,?_⟩,?_,?_,by abel⟩
    · change C.V (x-u) = 0
      rw [map_sub,hx.2,b,sub_zero]
    · intro f h
      by_contra n
      exact h (show u f = 0 from ite_eq_right n)
    intro f h
    change (x-u) f = 0
    rw [Pi.sub_apply,show u f = x f from ite_eq_left h,sub_self]


end Shadow.Cube.System

namespace Shadow.Cube.System
open Transfer
open scoped Classical
variable [DecidableEq D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [Fintype A] (C : System T A)

abbrev Pos (t : ℕ) := {i : A // C.shape i = t}

def inject (t : ℕ) : Vec (C.Pos t) →ₗ[Bit] Vec A where
  toFun x i := if h : C.shape i = t then x ⟨i,h⟩ else 0
  map_add' x y := by funext i; by_cases a : C.shape i = t <;> simp [a]
  map_smul' c x := by funext i; by_cases a : C.shape i = t <;> simp [a]

def extract (t : ℕ) : Vec A →ₗ[Bit] Vec (C.Pos t) where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pure_inject (t : ℕ) (x : Vec (C.Pos t)) : C.inject t x ∈ C.grade t :=
  fun _ n => dite_eq_right n

theorem left (t : ℕ) (x : Vec (C.Pos t)) : C.extract t (C.inject t x) = x :=
  funext fun i => dite_eq_left i.property

theorem right {t : ℕ} {x : Vec A} (h : x ∈ C.grade t) :
    C.inject t (C.extract t x) = x := by
  funext i
  by_cases a : C.shape i = t
  · exact dite_eq_left a
  simp [inject,a,h i a]

theorem live_bits (t : ℕ) (x : Vec (C.Pos t)) (f : Faces T) :
    C.inject t x ∉ C.faceBlocks.off f ↔ ∃ i : C.Pos t, C.face i.val = f ∧ x i ≠ 0 := by
  rw [C.live]
  constructor
  · rintro ⟨i,e,u⟩
    by_cases a : C.shape i = t
    · exact ⟨⟨i,a⟩,e,by simpa [inject,a] using u⟩
    exact (u (dite_eq_right a)).elim
  rintro ⟨i,e,u⟩
  exact ⟨i.val,e,by simpa [inject,i.property] using u⟩

theorem pairing (t : ℕ) (x : Vec (C.Pos t)) (y : Vec A) :
    C.inject t x ⬝ᵥ y = x ⬝ᵥ C.extract t y := by
  unfold dotProduct
  rw [← Finset.sum_subset (s₁:=Finset.univ.filter (fun i => C.shape i = t))
    (Finset.filter_subset _ _)]
  · refine Finset.sum_bij (fun i hi => (⟨i,(Finset.mem_filter.mp hi).2⟩ : C.Pos t))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ e => congrArg Subtype.val e) ?_ ?_
    · exact fun i _ => ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩,rfl⟩
    intro i hi
    simp [inject,extract,(Finset.mem_filter.mp hi).2]
  intro i h n
  rw [C.pure_inject _ _ i (fun e => n (Finset.mem_filter.mpr ⟨h,e⟩)),zero_mul]

def arrow (t : ℕ) : Vec (C.Pos t) →ₗ[Bit] Vec (C.Pos (t+1)) :=
  (C.extract (t+1)).comp (C.diff.comp (C.inject t))

theorem action (t : ℕ) (x : Vec (C.Pos t)) : C.inject (t+1) (C.arrow t x) = C.diff (C.inject t x) :=
  C.right (C.moves (C.pure_inject _ _))

theorem complex (t : ℕ) (x : Vec (C.Pos t)) : C.arrow (t+1) (C.arrow t x) = 0 := by
  change C.extract (t+1+1) (C.diff (C.inject (t+1) (C.arrow t x))) = _
  rw [C.action,C.dd,map_zero]

variable [DecidableEq (Faces T)] [Fintype (Faces T)]

def width (t : ℕ) :=
  Finset.univ.sup fun f : Faces T => (Finset.univ.filter fun i : C.Pos t => C.face i.val = f).card

variable [Fintype D] [IsDomain R] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] {k : ℚ}
    (s : C.row.Local k)

def coordinates (s : C.row.Local k) (t : ℕ) : Transfer.Coordinates (C.stair s) t (C.Pos t) where
  put := (C.inject t).toAddMonoidHom
  get := (C.extract t).toAddMonoidHom
  grade := C.pure_inject t
  left := C.left _
  right := C.right
  atFace i := C.face i.val
  width := C.width t
  length f := Finset.le_sup (f:=fun f : Faces T =>
    (Finset.univ.filter fun i : C.Pos t => C.face i.val = f).card) (Finset.mem_univ f)
  live := C.live_bits t

def dual (s : C.row.Local k) (t : ℕ) : Binary.Dual C.row (C.coordinates s t) where
  put := (C.inject t).toAddMonoidHom
  grade := C.pure_inject t
  onto y h := ⟨C.extract t y,C.right h⟩
  live := C.live_bits t

theorem link (s : C.row.Local k) (t : ℕ) :
    (C.dual s t).Link (C.dual s (t+1)) (C.arrow t) := C.action t

theorem transpose (s : C.row.Local k) (t : ℕ) (x : Vec (C.Pos t)) (y : Vec (C.Pos (t+1))) :
    C.arrow t x ⬝ᵥ y = x ⬝ᵥ (C.coordinates s (t+1)).arrow (C.coordinates s t) y := by
  change C.arrow t x ⬝ᵥ y = x ⬝ᵥ C.extract t (C.down (C.inject (t+1) y))
  rw [← C.pairing,← C.pair,← C.action,C.pairing,C.left]

end Shadow.Cube.System

namespace Shadow.Cube.System
open Transfer Grid
open scoped Classical
variable [DecidableEq D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [Fintype A] (C : System T A) [Fintype D] [IsDomain R]
    [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [Fintype (Faces T)]

/-- The second differential operates on the top entries of the same
binary matrix, retaining only the containing faces. -/
theorem top_iff {k : ℚ} (s : C.row.Local k) (j : ℕ) (x : Lists T A) :
    x ∈ (Kernel.row (C.stair s) (C.charts s)).grade j ↔
      (∀ f i, x f i ≠ 0 → f.1.card = j ∧ C.shape i = Fintype.card D ∧ Under f (C.face i)) ∧
        (∀ f i, Under f (C.face i) → ∑ u, C.M u i * x f u = 0) := by
  change (x ∈ C.cell j (Fintype.card D) ∧ C.V x = 0) ↔ _
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun _ _ => C.cell_entry a,fun f i g => by
      have v := congrFun (congrFun b f) i
      rwa [C.V_at,ite_eq_left g] at v⟩
  rintro ⟨a,b⟩
  refine ⟨C.cell_of a,?_⟩
  funext f i
  rw [C.V_at]
  split
  · exact b _ _ ‹_›
  rfl

end Shadow.Cube.System

namespace Grid.Jets
open Walk Shadow Shadow.Cube
variable {n m M ν : ℕ} {B : Base n m M ν} {c : B.Cover}
    [Fintype c.labels.Group] [∀ i, Fintype (B.model.Letter i)]
    [Fintype (Faces c.labels)]
    {K L U U' A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [Fintype L]
    [Fintype U] [Fintype U'] [Fintype A] (C : Shadow.Cube.System c.labels A)

/-- The forward charts induce the stair before the second chart is
read. The sole horizontal/vertical input is now the binary incidence
matrix itself and its two local coordinate identifications. -/
theorem recovery (odd : Odd M) (g : 8*Scale.mixing n ≤ M)
    {w p e h : ℕ} (grade : 0 < w ∧ w ≤ 2) (prof : 2^e ≤ p ∧ 4*p ≤ 2^ν)
    (hh : h ≤ 2^e)
    (a : Aligned (first B K L w p (2^e) h) (c:=c) C.row U)
    (b : ∀ s : C.row.Local (Scale.loss n ν),
      Aligned (last B K L w p e h) (c:=c) (Kernel.row (C.stair s) (C.charts s)) U') :
    ∃ s : C.row.Local (Scale.loss n ν),
      C.row.Valid (Scale.loss n ν) ∧
      (Kernel.row (C.stair s) (C.charts s)).Valid (Scale.loss n ν) := by
  have f := (entries B K L odd g grade prof hh).1
  have v := Scale.valid (U:=U) c odd g (Sphere.length B K) (Sphere.unity B K) C.row
    (fun I t => ⟨_,f,a I t⟩)
  exact ⟨v.localData,both odd g grade prof hh a (b v.localData)⟩

end Grid.Jets

namespace Shadow.Cube
open Transfer
open scoped Classical

/-- Compute the transfer constants from the base, without choices
depending on the size of the cover. -/
def upPrice (m : ℕ) : ℕ → ℕ
  | 0 => m*m
  | d+1 => m*(m*upPrice m d)

def downPrice (m : ℕ) : ℕ → ℕ
  | 0 => m*(upPrice m 0+1)
  | d+1 => downPrice m d * (1+m*(m*(upPrice m (d+1)+1)))

def price (m d b : ℕ) := downPrice m d * (1 + b * (m * upPrice m d))

section
variable {F X Y : Type} [Fintype F] [AddCommGroup X] [AddCommGroup Y] (s : Stair F X Y)

theorem cost_up (d : ℕ) : s.climbCost d = upPrice s.fan d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Stair.climbCost,upPrice,ih]

theorem cost_down (d : ℕ) : s.returnCost d = downPrice s.fan d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Stair.returnCost,downPrice,ih,cost_up]

theorem cost_decode (d b : ℕ) : s.decodeCost d b = price s.fan d b := by
  rw [Stair.decodeCost,price,cost_down,cost_up]
end

variable [Fintype D] [DecidableEq D] (P : Alphabet D R) [∀ i, Fintype (P.Letter i)]

def spread (w : ℕ) := w * (2*Fintype.card D*copies P + fan P)
def repair (k d w : ℕ) := w * (Row.bound P k + price (fan P) (d+1) (Row.bound P k))
def radiusScale (k d : ℕ) := 2 * Row.scale P k * (1 + fan P * upPrice (fan P) d)

theorem margins {k d r N : ℕ} (h : radiusScale P k d * r ≤ N) :
    Row.scale P k * (2*r) ≤ N ∧
    Row.scale P k * (fan P * upPrice (fan P) d * (2*r)) ≤ N := by
  unfold radiusScale at h
  rw [show 2 * Row.scale P k * (1 + fan P * upPrice (fan P) d) * r =
    Row.scale P k * (2*r) + Row.scale P k * (fan P * upPrice (fan P) d * (2*r)) by ring] at h
  exact ⟨(Nat.le_add_right ..).trans h,(Nat.le_add_left ..).trans h⟩

namespace System
variable {S : Type} {P} {T : Levels P S}
    {A : Type} [Fintype A] (C : System T A) [Fintype (Faces T)] [DecidableEq (Faces T)]

def Bounded (w : ℕ) := ∀ f : Faces T, (Finset.univ.filter fun i => C.face i = f).card ≤ w

omit [Fintype D] [∀ i, Fintype (P.Letter i)] in
theorem width_le {w : ℕ} (h : C.Bounded w) (t : ℕ) : C.width t ≤ w := by
  refine Finset.sup_le fun f _ => le_trans ?_ (h f)
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  exact Subtype.val_injective.injOn

variable [Fintype T.Group]

theorem total {w : ℕ} (h : C.Bounded w) :
    Fintype.card A ≤ w * cap P * Fintype.card T.Group := by
  have p : Fintype.card (Faces T) ≤ cap P * Fintype.card T.Group := by
    apply (Fintype.card_le_of_surjective _ (onto (T:=T))).trans
    simp only [Fintype.card_prod,Flag,cap,copies]
    exact le_of_eq (by ring)
  have g := Finset.sum_fiberwise Finset.univ C.face (fun _ => (1:ℕ))
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ] at g
  have u := (Finset.sum_le_sum (s:=Finset.univ) fun f _ => h f)
  rw [g,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm] at u
  rw [mul_assoc]
  exact u.trans (Nat.mul_le_mul_left _ p)
end System
end Shadow.Cube

/-! ## Local tables on an upper star

The same directions are used for every inactive subset. A change
within a symbol over the given letter is allowed. Cutting to the
fixed slice commutes with all line constraints on the other axes. -/
namespace Shadow.Coordinates
open Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
  {I J : Finset D} {z : Flag T} {K U : Type} {E : D → Finset K}

def slice (c : Coordinates E I z) := {w | key I (c.atGrid w) = key I z}

def label (c : Coordinates E I z) (J : Finset D) (w : D → K) :=
  addr Jᶜ (c.atGrid w)

def FlatLabels (c : Coordinates E I z) : Prop :=
  ∀ J ⊆ Iᶜ, ∀ v ∈ space E, ∀ w ∈ space E, (∀ i ∉ J, v i = w i) →
    key Jᶜ (c.atGrid v) = key Jᶜ (c.atGrid w)

theorem flat_ofLetters (a : ∀ i, P.Letter i ≃ ↥(E i)) (I : Finset D) (z : Flag T) :
    (ofLetters I z a).FlatLabels := by
  intro J _ v hv w hw e
  apply agree.mpr
  simp only [ofLetters,dite_eq_left hv,dite_eq_left hw,true_and]
  intro i hi
  exact congrArg (a i).symm (Subtype.ext (e i (Finset.mem_compl.mp hi)))

variable {c : Coordinates E I z}

theorem fixed (h : J ⊆ Iᶜ) : I ⊆ Jᶜ := by
  have a := Finset.compl_subset_compl.mpr h
  rwa [compl_compl] at a

theorem live (h : J ⊆ Iᶜ) (v : D → K) (hv : v ∈ c.slice) :
    Star I z (c.label J v) := ⟨fixed h,c.atGrid v,hv,rfl⟩

theorem same (a : c.FlatLabels) (h : J ⊆ Iᶜ)
    {v w : D → K} (hv : v ∈ space E) (hw : w ∈ space E) (e : ∀ i ∉ J, v i = w i) :
    c.label J v = c.label J w ∧ (v ∈ c.slice ↔ w ∈ c.slice) := by
  have q := a J h _ hv _ hw e
  obtain ⟨b,d,t⟩ := agree.mp q
  have r : key I (c.atGrid v) = key I (c.atGrid w) :=
    agree.mpr ⟨b,d,fun _ hi => t _ (fixed h hi)⟩
  exact ⟨addr_eq q,by simp [slice,r]⟩

variable [Field K]

def keep (c : Coordinates E I z) (U : Type) : Stack E U →ₗ[K] Stack E U where
  toFun x t := if t.1.val ∈ c.slice then x t else 0
  map_add' x y := by funext t; by_cases a : t.1.val ∈ c.slice <;> simp [a]
  map_smul' d x := by funext t; by_cases a : t.1.val ∈ c.slice <;> simp [a]

theorem keep_on (c : Coordinates E I z) (x : Stack E U) : c.keep U x ∈ On E U c.slice :=
  fun _ h _ => ite_eq_right h

theorem keep_fix (c : Coordinates E I z) {x : Stack E U} (h : x ∈ On E U c.slice) :
    c.keep U x = x := by
  funext ⟨w,u⟩
  by_cases a : w.val ∈ c.slice
  · exact ite_eq_left a
  simp [keep,a,h w a u]

theorem keep_rows {V : D → Type} {R₀ : Tensor.Codes E V} (a : c.FlatLabels)
    {i : D} (hi : i ∈ Iᶜ) {x : Stack E (Tensor.Labels V U)}
    (h : x ∈ Tensor.rows R₀ U i) : c.keep _ x ∈ Tensor.rows R₀ U i := by
  intro t
  have e : Tensor.line t i (c.keep _ x) =
      if t.1.val ∈ c.slice then Tensor.line t i x else 0 := by
    funext b
    have g := (same a (Finset.singleton_subset_iff.mpr hi) (site_in (put t.1 i b.1))
      (site_in t.1) (fun j n => Function.update_of_ne (by simpa using n) _ _)).2
    by_cases z : t.1.val ∈ c.slice
    · rw [ite_eq_left z]
      exact ite_eq_left (g.mpr z)
    rw [ite_eq_right z]
    exact ite_eq_right (mt g.mp z)
  rw [e]
  split
  · exact h _
  exact (R₀ i).zero_mem

end Shadow.Coordinates

namespace Shadow.Cube.System
open Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [Fintype A] (C : System T A) {I J : Finset D} {z : Flag T}

def slot (I : Finset D) (z : Flag T) (J : Finset D) (i : A) :=
  Star I z (C.face i) ∧ (C.face i).1ᶜ = J

theorem slot_type {i : A} (h : C.slot I z J i) :
    J ⊆ Iᶜ ∧ C.shape i + J.card = Fintype.card D := by
  rw [← h.2]
  exact ⟨Finset.compl_subset_compl.mpr h.1.1,Finset.card_add_card_compl _⟩

variable [IsDomain R]

omit [Fintype D] in
theorem propagates {a b : A} (h : Star I z (C.face a)) (e : C.M b a ≠ 0) :
    Star I z (C.face b) := star.mpr ((star.mp h).trans (C.incidence e))

omit [IsDomain R] in
theorem slot_step {a b : A} (h : Star I z (C.face a)) (e : C.M b a ≠ 0) :
    ∃ i ∈ Iᶜ \ (C.face b).1ᶜ, (C.face a).1ᶜ = insert i (C.face b).1ᶜ := by
  obtain ⟨i,hi,q,t⟩ := C.entry _ _ e
  have g := h.1
  rw [t,side_type] at g
  refine ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr ?_,by simpa using hi⟩,?_⟩
  · exact fun v => Finset.notMem_erase _ _ (g v)
  rw [t,side_type]
  ext j
  by_cases r : j = i <;> simp [r]

end Shadow.Cube.System

namespace Shadow.Cube.System
open Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [Fintype A] {C : System T A} {I J : Finset D} {z : Flag T}
    {K U : Type} [Field K] {E : D → Finset K} {V : D → Type}

def colSum (G : A → Stack E U) : (A → K) →ₗ[K] Stack E U where
  toFun x := ∑ i, x i • G i
  map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [Finset.smul_sum,mul_smul]

def supported (C : System T A) (I : Finset D) (z : Flag T) (J : Finset D)
    (x : A → K) := ∀ i, ¬C.slot I z J i → x i = 0

def agrees (c : Coordinates E I z) (R₀ : D → Submodule K (Stack E U))
    (J : Finset D) (y : Stack E U) := y ∈ On E U c.slice ∧ ∀ i ∈ J, y ∈ R₀ i

def select (C : System T A) (I : Finset D) (z : Flag T) (J : Finset D) (K : Type) [Field K] :
    (A → K) →ₗ[K] (A → K) where
  toFun x a := if C.slot I z J a then x a else 0
  map_add' x y := by funext a; by_cases h : C.slot I z J a <;> simp [h]
  map_smul' c x := by funext a; by_cases h : C.slot I z J a <;> simp [h]


def render (C : System T A) (I : Finset D) (z : Flag T)
    (G : A → Stack E U) (x : A → K) : Sheets E U :=
  fun J => colSum G (C.select I z J K x)

def Pure (C : System T A) (I : Finset D) (z : Flag T)
    (r : ℕ) (x : A → K) :=
  ∀ a, x a ≠ 0 → Star I z (C.face a) ∧ ((C.face a).1ᶜ).card = r

variable [CharP K 2]

def bit : Bit →+* K := ZMod.castHom (by exact dvd_refl 2) K

def arrowK (C : System T A) (x : A → K) (b : A) : K :=
  ∑ a, bit (C.M b a) * x a

/-- Single-bit tables over a specified corner. Each bit expands
only into its complementary flat. For each type the columns give
a basis of the local tensor product on the corner slice. Only the
single-column incidence rule is needed to intertwine all arrows. -/
structure Table (C : System T A) (c : Coordinates E I z)
    (R₀ : D → Submodule K (Stack E U)) where
  G : A → Stack E U
  localize : ∀ a, Star I z (C.face a) → ∀ w u, G a (w,u) ≠ 0 →
    w.val ∈ c.slice ∧ c.label (C.face a).1ᶜ w.val = C.face a
  rows : ∀ a, Star I z (C.face a) → ∀ i ∈ (C.face a).1ᶜ, G a ∈ R₀ i
  independent : ∀ J ⊆ Iᶜ, ∀ x y, C.supported I z J x → C.supported I z J y →
    colSum G x = colSum G y → x = y
  span : ∀ J ⊆ Iᶜ, ∀ w, agrees c R₀ J w → ∃ x, C.supported I z J x ∧ colSum G x = w
  restrict : ∀ a, Star I z (C.face a) → ∀ i ∈ (C.face a).1ᶜ,
    colSum G (C.select I z (((C.face a).1ᶜ).erase i) K (fun b => bit (C.M b a))) = G a

variable {c : Coordinates E I z} {R₀ : D → Submodule K (Stack E U)}

namespace Table
variable (p : Table C c R₀) {r : ℕ} {x y : A → K}

omit [CharP K 2] in
theorem selected (C : System T A) (I : Finset D) (z : Flag T) (J : Finset D) (x : A → K) :
    C.supported I z J (C.select I z J K x) := fun _ n => ite_eq_right n

theorem image (p : Table C c R₀) (x : A → K) (J : Finset D) :
    agrees c R₀ J (C.render I z p.G x J) := by
  have a (b : A) (e : C.slot I z J b) : p.G b ∈ On E U c.slice := by
    intro w n u
    by_contra t
    exact n (p.localize b e.1 w u t).1
  have h (L : Submodule K (Stack E U)) (g : ∀ b, C.slot I z J b → p.G b ∈ L) :
      C.render I z p.G x J ∈ L := by
    apply Submodule.sum_mem
    intro b _
    by_cases t : C.slot I z J b
    · exact L.smul_mem _ (g b t)
    rw [selected _ _ _ _ _ b t,zero_smul]; exact L.zero_mem
  exact ⟨h _ a,fun i hi => h _ (fun b hb => p.rows b hb.1 i (hb.2.symm ▸ hi))⟩

theorem unique (a : C.Pure I z r x) (b : C.Pure I z r y)
    (e : Rel Iᶜ r (C.render I z p.G x) (C.render I z p.G y)) : x = y := by
  funext i
  have h (g : Star I z (C.face i)) (l : ((C.face i).1ᶜ).card = r) : x i = y i := by
    have u := Finset.compl_subset_compl.mpr g.1
    have v := p.independent _ u _ _ (selected C I z _ x) (selected C I z _ y) (e _ u l)
    have w : C.slot I z (C.face i).1ᶜ i := ⟨g,rfl⟩
    simpa [select,w] using congrFun v i
  by_cases f : x i = 0
  · by_cases g : y i = 0
    · exact f.trans g.symm
    exact h (b i g).1 (b i g).2
  exact h (a i f).1 (a i f).2

/-- Decode each complementary type separately. Coordinates outside the
fixed slice are discarded at every grade. -/
def unpack (r : ℕ) (y : Sheets E U) (a : A) : K :=
  let J := (C.face a).1ᶜ
  if _ : J.card = r then
    if h : ∃ x, C.supported I z J x ∧ colSum p.G x = c.keep U (y J) then h.choose a else 0
  else 0

theorem unpack_pure (r : ℕ) (y : Sheets E U) : C.Pure I z r (p.unpack r y) := by
  intro a n
  unfold unpack at n
  dsimp only at n
  split at n
  · rename_i t
    split at n
    · rename_i h
      exact ⟨by by_contra e; exact n (h.choose_spec.1 a (fun u => e u.1)),t⟩
    contradiction
  contradiction

theorem unpack_congr {u v : Sheets E U} (e : Rel Iᶜ r u v) :
    p.unpack r u = p.unpack r v := by
  funext a
  by_cases h : Star I z (C.face a) ∧ ((C.face a).1ᶜ).card = r
  · unfold unpack
    dsimp only
    rw [e _ (Finset.compl_subset_compl.mpr h.1.1) h.2]
  have zero (x) : p.unpack r x a = 0 := by
    by_contra n
    exact h (p.unpack_pure r x a n)
  rw [zero,zero]

theorem unpack_image (y : Sheets E U) (j : J ⊆ Iᶜ) (a : J.card = r)
    (f : agrees c R₀ J (c.keep U (y J))) :
    C.render I z p.G (p.unpack r y) J = c.keep U (y J) := by
  have h := p.span _ j _ f
  have u : C.select I z J K (p.unpack r y) = h.choose := by
    funext b
    by_cases w : C.slot I z J b
    · rw [show C.select I z J K (p.unpack r y) b = p.unpack r y b from ite_eq_left w]
      obtain ⟨_,rfl⟩ := w
      unfold unpack
      dsimp only
      rw [dite_eq_left a,dite_eq_left h]
    rw [selected _ _ _ _ _ _ w,h.choose_spec.1 _ w]
  exact (congrArg (colSum p.G) u).trans h.choose_spec.2

theorem decode_render (e : C.Pure I z r x) :
    p.unpack r (C.render I z p.G x) = x := by
  refine p.unique (p.unpack_pure _ _) e ?_
  intro J j a
  have h := p.image x J
  have g := c.keep_fix h.1
  rw [p.unpack_image _ j a (by rw [g]; exact h),g]

theorem unpack_zero (r) : p.unpack r 0 = 0 := by
  have e : C.render I z p.G 0 = 0 := by funext; simp [render]
  exact e ▸ p.decode_render (r:=r) (x:=0) (fun i n => (n rfl).elim)


theorem step (p : Table C c R₀) {a : A} (u : Star I z (C.face a)) (J : Finset D) :
    C.render I z p.G (fun b => bit (C.M b a)) J =
      ∑ i ∈ Iᶜ \ J, if (C.face a).1ᶜ = insert i J then p.G a else 0 := by
  by_cases h : ∃ i ∈ Iᶜ \ J, (C.face a).1ᶜ = insert i J
  · obtain ⟨i,hi,e⟩ := h
    have n := (Finset.mem_sdiff.mp hi).2
    have t : i ∈ (C.face a).1ᶜ := e.symm ▸ Finset.mem_insert_self i J
    have v := p.restrict a u i t
    rw [e,Finset.erase_insert n] at v
    rw [render,v,Finset.sum_eq_single_of_mem i hi,ite_eq_left e]
    intro j hj g
    apply ite_eq_right
    intro q
    exact g ((Finset.mem_insert.mp
      (show j ∈ insert i J from (q.symm.trans e) ▸ Finset.mem_insert_self j J)).resolve_right
        ((Finset.mem_sdiff.mp hj).2))
  have r : C.select I z J K (fun b => bit (C.M b a)) = 0 := by
    funext b
    by_cases e : C.slot I z J b
    · rw [show C.select I z J K (fun b => bit (C.M b a)) b = bit (C.M b a) from ite_eq_left e]
      have v : C.M b a = 0 := by
        by_contra n
        obtain ⟨i,g,w⟩ := C.slot_step u n
        rw [e.2] at g w
        exact h ⟨i,g,w⟩
      rw [v,map_zero,Pi.zero_apply]
    exact selected _ _ _ _ _ _ e
  rw [render,r,map_zero,Finset.sum_eq_zero (fun i hi => ite_eq_right (fun e => h ⟨i,hi,e⟩))]

theorem transition (a : C.Pure I z r x) :
    C.render I z p.G (C.arrowK x) = bd Iᶜ (C.render I z p.G x) := by
  funext J
  have e : C.arrowK x = ∑ i : A, x i • (fun b => (bit (C.M b i) : K)) := by
    funext b
    simp [arrowK,Finset.sum_apply,mul_comm]
  rw [render,e,map_sum,map_sum,bd]
  simp only [map_smul]
  have g (L : Finset D) : C.render I z p.G x L =
      ∑ i, x i • (if (C.face i).1ᶜ = L then p.G i else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases n : x i = 0
    · simp [select,n]
    simp [select,slot,(a _ n).1,ite_smul,smul_ite]
  simp_rw [g]
  rw [Finset.sum_comm (s:=Iᶜ \ J)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases n : x i = 0
  · simp [n]
  rw [← Finset.smul_sum]
  exact congrArg (x i • ·) (p.step (a i n).1 J)

variable [IsDomain R]

theorem derivative {r : ℕ} (h : C.Pure I z (r+1) x) :
    C.Pure I z r (C.arrowK x) := by
  intro b n
  obtain ⟨a,_,v⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  obtain ⟨u,w⟩ := mul_ne_zero_iff.mp v
  have e : C.M b a ≠ 0 := fun e => u (by rw [e,map_zero])
  have y := C.rise e
  have t := (h a w).2
  rw [Finset.card_compl] at t
  refine ⟨C.propagates (h a w).1 e,?_⟩
  rw [Finset.card_compl]
  unfold shape at y
  omega

def Stable (c : Coordinates E I z) (L : D → Submodule K (Stack E U)) : Prop :=
  ∀ {i}, i ∈ Iᶜ → ∀ {x}, x ∈ L i → c.keep U x ∈ L i

omit [IsDomain R] in
theorem read (p' : Table C c R₀) (a : Stable c R₀)
    {y : Sheets E U} (g : Family R₀ Iᶜ (space E) r y)
    (j : J ⊆ Iᶜ) (h : J.card = r) :
    C.render I z p'.G (p'.unpack r y) J = c.keep _ (y J) :=
  p'.unpack_image _ j h ⟨c.keep_on _,fun i hi => a (j hi)
    ((g J j h).2 i hi)⟩

theorem commute (p' : Table C c R₀) (a : Stable c R₀)
    {y : Sheets E U} (g : Family R₀ Iᶜ (space E) (r+1) y) :
    C.arrowK (p'.unpack (r+1) y) = p'.unpack r (bd Iᶜ y) := by
  refine p'.unique (derivative (p'.unpack_pure _ _)) (p'.unpack_pure _ _) ?_
  rw [p'.transition (p'.unpack_pure _ _)]
  intro J j h
  rw [p'.read a g.bd j h,bd,bd,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨b,d⟩ := Finset.mem_sdiff.mp hi
  exact p'.read a g (Finset.insert_subset b j) (by rw [Finset.card_insert_of_notMem d,h])

omit [IsDomain R] in
theorem witness {w : Site E} {u : U} (n : C.render I z p.G x J (w,u) ≠ 0) :
    ∃ i, C.slot I z J i ∧ x i ≠ 0 ∧ w.val ∈ c.slice ∧ c.label J w.val = C.face i := by
  change (∑ i, C.select I z J K x i • p.G i) (w,u) ≠ 0 at n
  rw [Finset.sum_apply] at n
  obtain ⟨i,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  have m : C.slot I z J i := by
    by_contra a
    exact h (by rw [selected _ _ _ _ _ _ a,zero_smul]; rfl)
  change C.select I z J K x i * p.G i (w,u) ≠ 0 at h
  rw [show C.select I z J K x i = x i from ite_eq_left m] at h
  have r := p.localize i m.1 w u (mul_ne_zero_iff.mp h).2
  rw [m.2] at r
  exact ⟨i,m,(mul_ne_zero_iff.mp h).1,r⟩

omit [IsDomain R] in
theorem present {a : A} (h : C.slot I z J a) (n : x a ≠ 0) :
    ∃ w : Site E, w.val ∈ c.slice ∧ c.label J w.val = C.face a ∧
      ∃ u, C.render I z p.G x J (w,u) ≠ 0 := by
  by_contra g
  let y := fun b => if C.face b = C.face a then C.select I z J K x b else 0
  have hy : C.supported I z J y := by
    intro b e
    simp [y,selected _ _ _ _ _ b e]
  have e : colSum p.G y = colSum p.G 0 := by
    rw [map_zero]
    funext ⟨w,u⟩
    have l : colSum p.G y (w,u) =
        if w.val ∈ c.slice ∧ c.label J w.val = C.face a then
          C.render I z p.G x J (w,u) else 0 := by
      change (∑ i, y i • p.G i) (w,u) = if _ then (∑ i, C.select I z J K x i • p.G i) (w,u) else 0
      rw [Finset.sum_apply,Finset.sum_apply]
      trans ∑ i : A, if w.val ∈ c.slice ∧ c.label J w.val = C.face a then
        (C.select I z J K x i • p.G i) (w,u) else 0
      swap
      · rw [Finset.sum_ite_irrel]; simp
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases t : C.slot I z J i
      · by_cases b : p.G i (w,u) = 0
        · simp [b]
        have v := p.localize i t.1 w u b
        rw [t.2] at v
        by_cases d : C.face i = C.face a <;> simp [y,v.1,v.2,d]
      simp [y,selected _ _ _ _ _ i t]
    rw [l]
    split
    · rename_i b
      by_contra m
      exact g ⟨w,b.1,b.2,u,m⟩
    rfl
  have q := p.independent J (C.slot_type h).1 y 0 hy (fun _ _ => rfl) e
  exact n (by simpa [y,select,h] using congrFun q a)

end Table
end Shadow.Cube.System

namespace Shadow.Coordinates
open Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
  {I J : Finset D} {z : Flag T} {K : Type} {E : D → Finset K}

def Resolves (c : Coordinates E I z) : Prop :=
  ∀ J, ∀ v ∈ space E, ∀ w ∈ space E, v ∈ c.slice → w ∈ c.slice →
    c.label J v = c.label J w → ∀ i ∉ J, v i = w i

theorem resolves [IsDomain R] {c : Coordinates E I z} (a : ∀ i, P.Letter i ≃ ↥(E i))
    (e : c = ofLetters I z a) : c.Resolves := by
  subst c
  intro J v hv w hw _ _ r i hi
  unfold label at r
  have g := (agree.mp (specified r (by
    simp [ofLetters,hv,hw]))).2.2 i (Finset.mem_compl.mpr hi)
  simp only [ofLetters,dite_eq_left hv,dite_eq_left hw] at g
  exact congrArg Subtype.val ((a i).symm.injective g)

end Shadow.Coordinates

namespace Shadow.Cube.System
open Grid
open scoped Classical
variable {K : Type} [Field K] [CharP K 2]

theorem binary (x : Bit) : x = 0 ∨ x = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x

theorem descent (K : Type) [Field K] [CharP K 2] :
    ∃ q : K →+ Bit, ∀ a, q (bit a) = a := by
  let : Algebra (ZMod 2) K := ZMod.algebra _ _
  obtain ⟨φ,h,_⟩ := Submodule.exists_le_ker_of_notMem
    (show (1 : K) ∉ (⊥ : Submodule (ZMod 2) K) by simp)
  refine ⟨φ.toAddMonoidHom,fun a => ?_⟩
  rcases binary a with rfl|rfl
  · rw [map_zero,map_zero]
  rw [map_one]
  exact (binary (φ 1)).resolve_left h

variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [Fintype A] {C : System T A} {I J : Finset D} {z : Flag T}
    {U : Type} {E : D → Finset K} {V : D → Type}
    {j r : ℕ} {x : Vec A} {y : A → K}

omit [Fintype D] in
theorem ascend (C : System T A) (x : Vec A) :
    C.arrowK (bit ∘ x) = (bit : Bit →+* K) ∘ C.diff x := by
  funext b
  change (∑ a, bit (C.M b a) * bit (x a)) = bit (∑ a, C.M b a * x a)
  rw [map_sum]
  simp only [map_mul]

omit [Fintype D] in
theorem descend (C : System T A) (q : K →+ Bit) (y : A → K) :
    C.diff (q ∘ y) = q ∘ C.arrowK y := by
  funext b
  change (∑ a, C.M b a * q (y a)) = q (∑ a, bit (C.M b a) * y a)
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases binary (C.M b a) with h|h <;> simp [h]

theorem embed (e : j + r = Fintype.card D) (v : x ∈ C.grade j)
    (w : Over C.faceBlocks I z x) : C.Pure I z r ((bit : Bit →+* K) ∘ x) := by
  intro a h
  have n : x a ≠ 0 := fun g => h (by simp [g])
  have t := (C.live x (C.face a)).mpr ⟨a,rfl,n⟩
  refine ⟨w _ t,?_⟩
  rw [Finset.card_compl,C.pure v _ t]
  omega

omit [CharP K 2] in
theorem project (q : K →+ Bit) (e : j + r = Fintype.card D) (h : C.Pure I z r y) :
    q ∘ y ∈ C.grade j ∧ Over C.faceBlocks I z (q ∘ y) := by
  have a (i : A) (n : (q ∘ y) i ≠ 0) := h i (by intro g; exact n (by simp [g]))
  constructor
  · intro i b
    by_contra n
    have u := (a i n).2
    rw [Finset.card_compl] at u
    have := Finset.card_le_univ (C.face i).1
    unfold shape at b
    omega
  intro f n
  obtain ⟨i,rfl,b⟩ := (C.live _ _).mp n
  exact (a i b).1

namespace Table
variable {c : Coordinates E I z} {L : Tensor.Codes E V}
    {R₀ : D → Submodule K (Stack E U)} [IsDomain R]

/-- Primal corner chart with a coefficientwise retraction to the
binary alphabet. Independence is tested only on a single type.
In particular a decoder cannot create a new occupied flat. -/
def primalFor (p : Table C c R₀) (keep : Stable c R₀) (a : c.FlatLabels) (b : c.Resolves) :
    Row.Chart C.row I z E R₀ where
  toCoordinates := c
  send x := C.render I z p.G (bit ∘ x)
  back r y := (descent K).choose ∘ p.unpack r y
  send_zero := by funext; simp [render,select,colSum]
  back_zero r := by rw [p.unpack_zero]; funext; simp
  ext e := by rw [p.unpack_congr e]
  encode := by
    intro j r x _ _ _ J _ _
    refine ⟨?_,(p.image _ _).2⟩
    intro w n
    exact (n ⟨site_in w,fun _ h => hold_mem _ h (site_in w)⟩).elim
  decode := by
    intro j r y h _
    exact project _ h (p.unpack_pure _ _)
  retract := by
    intro j r x e v w
    rw [p.decode_render (embed e v w)]
    exact funext fun i => (descent K).choose_spec (x i)
  forward := by
    intro j r x e v w J _ _
    change bd Iᶜ _ J = C.render I z p.G (bit ∘ C.diff x) J
    rw [← p.transition (embed e v w),ascend]
  reverse := by
    intro r y _ g
    exact (descend C _ _).trans (congrArg ((descent K).choose ∘ ·) (p.commute keep g))
  upper := by
    intro j r x e v u J t w h
    obtain ⟨hw,d,g,k,n⟩ := Finset.mem_filter.mp h
    obtain ⟨i,f,s,m,q⟩ := p.witness n
    have l := Coordinates.same a (Finset.mem_powersetCard.mp t).1 (site_in d)
      (Fintype.mem_piFinset.mp hw) g
    refine Finset.mem_filter.mpr ⟨hw,l.2.mp m,(C.live x _).mpr ⟨i,q.symm.trans l.1,?_⟩⟩
    exact fun r => s (by simp [r])
  lower := by
    intro j r y e f J t w h
    obtain ⟨hw,d,k⟩ := Finset.mem_filter.mp h
    obtain ⟨i,l,n⟩ := (C.live _ _).mp k
    have u : p.unpack r y i ≠ 0 := fun q => n (by simp [q])
    have m : C.slot I z J i :=
      ⟨(p.unpack_pure _ _ _ u).1,by rw [l]; exact compl_compl J⟩
    obtain ⟨v,hv,hj,o,g⟩ := p.present m u
    obtain ⟨hJ,hc⟩ := Finset.mem_powersetCard.mp t
    rw [p.read keep f hJ hc] at g
    exact Finset.mem_filter.mpr ⟨hw,v,b J _ (site_in v) _ (Fintype.mem_piFinset.mp hw)
      hv d (hj.trans l),o,fun h => g ((ite_eq_left hv).trans h)⟩

def primal (p : Table C c (Tensor.rows L U)) (a : c.FlatLabels) (b : c.Resolves) :
    Row.Chart C.row I z E (Tensor.rows L U) :=
  p.primalFor (fun {_} j {_} h => Coordinates.keep_rows a j h) a b

end Table
end Shadow.Cube.System

namespace Grid.Tensor
open scoped Classical
variable [DecidableEq D] [Fintype D] {K U : Type} [Field K] {E : D → Finset K}
    {V : D → Type} [∀ i, Fintype (V i)] [Fintype U] {L : Codes E V} {i : D}

def orth (L : Codes E V) : Codes E V := fun i => Jets.orth (L i)


end Grid.Tensor

namespace Grid.Tensor
open scoped Classical
variable [DecidableEq D] [Fintype D] {K U : Type} [Field K] {E : D → Finset K}
    {V : D → Type} [∀ i, Fintype (V i)] [Fintype U] {L : Codes E V} {i : D}

theorem line_total (w : Block E V U) (i : D) (f : Block E V U → K) :
    (∑ t with replace t i (read w i) = w, f t) = ∑ b, f (replace w i b) := by
  symm
  refine Finset.sum_bij (fun a _ => replace w i a) (by simp) ?_ ?_ (by simp)
  · exact fun _ _ _ _ h => by simpa only [read_replace] using congrArg (fun t => read t i) h
  intro t ht
  let e := (Finset.mem_filter.mp ht).2
  exact ⟨read t i,Finset.mem_univ _,by rw [← e,replace_replace,replace_read]⟩

def strand (w : Block E V U) (i : D) (f : Words E V i) : Stack E (Labels V U) :=
  fun t => if replace t i (read w i) = w then f (read t i) else 0

omit [∀ i, Fintype (V i)] [Fintype U] in
theorem strand_in (w : Block E V U) {f : Words E V i} (h : f ∈ L i) :
    strand w i f ∈ rows L U i := by
  intro t
  by_cases e : replace t i (read w i) = w
  · rw [show line t i (strand w i f) = f by funext; simp [line,strand,e]]; exact h
  rw [show line t i (strand w i f) = 0 by funext; simp [line,strand,e]]
  exact (L i).zero_mem

theorem strand_dot (w : Block E V U) (f : Words E V i) (x : Stack E (Labels V U)) :
    strand w i f ⬝ᵥ x = ∑ a, ∑ v, f (a,v) * line w i x (a,v) := by
  simp only [dotProduct,strand,ite_mul,zero_mul,← Finset.sum_filter]
  rw [line_total w,Fintype.sum_prod_type]
  simp [line]

theorem dual_rows {x : Stack E (Labels V U)} :
    x ∈ rows (orth L) U i ↔ ∀ y ∈ rows L U i, y ⬝ᵥ x = 0 := by
  constructor
  · intro h y hy
    by_cases n : Nonempty (Block E V U)
    · obtain ⟨z⟩ := n
      unfold dotProduct
      rw [← Finset.sum_fiberwise Finset.univ (fun w => replace w i (read z i))]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases e : read w i = read z i
      · rw [← e,line_total w,Fintype.sum_prod_type]
        exact h w _ (hy w)
      refine Finset.sum_eq_zero fun t ht => ?_
      exact (e (by rw [← (Finset.mem_filter.mp ht).2,read_replace])).elim
    let : IsEmpty (Block E V U) := not_nonempty_iff.mp n
    exact Fintype.sum_empty _
  intro h w f hf
  exact (strand_dot w f x).symm.trans (h _ (strand_in w hf))

end Grid.Tensor

namespace Shadow.Cube.System.Table
open Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [Fintype A] {C : System T A} {I J : Finset D} {z : Flag T}
    {K U : Type} [Field K] [CharP K 2] {E : D → Finset K} {V : D → Type}
    {c : Coordinates E I z} {R₀ : D → Submodule K (Stack E U)}
    (p : Table C c R₀) {w : Site E} {a : A}

/-- On the top level each column lives at exactly one point of
the fixed slice. -/
theorem single (s : c.Resolves) (t : w.val ∈ c.slice)
    (e : C.face a = c.label ∅ w.val) {v : Site E} (h : v ≠ w) (u : U) :
    p.G a (v,u) = 0 := by
  by_contra n
  have m : Star I z (C.face a) := e.symm ▸ Coordinates.live (Finset.empty_subset _) _ t
  obtain ⟨g,l⟩ := p.localize a m v u n
  have b : (C.face a).1ᶜ = ∅ := by rw [e]; exact compl_compl _
  rw [b] at l
  exact h (Subtype.ext (funext fun i => s _ _ (site_in v) _ (site_in w) g t
    (l.trans e) _ (Finset.notMem_empty i)))

variable [Fintype U]

/-- The dual map is defined by its values on the primal top
columns. The inverse and uniqueness are both local to one point. -/
def evalAt (w : Site E) (a : A) (x : U → K) := ∑ u, p.G a (w,u) * x u

theorem determines (t : w.val ∈ c.slice) (x y : U → K)
    (e : ∀ a, C.face a = c.label ∅ w.val → p.evalAt w a x = p.evalAt w a y) :
    x = y := by
  funext u
  have h : agrees c R₀ ∅ (Pi.single (w,u) 1) := by
    refine ⟨?_,by simp⟩
    intro v n b
    apply Pi.single_eq_of_ne
    intro a
    exact n (by rw [show v = w from congrArg Prod.fst a]; exact t)
  obtain ⟨v,g,q⟩ := p.span ∅ (Finset.empty_subset _) _ h
  let b (x : U → K) := ∑ o, colSum p.G v (w,o) * x o
  have r (x : U → K) : b x = x u := by simp [b,q,Pi.single_apply]
  rw [← r x,← r y]
  simp only [b,colSum,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun o i => v i * (p.G i (w,o) * y o))]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases n : v i = 0
  · simp [n]
  have m : C.slot I z ∅ i := by by_contra f; exact n (g i f)
  by_cases l : C.face i = c.label ∅ w.val
  · rw [← Finset.mul_sum,← Finset.mul_sum]
    exact congrArg (v i * ·) (e i l)
  have zero (o) : p.G i (w,o) = 0 := by
    by_contra a
    have b := (p.localize _ m.1 w o a).2
    rw [m.2] at b
    exact l b.symm
  simp [zero]

def readOut (w : Site E) : (U → K) →ₗ[K] (A → K) where
  toFun x a := if C.face a = c.label ∅ w.val then p.evalAt w a x else 0
  map_add' := by
    intro x y
    funext a
    by_cases h : C.face a = c.label ∅ w.val <;> simp [h,evalAt,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    funext a
    by_cases h : C.face a = c.label ∅ w.val <;> simp [h,evalAt,mul_left_comm _ r,← Finset.mul_sum]

theorem onto (s : c.Resolves) (t : w.val ∈ c.slice) (x : A → K) :
    ∃ y, ∀ a, C.face a = c.label ∅ w.val → p.evalAt w a y = x a := by
  let f := c.label ∅ w.val
  let v := fun a => if C.face a = f then x a else 0
  suffices v ∈ LinearMap.range (p.readOut w) by
    obtain ⟨y,b⟩ := this
    refine ⟨y,fun a e => ?_⟩
    simpa only [readOut,LinearMap.coe_mk,AddHom.coe_mk,v,f,ite_eq_left e] using congrFun b a
  by_contra n
  obtain ⟨φ,b,l⟩ := Submodule.exists_le_ker_of_notMem n
  let r := fun i => φ (Pi.single i 1)
  let g := fun a => if C.face a = f then r a else 0
  have h : C.supported I z ∅ g := by
    intro i m
    refine ite_eq_right (fun e => m ?_)
    rw [slot,e]
    exact ⟨Coordinates.live (Finset.empty_subset _) _ t,compl_compl _⟩
  have eq : colSum p.G g = colSum p.G 0 := by
    rw [map_zero]
    funext ⟨d,u⟩
    change (∑ a, g a • p.G a) (d,u) = 0
    rw [Finset.sum_apply]
    by_cases e : d = w
    · subst d
      have q := (Grid.duality φ (p.readOut w (Pi.single u 1))).trans
        (l (LinearMap.mem_range_self (p.readOut w) _))
      apply Eq.trans _ q
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases e : C.face a = f <;> simp [readOut,g,evalAt,r,Pi.single_apply,show c.label ∅ w.val = f from rfl,e]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases m : C.face a = f
    · simp [p.single s t m e]
    simp [g,m]
  have zero := p.independent _ (Finset.empty_subset _) g 0 h (fun _ _ => rfl) eq
  apply b
  rw [← Grid.duality φ v]
  refine Finset.sum_eq_zero fun i _ => ?_
  have r₀ := congrFun zero i
  by_cases e : C.face i = f
  · have u : r i = 0 := by simpa [g,e] using r₀
    exact mul_eq_zero_of_left u _
  simp [v,e]

def showAt (w : Site E) (x : A → K) : U → K :=
  if h : ∃ y, ∀ a, C.face a = c.label ∅ w.val → p.evalAt w a y = x a then h.choose else 0

theorem showAt_val (s : c.Resolves) (t : w.val ∈ c.slice) (x : A → K)
    (e : C.face a = c.label ∅ w.val) : p.evalAt w a (p.showAt w x) = x a := by
  rw [showAt,dite_eq_left (p.onto s t x)]
  exact (p.onto s t x).choose_spec a e

theorem showAt_zero (s : c.Resolves) (t : w.val ∈ c.slice) (x : A → K) :
    p.showAt w x = 0 ↔ ∀ a, C.face a = c.label ∅ w.val → x a = 0 := by
  constructor
  · intro h a e
    rw [← p.showAt_val s t x e,h]
    simp [evalAt]
  intro h
  apply p.determines t
  intro a e
  rw [p.showAt_val s t x e,h a e]; simp [evalAt]

end Shadow.Cube.System.Table

namespace Shadow.Coordinates
open Grid Cube
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {I J : Finset D} {z : Flag T} {K : Type} {E : D → Finset K}
    {c : Coordinates E I z} {v : D → K} {f : Faces T}

theorem follow {J L : Finset D} (a : J ⊆ L) (c : Coordinates E I z) (v : D → K) :
    Under (c.label L v) (c.label J v) := along (Finset.compl_subset_compl.mpr a) _

variable [IsDomain R]

omit [Fintype D] [IsDomain R] in
theorem fixed_bit (s : Star I z f) {i : D} (n : i ∉ f.1) :
    Cube.bits f i = z.1 i := by
  obtain ⟨_,w,e,a⟩ := s
  exact (outside a n).trans (congrFun (agree.mp e).1 i)

theorem chain (t : v ∈ c.slice) (s : Star I z f) (h : Under f (c.label J v)) :
    c.label f.1ᶜ v = f := by
  have a : addr (c.label J v).1 (c.atGrid v) = c.label J v := rfl
  rw [label,compl_compl]
  exact (sub_addr h.1 a (t:=Cube.bits f) (fun i _ n =>
    (fixed_bit s n).trans (congrFun (agree.mp t).1.symm i))).symm.trans h.sub_eq

omit [IsDomain R] in
theorem realize (c : Coordinates E I z) (s : Star I z f) :
    ∃ w : Site E, w.val ∈ c.slice ∧ c.label f.1ᶜ w.val = f := by
  obtain ⟨_,d,h,a⟩ := s
  obtain ⟨v,m,b⟩ := c.cover d h
  exact ⟨⟨v,Fintype.mem_piFinset.mpr m⟩,by simpa only [slice,Set.mem_ofPred_eq,b] using h,
    by simpa only [label,compl_compl,b] using a⟩

omit [IsDomain R] in
theorem top (c : Coordinates E I z) (s : Star I z f) (e : f.1.card = Fintype.card D) :
    ∃ w : Site E, w.val ∈ c.slice ∧ c.label ∅ w.val = f := by
  obtain ⟨w,t,q⟩ := c.realize s
  rw [Finset.eq_univ_of_card _ e] at q
  exact ⟨w,t,by simpa using q⟩

end Shadow.Coordinates

namespace Shadow.Cube.System
open Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [Fintype A] {C : System T A} {I J : Finset D} {z : Flag T}
    {K U : Type} [Field K] [CharP K 2] {E : D → Finset K} {V : D → Type}
    {c : Coordinates E I z} {R₀ : D → Submodule K (Stack E U)}
    {w : Site E} {a : A} {f : Faces T} {r : ℕ} {x y : Faces T → A → K}

def Narrow (C : System T A) (I : Finset D) (z : Flag T) (r : ℕ)
    (x : Faces T → A → K) :=
  ∀ f a, x f a ≠ 0 → Star I z f ∧ (f.1ᶜ).card = r ∧ C.shape a = Fintype.card D ∧ Under f (C.face a)

def Test (C : System T A) (x : Faces T → A → K) :=
  ∀ f i, Under f (C.face i) → ∑ u, bit (C.M u i) * x f u = 0

variable [IsDomain R]

omit [CharP K 2] in
theorem find_top {W : Type} {F : D → Finset W} (c : Coordinates F I z) (u : C.Narrow I z r x) (h : x f a ≠ 0) :
    ∃ w : Site F, w.val ∈ c.slice ∧ C.face a = c.label ∅ w.val ∧ c.label f.1ᶜ w.val = f := by
  obtain ⟨m,_,q,g⟩ := u _ _ h
  obtain ⟨w,t,e⟩ := c.top (star.mpr ((star.mp m).trans g)) q
  exact ⟨w,t,e.symm,Coordinates.chain t m (by rw [e]; exact g)⟩

omit [CharP K 2] in
theorem n_ext {W : Type} {F : D → Finset W} (c : Coordinates F I z) (u : C.Narrow I z r x) (v : C.Narrow I z r y)
    (e : ∀ J ⊆ Iᶜ, J.card = r → ∀ w : Site F, w.val ∈ c.slice →
      ∀ a, C.face a = c.label ∅ w.val → x (c.label J w.val) a = y (c.label J w.val) a) :
    x = y := by
  funext f a
  suffices (Star I z f ∧ (f.1ᶜ).card = r) →
      (∃ w : Site F, w.val ∈ c.slice ∧ C.face a = c.label ∅ w.val ∧ c.label f.1ᶜ w.val = f) →
      x f a = y f a by
    by_cases d : x f a = 0
    · by_cases l : y f a = 0
      · exact d.trans l.symm
      exact this ⟨(v _ _ l).1,(v _ _ l).2.1⟩ (find_top c v l)
    exact this ⟨(u _ _ d).1,(u _ _ d).2.1⟩ (find_top c u d)
  rintro ⟨m,q⟩ ⟨w,t,b,d⟩
  have l := e _ (Finset.compl_subset_compl.mpr m.1) q w t a b
  rwa [d] at l

namespace Table
variable [Fintype U] (p : Table C c R₀)

def dress (x : Faces T → A → K) : Sheets E U :=
  fun J b => if b.1.val ∈ c.slice then p.showAt b.1 (x (c.label J b.1.val)) b.2 else 0

def strip (r : ℕ) (y : Sheets E U) (f : Faces T) (a : A) : K :=
  if Star I z f ∧ (f.1ᶜ).card = r ∧ Under f (C.face a) then
    if h : ∃ w : Site E, w.val ∈ c.slice ∧ C.face a = c.label ∅ w.val then
      p.evalAt h.choose a (fun u => y f.1ᶜ (h.choose,u)) else 0
  else 0

omit [IsDomain R] in
theorem strip_in (r : ℕ) (y : Sheets E U) : C.Narrow I z r (p.strip r y) := by
  intro f a h
  unfold strip at h
  split at h
  · rename_i t
    split at h
    · rename_i b
      refine ⟨t.1,t.2.1,?_,t.2.2⟩
      rw [shape,b.choose_spec.2]
      simp [Coordinates.label,addr]
    contradiction
  contradiction

omit [IsDomain R] in
theorem strip_val (s : c.Resolves) (j : J ⊆ Iᶜ) (e : J.card = r) (y : Sheets E U)
    (t : w.val ∈ c.slice) (b : C.face a = c.label ∅ w.val) :
    p.strip r y (c.label J w.val) a = p.evalAt w a (fun u => y J (w,u)) := by
  have h : ∃ v : Site E, v.val ∈ c.slice ∧ C.face a = c.label ∅ v.val := ⟨w,t,b⟩
  have q : h.choose = w := Subtype.ext (funext fun i =>
    s _ _ (site_in h.choose) _ (site_in w) h.choose_spec.1 t
      (h.choose_spec.2.symm.trans b) i (Finset.notMem_empty i))
  have l : (c.label J w.val).1ᶜ = J := compl_compl _
  rw [strip,l,ite_eq_left ⟨Coordinates.live j _ t,e,b.symm ▸ Coordinates.follow (Finset.empty_subset _) _ _⟩,
    dite_eq_left h,q]

theorem undo (s : c.Resolves) (n : C.Narrow I z r x) :
    p.strip r (p.dress x) = x := by
  refine n_ext c (p.strip_in _ _) n (fun J j e w t a b => ?_)
  rw [p.strip_val s j e _ t b]
  simp only [dress,ite_eq_left t]
  exact p.showAt_val s t _ b

omit [IsDomain R] in
theorem visible (s : c.Resolves) (j : J ⊆ Iᶜ) (e : J.card = r) (y : Sheets E U) :
    p.dress (p.strip r y) J = c.keep U (y J) := by
  funext ⟨w,u⟩
  by_cases t : w.val ∈ c.slice
  · have g := p.determines t (p.showAt w (p.strip r y (c.label J w.val))) (fun z => y J (w,z))
      (fun a b => (p.showAt_val s t _ b).trans (p.strip_val s j e _ t b))
    exact (ite_eq_left t).trans ((congrFun g u).trans (ite_eq_left t).symm)
  exact (ite_eq_right t).trans (ite_eq_right t).symm

omit [IsDomain R] in
theorem cap_value (s : c.Resolves) (x : Faces T → A → K) (J : Finset D)
    (t : w.val ∈ c.slice) (b : C.face a = c.label ∅ w.val) :
    p.G a ⬝ᵥ p.dress x J = x (c.label J w.val) a := by
  rw [dotProduct,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · simp only [dress,ite_eq_left t]
    exact p.showAt_val s t _ b
  intro v _ n
  simp [p.single s t b n]

theorem test_at (s : c.Resolves) (x : Faces T → A → K) {i : D}
    (d : C.slot I z {i} a) (m : Star I z f) (g : Under f (C.face a)) :
    p.G a ⬝ᵥ p.dress x f.1ᶜ = ∑ b, bit (C.M b a) * x f b := by
  have l := p.restrict a d.1 i (by rw [d.2]; simp)
  rw [d.2,Finset.erase_singleton] at l
  rw [← l]
  change (∑ b, C.select I z ∅ K (fun b => bit (C.M b a)) b • p.G b) ⬝ᵥ _ = _
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases e : C.M b a = 0
  · simp [select,e]
  have n := C.propagates d.1 e
  have h : C.shape b = Fintype.card D := by
    rw [C.rise e]
    simpa using (C.slot_type d).2
  obtain ⟨v,t,r⟩ := c.top n h
  have u : C.slot I z ∅ b := ⟨n,by rw [← r]; exact compl_compl _⟩
  have q := Coordinates.chain t m (show Under f (c.label ∅ v.val) by
    rw [r]; exact g.trans (C.incidence e))
  rw [smul_dotProduct,smul_eq_mul,p.cap_value s _ _ t r.symm,q]
  simp [select,u]

structure Paired (c : Coordinates E I z) (L M : D → Submodule K (Stack E U)) : Prop where
  first : Stable c L
  last : Stable c M
  annihilator : ∀ i x, x ∈ M i ↔ ∀ y ∈ L i, y ⬝ᵥ x = 0

variable {S₀ : D → Submodule K (Stack E U)}

theorem lines (p : Table C c R₀) (s : c.Resolves) (a : Paired c R₀ S₀)
    (h : C.Test x) (j : J ⊆ Iᶜ) {i : D} (e : i ∈ J) :
    p.dress x J ∈ S₀ i := by
  apply (a.annihilator _ _).mpr
  intro y hy
  have b : agrees c R₀ {i} (c.keep _ y) :=
    ⟨c.keep_on _,fun k hk => by
      rw [Finset.mem_singleton.mp hk]
      exact a.first (j e) hy⟩
  obtain ⟨v,g,q⟩ := p.span _ (Finset.singleton_subset_iff.mpr (j e)) _ b
  have d : y ⬝ᵥ p.dress x J = colSum p.G v ⬝ᵥ p.dress x J := by
    rw [q]
    refine Finset.sum_congr rfl fun ⟨w,u⟩ _ => ?_
    by_cases t : w.val ∈ c.slice <;> simp [dress,Coordinates.keep,t]
  rw [d]
  change (∑ a, v a • p.G a) ⬝ᵥ _ = 0
  rw [sum_dotProduct]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases k : C.slot I z {i} a
  · obtain ⟨w,t,r⟩ := c.realize k.1
    rw [k.2] at r
    have m : Under (c.label J w.val) (C.face a) := r ▸
      Coordinates.follow (Finset.singleton_subset_iff.mpr e) c w.val
    have l := (p.test_at s _ k (Coordinates.live j _ t) m).trans (h _ _ m)
    rw [show (c.label J w.val).1ᶜ = J from compl_compl _] at l
    rw [smul_dotProduct,l,smul_zero]
  rw [g a k,zero_smul,zero_dotProduct]

theorem holds (p : Table C c R₀) (s : c.Resolves) (a : Paired c R₀ S₀)
    {y : Sheets E U}
    (h : Family S₀ Iᶜ (space E) r y) :
    C.Test (p.strip r y) := by
  intro f d g
  by_contra n
  obtain ⟨b,_,l⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  obtain ⟨t,q⟩ := mul_ne_zero_iff.mp l
  have m : C.M b d ≠ 0 := fun u => t (by rw [u,map_zero])
  obtain ⟨v,e,u,_⟩ := p.strip_in _ _ _ _ q
  have b₀ : (C.face b).1ᶜ = ∅ := by
    rw [Finset.eq_univ_of_card _ u]; simp
  have k := star.mpr ((star.mp v).trans g)
  obtain ⟨i,mi,di⟩ := C.slot_step k m
  rw [b₀] at mi di
  have j := Finset.compl_subset_compl.mpr v.1
  have w := (h _ j e).2 i (Finset.compl_subset_compl.mpr g.1 (di.symm ▸ Finset.mem_insert_self i _))
  have r := a.last (Finset.mem_sdiff.mp mi).1 w
  rw [← p.visible s j e] at r
  apply n
  rw [← p.test_at s _ (i:=i) ⟨k,di⟩ v g]
  exact (a.annihilator _ _).mp r _ (p.rows _ k _ (di.symm ▸ Finset.mem_insert_self _ _))

end Table

omit [CharP K 2] [IsDomain R] in
theorem Narrow.change {F : Type} [Field F] {d : K → F} (u : C.Narrow I z r x) (e : d 0 = 0) :
    C.Narrow I z r (fun f => d ∘ x f) := by
  intro f a n
  exact u _ _ (fun g => n (by simp only [Function.comp_apply,g,e]))

omit [Fintype D] [IsDomain R] in
theorem Test.read (d : K →+ Bit) (h : C.Test x) :
    ∀ f i, Under f (C.face i) → ∑ u, C.M u i * d (x f u) = 0 := by
  intro f i e
  have l := congrArg d (h _ _ e)
  rw [map_sum,map_zero] at l
  refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) l
  rcases binary (C.M u i) with b | b <;> simp [b]

variable {l : Lists T A}

theorem Narrow.right (g : C.Narrow I z (r+1) l) : C.Narrow I z r (C.H l) := by
  intro f a h
  obtain ⟨u,i,v,q,e⟩ := C.side_live h
  obtain ⟨t,d,m,_⟩ := g _ _ e
  refine ⟨star.mpr ((star.mp t).trans (side_le _ _ _)),?_,m,u⟩
  rw [side_type,Finset.card_compl,Finset.card_erase_of_mem v] at d
  have := Finset.card_pos.mpr (show f.1.Nonempty from ⟨i,v⟩)
  rw [Finset.card_compl]
  omega

omit [Field K] [CharP K 2] in
theorem Narrow.value (g : C.Narrow I z r l) (t : w.val ∈ c.slice)
    (b : C.face a = c.label ∅ w.val) (J : Finset D) :
    C.H l (c.label J w.val) a =
      ∑ i ∈ Iᶜ \ J, l (c.label (insert i J) w.val) a := by
  have h : Under (c.label J w.val) (C.face a) := by
    rw [b]; exact Coordinates.follow (Finset.empty_subset _) _ _
  rw [H_at,ite_eq_left h,delta_at]
  let f := c.label J w.val
  have k (i : D) (m : i ∈ f.1) :
      column l a (side f i false) + column l a (side f i true) =
        if i ∈ Iᶜ then l (c.label (insert i J) w.val) a else 0 := by
    have u (q : Bool) (n : l (side f i q) a ≠ 0) : i ∈ Iᶜ ∧ q = (c.atGrid w.val).1 i := by
      have v := (g _ _ n).1
      have e := Coordinates.fixed_bit v (i:=i) (Finset.notMem_erase _ _)
      have lq : Cube.bits (side f i q) i = q := by
        rw [side,bit_sub _ _ m (Finset.notMem_erase _ _),Function.update_self]
      exact ⟨Finset.mem_compl.mpr fun r => Finset.notMem_erase _ _ (v.1 r),
        lq.symm.trans (e.trans (congrFun (agree.mp t).1.symm i))⟩
    unfold column
    by_cases r : i ∈ Iᶜ
    · rw [ite_eq_left r]
      have e : side f i ((c.atGrid w.val).1 i) = c.label (insert i J) w.val := by
        change side (addr Jᶜ (c.atGrid w.val)) _ _ = addr _ _
        rw [side_at (I:=Jᶜ) (c.atGrid w.val) m,show (Jᶜ).erase i = (insert i J)ᶜ by ext j; simp]
      have d (q : Bool) (s : q ≠ (c.atGrid w.val).1 i) : l (side f i q) a = 0 := by
        by_contra n
        exact s (u q n).2
      rw [← e]
      cases e' : (c.atGrid w.val).1 i
      · rw [d true (by rw [e']; decide),add_zero]
      rw [d false (by rw [e']; decide),zero_add]
    have d (q : Bool) : l (side f i q) a = 0 := by
      by_contra n
      exact r (u q n).1
    rw [d,d,ite_eq_right r,zero_add]
  rw [Finset.sum_congr rfl k,← Finset.sum_filter]
  rw [show f.1.filter (· ∈ Iᶜ) = Iᶜ \ J by
    change (Jᶜ).filter _ = _
    ext i; simp [and_comm]]

variable [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [Fintype (Faces T)] {k : ℚ}
    {j : ℕ}

theorem top_data (s : C.row.Local k) (e : j + r = Fintype.card D)
    (g : l ∈ (Kernel.row (C.stair s) (C.charts s)).grade j)
    (u : Over (listBlocks T A) I z l) :
    C.Narrow I z r l ∧ C.Test (fun f => (bit : Bit →+* K) ∘ l f) := by
  obtain ⟨a,b⟩ := (C.top_iff s j l).mp g
  constructor
  · intro f i n
    obtain ⟨v,t,m⟩ := a _ _ n
    exact ⟨u f (fun h => n (congrFun (show l f = 0 from h) i)),
      by rw [Finset.card_compl,v]; omega,t,m⟩
  intro f i h
  have z := congrArg (bit : Bit →+* K) (b _ _ h)
  simpa only [map_sum,map_zero,map_mul,Function.comp_apply] using z

theorem from_data (s : C.row.Local k) (d : K →+ Bit) (e : j + r = Fintype.card D)
    (g : C.Narrow I z r x) (u : C.Test x) :
    (fun f => d ∘ x f) ∈ (Kernel.row (C.stair s) (C.charts s)).grade j ∧
      Over (listBlocks T A) I z (fun f => d ∘ x f) := by
  have a := g.change (map_zero d)
  constructor
  · apply (C.top_iff s j _).mpr
    refine ⟨?_,u.read d⟩
    intro f i n
    obtain ⟨_,m,t,h⟩ := a _ _ n
    refine ⟨?_,t,h⟩
    rw [Finset.card_compl] at m
    have := Finset.card_le_univ f.1
    omega
  intro f n
  obtain ⟨i,b⟩ := Function.ne_iff.mp (show d ∘ x f ≠ 0 from n)
  exact (a _ _ b).1

end Shadow.Cube.System

namespace Shadow.Cube.System.Table
open Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [Fintype A] {C : System T A} {I J : Finset D} {z : Flag T}
    {K U : Type} [Field K] [CharP K 2] {E : D → Finset K} {V : D → Type}
    {c : Coordinates E I z} {R₀ : D → Submodule K (Stack E U)}
    {w : Site E} {a : A} {f : Faces T} {r : ℕ} {l : Lists T A}
    [Fintype U] (p : Table C c R₀)

theorem eval_bd (w : Site E) (a : A) (y : Sheets E U) :
    p.evalAt w a (fun u => bd Iᶜ y J (w,u)) =
      ∑ i ∈ Iᶜ \ J, p.evalAt w a (fun u => y (insert i J) (w,u)) := by
  simp only [evalAt,bd,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

variable [IsDomain R]

theorem forth (s : c.Resolves) (g : C.Narrow I z r l) :
    bd Iᶜ (p.dress (fun f => bit ∘ l f)) = p.dress (fun f => bit ∘ C.H l f) := by
  funext J ⟨w,u⟩
  by_cases t : w.val ∈ c.slice
  · refine congrFun (p.determines t (fun u => bd Iᶜ (p.dress (fun f => bit ∘ l f)) J (w,u)) (fun u =>
      p.dress (fun f => bit ∘ C.H l f) J (w,u)) ?_) u
    intro a b
    rw [p.eval_bd]
    simp only [dress,ite_eq_left t,p.showAt_val s t _ b,Function.comp_apply,g.value t b,map_sum]
  simp [bd,Finset.sum_apply,dress,t]

theorem back_arrow (s : c.Resolves) (d : K →+ Bit) (r : ℕ) (y : Sheets E U) :
    C.H (fun f => d ∘ p.strip (r+1) y f) = fun f => d ∘ p.strip r (bd Iᶜ y) f := by
  have v := (p.strip_in (r+1) y).change (map_zero d)
  refine n_ext (K:=Bit) c (Narrow.right v) ((p.strip_in r (bd Iᶜ y)).change (d:=d) (map_zero d)) ?_
  intro J j e w t a b
  rw [v.value t b]
  simp only [Function.comp_apply,p.strip_val s j e _ t b,p.eval_bd,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hi
  rw [p.strip_val s (Finset.insert_subset m j) (by rw [Finset.card_insert_of_notMem n,e]) _ t b]

omit [IsDomain R] in
theorem strip_congr {u v : Sheets E U} (e : Rel Iᶜ r u v) :
    p.strip r u = p.strip r v := by
  funext f a
  unfold strip
  split
  · rename_i h
    rw [e _ (Finset.compl_subset_compl.mpr h.1.1) h.2.1]
  rfl

omit [IsDomain R] in
theorem shows (s : c.Resolves) (h : c.FlatLabels) (x : Lists T A) (j : J ⊆ Iᶜ) :
    footprint (p.dress (fun f => bit ∘ x f)) J ⊆ c.seen (listBlocks T A) x J := by
  intro v n
  simp only [footprint,Finset.mem_filter] at n
  obtain ⟨m,w,e,u,g⟩ := n
  have t : w.val ∈ c.slice := by by_contra a; exact g (ite_eq_right a)
  obtain ⟨l,r⟩ := Coordinates.same h j (site_in w) (Fintype.mem_piFinset.mp m) e
  refine Finset.mem_filter.mpr ⟨m,r.mp t,?_⟩
  change x (c.label J v) ≠ 0
  rw [← l]
  intro q
  have b := (p.showAt_zero s t (bit ∘ x (c.label J w.val))).mpr (by simp [q])
  exact g ((ite_eq_left t).trans (congrFun b u))

theorem used_flat (s : c.Resolves) (d : K →+ Bit) (y : Sheets E U)
    (j : J ⊆ Iᶜ) (e : J.card = r) :
    c.seen (listBlocks T A) (fun f => d ∘ p.strip r y f) J ⊆ footprint y J := by
  intro v n
  obtain ⟨m,t,u⟩ := Finset.mem_filter.mp n
  obtain ⟨a,b⟩ := Function.ne_iff.mp (show d ∘ p.strip r y (c.label J v) ≠ 0 from u)
  have q : p.strip r y (c.label J v) a ≠ 0 := fun z => b (by simp [z])
  obtain ⟨w,h,g,l⟩ := find_top c (p.strip_in r y) q
  rw [show (c.label J v).1ᶜ = J from compl_compl _] at l
  rw [← l,p.strip_val s j e _ h g] at q
  obtain ⟨o,_,a⟩ := Finset.exists_ne_zero_of_sum_ne_zero q
  simp only [footprint,Finset.mem_filter]
  exact ⟨m,w,s _ _ (site_in w) _ (Fintype.mem_piFinset.mp m) h t l,
    o,(mul_ne_zero_iff.mp a).2⟩

variable {L : Tensor.Codes E V} [∀ i, Fintype (V i)] [Fintype T.Group]
    [∀ i, Fintype (P.Letter i)] [Fintype (Faces T)] {k : ℚ}

/-- The transpose corner chart uses the very same table as the
primal one. No separate top exactness or rank assumption. -/
def oppositeFor {S₀ : D → Submodule K (Stack E U)} (p : Table C c R₀)
    (s : c.Resolves) (a : c.FlatLabels) (h : Paired c R₀ S₀)
    (g : C.row.Local k) :
    Row.Chart (Kernel.row (C.stair g) (C.charts g)) I z E
      S₀ where
  toCoordinates := c
  send x := p.dress (fun f => bit ∘ x f)
  back r y f := (descent K).choose ∘ p.strip r y f
  send_zero := by
    funext J ⟨w,o⟩
    by_cases t : w.val ∈ c.slice
    · exact (ite_eq_left t).trans (congrFun
        ((p.showAt_zero s t (bit ∘ (0 : Lists T A) (c.label J w.val))).mpr (by simp)) o)
    exact ite_eq_right t
  back_zero r := by
    funext f i
    change (descent K).choose (p.strip r 0 f i) = 0
    unfold strip
    split
    · split <;> simp [evalAt]
    exact map_zero _
  ext e := by rw [p.strip_congr e]
  encode := by
    intro j r x e v u J b _
    refine ⟨?_,fun i hi => p.lines s h (top_data (K:=K) g e v u).2 b hi⟩
    intro w n
    exact (n ⟨site_in w,fun _ a => hold_mem _ a (site_in w)⟩).elim
  decode := by
    intro j r y e a
    exact from_data g _ e (p.strip_in _ _) (p.holds s h a)
  retract := by
    intro j r x e v u
    have t := (top_data (K:=K) g e v u).1
    rw [p.undo s (t.change (map_zero (bit : Bit →+* K)))]
    exact funext fun f => funext fun i => (descent K).choose_spec (x f i)
  forward := by
    intro j r x e v u J _ _
    exact congrFun (p.forth s (top_data (K:=K) g e v u).1) J
  reverse := by
    intro r y _ _
    exact p.back_arrow s _ _ _
  upper := by
    intro _ _ x _ _ _ J t
    exact p.shows s a x (Finset.mem_powersetCard.mp t).1
  lower := by
    intro _ _ y _ _ J t
    obtain ⟨b,a⟩ := Finset.mem_powersetCard.mp t
    exact p.used_flat s _ _ b a

def opposite (p : Table C c (Tensor.rows L U)) (s : c.Resolves) (h : c.FlatLabels)
    (g : C.row.Local k) :
    Row.Chart (Kernel.row (C.stair g) (C.charts g)) I z E
      (Tensor.rows (Tensor.orth L) U) :=
  p.oppositeFor s h ⟨fun {_} j {_} t => Coordinates.keep_rows h j t,
    fun {_} j {_} t => Coordinates.keep_rows h j t,fun _ _ => Tensor.dual_rows⟩ g

end Shadow.Cube.System.Table

/-! ## Relabel and scale a single table simultaneously at every axis -/
namespace Grid.Tensor
open scoped Classical
variable [DecidableEq D] [Fintype D] {K U : Type} [Field K] {E : D → Finset K}
    {V : D → Type}

structure Changes (E : D → Finset K) where
  perm : ∀ i, ↥(E i) ≃ ↥(E i)
  val : ∀ i, ↥(E i) → K
  nz : ∀ i w, val i w ≠ 0

namespace Changes
variable (d : Changes E)

def pull (w : Site E) : Site E :=
  ⟨fun i => ((d.perm i).symm (atAxis w i)).val,
    Fintype.mem_piFinset.mpr fun i => ((d.perm i).symm _).property⟩

@[simp] theorem read_pull (w : Site E) (i : D) :
    atAxis (d.pull w) i = (d.perm i).symm (atAxis w i) := rfl

theorem onto : Function.Surjective d.pull := by
  intro w
  refine ⟨⟨fun i => (d.perm i (atAxis w i)).val,
    Fintype.mem_piFinset.mpr fun i => (d.perm i _).property⟩,?_⟩
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val ((d.perm i).symm_apply_apply (atAxis w i))

def wt (w : Site E) := ∏ i, d.val i (atAxis w i)

def change (U : Type) : Stack E U →ₗ[K] Stack E U where
  toFun x t := d.wt t.1 * x (d.pull t.1,t.2)
  map_add' x y := by funext; simp [mul_add]
  map_smul' c x := by funext; simp [mul_left_comm _ c]

theorem wt_ne (w : Site E) : d.wt w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => d.nz _ _

theorem action (x : Stack E U) (w : Site E) (u : U) :
    d.change U x (w,u) = d.wt w * x (d.pull w,u) := rfl

theorem inject (U : Type) : Function.Injective (d.change U) := by
  intro x y e
  funext ⟨w,u⟩
  obtain ⟨w,rfl⟩ := d.onto w
  exact mul_left_cancel₀ (d.wt_ne w) (congrFun e (w,u))

def axis (V : D → Type) (i : D) : Words E V i →ₗ[K] Words E V i where
  toFun x b := d.val i b.1 * x ((d.perm i).symm b.1,b.2)
  map_add' x y := by funext; simp [mul_add]
  map_smul' c x := by funext; simp [mul_left_comm _ c]

omit [Fintype D] [DecidableEq D] in
theorem inject_axis (V : D → Type) (i : D) : Function.Injective (d.axis V i) := by
  intro x y e
  funext ⟨a,b⟩
  have g := mul_left_cancel₀ (d.nz i (d.perm i a)) (congrFun e (d.perm i a,b))
  simpa using g

def alter (L : Codes E V) : Codes E V := fun i => (L i).map (d.axis V i)

theorem pull_put (w : Site E) (i : D) (a : E i) :
    d.pull (put w i a) = put (d.pull w) i ((d.perm i).symm a) := by
  apply Subtype.ext
  funext j
  by_cases e : j = i
  · subst j
    simp [pull]
  have g : atAxis (put w i a) j = atAxis w j := Subtype.ext (Function.update_of_ne e _ _)
  simp [pull,g,e]

theorem line_change (t : Block E V U) (i : D) (x : Stack E (Labels V U)) :
    line t i (d.change _ x) =
      (∏ j ∈ Finset.univ.erase i, d.val j (atAxis t.1 j)) •
        d.axis V i (line (d.pull t.1,t.2) i x) := by
  funext ⟨r,a⟩
  simp only [line,replace,action,d.pull_put,Pi.smul_apply,smul_eq_mul,axis,LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [← mul_assoc]
  congr 1
  rw [wt,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),atAxis_put]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  exact congrArg (d.val j) (Subtype.ext
    (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _))

theorem in_rows (L : Codes E V) (i : D) (x : Stack E (Labels V U)) :
    d.change _ x ∈ rows (d.alter L) U i ↔ x ∈ rows L U i := by
  constructor
  · intro h t
    obtain ⟨w,b⟩ := d.onto t.1
    have e := h (w,t.2)
    rw [line_change,b,Prod.mk.eta] at e
    have g := ((d.alter L i).smul_mem_iff
      (show (∏ j ∈ Finset.univ.erase i, d.val j (atAxis w j)) ≠ 0 from
        Finset.prod_ne_zero_iff.mpr fun _ _ => d.nz _ _)).mp e
    obtain ⟨y,m,q⟩ := g
    exact (d.inject_axis V i q) ▸ m
  intro h t
  rw [line_change]
  exact (d.alter L i).smul_mem _ ⟨_,h _,rfl⟩

end Changes
end Grid.Tensor

namespace Shadow.Cube.System.Table
open Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [Fintype A] {C : System T A} {I : Finset D} {z : Flag T}
    {K U : Type} [Field K] [CharP K 2] {E : D → Finset K} {V : D → Type}
    {L : Tensor.Codes E V} [Fintype U] [∀ i, Fintype (V i)]

variable (a : ∀ i, P.Letter i ≃ ↥(E i))

omit [CharP K 2] in
theorem of_pull (d : Tensor.Changes E) (I : Finset D) (z : Flag T) (w : Site E) :
    (Coordinates.ofLetters I z (fun i => (a i).trans (d.perm i))).atGrid w.val =
      (Coordinates.ofLetters I z a).atGrid (d.pull w).val := by
  simp only [Coordinates.ofLetters,dite_eq_left (site_in w),dite_eq_left (site_in (d.pull w))]
  rfl

def mapBlocks {Z : Type} [Fintype Z] {P₀ Q₀ : D → Submodule K (Stack E Z)}
    (p : Table C (Coordinates.ofLetters I z a) P₀)
    (d : Tensor.Changes E) (g : Stack E Z →ₗ[K] Stack E Z)
    (act : ∀ x w u, g x (w,u) = 0 ↔ x (d.pull w,u) = 0)
    (one : Function.Injective g) (valid : ∀ i x, g x ∈ Q₀ i ↔ x ∈ P₀ i) :
    Table C (Coordinates.ofLetters I z (fun i => (a i).trans (d.perm i))) Q₀ where
  G u := g (p.G u)
  localize := by
    intro b e w u n
    simp only [Coordinates.slice,Set.mem_ofPred_eq,Coordinates.label,of_pull]
    exact p.localize b e _ u (mt (act _ _ _).mpr n)
  rows b e i hi := (valid _ _).mpr (p.rows b e i hi)
  independent := by
    intro J j x y h t e
    apply p.independent J j x y h t
    apply one
    simpa [colSum,map_sum] using e
  span := by
    intro J j x h
    obtain ⟨y,rfl⟩ := LinearMap.surjective_of_injective one x
    have gy : y ∈ On E _ (Coordinates.ofLetters I z a).slice := by
      intro w n u
      obtain ⟨w,rfl⟩ := d.onto w
      exact (act _ _ _).mp (h.1 w (by
        simpa only [Coordinates.slice,Set.mem_ofPred_eq,of_pull] using n) u)
    obtain ⟨v,b,e⟩ := p.span J j y ⟨gy,fun i t => (valid _ _).mp (h.2 i t)⟩
    refine ⟨v,b,?_⟩
    simpa [colSum,map_sum] using congrArg g e
  restrict := by
    intro b h i t
    simpa [colSum,map_sum] using congrArg g (p.restrict b h i t)

def reframe (p : Table C (Coordinates.ofLetters I z a) (Tensor.rows L U))
    (d : Tensor.Changes E) :
    Table C (Coordinates.ofLetters I z (fun i => (a i).trans (d.perm i)))
      (Tensor.rows (d.alter L) U) :=
  mapBlocks a p d (d.change _) (fun x w _ => by simp [d.action,d.wt_ne]) (d.inject _)
    (d.in_rows L)

end Shadow.Cube.System.Table

namespace Grid.Jets
open scoped Classical
variable {K U : Type} [Field K] {s : Finset K} [Fintype U]

theorem transport (C : Submodule K (Word s U)) (e : ↥s ≃ ↥s) :
    orth (C.map (relabel e U).toLinearMap) = (orth C).map (relabel e U).toLinearMap := by
  have h (x y : Word s U) :
      (∑ a : s, ∑ u, relabel e U x (a,u) * relabel e U y (a,u)) =
      ∑ a : s, ∑ u, x (a,u) * y (a,u) := by
    rw [← Equiv.sum_comp e (fun a => ∑ u, relabel e U x (a,u) * relabel e U y (a,u))]
    simp [relabel]
  ext y
  constructor
  · intro g
    obtain ⟨w,rfl⟩ := (relabel e U).surjective y
    exact ⟨w,fun x hx => (h x w).symm.trans (g _ ⟨x,hx,rfl⟩),rfl⟩
  rintro ⟨w,g,rfl⟩ _ ⟨x,hx,rfl⟩
  exact (h x w).trans (g x hx)

open Walk Shadow Shadow.Cube
variable {n m M ν : ℕ} (B : Base n m M ν) (F : Type)
    [Field F] [CharP F 2] [IsAlgClosed F]

def brighten : Tensor.Changes (Sphere.grid B F) where
  perm _ := Equiv.refl _
  val _ w := w.val
  nz i w := by
    intro g
    have h := Sphere.unity B F i _ w.property
    rw [g,zero_pow (by omega)] at h
    exact zero_ne_one h

def rotate (e : ℕ) : Tensor.Changes (Sphere.grid B F) where
  perm i := Sphere.perm B F i e
  val _ _ := 1
  nz _ _ := one_ne_zero

variable {B F} {c : B.Cover} {A L : Type} [Fintype A]
    (C : Shadow.Cube.System c.labels A)

def Identified (F L U : Type) [Field F] [CharP F 2] [IsAlgClosed F]
    (w p e h : ℕ) :=
  ∀ I z, ∃ a : ∀ i, B.model.Letter i ≃ ↥(Sphere.grid B F i),
    Nonempty (Shadow.Cube.System.Table C (Coordinates.ofLetters I z a)
      (Tensor.rows (localCode B F L w p (2^e) h) U))

variable [Fintype L] {w p e h : ℕ}

theorem converted (a : Identified (c:=c) C F L U w p e h) :
    Aligned (first B F L w p (2^e) h) (c:=c) C.row U := by
  intro I z
  obtain ⟨b,⟨t⟩⟩ := a I z
  let d := brighten B F
  have l : d.alter (localCode B F L w p (2^e) h) = first B F L w p (2^e) h := rfl
  rw [← l]
  exact ⟨(Shadow.Cube.System.Table.reframe b t d).primal (Coordinates.flat_ofLetters _ _ _)
    (Coordinates.resolves _ rfl)⟩

variable [Fintype c.labels.Group] [∀ i, Fintype (B.model.Letter i)] [Fintype (Faces c.labels)]

theorem reflected (a : Identified (c:=c) C F L U w p e h)
    {k : ℚ} (s : C.row.Local k) :
    Aligned (last B F L w p e h) (c:=c) (Kernel.row (C.stair s) (C.charts s)) U := by
  intro I z
  obtain ⟨b,⟨t⟩⟩ := a I z
  let d := rotate B F e
  have l : Tensor.orth (d.alter (localCode B F L w p (2^e) h)) = last B F L w p e h := by
    funext i
    have r : d.axis (fun _ => Labels L (2^e) h w) i =
        (relabel (Sphere.perm B F i e) (Labels L (2^e) h w)).toLinearMap := by
      ext x y; simp [d,rotate,Tensor.Changes.axis,relabel]
    rw [Tensor.orth,Tensor.Changes.alter,r]
    exact transport _ _
  rw [← l]
  exact ⟨(Shadow.Cube.System.Table.reframe b t d).opposite (Coordinates.resolves _ rfl)
    (Coordinates.flat_ofLetters _ _ _) s⟩

theorem paired (odd : Odd M) (g : 8*Scale.mixing n ≤ M)
    (grade : 0 < w ∧ w ≤ 2) (prof : 2^e ≤ p ∧ 4*p ≤ 2^ν) (hh : h ≤ 2^e)
    (a : Identified (c:=c) C F L U w p e h) :
    ∃ s : C.row.Local (Scale.loss n ν),
      C.row.Valid (Scale.loss n ν) ∧
      (Kernel.row (C.stair s) (C.charts s)).Valid (Scale.loss n ν) :=
  recovery C odd g grade prof hh (converted C a) (reflected C a)

end Grid.Jets

/-! ## Restriction of scalars on one block

Each embedding has its own conjugate row. Undo conjugation on
values, holding the grid and the support of the block fixed. -/
namespace Grid.Tensor
open scoped Classical
variable [DecidableEq D] [Fintype D] {K U : Type} [Field K] {E : D → Finset K}
    {V : D → Type} (σ : U → K ≃+* K)

def revertValues : Stack E (Labels V U) ≃+ Stack E (Labels V U) where
  toFun x b := (σ b.2.2).symm (x b)
  invFun x b := σ b.2.2 (x b)
  left_inv := by intro x; funext; simp
  right_inv := by intro x; funext; simp
  map_add' x y := by funext; simp

def families (L : Codes E V) (i : D) : Submodule K (Stack E (Labels V U)) where
  carrier := {x | revertValues σ x ∈ rows L U i}
  zero_mem' := by simp
  add_mem' := by
    intro x y h g
    change revertValues σ (x+y) ∈ rows L U i
    rw [map_add]
    exact (rows L U i).add_mem h g
  smul_mem' := by
    intro b x h w
    have e : line w i (revertValues σ (b • x)) =
        (σ w.2.2).symm b • line w i (revertValues σ x) := by
      funext
      simp [line,revertValues,replace]
    rw [e]
    exact (L i).smul_mem _ ((show revertValues σ x ∈ rows L U i from h) w)

theorem by_lines (L : Codes E V) {i : D} {x : Stack E (Labels V U)} :
    x ∈ families σ L i ↔ ∀ w : Block E V U, (σ w.2.2).symm ∘ line w i x ∈ L i := Iff.rfl

variable [∀ i, Fintype (V i)] [Fintype U]

theorem opposite (L : Codes E V) (i : D) (x : Stack E (Labels V U)) :
    x ∈ families σ (orth L) i ↔ ∀ y ∈ families σ L i, y ⬝ᵥ x = 0 := by
  constructor
  · intro h y hy
    by_cases n : Nonempty (Block E V U)
    · obtain ⟨z⟩ := n
      unfold dotProduct
      rw [← Finset.sum_fiberwise Finset.univ (fun w => replace w i (read z i))]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases e : read w i = read z i
      · rw [← e,line_total w,Fintype.sum_prod_type]
        apply (σ w.2.2).symm.injective
        simp only [map_sum,map_mul,map_zero]
        exact (by_lines σ (orth L)).mp h w _ ((by_lines σ L).mp hy w)
      refine Finset.sum_eq_zero fun t ht => ?_
      exact (e (by rw [← (Finset.mem_filter.mp ht).2,read_replace])).elim
    let : IsEmpty (Block E V U) := not_nonempty_iff.mp n
    exact Fintype.sum_empty _
  intro h
  apply (by_lines σ _).mpr
  intro w f hf
  have e : revertValues σ (strand w i (σ w.2.2 ∘ f)) = strand w i f := by
    funext t
    by_cases s : replace t i (read w i) = w
    · have l := congrArg (fun b : Block E V U => b.2.2) s
      have a : t.2.2 = w.2.2 := l
      simp [revertValues,strand,s,a]
    simp [revertValues,strand,s]
  have v : strand w i (σ w.2.2 ∘ f) ∈ families σ L i := by
    change revertValues σ _ ∈ rows L U i
    rw [e]; exact strand_in _ hf
  have b := h _ v
  rw [strand_dot] at b
  simpa only [map_sum,map_mul,map_zero,Function.comp_apply,RingEquiv.symm_apply_apply]
    using congrArg (σ w.2.2).symm b

end Grid.Tensor

namespace Shadow.Cube.System.Table
open Grid Grid.Tensor
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [Fintype A] {C : System T A} {I : Finset D} {z : Flag T}
    {K U : Type} [Field K] [CharP K 2] {E : D → Finset K} {V : D → Type}
    {c : Coordinates E I z} {L : Codes E V} (σ : U → K ≃+* K)

omit [CharP K 2] in
theorem stable_family (a : c.FlatLabels) (L : Codes E V) : Stable c (families σ L) := by
  intro i h x g
  change revertValues σ (c.keep _ x) ∈ Tensor.rows L U i
  have q : revertValues σ (c.keep _ x) = c.keep _ (revertValues σ x) := by
    funext ⟨w,b⟩
    by_cases t : w.val ∈ c.slice <;> simp [revertValues,Coordinates.keep,t]
  rw [q]; exact Coordinates.keep_rows a h g

variable [∀ i, Fintype (V i)] [Fintype U]

omit [CharP K 2] in
theorem paired_family (a : c.FlatLabels) (L : Codes E V) :
    Paired c (families σ L) (families σ (orth L)) :=
  ⟨stable_family _ a _,stable_family _ a _,Tensor.opposite _ _⟩

end Shadow.Cube.System.Table

namespace Shadow.Row.Chart
open Grid Grid.Tensor
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [AddCommGroup A] {C : Row T A} {I : Finset D} {z : Flag T}
    {K U : Type} [Field K] {E : D → Finset K} {V : D → Type}
    {L : Codes E V} (σ : U → K ≃+* K)

def untwist (y : Sheets E (Labels V U)) : Sheets E (Labels V U) :=
  fun J => revertValues σ (y J)

def twist (y : Sheets E (Labels V U)) : Sheets E (Labels V U) :=
  fun J => (revertValues σ).symm (y J)

theorem untwist_in {r} {y : Sheets E (Labels V U)}
    (h : Family (families σ L) Iᶜ (space E) r y) :
    Family (rows L U) Iᶜ (space E) r (untwist σ y) := by
  intro J j e
  refine ⟨?_,(h J j e).2⟩
  intro w n
  exact (n ⟨site_in w,fun _ a => hold_mem _ a (site_in w)⟩).elim

theorem twist_in {r} {y : Sheets E (Labels V U)}
    (h : Family (rows L U) Iᶜ (space E) r y) :
    Family (families σ L) Iᶜ (space E) r (twist σ y) := by
  intro J j e
  constructor
  · intro w n
    exact (n ⟨site_in w,fun _ a => hold_mem _ a (site_in w)⟩).elim
  intro i hi
  change revertValues σ ((revertValues σ).symm (y J)) ∈ rows L U i
  rw [AddEquiv.apply_symm_apply]; exact (h J j e).2 i hi

theorem undo_twist (y : Sheets E (Labels V U)) :
    twist σ (untwist σ y) = y := funext fun _ => (revertValues σ).symm_apply_apply _

theorem untwist_support (y : Sheets E (Labels V U)) (J : Finset D) :
    footprint (untwist σ y) J = footprint y J := by
  ext w
  simp [footprint,untwist,revertValues]

theorem twist_support (y : Sheets E (Labels V U)) (J : Finset D) :
    footprint (twist σ y) J = footprint y J := by
  ext w
  simp [footprint,twist,revertValues]

def descend (p : Chart C I z E (families σ L)) : Chart C I z E (rows L U) where
  toCoordinates := p.toCoordinates
  send x := untwist σ (p.send x)
  back r y := p.back r (twist σ y)
  send_zero := by rw [p.send_zero]; funext; simp [untwist]
  back_zero r := by
    rw [show twist σ (0 : Sheets E (Labels V U)) = 0 by funext; simp [twist],p.back_zero]
  ext e := p.ext (fun J j a => congrArg (revertValues σ).symm (e J j a))
  encode e v h := untwist_in _ (p.encode e v h)
  decode e h := p.decode e (twist_in _ h)
  retract e v h := by rw [undo_twist,p.retract e v h]
  forward := by
    intro j r x e v h J t w
    have q := congrArg (revertValues σ) (p.forward e v h J t w)
    simpa only [untwist,bd,map_sum] using q
  reverse := by
    intro r y q h
    rw [p.reverse q (twist_in _ h)]
    congr 1
    funext J
    simp only [twist,bd,map_sum]
  upper := by
    intro j r x e v h J t
    rw [untwist_support]
    exact p.upper e v h J t
  lower := by
    intro j r y e h J t
    rw [← twist_support σ y J]
    exact p.lower e (twist_in _ h) J t

end Shadow.Row.Chart

namespace Grid.Tensor
open scoped Classical
variable [DecidableEq D] [Fintype D] {K U : Type} [Field K] {E : D → Finset K}
    (V : D → Type) (σ : U → K ≃+* K) (d : Changes E)

/-- Conjugate the coordinate change on each spectator. The same
point permutation is used on every spectator slot. -/
def slotChange : Stack E (Labels V U) →ₗ[K] Stack E (Labels V U) where
  toFun x b := σ b.2.2 (d.wt b.1) * x (d.pull b.1,b.2)
  map_add' x y := by funext; simp [mul_add]
  map_smul' c x := by funext; simp [mul_left_comm _ c]

theorem after (x : Stack E (Labels V U)) :
    revertValues σ (slotChange V σ d x) = d.change _ (revertValues σ x) := by
  funext ⟨w,u⟩
  simp [slotChange,revertValues,d.action]

theorem slotChange_inj : Function.Injective (slotChange V σ d) := by
  intro x y e
  have h := congrArg (revertValues σ) e
  rw [after,after] at h
  exact (revertValues σ).injective (d.inject _ h)

end Grid.Tensor

namespace Shadow.Cube.System.Table
open Grid Grid.Tensor
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [Fintype A] {C : System T A} {I : Finset D} {z : Flag T}
    {K U : Type} [Field K] [CharP K 2] {E : D → Finset K} {V : D → Type}
    {L : Codes E V} {σ : U → K ≃+* K} [Fintype U] [∀ i, Fintype (V i)]

def changeFamily (a : ∀ i, P.Letter i ≃ ↥(E i))
    (p : Table C (Coordinates.ofLetters I z a) (families σ L)) (d : Changes E) :
    Table C (Coordinates.ofLetters I z (fun i => (a i).trans (d.perm i)))
      (families σ (d.alter L)) := by
  refine mapBlocks a p d (slotChange V σ d) ?_ (slotChange_inj _ _ _) ?_
  · intro x w u
    simp [slotChange,d.wt_ne]
  intro i x
  change revertValues σ (slotChange V σ d x) ∈ Tensor.rows (d.alter L) U i ↔
    revertValues σ x ∈ Tensor.rows L U i
  rw [after,d.in_rows]

end Shadow.Cube.System.Table

namespace Grid.Jets
open Walk Shadow
open scoped Classical
variable {n m M ν : ℕ} {B : Base n m M ν} {c : B.Cover} {A : Type}
    [Fintype A] (C : Shadow.Cube.System c.labels A)
    {K U L : Type} [Field K] [CharP K 2] [IsAlgClosed K]

def IdentifiedOver (σ : U → K ≃+* K) (L : Type) (w p e h : ℕ) :=
  ∀ I z, ∃ a : ∀ i, B.model.Letter i ≃ ↥(Sphere.grid B K i),
    Nonempty (Shadow.Cube.System.Table C (Coordinates.ofLetters I z a)
      (Tensor.families σ (localCode B K L w p (2^e) h)))

variable [Fintype U] [Fintype L] [Fintype c.labels.Group]
    [∀ i, Fintype (B.model.Letter i)] [Fintype (Faces c.labels)]

/-- The scalar restriction is simultaneous on the entire face,
and keeps each direction fixed in every embedding. -/
theorem overField {σ : U → K ≃+* K} {w p e h : ℕ}
    (odd : Odd M) (g : 8*Scale.mixing n ≤ M)
    (grade : 0 < w ∧ w ≤ 2) (prof : 2^e ≤ p ∧ 4*p ≤ 2^ν) (hh : h ≤ 2^e)
    (a : IdentifiedOver (c:=c) C σ L w p e h) :
    ∃ s : C.row.Local (Scale.loss n ν),
      C.row.Valid (Scale.loss n ν) ∧
      (Kernel.row (C.stair s) (C.charts s)).Valid (Scale.loss n ν) := by
  apply recovery (K:=K) (L:=L) (U:=U) (U':=U) C odd g grade prof hh
  · intro I z
    obtain ⟨b,⟨t⟩⟩ := a I z
    let d := brighten B K
    have l : d.alter (localCode B K L w p (2^e) h) = first B K L w p (2^e) h := rfl
    rw [← l]
    let t' := Shadow.Cube.System.Table.changeFamily b t d
    exact ⟨Row.Chart.descend σ (t'.primalFor
      (Shadow.Cube.System.Table.stable_family _ (Coordinates.flat_ofLetters _ _ _) _)
      (Coordinates.flat_ofLetters _ _ _) (Coordinates.resolves _ rfl))⟩
  intro s I z
  obtain ⟨b,⟨t⟩⟩ := a I z
  let d := rotate B K e
  have l : Tensor.orth (d.alter (localCode B K L w p (2^e) h)) = last B K L w p e h := by
    funext i
    have r : d.axis (fun _ => Labels L (2^e) h w) i =
        (relabel (Sphere.perm B K i e) (Labels L (2^e) h w)).toLinearMap := by
      ext x y; simp [d,rotate,Tensor.Changes.axis,relabel]
    rw [Tensor.orth,Tensor.Changes.alter,r]
    exact transport _ _
  rw [← l]
  let t' := Shadow.Cube.System.Table.changeFamily b t d
  exact ⟨Row.Chart.descend σ (t'.oppositeFor (Coordinates.resolves _ rfl) (Coordinates.flat_ofLetters _ _ _)
    (Shadow.Cube.System.Table.paired_family _ (Coordinates.flat_ofLetters _ _ _) _) s)⟩

end Grid.Jets

/-! ## A physical matrix from puncturing the same top values

Every coefficient space is stored by its measurements on complete
faces. Passing to a containing face keeps precisely the measurements
above that face. The binary basis is chosen only after all factors
over the common coefficient field have been assembled. -/
namespace Shadow.Cube
open scoped Classical
variable [DecidableEq D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {F Z : Type} [Field F] [Algebra Bit F] [Fintype D]

abbrev Samples (T : Levels P S) (Z F : Type) := Faces T → Z → F

def aboveTop (f y : Faces T) := y.1 = Finset.univ ∧ Under f y

def retain (f : Faces T) : Samples T Z F →ₗ[Bit] Samples T Z F where
  toFun x y := if aboveTop f y then x y else 0
  map_add' x y := by funext u; by_cases h : aboveTop f u <;> simp [h]
  map_smul' b x := by funext u; by_cases h : aboveTop f u <;> simp [h]

theorem retain_val (f y : Faces T) (x : Samples T Z F) :
    retain f x y = if aboveTop f y then x y else 0 := rfl

structure Code (T : Levels P S) (Z F : Type) [Field F] [Algebra Bit F] where
  space : Faces T → Submodule Bit (Samples T Z F)
  measured : ∀ f x, x ∈ space f → retain f x = x
  puncture : ∀ f g, Under f g → ∀ x ∈ space f, retain g x ∈ space g

namespace Code
variable (B : Code T Z F) [IsDomain R]

theorem nested {f g : Faces T} (q : Under f g) (x : Samples T Z F) :
    retain g (retain f x) = retain g x := by
  funext y
  by_cases h : aboveTop g y
  · have e : aboveTop f y := ⟨h.1,q.trans h.2⟩
    simp [retain_val,h,e]
  simp [retain_val,h]

abbrev Values (T : Levels P S) (Z F : Type) := Faces T → Samples T Z F

def boundary : Values T Z F →ₗ[Bit] Values T Z F where
  toFun x f := ∑ i ∈ f.1, retain f (x (side f i false) + x (side f i true))
  map_add' x y := by
    funext f
    rw [Pi.add_apply,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    rw [add_add_add_comm,map_add]
  map_smul' b x := by
    funext f
    simp only [Pi.smul_apply,← smul_add,map_smul,Finset.smul_sum,RingHom.id_apply]

omit [IsDomain R] in
theorem enter (x : Values T Z F) (f : Faces T) :
    boundary x f = ∑ i ∈ f.1, retain f (x (side f i false) + x (side f i true)) := rfl

omit [IsDomain R] in
theorem measure (x : Values T Z F) (f y : Faces T) (z : Z) (φ : F →ₗ[Bit] Bit)
    (h : aboveTop f y) :
    φ (boundary x f y z) = δ (fun g => φ (x g y z)) f := by
  rw [enter,delta_at]
  simp only [Finset.sum_apply,retain_val,ite_eq_left h,Pi.add_apply,map_sum,map_add]

theorem measured_boundary (x : Values T Z F) (f : Faces T) :
    retain f (boundary x f) = boundary x f := by
  rw [enter,map_sum]
  exact Finset.sum_congr rfl fun _ _ => nested (Under.refl f) _

theorem twice (x : Values T Z F) : boundary (boundary x) = 0 := by
  funext f y z
  by_cases h : aboveTop f y
  · by_contra n
    obtain ⟨φ,e,_⟩ := Submodule.exists_le_ker_of_notMem
      (show boundary (boundary x) f y z ∉ (⊥ : Submodule Bit F) from fun g =>
        n (Submodule.mem_bot _ |>.mp g))
    apply e
    rw [measure _ _ _ _ _ h]
    let v := fun f => φ (x f y z)
    suffices δ (fun g => φ (boundary x g y z)) f = δ (δ v) f by
      exact this.trans (congrFun (delta_delta v) f)
    rw [delta_at,delta_at]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg₂ (· + ·) (measure _ _ _ _ _ ⟨h.1,(side_le _ _ _).trans h.2⟩)
      (measure _ _ _ _ _ ⟨h.1,(side_le _ _ _).trans h.2⟩)
  rw [← measured_boundary (boundary x) f,retain_val,ite_eq_right h]
  rfl

theorem closed (x : Values T Z F) (u : ∀ f, x f ∈ B.space f) (f : Faces T) :
    boundary x f ∈ B.space f := by
  rw [enter]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_add]
  exact (B.space f).add_mem (B.puncture _ _ (side_le _ _ false) _ (u _))
    (B.puncture _ _ (side_le _ _ true) _ (u _))

variable [Fintype (Faces T)] [Fintype Z] [Fintype F]

abbrev Rank (f : Faces T) := Fin (Module.finrank Bit (B.space f))

abbrev Label := Σ f, B.Rank f

def basis (f : Faces T) := Module.finBasis Bit (B.space f)

def load : (B.Label → Bit) →ₗ[Bit] Values T Z F where
  toFun x f := ((B.basis f).equivFun.symm (fun i => x ⟨f,i⟩)).val
  map_add' x y := by
    funext f
    rw [Pi.add_apply,← Submodule.coe_add,← map_add]
    rfl
  map_smul' b x := by
    funext f
    rw [Pi.smul_apply,RingHom.id_apply,← SetLike.val_smul,← map_smul]
    rfl

omit [IsDomain R] in
theorem in_space (x : B.Label → Bit) (f : Faces T) : B.load x f ∈ B.space f :=
  Subtype.property ((B.basis f).equivFun.symm (fun i => x ⟨f,i⟩))

omit [IsDomain R] in
theorem faithful : Function.Injective B.load := by
  intro x y h
  funext ⟨f,i⟩
  exact congrFun ((B.basis f).equivFun.symm.injective (Subtype.ext (congrFun h f))) i

def diff : (B.Label → Bit) →ₗ[Bit] (B.Label → Bit) where
  toFun x a := (B.basis a.1).equivFun
    ⟨boundary (B.load x) a.1,B.closed _ (B.in_space _) _⟩ a.2
  map_add' := by
    intro x y
    funext a
    rw [Pi.add_apply,← Pi.add_apply,← map_add]
    refine congrFun (congrArg (B.basis a.1).equivFun ?_) a.2
    apply Subtype.ext
    simp
  map_smul' := by
    intro b x
    funext a
    rw [Pi.smul_apply,RingHom.id_apply,← Pi.smul_apply,← map_smul]
    refine congrFun (congrArg (B.basis a.1).equivFun ?_) a.2
    apply Subtype.ext
    simp

theorem realizes (x : B.Label → Bit) : B.load (B.diff x) = boundary (B.load x) := by
  funext f
  exact congrArg Subtype.val ((B.basis f).equivFun.symm_apply_apply
    ⟨boundary (B.load x) f,B.closed _ (B.in_space _) _⟩)

omit [IsDomain R] in
theorem load_eq {x y : B.Label → Bit} (f : Faces T) :
    B.load x f = B.load y f ↔ ∀ i, x ⟨f,i⟩ = y ⟨f,i⟩ := by
  constructor
  · intro h i
    exact congrFun ((B.basis f).equivFun.symm.injective (Subtype.ext h)) i
  intro h
  exact congrArg Subtype.val (congrArg (B.basis f).equivFun.symm (funext h))

omit [IsDomain R] in
theorem load_zero (x : B.Label → Bit) (f : Faces T) :
    B.load x f = 0 ↔ ∀ i, x ⟨f,i⟩ = 0 := by
  simpa only [map_zero,Pi.zero_apply] using B.load_eq (x:=x) (y:=0) f

variable [DecidableEq (Faces T)]

omit [IsDomain R] in
theorem missing (a : B.Label) (f : Faces T) (h : f ≠ a.1) :
    B.load (Pi.single a 1) f = 0 := by
  apply (B.load_zero _ _).mpr
  intro i
  exact Pi.single_eq_of_ne (fun e => h (congrArg Sigma.fst e)) _

def system : System T B.Label where
  face a := a.1
  M := LinearMap.toMatrix' B.diff
  square := by
    rw [← LinearMap.toMatrix'_comp]
    suffices B.diff.comp B.diff = 0 by rw [this,map_zero]
    apply LinearMap.ext
    intro x
    apply B.faithful
    rw [LinearMap.comp_apply,B.realizes,B.realizes,twice,LinearMap.zero_apply,map_zero]
  entry := by
    intro i j n
    rw [LinearMap.toMatrix'_apply] at n
    by_contra h
    have a : B.load (B.diff (Pi.single j 1)) i.1 = 0 := by
      rw [B.realizes,enter]
      refine Finset.sum_eq_zero fun d e => ?_
      have g (q) : B.load (Pi.single j 1) (side i.1 d q) = 0 :=
        B.missing _ _ (fun l => h ⟨d,e,q,l.symm⟩)
      rw [g,g,zero_add,map_zero]
    exact n ((B.load_zero _ _).mp a i.2)

theorem apply_system (x : B.Label → Bit) : B.system.diff x = B.diff x :=
  LinearMap.toMatrix'_mulVec B.diff x

omit [IsDomain R] [Fintype D] [Fintype (Faces T)] [DecidableEq (Faces T)] in
theorem unique_side {f : Faces T} {i j : D} (h : i ∈ f.1) {q r : Bool}
    (e : side f i q = side f j r) : i = j ∧ q = r := by
  have g := congrArg Sigma.fst e
  change f.1.erase i = f.1.erase j at g
  have l : i = j := by
    by_contra n
    have u := Finset.mem_erase.mpr ⟨n,h⟩
    rw [← g] at u
    exact Finset.notMem_erase _ _ u
  subst j
  have t := congrArg (fun w => bits w i) e
  simp only [side,bit_sub _ _ h (Finset.notMem_erase _ _),Function.update_self] at t
  exact ⟨rfl,t⟩

theorem single_step (a : B.Label) {f : Faces T} {i : D} (h : i ∈ f.1) {q : Bool}
    (e : a.1 = side f i q) :
    B.load (B.diff (Pi.single a 1)) f = retain f (B.load (Pi.single a 1) a.1) := by
  rw [B.realizes,enter,Finset.sum_eq_single_of_mem i h]
  · have g (r : Bool) (l : q ≠ r) : B.load (Pi.single a 1) (side f i r) = 0 :=
      B.missing _ _ fun w => l (unique_side h (e.symm.trans w.symm)).2
    cases q
    · rw [g true (by decide),add_zero,e]
    rw [g false (by decide),zero_add,e]
  intro j _ n
  have g (r : Bool) : B.load (Pi.single a 1) (side f j r) = 0 :=
    B.missing _ _ fun w => n (unique_side h (e.symm.trans w.symm)).1.symm
  rw [g,g,zero_add,map_zero]

end Code

namespace Rational
open Shadow.Cube.System
variable {X : Type} {K : Type} [Field K] [CharP K 2]

def expand (x : X → Z → Bit) : X → Z → K := fun i j => bit (x i j)

def Closed (V : Submodule K (X → Z → K)) :=
  ∀ x ∈ V, (fun i j => x i j * x i j) ∈ V

variable [Fintype X] [Fintype Z]

def supp (x : X → Z → K) := Finset.univ.filter fun a : X × Z => x a.1 a.2 ≠ 0

/-- Stability by pointwise squaring suffices for binary descent.
If two nonzero values differ, cancel each of them in turn and
subtract. Both inputs to the recursion have strictly smaller support. -/
theorem generate {V W : Submodule K (X → Z → K)} (h : Closed V)
    (contains : ∀ u : X → Z → Bit, expand u ∈ V → expand u ∈ W) : V ≤ W := by
  intro x hx
  suffices g : ∀ n : ℕ, ∀ x ∈ V, (supp x).card = n → x ∈ W from g _ _ hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx e
    by_cases z : x = 0
    · exact z.symm ▸ W.zero_mem
    obtain ⟨a,y⟩ := Function.ne_iff.mp z
    obtain ⟨b,k⟩ := Function.ne_iff.mp y
    change x a b ≠ 0 at k
    by_cases p : ∀ i j, x i j ≠ 0 → x i j = x a b
    · let u : X → Z → Bit := fun i j => if x i j = 0 then 0 else 1
      have r : x a b • expand u = x := by
        funext i j
        by_cases t : x i j = 0
        · simp [expand,u,t]
        simp [expand,u,t,(p i j t).symm]
      have v : expand u ∈ V := (V.smul_mem_iff k).mp (r.symm ▸ hx)
      exact r ▸ W.smul_mem _ (contains _ v)
    push Not at p
    obtain ⟨i,j,m,l⟩ := p
    let q := fun i j => x i j * x i j
    have r (u v) (d : x u v ≠ 0) : q - x u v • x ∈ W := by
      have s : supp (q - x u v • x) ⊂ supp x := by
        constructor
        · intro o g
          simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and] at g ⊢
          exact fun e => g (by simp [q,e])
        intro a
        have t := a (Finset.mem_filter.mpr ⟨Finset.mem_univ (u,v),d⟩)
        simp [supp,q] at t
      exact ih _ (e ▸ Finset.card_lt_card s) _ (V.sub_mem (h x hx) (V.smul_mem _ hx)) rfl
    apply (W.smul_mem_iff (sub_ne_zero.mpr l)).mp
    rw [sub_smul,show x i j • x - x a b • x = (q - x a b • x) - (q - x i j • x) by abel]
    exact W.sub_mem (r a b k) (r i j m)

end Rational
end Shadow.Cube

namespace Shadow.Cube
open scoped Classical
variable [DecidableEq D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {Z K : Type} [Field K] [CharP K 2] [Fintype D]

namespace Rational
open Shadow.Cube.System

def cut (f : Faces T) : Samples T Z K →ₗ[K] Samples T Z K where
  toFun x y := if aboveTop f y then x y else 0
  map_add' x y := by funext u; by_cases h : aboveTop f u <;> simp [h]
  map_smul' b x := by funext u; by_cases h : aboveTop f u <;> simp [h]

omit [CharP K 2] in
theorem cut_apply (f : Faces T) (x : Samples T Z K) (y : Faces T) :
    cut f x y = if aboveTop f y then x y else 0 := rfl

theorem cut_expand (f : Faces T) (x : Samples T Z Bit) :
    expand (K:=K) (retain f x) = cut f (expand x) := by
  funext y z
  by_cases h : aboveTop f y <;> simp [cut_apply,expand,retain_val,h]

omit [Fintype D] in
theorem injective {X : Type} : Function.Injective (expand (K:=K) (X:=X) (Z:=Z)) := by
  intro x y e
  funext i j
  exact (bit : Bit →+* K).injective (congrFun (congrFun e i) j)

structure Bundle (T : Levels P S) (Z K : Type) [Field K] where
  space : Faces T → Submodule K (Samples T Z K)
  measured : ∀ f x, x ∈ space f → cut f x = x
  puncture : ∀ f g, Under f g → ∀ x ∈ space f, cut g x ∈ space g
  stable : ∀ f, Closed (space f)

namespace Bundle
variable (B : Bundle T Z K)

/-- Recover the actual binary cochains in the raw top coordinates. -/
def binary : Code T Z Bit where
  space f := {
    carrier := {x | expand x ∈ B.space f}
    zero_mem' := by
      change expand 0 ∈ B.space f
      rw [show expand (K:=K) (0 : Samples T Z Bit) = 0 by funext; simp [expand]]
      exact (B.space f).zero_mem
    add_mem' := by
      intro x y a b
      change expand (x+y) ∈ B.space f
      rw [show expand (K:=K) (x+y) = expand x + expand y by funext; simp [expand]]
      exact (B.space f).add_mem a b
    smul_mem' := by
      intro d x h
      change expand (d • x) ∈ B.space f
      rw [show expand (K:=K) (d • x) = (bit : Bit →+* K) d • expand (K:=K) x by funext; simp [expand]]
      exact (B.space f).smul_mem _ h }
  measured := by
    intro f x h
    apply injective (K:=K)
    rw [cut_expand,B.measured _ _ h]
  puncture := by
    intro f g u x h
    change expand (retain g x) ∈ B.space g
    rw [cut_expand]; exact B.puncture _ _ u _ h

end Bundle
end Rational

namespace Code
open Rational
variable [Fintype (Faces T)] [DecidableEq (Faces T)] [Fintype Z] (B : Code T Z Bit)

def pack (f : Faces T) : (B.Label → K) →ₗ[K] Samples T Z K where
  toFun x := ∑ a, x a • expand (K:=K) (B.load (Pi.single a 1) f)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' d x := by simp [Finset.smul_sum,mul_smul]

theorem pack_at (x : B.Label → K) (f : Faces T) (y : Faces T) (z : Z) :
    B.pack f x y z = ∑ a, x a * System.bit (B.load (Pi.single a 1) f y z) := by
  simp [pack,expand,Finset.sum_apply]

theorem load_at (x : B.Label → Bit) (f y : Faces T) (z : Z) :
    B.load x f y z = ∑ i, x i * B.load (Pi.single i 1) f y z := by
  have e := Grid.duality ((LinearMap.proj z).comp ((LinearMap.proj y).comp
    ((LinearMap.proj f).comp B.load))) x
  simpa [dotProduct,mul_comm] using e.symm

theorem pack_bits (x : B.Label → Bit) (f : Faces T) :
    B.pack f (System.bit ∘ x) = expand (K:=K) (B.load x f) := by
  funext y z
  rw [pack_at,expand,B.load_at x f y z,map_sum]
  simp only [map_mul,Function.comp_apply]

theorem pack_congr {x y : B.Label → K} (f : Faces T)
    (e : ∀ a : B.Label, a.1 = f → x a = y a) : B.pack f x = B.pack f y := by
  funext g z
  rw [pack_at,pack_at]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f = a.1
  · rw [e a h.symm]
  simp [B.missing a f h]

theorem pack_spec (x : B.Label → K) (f : Faces T) :
    B.pack f x = 0 ↔ ∀ a : B.Label, a.1 = f → x a = 0 := by
  constructor
  · intro h a e
    by_contra n
    have g := congrArg (fun y => (x a)⁻¹ • y) h
    rw [smul_zero,← map_smul] at g
    let q := (System.descent K).choose
    let v := fun b => q ((x a)⁻¹ * x b)
    have p : B.load v f = 0 := by
      funext y z
      have l := congrArg q (congrFun (congrFun g y) z)
      rw [pack_at,map_sum,Pi.zero_apply,Pi.zero_apply,map_zero] at l
      rw [B.load_at v f y z]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) l
      rcases System.binary (B.load (Pi.single i 1) f y z) with w | w <;> simp [v,w]
    have t := (B.load_zero v f).mp p
    subst f
    have z := t a.2
    change q ((x a)⁻¹ * x a) = 0 at z
    rw [inv_mul_cancel₀ n] at z
    have u : q 1 = 1 := by simpa using (System.descent K).choose_spec 1
    exact one_ne_zero (u.symm.trans z)
  intro h
  rw [B.pack_congr f (y:=0) h,map_zero]

omit [DecidableEq (Faces T)] in
theorem fill (f : Faces T) (x : Samples T Z Bit) (h : x ∈ B.space f) :
    ∃ v, B.load v f = x := by
  let v : B.Label → Bit := fun a =>
    if e : a.1 = f then (B.basis a.1).equivFun ⟨x,e.symm ▸ h⟩ a.2 else 0
  refine ⟨v,?_⟩
  change ((B.basis f).equivFun.symm (fun i => v ⟨f,i⟩)).val = x
  simpa only [v,dite_eq_left (rfl : f = f)] using congrArg Subtype.val ((B.basis f).equivFun.symm_apply_apply ⟨x,h⟩)

end Code
namespace Rational.Bundle
variable [Fintype (Faces T)] [DecidableEq (Faces T)] [Fintype Z] (B : Bundle T Z K)

theorem pack_all (f : Faces T) :
    LinearMap.range (B.binary.pack f (K:=K)) = B.space f := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    apply Submodule.sum_mem
    intro a _
    exact (B.space f).smul_mem _ (show expand (B.binary.load (Pi.single a 1) f) ∈ B.space f from
      B.binary.in_space _ _)
  apply generate (B.stable f)
  intro u q
  obtain ⟨x,e⟩ := B.binary.fill f u q
  exact ⟨_,(B.binary.pack_bits (K:=K) x f).trans (congrArg expand e)⟩

theorem pack_mem (f : Faces T) (x : B.binary.Label → K) :
    B.binary.pack f x ∈ B.space f := by
  rw [← B.pack_all]
  exact LinearMap.mem_range_self _ _

variable [IsDomain R]

theorem step (a : B.binary.Label) {f : Faces T} {i : D} (h : i ∈ f.1) {q : Bool}
    (e : a.1 = side f i q) :
    B.binary.pack f (fun b => System.bit (B.binary.system.M b a)) =
      cut f (expand (K:=K) (B.binary.load (Pi.single a 1) a.1)) := by
  have u : (fun b => B.binary.system.M b a) = B.binary.diff (Pi.single a 1) := by
    funext b
    exact LinearMap.toMatrix'_apply _ _ _
  have l : (fun b => System.bit (B.binary.system.M b a)) =
      (System.bit : Bit →+* K) ∘ B.binary.diff (Pi.single a 1) :=
    congrArg ((System.bit : Bit →+* K) ∘ ·) u
  rw [l,B.binary.pack_bits,B.binary.single_step a h e,cut_expand]

end Rational.Bundle
end Shadow.Cube

namespace Shadow.Cube
open Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {Z K U : Type} [Field K] [CharP K 2] {E : D → Finset K} {I J : Finset D}
    {z : Flag T} {c : Coordinates E I z} {f : Faces T}

namespace Rational

/-- At a complete flag only a change within that symbol is allowed. -/
abbrev Frame (E : D → Finset K) (Z U : Type) :=
  ∀ _ : Site E, (Z → K) ≃ₗ[K] (U → K)

variable (c) (b : Frame E Z U)

def view : Samples T Z K →ₗ[K] Stack E U where
  toFun x t := if t.1.val ∈ c.slice then b t.1 (x (c.label ∅ t.1.val)) t.2 else 0
  map_add' x y := by funext t; by_cases a : t.1.val ∈ c.slice <;> simp [a]
  map_smul' d x := by funext t; by_cases a : t.1.val ∈ c.slice <;> simp [a]

def piece (J : Finset D) (f : Faces T) : Stack E U →ₗ[K] Stack E U where
  toFun x t := if c.label J t.1.val = f then x t else 0
  map_add' x y := by funext t; by_cases a : c.label J t.1.val = f <;> simp [a]
  map_smul' d x := by funext t; by_cases a : c.label J t.1.val = f <;> simp [a]

def unview (y : Stack E U) (t : Faces T) : Z → K :=
  if h : ∃ w : Site E, w.val ∈ c.slice ∧ c.label ∅ w.val = t then
    (b h.choose).symm (fun u => y (h.choose,u))
  else 0

variable {c}

omit [CharP K 2] in
theorem view_val (x : Samples T Z K) (w : Site E) (h : w.val ∈ c.slice) :
    (fun u => view c b x (w,u)) = b w (x (c.label ∅ w.val)) :=
  funext fun _ => ite_eq_left h

omit [CharP K 2] in
theorem view_full (s : c.Resolves) {y : Stack E U} (d : y ∈ On E U c.slice) :
    view c b (unview c b y) = y := by
  funext ⟨w,u⟩
  by_cases t : w.val ∈ c.slice
  · have h : ∃ v : Site E, v.val ∈ c.slice ∧ c.label ∅ v.val = c.label ∅ w.val := ⟨w,t,rfl⟩
    have e : h.choose = w := Subtype.ext (funext fun i =>
      s _ _ (site_in h.choose) _ (site_in w) h.choose_spec.1 t h.choose_spec.2 _ (Finset.notMem_empty i))
    rw [show view c b _ (w,u) = _ from congrFun (view_val b (unview c b y) w t) u,
      unview,dite_eq_left h,e,LinearEquiv.apply_symm_apply]
  exact (ite_eq_right t).trans (d w t u).symm

variable [IsDomain R]

omit [CharP K 2] [Field K] in
theorem above_iff {w : Site E} (t : w.val ∈ c.slice) (m : Star I z f) :
    aboveTop f (c.label ∅ w.val) ↔ c.label f.1ᶜ w.val = f := by
  refine ⟨fun h => Coordinates.chain t m h.2,fun e => ⟨by simp [Coordinates.label,addr],?_⟩⟩
  exact e ▸ Coordinates.follow (Finset.empty_subset _) c w.val

omit [CharP K 2] in
theorem view_cut (m : Star I z f) (x : Samples T Z K) :
    view c b (cut f x) = piece c f.1ᶜ f (view c b x) := by
  funext ⟨w,u⟩
  by_cases t : w.val ∈ c.slice
  · by_cases e : c.label f.1ᶜ w.val = f <;> simp [view,t,cut_apply,above_iff t m,piece,e]
  simp [view,piece,t]

omit [CharP K 2] in
theorem view_inj (m : Star I z f) {x y : Samples T Z K}
    (hx : cut f x = x) (hy : cut f y = y) (e : view c b x = view c b y) : x = y := by
  funext g
  by_cases h : aboveTop f g
  · obtain ⟨w,t,l⟩ := c.top (star.mpr ((star.mp m).trans h.2))
      (by rw [h.1,Finset.card_univ])
    apply (b w).injective
    have q := view_val b x w t
    rw [e,view_val b y w t,l] at q
    exact q.symm
  exact (congrFun hx.symm g).trans ((ite_eq_right h).trans
    ((ite_eq_right h).symm.trans (congrFun hy g)))

namespace Bundle
variable [Fintype (Faces T)] [DecidableEq (Faces T)] [Fintype Z]
    (B : Bundle T Z K) (c : Coordinates E I z) (b : Frame E Z U)

def col (a : B.binary.Label) :=
  view c b (expand (K:=K) (B.binary.load (Pi.single a 1) a.1))

omit [IsDomain R] in
theorem column_mem (a : B.binary.Label) :
    expand (K:=K) (B.binary.load (Pi.single a 1) a.1) ∈ B.space a.1 :=
  B.binary.in_space _ _

variable {c}

theorem location (a : B.binary.Label) (h : Star I z a.1) (w : Site E) (u : U)
    (n : B.col c b a (w,u) ≠ 0) : w.val ∈ c.slice ∧ c.label a.1.1ᶜ w.val = a.1 := by
  have r := view_cut (c:=c) b h (expand (K:=K) (B.binary.load (Pi.single a 1) a.1))
  rw [B.measured _ _ (B.column_mem a)] at r
  exact ⟨by by_contra e; exact n (ite_eq_right e),by
    by_contra e
    exact n ((congrFun r (w,u)).trans (ite_eq_right e))⟩

theorem focus (m : Star I z f) (e : f.1ᶜ = J) (x : B.binary.Label → K) :
    piece c J f (B.binary.system.render I z (B.col c b) x J) =
      view c b (B.binary.pack f x) := by
  simp only [System.render,System.colSum,Code.pack,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases d : f = a.1
  · subst f
    have q : B.binary.system.slot I z J a := ⟨m,e⟩
    rw [show B.binary.system.select I z J K x a = x a from ite_eq_left q]
    rw [col,← e,← view_cut b m,B.measured _ _ (B.column_mem _)]

  rw [B.binary.missing a f d]
  have g : expand (K:=K) (0 : Samples T Z Bit) = 0 := by funext; simp [expand]
  rw [g,map_zero,smul_zero]
  by_cases l : B.binary.system.slot I z J a
  · have r : piece c J f (B.col c b a) = 0 := by
      funext ⟨w,u⟩
      by_cases t : c.label J w.val = f
      · apply (ite_eq_left t).trans
        by_contra n
        have q := (B.location b a l.1 w u n).2
        have s : a.1.1ᶜ = J := l.2
        rw [s,t] at q
        contradiction
      exact ite_eq_right t
    rw [r,smul_zero]
  rw [System.Table.selected _ _ _ _ _ a l,zero_smul]

/-- Compare blockwise on one slice, including zero-valued blocks. -/
theorem by_face (j : J ⊆ Iᶜ) (x : B.binary.Label → K) {y : Stack E U}
    (h : y ∈ On E U c.slice)
    (eq : ∀ f, Star I z f → f.1ᶜ = J → view c b (B.binary.pack f x) = piece c J f y) :
    B.binary.system.render I z (B.col c b) x J = y := by
  funext ⟨w,u⟩
  by_cases t : w.val ∈ c.slice
  · have r := Coordinates.live j _ t
    have l := (B.focus (c:=c) b r (compl_compl J) x).trans (eq _ r (compl_compl J))
    simpa [piece] using congrFun l (w,u)
  rw [h w t u]
  simp only [System.render,System.colSum,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [show B.col c b a (w,u) = 0 from ite_eq_right t,mul_zero]

theorem independent (c : Coordinates E I z) (J : Finset D)
    (x y : B.binary.Label → K)
    (h : B.binary.system.supported I z J x) (g : B.binary.system.supported I z J y)
    (e : System.colSum (B.col c b) x = System.colSum (B.col c b) y) : x = y := by
  have keep (x : B.binary.Label → K) (h : B.binary.system.supported I z J x) :
      B.binary.system.select I z J K x = x := by
    funext a
    by_cases l : B.binary.system.slot I z J a
    · exact ite_eq_left l
    exact (ite_eq_right l).trans (h _ l).symm
  have r : B.binary.system.render I z (B.col c b) x J =
      B.binary.system.render I z (B.col c b) y J := by rw [System.render,System.render,keep _ h,keep _ g,e]
  funext a
  by_cases m : B.binary.system.slot I z J a
  · have l := B.focus (c:=c) b m.1 m.2 x
    rw [r,B.focus b m.1 m.2] at l
    have u : B.binary.pack a.1 x = B.binary.pack a.1 y := view_inj b m.1 (B.measured _ _ (B.pack_mem _ x)) (B.measured _ _ (B.pack_mem _ y)) l.symm
    have t := (B.binary.pack_spec (x-y) a.1).mp (by rw [map_sub,u,sub_self]) a rfl
    exact sub_eq_zero.mp t
  exact (h _ m).trans (g _ m).symm

theorem restrict (a : B.binary.Label) (m : Star I z a.1) (i : D) (t : i ∈ a.1.1ᶜ) :
    System.colSum (B.col c b)
      (B.binary.system.select I z ((a.1.1ᶜ).erase i) K (fun u => System.bit (B.binary.system.M u a))) =
      B.col c b a := by
  let J := (a.1.1ᶜ).erase i
  have j : J ⊆ Iᶜ := (Finset.erase_subset _ _).trans (Finset.compl_subset_compl.mpr m.1)
  refine B.by_face b j (fun u => System.bit (B.binary.system.M u a))
    (fun _ d _ => ite_eq_right d) ?_
  intro f s e
  by_cases h : Under a.1 f
  · have k : i ∈ f.1 := by
      by_contra u
      have q := Finset.mem_compl.mpr u
      rw [e] at q
      exact Finset.notMem_erase _ _ q
    have w : f.1.erase i = a.1.1 := by
      have v := congrArg (fun s : Finset D => sᶜ) e
      rw [compl_compl] at v
      rw [v]
      ext d
      by_cases r : d = i
      · subst d; simp [J,Finset.mem_compl.mp t]
      simp [J,r]
    have l : a.1 = side f i (bits a.1 i) := by
      rw [side,w]
      refine h.sub_eq.symm.trans (sub_frozen f h.1 (fun d hd n => ?_))
      have z : d = i := by by_contra u; rw [← w] at n; exact n (Finset.mem_erase.mpr ⟨u,hd⟩)
      subst d; rw [Function.update_self]
    rw [B.step a k l,view_cut b s,e,col]
  have o : B.binary.pack f (K:=K) (fun u => System.bit (B.binary.system.M u a)) = 0 := by
    apply (B.binary.pack_spec _ _).mpr
    intro u g
    have q : B.binary.system.M u a = 0 := by
      by_contra l
      exact h (g ▸ (show Under a.1 u.1 from B.binary.system.incidence l))
    rw [q,map_zero]
  rw [o,map_zero]
  funext ⟨w,u⟩
  by_cases q : c.label J w.val = f
  · symm
    apply (ite_eq_left q).trans
    by_contra n
    have v := (B.location b a m w u n).2
    exact h (by rw [← q,← v]; exact Coordinates.follow (Finset.erase_subset _ _) _ _)
  exact (ite_eq_right q).symm

/-- A local membership test, with no choice of bases on lower
faces, matrix identities, or numerical estimates. -/
def Matches (c : Coordinates E I z) (L : D → Submodule K (Stack E U)) :=
  ∀ f, Star I z f → ∀ x : Samples T Z K, cut f x = x →
    (x ∈ B.space f ↔ ∀ i ∈ f.1ᶜ, view c b x ∈ L i)

theorem span {L : D → Submodule K (Stack E U)} (s : c.Resolves) (h : B.Matches b c L)
    (flat : ∀ f, Star I z f → ∀ i ∈ f.1ᶜ, ∀ y ∈ L i, piece c f.1ᶜ f y ∈ L i)
    (j : J ⊆ Iᶜ) (y : Stack E U) (g : System.agrees c L J y) :
    ∃ x, B.binary.system.supported I z J x ∧ System.colSum (B.col c b) x = y := by
  have r (f : Faces T) : ∃ x : B.binary.Label → K, Star I z f → f.1ᶜ = J →
      B.binary.pack f x = cut f (unview c b y) := by
    by_cases t : Star I z f ∧ f.1ᶜ = J
    · have l : cut f (unview c b y) ∈ B.space f := by
        apply (h _ t.1 _ (by
          funext z; by_cases a : aboveTop f z <;> simp [cut_apply,a])).mpr
        intro i v
        rw [view_cut b t.1,view_full b s g.1]
        exact flat f t.1 i v _ (g.2 i (t.2 ▸ v))
      rw [← B.pack_all] at l
      obtain ⟨x,m⟩ := l
      exact ⟨x,fun _ _ => m⟩
    exact ⟨0,fun m n => (t ⟨m,n⟩).elim⟩
  choose v hv using r
  let w := fun a : B.binary.Label => v a.1 a
  refine ⟨_,System.Table.selected B.binary.system I z J w,?_⟩
  apply B.by_face b j w g.1
  intro f t e
  have q : B.binary.pack f w = B.binary.pack f (v f) :=
    B.binary.pack_congr _ (fun a l => by simp [w,l])
  rw [q,hv _ t e,view_cut b t,e,view_full b s g.1]

def table {L : D → Submodule K (Stack E U)} (s : c.Resolves) (h : B.Matches b c L)
    (flat : ∀ f, Star I z f → ∀ i ∈ f.1ᶜ, ∀ y ∈ L i, piece c f.1ᶜ f y ∈ L i) :
    System.Table B.binary.system c L where
  G := B.col c b
  localize := B.location b
  rows a m := (h _ m _ (B.measured _ _ (B.column_mem a))).mp (B.column_mem a)
  independent J _ := B.independent b c J
  span _ j := B.span b s h flat j
  restrict := B.restrict b

end Bundle

/-- Single-direction constraints live one step below the top.
All lower spaces are defined by intersections of their restrictions. -/
structure Constraints (T : Levels P S) (Z K : Type) [Field K] where
  space : Faces T → Submodule K (Samples T Z K)
  stable : ∀ f, Closed (space f)

namespace Constraints
variable (p : Constraints T Z K) {g : Faces T}

def cell (f : Faces T) : Submodule K (Samples T Z K) where
  carrier := {x | cut f x = x ∧ ∀ i ∈ f.1ᶜ, ∀ g, Under f g → g.1ᶜ = {i} → cut g x ∈ p.space g}
  zero_mem' := ⟨map_zero _,fun _ _ g _ _ => by rw [map_zero]; exact (p.space g).zero_mem⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨by rw [map_add,hx.1,hy.1],fun i h g l e => ?_⟩
    rw [map_add]
    exact (p.space g).add_mem (hx.2 i h g l e) (hy.2 i h g l e)
  smul_mem' := by
    intro b x h
    refine ⟨by rw [map_smul,h.1],fun i t g l e => ?_⟩
    rw [map_smul]
    exact (p.space g).smul_mem _ (h.2 i t g l e)

omit [CharP K 2] in
theorem nested (r : Under f g) (x : Samples T Z K) :
    cut g (cut f x) = cut g x := by
  funext y
  by_cases h : aboveTop g y
  · have e : aboveTop f y := ⟨h.1,r.trans h.2⟩
    simp [cut_apply,h,e]
  simp [cut_apply,h]

def bundle : Bundle T Z K where
  space := p.cell
  measured _ _ h := h.1
  puncture := by
    intro f g h x t
    refine ⟨nested (Under.refl g) _,fun i a u b e => ?_⟩
    rw [nested b]
    exact t.2 i (Finset.compl_subset_compl.mpr h.1 a) u (h.trans b) e
  stable := by
    intro f x t
    have e (g : Faces T) : cut g (fun i j => x i j * x i j) =
        (fun i j => cut g x i j * cut g x i j) := by
      funext i j; by_cases m : aboveTop g i <;> simp [cut_apply,m]
    refine ⟨by rw [e,t.1],fun i h g b d => ?_⟩
    rw [e]
    exact p.stable g _ (t.2 i h _ b d)

def OneAxis (b : Frame E Z U) (c : Coordinates E I z)
    (L : D → Submodule K (Stack E U)) :=
  ∀ i ∈ Iᶜ, ∀ f, Star I z f → f.1ᶜ = {i} → ∀ x : Samples T Z K, cut f x = x →
    (x ∈ p.space f ↔ view c b x ∈ L i)

variable [Fintype (Faces T)]

omit [CharP K 2] in
theorem along_fiber (b : Frame E Z U) {L : Submodule K (Stack E U)}
    {i : D} (m : Star I z f) (u : i ∈ f.1ᶜ)
    {x : Samples T Z K} (q : cut f x = x)
    (g : ∀ y, Under f y → y.1ᶜ = {i} → view c b (cut y x) ∈ L) :
    view c b x ∈ L := by
  let A := Finset.univ.filter fun y : Faces T => Under f y ∧ y.1ᶜ = {i}
  have e : view c b x = ∑ y ∈ A, view c b (cut y x) := by
    funext ⟨w,v⟩
    rw [Finset.sum_apply]
    have a (y) (h : y ∈ A) : view c b (cut y x) (w,v) =
        if c.label {i} w.val = y then view c b x (w,v) else 0 := by
      obtain ⟨h,l⟩ := (Finset.mem_filter.mp h).2
      rw [view_cut b (star.mpr ((star.mp m).trans h)),l]
      rfl
    rw [Finset.sum_congr rfl a]
    by_cases n : view c b x (w,v) = 0
    · simp [n]
    have k := view_cut (c:=c) b m x
    rw [q] at k
    have l : c.label f.1ᶜ w.val = f := by
      by_contra l
      exact n ((congrFun k (w,v)).trans (ite_eq_right l))
    have r : Under f (c.label {i} w.val) :=
      l ▸ Coordinates.follow (Finset.singleton_subset_iff.mpr u) c w.val
    have z : c.label {i} w.val ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,compl_compl _⟩
    simp [z]
  exact e.symm ▸ L.sum_mem fun y h =>
    g _ (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h).2.2

omit [CharP K 2] in
theorem recognize (b : Frame E Z U) {L : D → Submodule K (Stack E U)}
    (one : p.OneAxis b c L)
    (flat : ∀ f, Star I z f → ∀ i ∈ f.1ᶜ, ∀ y ∈ L i, piece c f.1ᶜ f y ∈ L i) :
    p.bundle.Matches b c L := by
  intro f m x q
  constructor
  · intro o i u
    apply along_fiber b m u q
    intro y r d
    exact (one _ (Finset.compl_subset_compl.mpr m.1 u) _ (star.mpr ((star.mp m).trans r))
      d _ (nested (Under.refl y) _)).mp (o.2 i u _ r d)
  intro o
  refine ⟨q,fun i t g r d => ?_⟩
  have s := star.mpr ((star.mp m).trans r)
  apply (one _ (Finset.compl_subset_compl.mpr m.1 t) _ s d _ (nested (Under.refl g) _)).mpr
  rw [view_cut b s]
  exact flat _ s _ (by rw [d]; simp) _ (o _ t)

end Constraints

open Grid.Tensor

omit [CharP K 2] [IsDomain R] in
theorem flat {V : D → Type} {L : Codes E V} {σ : U → K ≃+* K}
    (a : c.FlatLabels) (f : Faces T) (h : Star I z f) (i : D) (e : i ∈ f.1ᶜ)
    (y : Stack E (Labels V U)) (d : y ∈ families σ L i) :
    piece c f.1ᶜ f y ∈ families σ L i := by
  apply (by_lines σ _).mpr
  intro t
  have g : (σ t.2.2).symm ∘ line t i (piece c f.1ᶜ f y) =
      if c.label f.1ᶜ t.1.val = f then (σ t.2.2).symm ∘ line t i y else 0 := by
    funext b
    have q := (Coordinates.same a (Finset.compl_subset_compl.mpr h.1)
      (site_in (put t.1 i b.1)) (site_in t.1)
      (fun j n => Function.update_of_ne (by intro v; exact n (v.symm ▸ e)) _ _)).1
    rw [put_val] at q
    by_cases m : c.label f.1ᶜ t.1.val = f <;> simp [m,Tensor.line,piece,Tensor.replace,q]
  rw [g]
  split
  · exact (by_lines σ L).mp d t
  exact (L i).zero_mem

end Rational
end Shadow.Cube

namespace Grid.Jets
open Walk Shadow Shadow.Cube Shadow.Cube.Rational
open scoped Classical
variable {n m M ν : ℕ} {B : Base n m M ν} {c : B.Cover}
    {Z K U L : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (P : Constraints c.labels Z K)

abbrev Joint (n : ℕ) (L U : Type) (w e h : ℕ) :=
  Tensor.Labels (fun _ : Fin n => Labels L (2^e) h w) U

/-- One equality of subspaces for each one-axis neighbourhood in
a fixed frame. Every larger intersection is forced by these tests. -/
def Corners (σ : U → K ≃+* K) (L : Type) (w p e h : ℕ) :=
  ∀ I z, ∃ a : ∀ i, B.model.Letter i ≃ ↥(Sphere.grid B K i),
    ∃ b : Rational.Frame (Sphere.grid B K) Z (Joint n L U w e h),
    P.OneAxis b (Coordinates.ofLetters I z a)
      (Tensor.families σ (localCode B K L w p (2^e) h))

variable [Fintype (Faces c.labels)] [DecidableEq (Faces c.labels)] [Fintype Z]
    {σ : U → K ≃+* K} {w p e h : ℕ}

theorem tables (v : Corners P σ L w p e h) :
    IdentifiedOver P.bundle.binary.system σ L w p e h := by
  intro I z
  obtain ⟨a,b,q⟩ := v I z
  have m := Coordinates.flat_ofLetters a I z
  exact ⟨a,⟨P.bundle.table b (Coordinates.resolves _ rfl)
    (P.recognize b q (Rational.flat m)) (Rational.flat m)⟩⟩

end Grid.Jets

namespace Shadow.Cube.Rational
open Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {Z K U : Type} [Field K] {E : D → Finset K} {I J : Finset D}
    {z w : Flag T} {f : Faces T} {i : D}
    (a : ∀ i, P.Letter i ≃ ↥(E i)) (b : Frame E Z U)

omit [Field K] in
theorem grid_key (s : Site E) :
    key ∅ ((Coordinates.ofLetters I z a).atGrid s.val) = key ∅ z := by
  apply agree.mpr
  simp [Coordinates.ofLetters,site_in s]

variable [IsDomain R]

theorem vertex_view (m : Star I z f) {x : Samples T Z K} (h : cut f x = x) :
    view (Coordinates.ofLetters I z a) b x = view (Coordinates.ofLetters ∅ z a) b x := by
  funext ⟨s,u⟩
  have q : s.val ∈ (Coordinates.ofLetters ∅ z a).slice := grid_key a s
  have r : (Coordinates.ofLetters ∅ z a).label ∅ s.val =
      (Coordinates.ofLetters I z a).label ∅ s.val := rfl
  rw [show view (Coordinates.ofLetters ∅ z a) b x (s,u) = _ from congrFun (view_val b _ s q) u,r]
  let c := Coordinates.ofLetters I z a
  by_cases t : s.val ∈ c.slice
  · exact ite_eq_left t
  have e : ¬aboveTop f (c.label ∅ s.val) := by
    intro v
    have u := star.mpr ((star.mp m).trans v.2)
    exact t ((at_corner u).mp (fun i _ => congrFun (agree.mp (grid_key (I:=I) (z:=z) a s)).1 i))
  have l : x (c.label ∅ s.val) = 0 := (congrFun h.symm _).trans (ite_eq_right e)
  change view c b x (s,u) = b s (x (c.label ∅ s.val)) u
  rw [l,map_zero]
  exact ite_eq_right t

omit [Fintype D] in
/-- A test which respects the elementary changes of corner on a face
is independent of the chosen incident vertex. -/
theorem transport {P₀ : Flag T → Prop}
    (coarse : ∀ v u, key ∅ v = key ∅ u → P₀ v → P₀ u)
    (step : ∀ v, addr J v = f → ∀ i ∈ J, P₀ v → P₀ (flip i v))
    (x : addr J z = f) (y : addr J w = f) (p : P₀ z) : P₀ w := by
  suffices ∀ l : Finset D, ∀ z, addr J z = f →
      (∀ i ∈ J, z.1 i ≠ w.1 i → i ∈ l) → P₀ z → P₀ w from
    this J z x (fun _ h _ => h) p
  intro l
  induction l using Finset.induction_on with
  | empty =>
    intro z t h a
    have g := agree.mp (specified (t.trans y.symm)
      (fun i hi => by by_contra n; exact Finset.notMem_empty i (h i hi n)))
    exact coarse z w (agree.mpr ⟨g.1,g.2.1,by simp⟩) a
  | @insert i l n ih =>
    intro z t h a
    by_cases m : i ∈ J ∧ z.1 i ≠ w.1 i
    · refine ih (flip i z) ((addr_flip m.1 z).trans t) ?_ (step z t i m.1 a)
      intro j hj u
      by_cases e : j = i
      · subst j
        have r := m.2
        simp only [flip,Point.toggle,ite_true] at u
        cases l : z.1 i <;> cases k : w.1 i <;> simp [l,k] at u r
      exact (Finset.mem_insert.mp (h j hj (by simpa [flip,Point.toggle,e] using u))).resolve_left e
    refine ih z t (fun j hj u => ?_) a
    exact (Finset.mem_insert.mp (h j hj u)).resolve_left (fun e => m (e ▸ ⟨hj,u⟩))

/-- All dependence on moving levels is in the incidence data. The
within-symbol frame is chosen on the base at a fixed parity. -/
structure Atlas (P : Alphabet D R) (E : D → Finset K) (Z U : Type) where
  letters : (D → Bool) → ∀ i, P.Letter i ≃ ↥(E i)
  frame : (D → Bool) → Frame E Z U

namespace Atlas
variable (A : Atlas P E Z U) (L : D → Submodule K (Stack E U))

def read (z : Flag T) := view (Coordinates.ofLetters ∅ z (A.letters z.1)) (A.frame z.1)

def test (z : Flag T) (i : D) : Submodule K (Samples T Z K) :=
  (L i).comap (A.read z)

def raw (f : Faces T) : Submodule K (Samples T Z K) :=
  ⨅ i : D, ⨅ _ : f.1ᶜ = {i}, ⨅ z : Flag T, ⨅ _ : addr f.1 z = f, A.test L z i

omit [IsDomain R] in
theorem raw_iff (f : Faces T) (x : Samples T Z K) :
    x ∈ A.raw L f ↔ ∀ i, f.1ᶜ = {i} → ∀ z, addr f.1 z = f → A.read z x ∈ L i := by
  simp only [raw,Submodule.mem_iInf,test,Submodule.mem_comap]

omit [IsDomain R] in
theorem at_key (h : key ∅ z = key ∅ w) : A.read z = A.read w := by
  obtain ⟨d,r,_⟩ := agree.mp h
  apply LinearMap.ext
  intro x
  funext ⟨s,u⟩
  have m : s.val ∈ (Coordinates.ofLetters ∅ z (A.letters z.1)).slice :=
    grid_key _ s
  have n : s.val ∈ (Coordinates.ofLetters ∅ w (A.letters w.1)).slice :=
    grid_key _ s
  rw [read,read,show view _ _ _ (s,u) = _ from congrFun
    (view_val (A.frame z.1) x s m) u,show view _ _ _ (s,u) = _ from congrFun
    (view_val (A.frame w.1) x s n) u]
  simp [Coordinates.label,Coordinates.ofLetters,site_in s,d,r]

def Compatible (T : Levels P S) :=
  ∀ (z : Flag T) (i j : D), j ≠ i → ∀ x : Samples T Z K, cut (addr {i}ᶜ z) x = x →
    A.read z x ∈ L i → A.read (flip j z) x ∈ L i

def constraints (T : Levels P S) (h : ∀ (z : Flag T) i, Closed (A.test L z i)) :
    Constraints T Z K where
  space := A.raw L
  stable f x g := by
    apply (A.raw_iff _ _ _).mpr
    intro i e z v
    exact h z i _ ((A.raw_iff _ _ _).mp g i e z v)

theorem recognize (h : ∀ (z : Flag T) i, Closed (A.test L z i))
    (q : A.Compatible L T) (I : Finset D) (z : Flag T) :
    (A.constraints L T h).OneAxis (A.frame z.1)
      (Coordinates.ofLetters I z (A.letters z.1)) L := by
  intro i _ f m e x u
  obtain ⟨w,d,p⟩ := m.2
  have g : key ∅ w = key ∅ z := agree.mpr
    ⟨(agree.mp d).1,(agree.mp d).2.1,by simp⟩
  rw [vertex_view _ _ m u]
  change x ∈ A.raw L f ↔ A.read z x ∈ L i
  rw [A.raw_iff,← A.at_key g]
  refine ⟨fun v => v i e w p,fun v k b t y => ?_⟩
  have eq : k = i := Finset.singleton_injective (b.symm.trans e)
  subst k
  refine transport (P₀:=fun l => A.read l x ∈ L i)
    (fun _ _ a => by rw [A.at_key a]; exact id) ?_ p y v
  intro l r j hj hl
  have t : {i}ᶜ = f.1 := by rw [← e,compl_compl]
  refine q _ _ j ?_ _ ?_ hl
  · exact fun g => Finset.mem_compl.mp (show i ∈ f.1ᶜ by rw [e]; simp) (g ▸ hj)

  · rw [t,r,u]

end Atlas
end Shadow.Cube.Rational


/-! ## Simultaneous extension of a fixed finite alphabet

Use the distinct restrictions of automorphisms. Separating a
proper span of the value columns would contradict linear
independence of the corresponding multiplicative characters. -/
namespace Grid.Slots
open scoped Classical
variable {F K : Type} [Field F] [Field K] {U : Type}

/-- The choices are made once, before the moving levels. -/
structure Split (K U J : Type) [Field K] where
  σ : U → K ≃+* K
  coeff : J → K
  basis : Module.Basis J K (U → K)
  value : ∀ j u, basis j u = σ u (coeff j)

theorem span [Fintype U] (φ : U → F →* K) (h : Function.Injective φ) :
    Submodule.span K (Set.range (fun a : F => fun u => φ u a)) = ⊤ := by
  apply top_unique
  intro x _
  by_contra n
  obtain ⟨ψ,g,t⟩ := Submodule.exists_le_ker_of_notMem n
  let y := fun u => ψ (Pi.single u 1)
  have e : ∑ u, y u • (φ u : F → K) = 0 := by
    funext a
    have b := (Grid.duality ψ (fun u => φ u a)).trans
      (t (Submodule.subset_span (Set.mem_range_self a)))
    simpa [dotProduct,Finset.sum_apply,y] using b
  have z := linearIndependent_iff'.mp ((linearIndependent_monoidHom F K).comp φ h)
    Finset.univ y e
  apply g
  rw [← Grid.duality ψ]
  exact Finset.sum_eq_zero fun i hi => mul_eq_zero_of_left (z i hi) _

variable [Algebra (ZMod 2) F] [Algebra (ZMod 2) K]

def restriction (ι : F →+* K) (τ : K ≃+* K) : F →ₐ[ZMod 2] K where
  toRingHom := τ.toRingHom.comp ι
  commutes' a := by
    change τ (ι (algebraMap (ZMod 2) F a)) = _
    rcases Shadow.Cube.System.binary a with rfl | rfl <;> simp

abbrev Index (ι : F →+* K) := ↥(Set.range (restriction ι))

variable (ι : F →+* K)

def rep (j : Index ι) := j.property.choose

theorem rep_val (j : Index ι) (x : F) : rep ι j (ι x) = j.val x :=
  DFunLike.congr_fun j.property.choose_spec x

def hom (j : Index ι) : F →* K := j.val.toMonoidHom

theorem faithful : Function.Injective (hom ι) := by
  intro i j e
  exact Subtype.ext (AlgHom.ext fun a => DFunLike.congr_fun e a)

variable [Finite F]

theorem index_finite : Finite (Index ι) := by infer_instance

variable [Fintype (Index ι)]

def pool := Set.range fun a : F => fun u => hom ι u a

def chosen : Set (Index ι → K) := (exists_linearIndependent K (pool ι)).choose

omit [Fintype (Index ι)] in
theorem chosen_finite : (chosen ι).Finite :=
  (Set.finite_range _).subset (exists_linearIndependent K (pool ι)).choose_spec.1

def selectedBasis : Module.Basis ↥(chosen ι) K (Index ι → K) := by
  have b : LinearIndependent K (fun j : ↥(chosen ι) => j.val) :=
    (exists_linearIndependent K (pool ι)).choose_spec.2.2
  refine Module.Basis.mk b ?_
  have a : Set.range (fun j : ↥(chosen ι) => j.val) = chosen ι := by ext; simp
  rw [a,chosen,(exists_linearIndependent K (pool ι)).choose_spec.2.1,pool,span _ (faithful ι)]

def split : Split K (Index ι) ↥(chosen ι) where
  σ := rep ι
  coeff j := ι (((exists_linearIndependent K (pool ι)).choose_spec.1 j.property).choose)
  basis := selectedBasis ι
  value j u := by
    rw [rep_val,selectedBasis]
    erw [Module.Basis.mk_apply]
    have e := (exists_linearIndependent K (pool ι)).choose_spec.1 j.property
    exact (congrFun e.choose_spec u).symm

variable {J : Type}

def Split.Rational (d : Split K U J) (H : Set K) :=
  ∀ u, ∃ (v : U) (τ : K ≃+* K), (∀ x ∈ H, τ x = x) ∧ (∀ j, τ (d.coeff j) = d.coeff j) ∧
    ∀ x, (d.σ u).symm (x*x) = τ ((d.σ v).symm x)

variable [IsAlgClosed K] [CharP K 2]

omit [Finite F] in
theorem fixed : (split ι).Rational (Set.range ι) := by
  let := IsAlgClosed.perfectRing K 2
  let φ := frobeniusEquiv K 2
  intro u
  let v : Index ι := ⟨_,Set.mem_range_self ((rep ι u).trans φ.symm)⟩
  let τ := (rep ι v).trans (φ.trans (rep ι u).symm)
  have e (x : F) : τ (ι x) = ι x := by
    change (rep ι u).symm (φ (rep ι v (ι x))) = _
    rw [rep_val]
    change (rep ι u).symm (φ (φ.symm (rep ι u (ι x)))) = _
    simp
  refine ⟨v,τ,?_,fun _ => e _,?_⟩
  · rintro _ ⟨x,rfl⟩; exact e x
  intro x
  change (rep ι u).symm (x*x) = (rep ι u).symm (φ (rep ι v ((rep ι v).symm x)))
  rw [RingEquiv.apply_symm_apply]
  change _ = (rep ι u).symm (x^2)
  rw [sq]

/-- Finitely many coefficients determine a simultaneous alphabet.
The statement can keep any additional prescribed finite set. -/
theorem supplies [Algebra.IsAlgebraic (ZMod 2) K] (H : Set K) (small : H.Finite) :
    ∃ (U J : Type) (_ : Fintype U) (_ : Fintype J) (_ : Nonempty U)
      (d : Split K U J), d.Rational H := by
  let := small.to_subtype
  let F₀ := IntermediateField.adjoin (ZMod 2) H
  let : FiniteDimensional (ZMod 2) F₀ :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  let : Finite F₀ := Module.finite_of_finite (ZMod 2)
  let ι : F₀ →+* K := F₀.subtype
  let := index_finite ι
  let := Fintype.ofFinite (Index ι)
  refine ⟨Index ι,↥(chosen ι),inferInstance,(chosen_finite ι).fintype,
    ⟨⟨_,Set.mem_range_self (RingEquiv.refl K)⟩⟩,split ι,?_⟩
  intro u
  obtain ⟨v,τ,h,l,e⟩ := fixed ι u
  exact ⟨v,τ,fun x hx => h _ ⟨⟨x,IntermediateField.subset_adjoin _ _ hx⟩,rfl⟩,l,e⟩

end Grid.Slots

namespace Grid.Slots.Split
open scoped Classical
variable {U J K Z W : Type} [Field K] [Fintype J] (d : Split K U J)

def values (x : Z × J → K) (u : U) : Z → K :=
  fun z => (d.σ u).symm (d.basis.equivFun.symm (fun j => x (z,j)) u)

theorem formula (x : Z × J → K) (u : U) (z : Z) :
    d.values x u z = ∑ j, (d.σ u).symm (x (z,j)) * d.coeff j := by
  simp [values,Module.Basis.equivFun_symm_apply,Finset.sum_apply,d.value]

theorem values_add (x y : Z × J → K) (u : U) :
    d.values (x+y) u = d.values x u + d.values y u := by
  funext z; simp [formula,add_mul,Finset.sum_add_distrib]

theorem values_smul (c : K) (x : Z × J → K) (u : U) :
    d.values (c • x) u = (d.σ u).symm c • d.values x u := by
  funext z; simp [formula,Finset.mul_sum,mul_assoc]

def symbols (A : (Z → K) ≃ₗ[K] (W → K)) : (Z × J → K) ≃ₗ[K] (W × U → K) where
  toFun x t := d.σ t.2 (A (d.values x t.2) t.1)
  invFun y p := d.basis.equivFun (fun u => d.σ u
    (A.symm (fun w => (d.σ u).symm (y (w,u))) p.1)) p.2
  map_add' x y := by funext; simp [values_add]
  map_smul' c x := by funext; simp [values_smul]
  left_inv x := by
    funext ⟨z,j⟩
    simp only [RingEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    simp only [values,RingEquiv.apply_symm_apply]
    exact congrFun (d.basis.equivFun.apply_symm_apply (fun j => x (z,j))) j
  right_inv y := by
    funext ⟨w,u⟩
    have r : d.values (fun p : Z × J => d.basis.equivFun (fun v => d.σ v
        (A.symm (fun w => (d.σ v).symm (y (w,v))) p.1)) p.2) u =
        A.symm (fun w => (d.σ u).symm (y (w,u))) := by
      funext z
      change (d.σ u).symm (d.basis.equivFun.symm
        (d.basis.equivFun (fun v => d.σ v (A.symm (fun w => (d.σ v).symm (y (w,v))) z))) u) = _
      rw [LinearEquiv.symm_apply_apply,RingEquiv.symm_apply_apply]
    dsimp only
    rw [r,LinearEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]

theorem next_value {H : Set K} (h : d.Rational H) (u : U) :
    ∃ (v : U) (τ : K ≃+* K), (∀ x ∈ H, τ x = x) ∧
      ∀ x : Z × J → K, d.values (fun a => x a * x a) u = τ ∘ d.values x v := by
  obtain ⟨v,τ,g,b,e⟩ := h u
  refine ⟨v,τ,g,fun x => ?_⟩
  funext z
  simp [formula,map_sum,e,b]

end Grid.Slots.Split

namespace Shadow.Cube.Rational
open Grid Grid.Tensor
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {Z K U J : Type} [Field K] {E : D → Finset K} {V : D → Type}

abbrev Fields (P : Alphabet D R) (E : D → Finset K) (Z : Type) (V : D → Type) :=
  Atlas P E Z (∀ i, V i)

namespace Atlas

variable (A : Fields P E Z V) (L : Codes E V)

def evaluate (v : D → Bool) (i : D) (w : Site E) (t : ∀ i, V i) :
    Stack E Z →ₗ[K] Words E V i where
  toFun x b := A.frame v (put w i b.1) (fun a => x (put w i b.1,a)) (Function.update t i b.2)
  map_add' x y := by
    funext b
    simp only [Pi.add_apply]
    rw [← Pi.add_def, map_add]; rfl
  map_smul' c x := by
    funext b
    simp only [Pi.smul_apply,RingHom.id_apply]
    rw [← Pi.smul_def,map_smul]; rfl

def localRows (v : D → Bool) (i : D) : Submodule K (Stack E Z) :=
  ⨅ w, ⨅ t, (L i).comap (A.evaluate v i w t)

theorem accepts {v i} {x : Stack E Z} :
    x ∈ A.localRows L v i ↔ ∀ w t, A.evaluate v i w t x ∈ L i := by
  simp [localRows]

def labels (z : Flag T) (w : Site E) : Flag T :=
  (z.1,z.2.1,fun i => (A.letters z.1 i).symm (atAxis w i))

def detect (z : Flag T) (x : Samples T Z K) : Stack E Z :=
  fun t => x (addr Finset.univ (A.labels z t.1)) t.2

variable [Fintype J] (d : Slots.Split K U J)

def separated : Atlas P E (Z × J) (Labels V U) where
  letters := A.letters
  frame v w := d.symbols (A.frame v w)

def part (x : Samples T (Z × J) K) (u : U) : Samples T Z K :=
  fun f => d.values (x f) u

theorem evaluated (z : Flag T) (x : Samples T (Z × J) K)
    (w : Site E) (t : ∀ i, V i) (u : U) :
    (A.separated d).read z x (w,t,u) =
      d.σ u (A.frame z.1 w (part d x u (addr Finset.univ (A.labels z w))) t) := by
  have g : w.val ∈ (Coordinates.ofLetters ∅ z ((A.separated d).letters z.1)).slice := grid_key _ w
  unfold read
  rw [show view _ _ _ (w,t,u) = _ from congrFun
    (view_val ((A.separated d).frame z.1) x w g) (t,u)]
  simp only [Coordinates.label,Coordinates.ofLetters,dite_eq_left (site_in w)]
  simp only [Finset.compl_empty]
  rfl

theorem accepted (z : Flag T) (x : Samples T (Z × J) K) (i : D) :
    (A.separated d).read z x ∈ families d.σ L i ↔
      ∀ u, A.detect z (part d x u) ∈ A.localRows L z.1 i := by
  have e (w : Site E) (t : ∀ i, V i) (u : U) :
      (d.σ u).symm ∘ Tensor.line (w,t,u) i ((A.separated d).read z x) =
        A.evaluate z.1 i w t (A.detect z (part d x u)) := by
    funext b
    rw [Function.comp_apply,Tensor.line,Tensor.replace,evaluated,RingEquiv.symm_apply_apply]
    rfl
  rw [by_lines]
  constructor
  · intro h u
    apply (A.accepts L).mpr
    intro w t
    rw [← e]
    exact h (w,t,u)
  rintro h ⟨w,t,u⟩
  rw [e]
  exact (A.accepts L).mp (h u) w t

def Transports (T : Levels P S) :=
  ∀ z : Flag T, ∀ i j, j ≠ i → ∀ x : Samples T Z K, cut (addr {i}ᶜ z) x = x →
    A.detect z x ∈ A.localRows L z.1 i →
      A.detect (flip j z) x ∈ A.localRows L (flip j z).1 i

theorem transport_slots (r : A.Transports L T) :
    (A.separated d).Compatible (families d.σ L) T := by
  intro z i j n x h g
  rw [accepted] at g ⊢
  intro u
  refine r z i j n _ ?_ (g u)
  funext f a
  by_cases m : aboveTop (addr {i}ᶜ z) f
  · rw [cut_apply,ite_eq_left m]
  rw [cut_apply,ite_eq_right m]
  have t : x f = 0 := (congrFun h.symm f).trans (ite_eq_right m)
  simp [part,t,Slots.Split.formula]

/-- A finite list of raw scalar entries is enough. It is chosen
before any level groups or large cochain spaces are used. -/
def DefinedOn (H : Set K) :=
  ∀ (v : D → Bool) (i : D) (τ : K ≃+* K), (∀ x ∈ H, τ x = x) →
    ∀ y ∈ A.localRows L v i, τ ∘ y ∈ A.localRows L v i

theorem closed {H : Set K} (g : A.DefinedOn L H) (e : d.Rational H)
    (z : Flag T) (i : D) : Closed ((A.separated d).test (families d.σ L) z i) := by
  intro x h
  have m := (A.accepted L d z x i).mp h
  apply (A.accepted L d z _ i).mpr
  intro u
  obtain ⟨v,τ,r,k⟩ := d.next_value (Z:=Z) e u
  have q := g z.1 i τ r _ (m v)
  have l : A.detect z (part d (fun a b => x a b * x a b) u) =
      τ ∘ A.detect z (part d x v) := by
    funext t
    exact congrFun (k _) t.2
  rw [l]; exact q

variable [Fintype Z]

def entries : Set K :=
  Set.range fun p : Σ v : D → Bool, Σ i : D,
      Fin (Module.finrank K (A.localRows L v i)) × (Site E × Z) =>
    (Module.finBasis K (A.localRows L p.1 p.2.1) p.2.2.1).val p.2.2.2

theorem defined : A.DefinedOn L (A.entries L) := by
  intro v i τ h x hx
  let M := A.localRows L v i
  let B := Module.finBasis K M
  let y : M := ⟨x,hx⟩
  have e : τ ∘ x = ∑ j, τ (B.equivFun y j) • (B j).val := by
    funext w
    have q := congrArg (fun u : M => u.val w) (B.equivFun.symm_apply_apply y)
    have l (j) : τ ((B j).val w) = (B j).val w := h _ ⟨⟨v,i,j,w⟩,rfl⟩
    rw [Module.Basis.equivFun_symm_apply] at q
    change (∑ j, B.equivFun y j • B j).val w = x w at q
    simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul] at q ⊢
    simp only [Function.comp_apply,← q,map_sum,map_mul,l]
  rw [e]
  exact M.sum_mem fun i _ => M.smul_mem _ (B i).property

end Atlas
end Shadow.Cube.Rational

namespace Grid.Jets
open Walk Shadow Shadow.Cube Shadow.Cube.Rational
open scoped Classical
variable {n m M ν : ℕ} {B : Base n m M ν} {c : B.Cover}
    {Z K L U J : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {w p e h : ℕ} [Fintype J]

abbrev Scalar (B : Base n m M ν) (K L Z : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (w e h : ℕ) :=
  Fields B.model (Sphere.grid B K) Z (fun _ => Labels L (2^e) h w)

variable (A : Scalar B K L Z w e h)

def coefficients (p : ℕ) [Fintype Z] :=
  A.entries (localCode B K L w p (2^e) h)

def Moves (p : ℕ) (c : B.Cover) :=
  A.Transports (localCode B K L w p (2^e) h) c.labels

variable [Fintype Z] (d : Slots.Split K U J)

def fromAtlas (c : B.Cover) (r : d.Rational (coefficients A p)) :
    Constraints c.labels (Z × J) K :=
  (A.separated d).constraints (Tensor.families d.σ (localCode B K L w p (2^e) h))
    c.labels (A.closed _ d (A.defined _) r)

theorem allCorners (r : d.Rational (coefficients A p)) (m : Moves A p c) :
    Corners (fromAtlas A d c r) d.σ L w p e h := by
  intro I z
  exact ⟨A.letters z.1,(A.separated d).frame z.1,
    (A.separated d).recognize _ (A.closed _ d (A.defined _) r) (A.transport_slots _ d m) I z⟩

variable [Fintype (Faces c.labels)] [DecidableEq (Faces c.labels)]

def matrix (c : B.Cover) [Fintype (Faces c.labels)] [DecidableEq (Faces c.labels)]
    (r : d.Rational (coefficients A p)) :=
  (fromAtlas A d c r).bundle.binary.system

theorem compatible (r : d.Rational (coefficients A p)) (g : Moves A p c) :
    IdentifiedOver (matrix A d c r) d.σ L w p e h :=
  tables _ (allCorners A d r g)

theorem alphabet [Algebra (ZMod 2) K] [Algebra.IsAlgebraic (ZMod 2) K] (p : ℕ) :
    ∃ (U J : Type) (_ : Fintype U) (_ : Fintype J) (_ : Nonempty U)
      (d : Slots.Split K U J), d.Rational (coefficients A p) :=
  Slots.supplies _ (Set.finite_range _)

end Grid.Jets

namespace Shadow.Cube.Rational.Atlas
open Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {Z K : Type} [Field K] {E : D → Finset K} {V : D → Type}
    (A : Fields P E Z V) (L : Tensor.Codes E V)

def turn (v : D → Bool) {j : D} (a : P.Letter j) (w : Site E) : Site E :=
  let g (i : D) := A.letters v i (P.move (P.back a)
    ((A.letters (Point.toggle j v) i).symm (atAxis w i)))
  ⟨fun i => (g i).val,Fintype.mem_piFinset.mpr fun i => (g i).property⟩

def switched (v : D → Bool) {j : D} (a : P.Letter j) (x : Stack E Z) : Stack E Z :=
  fun t => if atAxis t.1 j = A.letters (Point.toggle j v) j (P.back a)
    then x (A.turn v a t.1,t.2) else 0

/-- The last geometric condition for recovery lives entirely on
the fixed parity base. No level group is present. -/
def BaseChange :=
  ∀ v i j, j ≠ i → ∀ a : P.Letter j, ∀ x ∈ A.localRows L v i,
    A.switched v a x ∈ A.localRows L (Point.toggle j v) i

variable [IsDomain R]

omit [IsDomain R] in
theorem at_step (z : Flag T) (j : D) (w : Site E)
    (h : atAxis w j = A.letters (Point.toggle j z.1) j (P.back (z.2.2 j))) :
    A.labels z (A.turn z.1 (z.2.2 j) w) = flip j (A.labels (flip j z) w) := by
  have q : (A.labels (flip j z) w).2.2 j = P.back (z.2.2 j) := by
    change (A.letters (Point.toggle j z.1) j).symm (atAxis w j) = _
    rw [h,Equiv.symm_apply_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact ((Shadow.bits j).symm_apply_apply z.1).symm
  · change z.2.1 = (z.2.1 * T.tag (z.2.2 j)) * T.tag ((A.labels (flip j z) w).2.2 j)
    rw [q,mul_assoc,T.step_back,mul_one]
  funext i
  change (A.letters z.1 i).symm (atAxis (A.turn z.1 (z.2.2 j) w) i) =
    P.move ((A.labels (flip j z) w).2.2 j) ((A.labels (flip j z) w).2.2 i)
  rw [q]
  exact Equiv.symm_apply_apply _ _

theorem switch_detect (z : Flag T) {i j : D} (n : j ≠ i)
    (x : Samples T Z K) (h : cut (addr {i}ᶜ z) x = x) :
    A.detect (flip j z) x = A.switched z.1 (z.2.2 j) (A.detect z x) := by
  funext ⟨w,u⟩
  have t : j ∈ ({i} : Finset D)ᶜ := by simpa using n
  unfold switched
  split
  · rename_i g
    simp only [detect,A.at_step z j w g,addr_flip (Finset.mem_univ _)]
  rename_i m
  let y := A.labels (flip j z) w
  have b : ¬aboveTop (addr {i}ᶜ z) (addr Finset.univ y) := by
    intro a
    obtain ⟨d,e,r⟩ := a.2.lift (addr_flip t z)
    have l := agree.mp e
    have v := agree.mp (specified (z:=d) (w:=y) (J:=Finset.univ) r
      (fun k _ => congrFun l.1 k))
    have s := (v.2.2 j (Finset.mem_univ _)).symm.trans (l.2.2 j t)
    apply m
    apply (A.letters (Point.toggle j z.1) j).symm.injective
    rw [Equiv.symm_apply_apply]
    exact s.trans (P.own _ _)
  exact congrFun ((congrFun h.symm (addr Finset.univ y)).trans (ite_eq_right b)) u

theorem moves (h : A.BaseChange L) : A.Transports L T := by
  intro z i j n x g t
  rw [A.switch_detect z n x g]
  exact h _ i j n _ _ t

end Shadow.Cube.Rational.Atlas

namespace Shadow.Cube.System
open Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {S : Type} {P : Alphabet D R} {T : Levels P S}
    {A : Type} [Fintype A] (C : System T A) [DecidableEq (Faces T)]
    {K U : Type} [Field K] [CharP K 2] [Fintype U] {E : D → Finset K}

theorem bound_face (f : Faces T) {z : Flag T} (t : addr f.1 z = f)
    {c : Coordinates E f.1 z} {R₀ : D → Submodule K (Stack E U)}
    (u : Table C c R₀) :
    (Finset.univ.filter fun i => C.face i = f).card ≤ Fintype.card (Site E × U) := by
  let S := Finset.univ.filter fun i => C.face i = f
  let put : (↥S → K) →ₗ[K] (A → K) :=
    { toFun := fun x i => if h : i ∈ S then x ⟨i,h⟩ else 0
      map_add' := by intro x y; funext i; by_cases k : i ∈ S <;> simp [k]
      map_smul' := by intro c x; funext i; by_cases k : i ∈ S <;> simp [k] }
  have live : Star f.1 z f := ⟨Finset.Subset.refl _,z,rfl,t⟩
  have v (x) : C.supported f.1 z f.1ᶜ (put x) := by
    intro i b
    apply dite_eq_right
    intro k
    exact b (by rw [System.slot,(Finset.mem_filter.mp k).2]; exact ⟨live,rfl⟩)
  have inj : Function.Injective ((System.colSum u.G).comp put) := by
    intro x y a
    have q := u.independent f.1ᶜ (Finset.Subset.refl _) (put x) (put y) (v x) (v y) a
    funext i
    simpa [put,i.property] using congrFun q i.val
  have b := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Grid.Stack,Module.finrank_pi,Fintype.card_coe,S] using b


end Shadow.Cube.System

namespace Grid.Jets
open Walk Shadow Shadow.Cube Shadow.Cube.Rational
open scoped Classical
variable {n m M ν : ℕ} {B : Base n m M ν} {c : B.Cover}
    {Z K L U J : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {w p e h : ℕ} [Fintype J] [Fintype Z] [Fintype L] [Fintype U]

def width (B : Base n m M ν) (K L U : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    [Fintype L] [Fintype U] (w e h : ℕ) :=
  Fintype.card (Site (Sphere.grid B K) × Joint n L U w e h)

variable (A : Scalar B K L Z w e h) (d : Slots.Split K U J)

def Cross (p : ℕ) :=
  A.BaseChange (localCode B K L w p (2^e) h)

variable [∀ i, Fintype (B.model.Letter i)]

/-- From one finite base test, obtain both valid rows, all four
local maps and a uniform block bound on any of the moving levels. -/
theorem on_cover (c : B.Cover) [Fintype (Faces c.labels)] [DecidableEq (Faces c.labels)]
    [Fintype c.labels.Group] (r : d.Rational (coefficients A p)) (q : Cross A p)
    (odd : Odd M) (g : 8*Scale.mixing n ≤ M) (grade : 0 < w ∧ w ≤ 2)
    (prof : 2^e ≤ p ∧ 4*p ≤ 2^ν) (hh : h ≤ 2^e) :
    let C := matrix A d c r
    C.Bounded (width B K L U w e h) ∧ ∃ s : C.row.Local (Scale.loss n ν),
      C.row.Valid (Scale.loss n ν) ∧
      (Kernel.row (C.stair s) (C.charts s)).Valid (Scale.loss n ν) := by
  let C := matrix A d c r
  have u := compatible (c:=c) A d r (A.moves _ q)
  refine ⟨?_,overField C odd g grade prof hh u⟩
  intro f
  obtain ⟨z,t⟩ := Cube.at_address f
  obtain ⟨_,⟨b⟩⟩ := u f.1 z
  exact C.bound_face f t b

end Grid.Jets

/-! Top symbols in changing vertex charts. The change of fibre
coordinates may shear all the transverse labels by the label of the
edge crossed. The jet changes are tensor products, independent of
those labels. We keep both actions on the very same top symbol. -/
namespace Grid.Product
open scoped Classical
variable [DecidableEq D] [Fintype D] {K V L W : Type} [Field K] [Fintype V] [DecidableEq V]

abbrev Auto (V K : Type) [Field K] := (V → K) ≃ₗ[K] (V → K)

def bundle (m : D → Matrix V V K) : Matrix (D → V) (D → V) K :=
  Matrix.of fun u v => ∏ i, m i (u i) (v i)

omit [DecidableEq D] [Fintype V] in
theorem bundle_one : bundle (fun _ : D => (1 : Matrix V V K)) = 1 := by
  ext s t
  rw [bundle,Matrix.of_apply,Matrix.one_apply]
  by_cases h : s = t
  · subst t; simp
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

omit [DecidableEq V] in
theorem bundle_mul (m n : D → Matrix V V K) :
    bundle (fun i => m i * n i) = bundle m * bundle n := by
  ext s t
  simp only [bundle,Matrix.mul_apply,Matrix.of_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

def mat (f : Auto V K) := LinearMap.toMatrix' f.toLinearMap

theorem mat_comp (f g : Auto V K) : mat (f.trans g) = mat g * mat f :=
  LinearMap.toMatrix'_comp _ _

theorem mat_cancel (f : Auto V K) : mat f.symm * mat f = 1 := by
  rw [← mat_comp,LinearEquiv.self_trans_symm]
  exact LinearMap.toMatrix'_id

def lift (f : D → Auto V K) : Auto (D → V) K :=
  LinearEquiv.ofLinearMap (Matrix.toLin' (bundle fun i => mat (f i)))
    (Matrix.toLin' (bundle fun i => mat (f i).symm))
    (by
      apply LinearMap.toMatrix'.injective
      rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_toLin',
        ← bundle_mul,LinearMap.toMatrix'_id]
      simp only [show ∀ a : Auto V K, mat a * mat a.symm = 1 from
        fun a => mat_cancel a.symm,bundle_one])
    (by
      apply LinearMap.toMatrix'.injective
      rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_toLin',
        ← bundle_mul,LinearMap.toMatrix'_id]
      simp only [mat_cancel,bundle_one])

theorem mat_lift (f : D → Auto V K) :
    mat (lift f) = bundle (fun i => mat (f i)) :=
  LinearMap.toMatrix'_toLin' _

theorem lift_trans (f g : D → Auto V K) :
    lift (fun i => (f i).trans (g i)) = (lift f).trans (lift g) := by
  have h : mat (lift (fun i => (f i).trans (g i))) = mat ((lift f).trans (lift g)) := by
    simp only [mat_comp,mat_lift,bundle_mul]
  exact LinearEquiv.toLinearMap_injective (LinearMap.toMatrix'.injective h)

theorem expand (f : D → Auto V K) (x : (D → V) → K) (u : D → V) :
    lift f x u = ∑ t : D → V, (∏ i, mat (f i) (u i) (t i)) * x t := by
  have p := LinearMap.toMatrix'_mulVec (lift f).toLinearMap x
  rw [show LinearMap.toMatrix' (lift f).toLinearMap = _ from mat_lift f] at p
  exact (congrFun p u).symm

omit [Field K] in
theorem by_axis (i : D) (a : V) {M : Type} [AddCommMonoid M] (f : (D → V) → M) :
    ∑ t, f t = ∑ t : D → V with t i = a, ∑ u, f (Function.update t i u) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun t _ => Function.update t.1 i t.2)
    (fun t _ => (Function.update t i a,t i)) (by intros; simp) (by intros; simp) ?_ ?_ ?_
  · rintro ⟨t,u⟩ h
    have ht : t i = a := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
    simp [← ht]
  · intro t _; simp
  · intros; rfl

theorem across (i : D) (f : D → Auto V K) (x : (D → V) → K) (t : D → V) (b : V) :
    lift f x (Function.update t i b) =
      ∑ r : D → V with r i = t i,
        (∏ k ∈ Finset.univ.erase i, mat (f k) (t k) (r k)) *
          f i (fun u => x (Function.update r i u)) b := by
  rw [expand,by_axis i (t i)]
  refine Finset.sum_congr rfl fun r _ => ?_
  let y := fun u => x (Function.update r i u)
  have p := LinearMap.toMatrix'_mulVec (f i).toLinearMap y
  change mat (f i) *ᵥ y = f i y at p
  rw [show f i (fun u => x (Function.update r i u)) b =
    ∑ u, mat (f i) b u * x (Function.update r i u) from (congrFun p b).symm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self,Function.update_self,
    mul_assoc]
  congr 1
  exact Finset.prod_congr rfl fun k h => by simp only [Function.update_of_ne (Finset.mem_erase.mp h).1]

abbrev Raw (D L V : Type) := (D → L) × (D → V)

/-- Reassemble the two factors only at the chart boundary. -/
def frame (p : W ≃ L × V) (l : Equiv.Perm (D → L)) (f : D → Auto V K) :
    (Raw D L V → K) ≃ₗ[K] ((D → W) → K) where
  toFun x t := lift f (fun u => x (l (fun i => (p (t i)).1),u)) (fun i => (p (t i)).2)
  invFun y a := (lift f).symm (fun t => y (fun i => p.symm ((l.symm a.1) i,t i))) a.2
  left_inv x := by
    funext a
    simp
    exact congrFun ((lift f).symm_apply_apply (fun u => x (a.1,u))) a.2
  right_inv y := by
    funext t
    simp
  map_add' x y := by
    funext t
    simp only [Pi.add_apply,← Pi.add_def,map_add]
  map_smul' c x := by
    funext t
    simp only [Pi.smul_apply,RingHom.id_apply,← Pi.smul_def,map_smul]

end Grid.Product

namespace Grid.Product
open Shadow.Cube.Rational
open scoped Classical
variable [DecidableEq D] [Fintype D] {K V L W : Type} [Field K] {E : D → Finset K}
    {P : Alphabet D R}

structure Fibre (D L : Type) [DecidableEq D] where
  key : (D → Bool) → Equiv.Perm (D → L)
  shear : ∀ v i j, j ≠ i → ∀ r : D → L, ∃ s : D → L, ∃ e : Equiv.Perm L, ∀ a,
    key (Point.toggle j v) (Function.update r i a) = key v (Function.update s i (e a))

/-- A one-dimensional change is specified on the receiving letter.
The independent frames need agree on the one slice that moves. -/
structure Plan (P : Alphabet D R) (E : D → Finset K) (V : Type) [DecidableEq D] where
  mark : (D → Bool) → ∀ i, P.Letter i ≃ ↥(E i)
  basis : (D → Bool) → (∀ i, P.Letter i) → D → Auto V K
  step : (D → Bool) → ∀ j, P.Letter j → ∀ i, P.Letter i → Auto V K
  along : ∀ v j (a : P.Letter j) (b : ∀ i, P.Letter i), b j = P.back a → ∀ i,
    basis (Point.toggle j v) b i =
      (basis v (fun k => P.move (P.back a) (b k)) i).trans (step v j a i (b i))

namespace Plan
variable (A : Plan P E V) (p : W ≃ L × V) (F : Fibre D L)

def fromGrid (v : D → Bool) (z : Site E) := fun i => (A.mark v i).symm (atAxis z i)

def prev (v : D → Bool) {j : D} (a : P.Letter j) (i : D) (u : ↥(E i)) : ↥(E i) :=
  A.mark v i (P.move (P.back a) ((A.mark (Point.toggle j v) i).symm u))

def change (v : D → Bool) {j : D} (a : P.Letter j) (i : D) (u : ↥(E i)) : Auto V K :=
  A.step v j a i ((A.mark (Point.toggle j v) i).symm u)

def onLine (v : D → Bool) {j : D} (a : P.Letter j) (i : D) (e : Equiv.Perm L)
    (x : ↥(E i) × W → K) : ↥(E i) × W → K :=
  fun q => A.change v a i q.1
    (fun u => x (A.prev v a i q.1,p.symm (e (p q.2).1,u))) (p q.2).2

def Stable (C : Tensor.Codes E (fun _ => W)) :=
  ∀ v i j, j ≠ i → ∀ (a : P.Letter j) (e : Equiv.Perm L) (x : ↥(E i) × W → K),
    x ∈ C i → A.onLine p v a i e x ∈ C i

variable [Fintype V]

def atlas : Fields P E (Raw D L V) (fun _ => W) where
  letters := A.mark
  frame v w := frame p (F.key v) (A.basis v (A.fromGrid v w))

theorem read_turn (v : D → Bool) {j : D} (a : P.Letter j) (w : Site E) (i : D) :
    atAxis ((A.atlas p F).turn v a w) i = A.prev v a i (atAxis w i) := rfl

theorem turn_put (v : D → Bool) {j : D} (a : P.Letter j) (w : Site E) (i : D) (y : ↥(E i)) :
    (A.atlas p F).turn v a (put w i y) =
      put ((A.atlas p F).turn v a w) i (A.prev v a i y) := by
  apply Subtype.ext
  funext k
  change (atAxis ((A.atlas p F).turn v a (put w i y)) k).val =
    (atAxis (put ((A.atlas p F).turn v a w) i (A.prev v a i y)) k).val
  by_cases h : k = i
  · subst k; simp only [read_turn,atAxis_put]
  have q (w : Site E) (y : ↥(E i)) : atAxis (put w i y) k = atAxis w k :=
    Subtype.ext (Function.update_of_ne h _ _)
  rw [read_turn,q,q,read_turn]

theorem jump (v : D → Bool) {j : D} (a : P.Letter j) (w : Site E)
    (live : atAxis w j = A.mark (Point.toggle j v) j (P.back a)) :
    lift (A.basis (Point.toggle j v) (A.fromGrid (Point.toggle j v) w)) =
      (lift (A.basis v (A.fromGrid v ((A.atlas p F).turn v a w)))).trans
        (lift fun k => A.change v a k (atAxis w k)) := by
  rw [← lift_trans]
  congr 1
  funext k
  rw [A.along _ j a _ (by simp [fromGrid,live])]
  have r : A.fromGrid v ((A.atlas p F).turn v a w) =
      fun k => P.move (P.back a) (A.fromGrid (Point.toggle j v) w k) := by
    funext u
    rw [fromGrid,read_turn,prev,Equiv.symm_apply_apply]; rfl
  rw [r]; rfl

def assemble (p : W ≃ L × V) (s : D → L) (r : D → V) := fun k => p.symm (s k,r k)

def value (v : D → Bool) (w : Site E) (x : Stack E (Raw D L V)) (s : D → L) :=
  lift (A.basis v (A.fromGrid v w)) (fun u => x (w,F.key v s,u))

theorem line_value (v : D → Bool) (i : D) (w : Site E) (x : Stack E (Raw D L V))
    (s : D → L) (r : D → V) (z : ↥(E i)) (b : W) :
    (A.atlas p F).evaluate v i w (assemble p s r) x (z,b) =
      A.value F v (put w i z) x (Function.update s i (p b).1) (Function.update r i (p b).2) := by
  have q : (fun k => (p (Function.update (assemble p s r) i b k)).1) =
      Function.update s i (p b).1 := by
    funext k
    by_cases h : k = i <;> simp [assemble,h]
  have g : (fun k => (p (Function.update (assemble p s r) i b k)).2) =
      Function.update r i (p b).2 := by
    funext k
    by_cases h : k = i <;> simp [assemble,h]
  change A.value F v (put w i z) x (fun k => (p (Function.update (assemble p s r) i b k)).1)
    (fun k => (p (Function.update (assemble p s r) i b k)).2) = _
  rw [q,g]

theorem value_jump (v : D → Bool) {j : D} (a : P.Letter j) (w : Site E)
    (live : atAxis w j = A.mark (Point.toggle j v) j (P.back a))
    (x : Stack E (Raw D L V)) (l s : D → L)
    (eq : F.key (Point.toggle j v) l = F.key v s) :
    A.value F (Point.toggle j v) w ((A.atlas p F).switched v a x) l =
    lift (fun k => A.change v a k (atAxis w k))
      (A.value F v ((A.atlas p F).turn v a w) x s) := by
  rw [value,A.jump p F v a w live,LinearEquiv.trans_apply,eq]
  have q : (fun u => (A.atlas p F).switched v a x (w,F.key v s,u)) =
      (fun u => x ((A.atlas p F).turn v a w,F.key v s,u)) := by
    funext u
    exact ite_eq_left live
  rw [q]; rfl

theorem changed (v : D → Bool) {i j : D} (n : j ≠ i) (a : P.Letter j)
    (w : Site E) (live : atAxis w j = A.mark (Point.toggle j v) j (P.back a))
    (x : Stack E (Raw D L V)) (l s : D → L) (e : Equiv.Perm L)
    (shift : ∀ b, F.key (Point.toggle j v) (Function.update l i b) =
      F.key v (Function.update s i (e b))) (t : D → V) :
    (A.atlas p F).evaluate (Point.toggle j v) i w (assemble p l t)
      ((A.atlas p F).switched v a x) =
    ∑ r : D → V with r i = t i,
      (∏ k ∈ Finset.univ.erase i, mat (A.change v a k (atAxis w k)) (t k) (r k)) •
      A.onLine p v a i e
        ((A.atlas p F).evaluate v i ((A.atlas p F).turn v a w) (assemble p s r) x) := by
  funext ⟨z,b⟩
  have off (k) (h : k ≠ i) : atAxis (put w i z) k = atAxis w k :=
    Subtype.ext (Function.update_of_ne h _ _)
  have hit := (off j n).trans live
  rw [A.line_value,A.value_jump p F v a (put w i z) hit x _ _ (shift _),across]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,onLine,A.line_value,p.apply_symm_apply,
    A.turn_put,atAxis_put]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg (· * _) (Finset.prod_congr rfl fun k hk => by
    rw [off k (Finset.mem_erase.mp hk).1])

theorem cross (C : Tensor.Codes E (fun _ => W)) (h : A.Stable p C) :
    (A.atlas p F).BaseChange C := by
  intro v i j n a x hx
  rw [Atlas.accepts] at hx ⊢
  intro w u
  let l := fun k => (p (u k)).1
  let t := fun k => (p (u k)).2
  by_cases live : atAxis w j = A.mark (Point.toggle j v) j (P.back a)
  · obtain ⟨s,e,shift⟩ := F.shear v i j n l
    have eq : u = assemble p l t := by funext k; simp [assemble,l,t]
    rw [eq,A.changed p F v n a w live x l s e shift t]
    exact (C i).sum_mem fun r _ => (C i).smul_mem _ (h v i j n a e _ (hx _ _))
  have eq : (A.atlas p F).evaluate (Point.toggle j v) i w u
      ((A.atlas p F).switched v a x) = 0 := by
    funext ⟨z,b⟩
    have q : atAxis (put w i z) j = atAxis w j := Subtype.ext (Function.update_of_ne n _ _)
    have g : (fun y => (A.atlas p F).switched v a x (put w i z,y)) = 0 := by
      funext y; simp only [Atlas.switched,q,show (A.atlas p F).letters = A.mark from rfl,
        ite_eq_right live,Pi.zero_apply]
    change (A.atlas p F).frame _ _ (fun y =>
      (A.atlas p F).switched v a x (put w i z,y)) (Function.update u i b) = 0
    rw [g,map_zero]; rfl
  rw [eq]; exact (C i).zero_mem

end Plan
end Grid.Product

namespace Grid.Product.Fibre
variable {n : ℕ} {L : Type} [AddCommGroup L]

def prior (x : Fin n → L) (i : Fin n) : L :=
  if h : 0 < i.val then x ⟨i.val-1,by omega⟩ else 0

def left (v : Fin n → Bool) (r : Fin n → L) (i : Fin n) := if v i then r i else 0

def right (v : Fin n → Bool) (r : Fin n → L) (i : Fin n) := if v i then 0 else r i

def index (x y : Fin n → L) := y - x - prior y

theorem orbit (x y x' y' : Fin n → L) :
    index x y = index x' y' ↔ ∃ g : Fin n → L, x' = x + (g - prior g) ∧ y' = y + g := by
  have sub (a b : Fin n → L) : prior (a-b) = prior a - prior b := by
    funext i; simp only [prior,Pi.sub_apply]; split <;> simp
  constructor
  · intro h
    refine ⟨y'-y,?_,by abel⟩
    unfold index at h
    rw [sub]
    calc
      _ = -(y'-x'-prior y') + (y'-prior y') := by abel
      _ = _ := by rw [← h]; abel
  rintro ⟨g,rfl,rfl⟩
  have add : prior (y+g) = prior y + prior g := by
    funext i; simp only [prior,Pi.add_apply]; split <;> simp
  rw [index,index,add]; abel

def label (v : Fin n → Bool) (r : Fin n → L) := index (left v r) (right v r)

theorem label_inj (v : Fin n → Bool) : Function.Injective (label (L:=L) v) := by
  intro r s h
  funext i
  induction i using WellFounded.induction (measure (fun i : Fin n => i.val)).wf with
  | h i ih =>
    have q : prior (right v r) i = prior (right v s) i := by
      unfold prior
      split
      · have h₀ : r ⟨i.val-1,by omega⟩ = s ⟨i.val-1,by omega⟩ :=
          ih _ (show i.val-1 < i.val by omega)
        rw [right,right,h₀]
      rfl
    have g := congrFun h i
    simp only [label,index,Pi.sub_apply,q,sub_left_inj] at g
    cases b : v i <;> simpa [left,right,b] using g

variable [Fintype L]

def labels (v : Fin n → Bool) : Equiv.Perm (Fin n → L) :=
  Equiv.ofBijective (label v) (Finite.injective_iff_bijective.mp (label_inj v))

omit [Fintype L] in
/-- The key changes by the same increment on any axis whose
parity did not change, including the two neighbours of a toggle. -/
theorem difference (v v' : Fin n → Bool) (r s : Fin n → L) (i : Fin n)
    (h : v' i = v i) (a b : L) (d : a - r i = b - s i) :
    label v' (Function.update r i a) - label v' r =
      label v (Function.update s i b) - label v s := by
  have x : left v' (Function.update r i a) - left v' r =
      left v (Function.update s i b) - left v s := by
    funext k
    by_cases e : k = i
    · subst k; cases g : v i <;> simp [left,h,g,d]
    simp [left,Function.update_of_ne e]
  have y : right v' (Function.update r i a) - right v' r =
      right v (Function.update s i b) - right v s := by
    funext k
    by_cases e : k = i
    · subst k; cases g : v i <;> simp [right,h,g,d]
    simp [right,Function.update_of_ne e]
  have sub (w : Fin n → Bool) (t t' : Fin n → L) :
      label w t - label w t' = index (left w t-left w t') (right w t-right w t') := by
    have q (c d : Fin n → L) : prior (c-d) = prior c - prior d := by
      funext k; simp only [prior,Pi.sub_apply]; split <;> simp
    unfold label index
    rw [q]; abel
  rw [sub,sub,x,y]

def cyclic (n : ℕ) (L : Type) [AddCommGroup L] [Fintype L] : Fibre (Fin n) L where
  key := labels
  shear v i j n r := by
    let s := (labels v).symm (labels (Point.toggle j v) r)
    refine ⟨s,Equiv.addRight (s i - r i),fun a => ?_⟩
    have c : label v s = label (Point.toggle j v) r :=
      (labels v).apply_symm_apply _
    have q := difference v (Point.toggle j v) r s i (by simp [Point.toggle,n.symm])
      a (a + (s i - r i)) (by abel)
    rw [c] at q
    exact sub_left_inj.mp q

end Grid.Product.Fibre
