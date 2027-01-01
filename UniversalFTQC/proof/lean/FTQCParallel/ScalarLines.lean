module

public import FTQCParallel.Chambers

/-! # Scalar transports at the walking places

The endpoints of a singular letter give two vectors over its own residue
field. Reversing the letter interchanges those vectors. A square with a
different direction transports both by normalized adjugates. This also
controls the relative scale between the two parity charts.
-/

@[expose] public section
noncomputable section
namespace FTQC.Lines

open Geometry Chambers Matrix Scalar.Density
open scoped Classical BigOperators

section Frame
variable {F : Type} [Field F]

abbrev Vec (F : Type) := F × F

def frame (v w : Vec F) : Two F :=
  !![v.1*w.2, v.1*w.1; v.2*w.2, v.2*w.1]

def push (A : Two F) (v : Vec F) : Vec F :=
  (A 0 0 * v.1 + A 0 1 * v.2,A 1 0 * v.1 + A 1 1 * v.2)

@[simp] theorem push_one (v : Vec F) : push 1 v = v := by
  simp [push]

theorem push_mul (A B : Two F) (v : Vec F) : push (A*B) v = push A (push B v) := by
  ext <;> simp [push,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem push_scale (A : Two F) (r : F) (v : Vec F) : push A (r • v) = r • push A v := by
  ext <;> simp [push] <;> ring

theorem frame_unique {v w z : Vec F} (n : v ≠ 0) (h : frame v w = frame v z) : w = z := by
  by_cases e : v.1 = 0
  · have u : v.2 ≠ 0 := fun f => n (Prod.ext e f)
    exact Prod.ext (mul_left_cancel₀ u (congrArg (fun M : Two F => M 1 1) h))
      (mul_left_cancel₀ u (congrArg (fun M : Two F => M 1 0) h))
  exact Prod.ext (mul_left_cancel₀ e (congrArg (fun M : Two F => M 0 1) h))
    (mul_left_cancel₀ e (congrArg (fun M : Two F => M 0 0) h))

theorem frame_left {v w : Vec F} (n : frame v w ≠ 0) : v ≠ 0 := by
  rintro rfl
  apply n
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame]

def ray : Option F → Vec F
  | none => (0,1)
  | some x => (1,x)

theorem ray_of_column {x : Option F} {A : Two F} (e : Same A (column x)) :
    ∃ w, A = frame (ray x) w := by
  obtain ⟨B,hB⟩ := e.1
  refine ⟨(B 0 1,B 0 0),?_⟩
  rw [hB]
  ext i j
  cases x <;> fin_cases i <;> fin_cases j <;>
    simp [column,ray,frame,Matrix.mul_apply,Fin.sum_univ_two]

theorem frame_proportional {v w z u : Vec F} (n : frame v w ≠ 0)
    (e : frame v w = frame z u) : ∃ r : Fˣ, v = (r:F) • z ∧ w = (↑r⁻¹:F) • u := by
  have hv := frame_left n
  have hw : w ≠ 0 := by
    rintro rfl
    apply n
    ext i j
    fin_cases i <;> fin_cases j <;> simp [frame]
  have obtain_ratio : ∃ a b : F, a ≠ 0 ∧ a • v = b • z := by
    by_cases f : w.1 = 0
    · exact ⟨w.2,u.2,fun h => hw (Prod.ext f h),
        Prod.ext (by simpa only [Prod.smul_fst,smul_eq_mul,mul_comm w.2,mul_comm u.2]
          using (show v.1*w.2 = z.1*u.2 from congrArg (fun M : Two F => M 0 0) e))
          (by simpa only [Prod.smul_snd,smul_eq_mul,mul_comm w.2,mul_comm u.2]
          using (show v.2*w.2 = z.2*u.2 from congrArg (fun M : Two F => M 1 0) e))⟩
    exact ⟨w.1,u.1,f,
      Prod.ext (by simpa only [Prod.smul_fst,smul_eq_mul,mul_comm w.1,mul_comm u.1]
        using (show v.1*w.1 = z.1*u.1 from congrArg (fun M : Two F => M 0 1) e))
        (by simpa only [Prod.smul_snd,smul_eq_mul,mul_comm w.1,mul_comm u.1]
        using (show v.2*w.1 = z.2*u.1 from congrArg (fun M : Two F => M 1 1) e))⟩
  obtain ⟨a,b,ha,he⟩ := obtain_ratio
  have hb : b ≠ 0 := by
    intro h
    rw [h,zero_smul] at he
    exact hv ((smul_eq_zero.mp he).resolve_left ha)
  let r := Units.mk0 (a⁻¹*b) (mul_ne_zero (inv_ne_zero ha) hb)
  have vr : v = (r:F) • z := by
    change v = (a⁻¹*b) • z
    rw [mul_smul,← he,inv_smul_smul₀ ha]
  refine ⟨r,vr,frame_unique hv (e.trans ?_)⟩
  rw [vr]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame] <;> field_simp

variable [CharP F 2]

theorem frame_adj (v w : Vec F) : (frame v w).adjugate = frame w v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame,Matrix.adjugate_fin_two,CharTwo.neg_eq,mul_comm]

theorem frame_push (A B : Two F) (v w : Vec F) :
    frame (push A v) (push B w) = A * frame v w * B.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame,push,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two,CharTwo.neg_eq] <;> ring

end Frame

variable {D R : Type} [CommRing R] {i j k : D} (P : Alphabet D R)

structure Decor (P : Alphabet D R) (i : D) where
  letter : P.Letter i
  v : Vec (P.k i)
  w : Vec (P.k i)
  form : P.atPrime i letter.val = frame v w

namespace Decor
variable {P} (a : Decor P i)

theorem nz : frame a.v a.w ≠ 0 := a.form ▸ P.nonzero i _ a.letter.2.1 a.letter.2.2

theorem first : a.v ≠ 0 := frame_left a.nz

@[ext] theorem ext {a b : Decor P i} (l : a.letter = b.letter) (v : a.v = b.v) : a = b := by
  have f := a.form
  rw [l,b.form,v] at f
  have w := frame_unique b.first f
  cases a
  cases b
  congr
  exact w.symm

def pos (a : P.Letter i) := (P.directions i).symm a

theorem factor (a : P.Letter i) : ∃ w, P.atPrime i a.val = frame (ray (pos a)) w := by
  apply ray_of_column
  have e := P.line i (pos a)
  change Same (P.atPrime i (P.directions i (pos a)).val) _ at e
  rwa [pos,Equiv.apply_symm_apply] at e

def start (a : P.Letter i) : Decor P i :=
  ⟨a,ray (pos a),(factor a).choose,(factor a).choose_spec⟩

theorem ratio : ∃ r : (P.k i)ˣ,
    a.v = (r : P.k i) • ray (pos a.letter) ∧
    a.w = (↑r⁻¹ : P.k i) • (start a.letter).w :=
  frame_proportional a.nz (a.form.symm.trans (start a.letter).form)

variable [∀ i, CharP (P.k i) 2]

omit [∀ i, CharP (P.k i) 2] in
theorem adj (a : P.Letter i) (j : D) :
    P.atPrime j (P.back a).val = (P.atPrime j a.val).adjugate := by
  rw [Alphabet.atPrime,← RingHom.map_adjugate]
  rfl

def turn : Decor P i :=
  ⟨P.back a.letter,a.w,a.v,by rw [adj,a.form,frame_adj]⟩

@[simp] theorem turn_turn : a.turn.turn = a := Decor.ext (P.back_back _) rfl

end Decor

variable [∀ i, CharP (P.k i) 2] [∀ i, Finite (P.k i)]

def root (i j : D) : P.k j :=
  (Finite.surjective_of_injective (frobenius (P.k j) 2).injective (P.red j (P.p i))).choose

theorem sq (i j : D) : root P i j ^ 2 = P.red j (P.p i) :=
  (Finite.surjective_of_injective (frobenius (P.k j) 2).injective (P.red j (P.p i))).choose_spec

theorem unit (ne : i ≠ j) : root P i j ≠ 0 := by
  intro h
  apply P.other ne.symm
  rw [← sq,h]
  simp

def mat (j : D) (a : P.Letter i) : Two (P.k j) :=
  (root P i j)⁻¹ • P.atPrime j a.val

theorem mat_adj (j : D) (a : P.Letter i) :
    (mat P j a).adjugate = mat P j (P.back a) := by
  rw [mat,mat,Decor.adj]
  ext x y
  fin_cases x <;> fin_cases y <;> simp [Matrix.adjugate_fin_two]

theorem mat_one (ne : i ≠ j) (a : P.Letter i) :
    mat P j a * mat P j (P.back a) = 1 := by
  rw [mat,mat,Matrix.smul_mul,Matrix.mul_smul,← map_mul,P.back_right,P.at_smul,map_one,
    ← sq,smul_smul,smul_smul,← pow_two,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (unit P ne)),one_smul]

variable [IsDomain R]

theorem shifted (ne : i ≠ j) (a : P.Letter i) (b : P.Letter j) :
    mat P j a * P.atPrime j (P.move a b).val =
      P.atPrime j b.val * mat P j (P.move b a) := by
  rw [mat,mat,Matrix.smul_mul,Matrix.mul_smul,← map_mul,← map_mul,P.square ne]

theorem commute (ne : i ≠ j) (k : D) (a : P.Letter i) (b : P.Letter j) :
    mat P k a * mat P k (P.move a b) = mat P k b * mat P k (P.move b a) := by
  simp only [mat, Matrix.smul_mul,Matrix.mul_smul,← map_mul,P.square ne a b]
  rw [smul_comm]

namespace Decor
variable {P}

def carry (ne : i ≠ j) (a : Decor P i) (b : Decor P j) : Decor P j where
  letter := P.move a.letter b.letter
  v := push (mat P j (P.back a.letter)) b.v
  w := push (mat P j (P.back (P.move b.letter a.letter))) b.w
  form := by
    rw [frame_push,← b.form,mat_adj,P.back_back,Matrix.mul_assoc,← shifted P ne,← Matrix.mul_assoc]
    have h := mat_one P ne (P.back a.letter)
    rw [P.back_back] at h
    rw [h,Matrix.one_mul]

def move (a : Decor P i) (b : Decor P j) : Decor P j :=
  if ne : i ≠ j then carry ne a b else b.turn

@[simp] theorem bare (a : Decor P i) (b : Decor P j) :
    (move a b).letter = P.move a.letter b.letter := by
  by_cases e : i = j
  · subst j
    simp [move,turn]
  rw [move,dite_eq_left e]; rfl

@[simp] theorem own (a b : Decor P i) : move a b = b.turn := by simp [move]

theorem fresh (ne : i ≠ j) (a : Decor P i) (b : Decor P j) :
    (move a b).v = push (mat P j (P.back a.letter)) b.v := by
  rw [move,dite_eq_left ne]
  rfl

theorem reverse (a : Decor P i) (b : Decor P j) : move a.turn (move a b) = b := by
  by_cases ne : i = j
  · subst j
    simp only [own,turn_turn]
  apply Decor.ext
  · simp only [bare,turn,P.reverse]
  rw [fresh ne,fresh ne,← push_mul,show a.turn.letter = P.back a.letter from rfl,
    P.back_back,mat_one P ne,push_one]

theorem back_corner (ne : i ≠ j) (a : Decor P i) (b : Decor P j) :
    move (move a b) a.turn = (move b a).turn := by
  apply Decor.ext
  · simp only [bare,turn,P.back_corner ne]
  rw [fresh ne.symm,bare,move,dite_eq_left ne.symm]
  rfl

theorem transverse (ne : i ≠ j) (ni : i ≠ k) (nj : j ≠ k)
    (a : Decor P i) (b : Decor P j) (c : Decor P k) :
    move (move a b) (move a c) = move (move b a) (move b c) := by
  apply Decor.ext
  · simp only [bare,P.transverse ne ni nj]
  rw [fresh nj,fresh ni,fresh ni,fresh nj,← push_mul,← push_mul,bare,bare]
  have e := congrArg Matrix.adjugate (commute P ne k a.letter b.letter)
  simp only [Matrix.adjugate_mul_distrib,mat_adj] at e
  rw [e]

variable (P) [DecidableEq D]

def tile : Tile Unit (Decor P) where
  back a := Decor.turn a
  move a b := Decor.move a b
  step _ _ g := g
  own a := Decor.own a a
  reverse a b := Decor.reverse a b
  undo _ _ _ := rfl
  back_corner ne a b := Decor.back_corner ne a b
  transverse ne u v a b c := Decor.transverse ne u v a b c
  square _ _ _ _ _ := rfl

def raw : Tile Unit P.Letter where
  back := P.back
  move := P.move
  step _ _ g := g
  own a := P.own a a
  reverse := P.reverse
  undo _ _ _ := rfl
  back_corner := P.back_corner
  transverse := P.transverse
  square _ _ _ _ _ := rfl

end Decor

namespace Lift
open Chambers.Point
variable {C : Type} [DecidableEq C] {A B : C → Type} (T : Tile Unit A) (U : Tile Unit B)

/-- A map of decorated letters and a choice of section at the zero
corner. Equivariance away from that reference corner is a conclusion. -/
structure Pick (T : Tile Unit A) (U : Tile Unit B) where
  forget : ∀ {i}, B i → A i
  start : ∀ {i}, A i → B i
  first : ∀ {i} (a : A i), forget (start a) = a
  moves : ∀ {i j} (a : B i) (b : B j), forget (U.move a b) = T.move (forget a) (forget b)

namespace Pick
variable {T U} (p : Pick T U)

def lower (x : U.All) : T.All := ⟨x.bit,(),fun i => p.forget (x.letter i)⟩

theorem lower_flip (i : (Set.univ : Set C)) (x : U.All) :
    p.lower (flip i x) = flip i (p.lower x) :=
  Chambers.Point.ext rfl (Subsingleton.elim _ _) (funext fun _ => p.moves _ _)

theorem lower_seek (z : ↥(Set.univ : Set C) → Bool) (w : List ↥(Set.univ : Set C)) (x : U.All) :
    p.lower (seek z w x) = seek z w (p.lower x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    change p.lower (seek z w (aim z i x)) = seek z w (aim z i (p.lower x))
    rw [ih]
    simp only [aim,show (p.lower x).bit = x.bit from rfl]
    split
    · rfl
    rw [p.lower_flip]

variable [Fintype C]

theorem lower_site (t : C → Bool) (x : Box B) :
    ((),fun i => p.forget ((U.site t ((),x)).2 i)) = T.site t ((),fun i => p.forget (x i)) :=
  congrArg T.read (p.lower_seek (fun _ => false) Finset.univ.toList (U.corner t ((),x)))

def choose (t : C → Bool) (x : Box A) : Box B :=
  ((U.site t).symm ((),fun i => p.start ((T.site t ((),x)).2 i))).2

theorem base (t : C → Bool) (x : Box A) :
    U.site t ((),p.choose t x) = ((),fun i => p.start ((T.site t ((),x)).2 i)) :=
  (U.site t).apply_symm_apply _

theorem letter (t : C → Bool) (x : Box A) (i : C) :
    p.forget (p.choose t x i) = x i := by
  have h := p.lower_site t (p.choose t x)
  rw [p.base] at h
  simp only [p.first] at h
  exact congrArg (fun z => z.2 i) ((T.site t).injective h.symm)

theorem origin (x : Box A) (i : C) : p.choose (fun _ => false) x i = p.start (x i) := by
  have h := p.base (fun _ => false) x
  rw [U.zero,T.zero] at h
  exact congrArg (fun z => z.2 i) h

theorem change (t : C → Bool) (x : Box A) (i j : C) :
    p.choose (toggle i t) (fun k => T.move (x i) (x k)) j =
      U.move (p.choose t x i) (p.choose t x j) := by
  have f := p.base (toggle i t) (fun k => T.move (x i) (x k))
  have u := U.cross i t () (p.choose t x)
  have v := T.cross i t () x
  rw [p.base,← v] at u
  exact congrArg (fun z => z.2 j) ((U.site _).injective (f.trans u.symm))

end Pick
end Lift

namespace Decor
variable [DecidableEq D] {C : Type} [DecidableEq C] (f : C ↪ D)

def pick : Lift.Pick (Tile.Select.small (raw P) f) (Tile.Select.small (tile P) f) where
  forget a := a.letter
  start a := Decor.start a
  first _ := rfl
  moves a b := Decor.bare a b

variable [Fintype C]

abbrev Letters (P : Alphabet D R) (f : C ↪ D) := fun i => P.Letter (f i)
abbrev rep (t : C → Bool) (x : Box (Letters P f)) (i : C) : Decor P (f i) :=
  (pick P f).choose t x i

theorem projection (t : C → Bool) (x : Box (Letters P f)) (i : C) :
    (rep P f t x i).letter = x i := (pick P f).letter t x i

theorem chart (t : C → Bool) (x : Box (Letters P f)) (i j : C) :
    rep P f (Chambers.Point.toggle i t) (fun k => P.move (x i) (x k)) j =
      move (rep P f t x i) (rep P f t x j) := (pick P f).change t x i j

end Decor

section Homogeneous
open Polynomial
variable {K : Type} [Field K]

def reparam (m : ℕ) (p : K[X]) (L : Two K) : K[X] :=
  ∑ k ∈ Finset.range (m+1), C (p.coeff k) *
    (C (L 1 0) + C (L 1 1)*X)^k * (C (L 0 0) + C (L 0 1)*X)^(m-k)

theorem reparam_low (m : ℕ) (p : K[X]) (L : Two K) : (reparam m p L).natDegree ≤ m := by
  have d (a b : K) : (C a + C b*X).natDegree ≤ 1 :=
    natDegree_add_le _ _ |>.trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have l : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  refine natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (le_of_eq (natDegree_C _))
      ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ (d _ _)))))
    ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ (d _ _)))).trans ?_)
  simp only [mul_one,zero_add,Nat.add_sub_of_le l,le_refl]

theorem reparam_eval {p : K[X]} {m : ℕ} (l : p.natDegree ≤ m) (L : Two K)
    (u v : Vec K) (hu : u.1 ≠ 0) (hv : v.1 ≠ 0) (he : v = push L u) :
    v.1^m * p.eval (v.2/v.1) = u.1^m * (reparam m p L).eval (u.2/u.1) := by
  have a : L 0 0 + L 0 1 * (u.2/u.1) = v.1/u.1 := by
    rw [he,push]; dsimp; field_simp
  have b : L 1 0 + L 1 1 * (u.2/u.1) = v.2/u.1 := by
    rw [he,push]; dsimp; field_simp
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le l),reparam,eval_finsetSum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have e := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  simp only [eval_mul,eval_C,eval_add,eval_X,eval_pow,b,a,div_pow]
  conv_lhs => lhs; rw [← e,pow_add]
  conv_rhs => lhs; rw [← e,pow_add]
  field_simp

variable {E U : Type} [Fintype E] [DecidableEq E] {i : E} {m : E → ℕ}

def Along (m : E → ℕ) (i : E) (v : U → E → Vec K) (h : U → K) : Prop :=
  ∃ p : K[X], p.natDegree ≤ m i ∧ ∀ a, h a =
    (∏ j, (v a j).1 ^ m j) * p.eval ((v a i).2/(v a i).1)

theorem Along.change {v w : U → E → Vec K} {h : U → K}
    (old : Along m i v h) (hv : ∀ a, (v a i).1 ≠ 0) (hw : ∀ a, (w a i).1 ≠ 0)
    (on : ∃ L, ∀ a, v a i = push L (w a i))
    (off : ∀ j, j ≠ i → ∃ c : K, ∀ a, (v a j).1 ^ m j = c * (w a j).1 ^ m j) :
    Along m i w h := by
  obtain ⟨p,lp,ep⟩ := old
  obtain ⟨L,hL⟩ := on
  let c (j : E) := if n : j ≠ i then (off j n).choose else 1
  let s := Finset.univ.erase i
  have eq (a : U) : (∏ j ∈ s, (v a j).1 ^ m j) =
      (∏ j ∈ s, c j) * ∏ j ∈ s, (w a j).1 ^ m j := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have n := (Finset.mem_erase.mp hj).1
    rw [show c j = _ from dite_eq_left n]
    exact (off j n).choose_spec a
  refine ⟨C (∏ j ∈ s, c j) * reparam (m i) p L,
    natDegree_mul_le.trans (by simpa only [natDegree_C,zero_add] using reparam_low (m i) p L),fun a => ?_⟩
  rw [ep,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),mul_assoc,
    reparam_eval lp L _ _ (hw a) (hv a) (hL a),eq,eval_mul,eval_C,
    ← Finset.prod_erase_mul Finset.univ (fun j => (w a j).1 ^ m j) (Finset.mem_univ i)]
  change _ * _ = ((∏ j ∈ s, (w a j).1 ^ m j) * _) * _
  ring

end Homogeneous

namespace Coordinate
open Grid.Sphere
variable {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [CharP K 2]

/-- A paired chart. Its orientation exponent and homogeneous unit are
both fixed by the residue size in the actual walking construction. -/
structure Row (F K : Type) [Field F] [Fintype F] [Field K] where
  chart : Chart F K
  d : ℕ
  grade : ℕ
  length : Fintype.card F = 2^(d+d)
  cycle : Fintype.card F - 1 ∣ (2^d+1)*grade

namespace Row
variable (r : Row F K)

def phase (b : Bool) : F →+* F := if b then iterateFrobenius F 2 r.d else RingHom.id _

def value (b : Bool) : F →+* K := r.chart.φ.comp (r.phase b)

def linear : Two K := !![r.chart.c+1,1;r.chart.c,1]

def encode (b : Bool) (v : Vec F) : Vec K :=
  push r.linear (r.value b v.1, r.value b v.2)

omit [CharP K 2] in
theorem scaling (b : Bool) (v : Vec F) (a : F) :
    r.encode b (a • v) = (r.value b a) • r.encode b v := by
  simp [encode,← push_scale,map_mul,Prod.smul_mk]

omit [CharP K 2] in
theorem normal (b : Bool) (x : Option F) :
    r.encode b (ray x) =
      (bottom r.chart (x.map (r.phase b)),top r.chart (x.map (r.phase b))) := by
  cases x <;> ext <;> simp [top,bottom,encode,push,ray,linear,value] <;> ring

def point (b : Bool) (x : Option F) := turn r.chart (x.map (r.phase b))

theorem roots (b : Bool) (x : Option F) : r.point b x ^ (Fintype.card F + 1) = 1 :=
  Grid.Sphere.root r.chart r.length _

theorem separate (b : Bool) : Function.Injective (r.point b) := by
  intro x y h
  have a := Grid.Sphere.injective r.chart r.length h
  cases x <;> cases y <;> simp [RingHom.injective (r.phase b) |>.eq_iff] at a ⊢
  exact a

theorem ray_at (b : Bool) (v : Vec F) (x : Option F) (s : Fˣ) (hv : v = (s:F) • ray x) :
    (r.encode b v).1 ≠ 0 ∧ (r.encode b v).2/(r.encode b v).1 = r.point b x := by
  have hs := (map_ne_zero (r.value b)).mpr (Units.ne_zero s)
  rw [hv,r.scaling,r.normal]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  exact ⟨mul_ne_zero hs (Grid.Sphere.nz r.chart r.length _).2,
    mul_div_mul_left _ _ hs⟩

omit [CharP K 2] in
theorem pair (b : Bool) (s : Fˣ) {m : ℕ} (hm : r.grade ∣ m) :
    (r.value b s)^m = (r.value (!b) (↑s⁻¹:F))^m := by
  have h : Fintype.card F - 1 ∣ (2^r.d+1)*m :=
    r.cycle.trans (Nat.mul_dvd_mul_left _ hm)
  have e (a : Fˣ) : r.value true a ^ m * r.value false a ^ m = 1 := by
    change r.chart.φ ((a:F)^(2^r.d)) ^ m * r.chart.φ a ^ m = 1
    rw [← map_pow,← map_pow,← map_mul,← mul_pow,← pow_succ,← pow_mul]
    obtain ⟨k,hk⟩ := h
    rw [hk,pow_mul,FiniteField.pow_card_sub_one_eq_one _ a.ne_zero,one_pow,map_one]
  have inv (b : Bool) : r.value b (↑s⁻¹:F) ^ m = (r.value b s ^ m)⁻¹ := by
    rw [Units.val_inv_eq_inv_val,map_inv₀,inv_pow]
  rw [inv]
  apply eq_inv_of_mul_eq_one_left
  cases b
  · exact (mul_comm _ _).trans (e s)
  exact e s

omit [CharP F 2] [CharP K 2] in
theorem linear_one : r.linear.adjugate * r.linear = 1 := by
  rw [adjugate_mul,show r.linear.det = 1 by simp [linear,Matrix.det_fin_two],one_smul]

def transport (b : Bool) (M : Two F) : Two K :=
  r.linear * (r.value b).mapMatrix M * r.linear.adjugate

omit [CharP K 2] in
theorem carried (b : Bool) (M : Two F) (v : Vec F) :
    r.encode b (push M v) = push (r.transport b M) (r.encode b v) := by
  rw [transport,encode,encode,← push_mul,Matrix.mul_assoc, r.linear_one, Matrix.mul_one,push_mul]
  simp [push,RingHom.mapMatrix_apply]

end Row
end Coordinate

end FTQC.Lines
namespace FTQC.Lines
open Geometry Chambers Scalar Scalar.Density Coordinate Decor
open scoped Classical BigOperators

variable {R D C K : Type} [CommRing R] [IsDomain R] [DecidableEq D] [DecidableEq C]
  [Fintype C] {P : Alphabet D R} [∀ j, CharP (P.k j) 2] [∀ j, Fintype (P.k j)]
  [Field K] [CharP K 2] {f : C ↪ D}

omit [IsDomain R] [DecidableEq D] [∀ j, CharP (P.k j) 2] [∀ j, Fintype (P.k j)] in
theorem same {i : D} (a b : Decor P i) (e : a.letter = b.letter) :
    ∃ s : (P.k i)ˣ, a.v = (s : P.k i) • b.v ∧ a.w = (↑s⁻¹ : P.k i) • b.w := by
  apply frame_proportional a.nz
  rw [← a.form,← b.form,e]

namespace Panel

abbrev Rows (P : Alphabet D R) [∀ j, Fintype (P.k j)] (f : C ↪ D) (K : Type) [Field K] :=
  ∀ i : C, Coordinate.Row (P.k (f i)) K

variable (r : Rows P f K)

def pair (t : C → Bool) (x : Box (Letters P f)) (i : C) : Vec K :=
  (r i).encode (t i) (rep P f t x i).v

def point (t : C → Bool) (i : C) : Letters P f i ↪ K where
  toFun a := (r i).point (t i) (pos a)
  inj' _ _ h := (P.directions _).symm.injective ((r i).separate _ h)

theorem read (t : C → Bool) (x : Box (Letters P f)) (i : C) :
    (pair r t x i).1 ≠ 0 ∧ (pair r t x i).2 / (pair r t x i).1 = point r t i (x i) := by
  obtain ⟨s,h,_⟩ := (rep P f t x i).ratio
  rw [projection] at h
  exact (r i).ray_at _ _ _ s h

def marks : Marks K (Letters P f) where
  size i := (r i).grade
  axis t i y := {
    place := point r t i
    scale := fun a j =>
      let x := ((order Unit (Letters P f) i).symm (((),y),a)).2
      Units.mk0 (pair r t x j).1 (read r t x j).1 }

def shift (i : C) (x : Box (Letters P f)) : Box (Letters P f) :=
  fun j => P.move (x i) (x j)

open Chambers.Point

omit [CharP K 2] in
theorem transverse (t : C → Bool) {i j : C} (ne : i ≠ j) (x : Box (Letters P f)) :
    pair r (toggle i t) (shift i x) j =
      push ((r j).transport (t j) (mat P (f j) (P.back (x i)))) (pair r t x j) := by
  unfold shift
  rw [pair,chart,Decor.fresh (f.injective.ne ne),projection,show toggle i t j = t j by
    simp [toggle,ne.symm],Coordinate.Row.carried]
  rfl

omit [CharP K 2] in
theorem pivot (t : C → Bool) (i : C) (x : Box (Letters P f)) :
    pair r (toggle i t) (shift i x) i =
      (r i).encode (!t i) (rep P f t x i).w := by
  unfold shift
  rw [pair,chart,Decor.own,show toggle i t i = !t i by simp [toggle]]
  rfl

omit [CharP K 2] in
/-- When the bare moved letter is held fixed, the decoration at that
slot may still vary with the free letter. The factors on the two sides
agree only after taking the prescribed power. -/
theorem ratio (t : C → Bool) (i j : C) (x y : Box (Letters P f))
    (hi : y i = x i) (hj : y j = x j) {m : ℕ} (hm : (r j).grade ∣ m) :
    ∃ a : K, (pair r t y j).1 ^ m = a * (pair r t x j).1 ^ m ∧
      (pair r (toggle i t) (shift i y) j).1 ^ m =
      a * (pair r (toggle i t) (shift i x) j).1 ^ m := by
  obtain ⟨s,v,w⟩ := same (rep P f t y j) (rep P f t x j) (by rw [projection,projection,hj])
  refine ⟨((r j).value (t j) s)^m,?_,?_⟩
  · rw [pair,pair,v,Coordinate.Row.scaling,Prod.smul_fst,smul_eq_mul,mul_pow]
  by_cases e : i = j
  · subst j
    rw [pivot,pivot,w,Coordinate.Row.scaling,Prod.smul_fst,smul_eq_mul,mul_pow,(r i).pair (t i) s hm]
  rw [transverse r t e,transverse r t e,hi,pair,pair,v,Coordinate.Row.scaling,push_scale,
    Prod.smul_fst,smul_eq_mul,mul_pow]

variable {U : Type} {m : C → ℕ} {i j : C}

theorem transfer (t : C → Bool) (ne : i ≠ j) (x : Box (Letters P f))
    (y : U → Box (Letters P f)) (fixed : ∀ u k, k ≠ j → y u k = x k)
    (grade : ∀ k, (r k).grade ∣ m k) (h : U → K)
    (line : Along m j (fun u => pair r (toggle i t) (shift i (y u))) h) :
    Along m j (fun u => pair r t (y u)) h := by
  refine line.change (fun _ => (read r _ _ _).1) (fun _ => (read r _ _ _).1)
    ⟨(r j).transport (t j) (mat P (f j) (P.back (x i))),fun u => ?_⟩ ?_
  · rw [transverse r t ne,fixed u i ne]
  intro k hk
  refine ⟨(pair r (toggle i t) (shift i x) k).1 ^ m k / (pair r t x k).1 ^ m k,fun u => ?_⟩
  obtain ⟨a,v,w⟩ := ratio r t i k x (y u) (fixed u i ne) (fixed u k hk) (grade k)
  rw [w,v]
  have n := (read r t x k).1
  field_simp

theorem scale (m : C → ℕ) (t : C → Bool) (x : Box (Letters P f)) (i : C)
    (a : Letters P f i) :
    (((marks r).axis t i (fun j => x j.val)).atDegree m).base a =
      ∏ j, (pair r t (Function.update x i a) j).1 ^ m j := by
  have eq : ((order Unit (Letters P f) i).symm (((),fun j => x j.val),a)).2 =
      Function.update x i a :=
    congrArg Prod.snd (((order Unit (Letters P f) i).eq_symm_apply.mpr
      (order_update i () x a)).symm)
  change (∏ j, (pair r t ((order Unit (Letters P f) i).symm
    (((),fun j => x j.val),a)).2 j).1 ^ m j) = _
  rw [eq]

theorem line (m : C → ℕ) (t : C → Bool) (x : Box (Letters P f)) (i : C)
    (h : Letters P f i → K) :
    h ∈ (((marks r).axis t i (fun j => x j.val)).atDegree m).code (m i) ↔
    Along m i (fun a => pair r t (Function.update x i a)) h := by
  rw [Axis.member,Along]
  have eq (a : Letters P f i) : (pair r t (Function.update x i a) i).2 /
      (pair r t (Function.update x i a) i).1 = point r t i a := by
    rw [(read r t _ _).2,Function.update_self]
  simp only [scale,eq]
  rfl

end Panel

omit [DecidableEq C] [CharP K 2] in
theorem Along.sub {U V : Type} {m : C → ℕ} {i : C} {v : V → C → Vec K}
    {h : V → K} (e : Along m i v h) (p : U → V) :
    Along m i (fun a => v (p a)) (fun a => h (p a)) := by
  obtain ⟨q,hq,w⟩ := e
  exact ⟨q,hq,fun a => w (p a)⟩

namespace Panel
open Chambers.Point

variable {G Z : Type} (r : Rows P f K) (T : Tile G (Letters P f)) (e : Tile.Top G (Letters P f) ≃ Z)
    (m : C → ℕ) (h : Z → K) {i j : C}

def Test (t : C → Bool) (j : C) :=
  ∀ (g : G) (x : Box (Letters P f)),
    Along m j (fun a => pair r t (Function.update x j a))
      (fun a => h (e (T.site t (g,Function.update x j a))))

def Matches : Prop :=
  ∀ {i j} (a : Letters P f i) (b : Letters P f j), T.move a b = P.move a b

variable {r T e m h}

theorem propagate (matchT : Matches T) (grade : ∀ k, (r k).grade ∣ m k)
    (t : C → Bool) (n : i ≠ j) (ok : Test r T e m h (toggle i t) j) :
    Test r T e m h t j := by
  intro g x
  let y (a : Letters P f j) := Function.update x j a
  have fixed (a : Letters P f j) (k) (l : k ≠ j) : y a k = x k :=
    Function.update_of_ne l _ _
  apply transfer r t n x y fixed grade
  let b (a : Letters P f j) := P.move (x i) a
  have change (a : Letters P f j) : Function.update (shift i x) j (b a) = shift i (y a) := by
    funext k
    by_cases eq : k = j
    · subst k
      rw [Function.update_self]
      unfold shift
      rw [fixed _ _ n]
      unfold y b
      rw [Function.update_self]
    rw [Function.update_of_ne eq]
    simp only [shift,fixed _ i n,fixed _ k eq]
  have cross (a : Letters P f j) :
      T.site (toggle i t) (T.step t (x i) g,shift i (y a)) = T.site t (g,y a) := by
    have q := T.cross i t g (y a)
    unfold Matches at matchT
    simp only [matchT,fixed _ i n] at q
    unfold shift
    rw [fixed a i n]
    exact q
  have z := (ok (T.step t (x i) g) (shift i x)).sub b
  simp only [change,cross] at z
  exact z

theorem corners (matchT : Matches T) (grade : ∀ k, (r k).grade ∣ m k)
    (simple : ∀ t, (∀ k, k ≠ j → t k = false) → Test r T e m h t j)
    (t : C → Bool) : Test r T e m h t j := by
  suffices ∀ s : Finset C, ∀ w : C → Bool,
      (∀ k, k ≠ j → k ∉ s → w k = false) → Test r T e m h w j from
    this Finset.univ t (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun w hw => simple w (fun k n => hw k n (Finset.notMem_empty _))
  | @insert i s _ ih =>
    intro w hw
    by_cases n : i = j
    · apply ih w
      intro k nk hk
      exact hw k nk (by simpa [n,nk] using hk)
    by_cases v : w i = false
    · apply ih w
      intro k nk hk
      by_cases l : k = i
      · exact l.symm ▸ v
      exact hw k nk (by simp [l,hk])
    apply propagate matchT grade w n
    apply ih
    intro k nk hk
    by_cases l : k = i
    · subst k
      simp [toggle,v]
    simpa [toggle,l] using hw k nk (by simp [l,hk])

variable [∀ i, Fintype (Letters P f i)] [∀ i, Nonempty (Letters P f i)] [Fintype G]

theorem laws : h ∈ ((marks r).book T e).laws m ↔ ∀ t j, Test r T e m h t j := by
  rw [Marks.laws]
  simp only [line,Test]

/-- For each direction it suffices to test the two types with all
other bits false. These are precisely the two one-variable determinant
comparisons. No simultaneous choice of transverse affine coordinates
is required in either comparison. -/
theorem two (matchT : Matches T) (grade : ∀ k, (r k).grade ∣ m k)
    (zero : ∀ j, Test r T e m h (fun _ => false) j)
    (one : ∀ j, Test r T e m h (toggle j (fun _ => false)) j) :
    h ∈ ((marks r).book T e).laws m := by
  apply laws.mpr
  intro t j
  apply corners matchT grade _ t
  intro w hw
  by_cases v : w j = false
  · rw [show w = fun _ => false by
      funext k
      by_cases n : k = j
      · exact n.symm ▸ v
      exact hw k n]
    exact zero j
  rw [show w = toggle j (fun _ => false) by
    funext k
    by_cases n : k = j
    · subst k
      simp [toggle,v]
    simp [toggle,n,hw k n]]
  exact one j

end Panel

namespace Panel
open Grid.Sphere
variable (r : Rows P f K) {G Z : Type} (T : Tile G (Letters P f)) (e : Tile.Top G (Letters P f) ≃ Z)
    (t : C → Bool) (m : C → ℕ)

def grid (i : C) := axis (r i).chart

omit [DecidableEq C] [Fintype C] [IsDomain R] [DecidableEq D] [∀ j, CharP (P.k j) 2] in
theorem size (i : C) : (grid r i).card = Fintype.card (P.k (f i))+1 :=
  card (r i).chart (r i).length

omit [DecidableEq C] [Fintype C] [IsDomain R] [DecidableEq D] [∀ j, CharP (P.k j) 2] in
theorem unity (i : C) (a) (ha : a ∈ grid r i) : a ^ (grid r i).card = 1 := by
  rw [size]
  exact Grid.Sphere.roots (r i).chart (r i).length _ ha

def index (i : C) : Letters P f i ≃ ↥(grid r i) :=
  ((P.directions (f i)).symm.trans
    (Equiv.optionCongr (Equiv.ofBijective ((r i).phase (t i))
      (Finite.injective_iff_bijective.mp ((r i).phase (t i)).injective)))).trans
    (directions (r i).chart (r i).length)

omit [DecidableEq C] [Fintype C] [IsDomain R] [DecidableEq D] in
theorem index_val (i : C) (a : Letters P f i) : (index r t i a).val = point r t i a := by
  rfl

omit [DecidableEq C] [Fintype C] [IsDomain R] [DecidableEq D] in
theorem pos_ne (i : C) (a : Letters P f i) : point r t i a ≠ 0 := by
  have u := (r i).roots (t i) (pos a)
  intro h
  change (r i).point (t i) (pos a) = 0 at h
  rw [h,zero_pow (Nat.succ_ne_zero _)] at u
  exact zero_ne_one u

def denominator (x : Box (Letters P f)) := ∏ j, (pair r t x j).1 ^ m j

theorem unit (x : Box (Letters P f)) : denominator r t m x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (read r t x j).1

def factor (x : Box (Letters P f)) := (∏ j, point r t j (x j)) / denominator r t m x

theorem scale_ne (x : Box (Letters P f)) : factor r t m x ≠ 0 := by
  apply div_ne_zero _ (unit r t m x)
  exact Finset.prod_ne_zero_iff.mpr fun j _ => pos_ne r t j _

/-- The common change at the whole tuple produces independent
root-grid rows. The extra factor of each evaluation point removes
the constant mode from the primal checks. -/
def normalize (g : G) : (Z → K) →ₗ[K] Box (Letters P f) → K where
  toFun h x := factor r t m x * h (e (T.site t (g,x)))
  map_add' h k := by funext x; simp [mul_add]
  map_smul' c h := by funext x; simp [mul_left_comm]

def Independent (i : C) (v : Box (Letters P f) → K) : Prop :=
  ∀ x : Box (Letters P f), ∃ p : Polynomial K, p.natDegree ≤ m i ∧
    ∀ a : Letters P f i, v (Function.update x i a) =
      (index r t i a).val * p.eval (index r t i a).val

theorem test (i : C) (h : Z → K) :
    Test r T e m h t i ↔ ∀ g, Independent r t m i (normalize r T e t m g h) := by
  let c (x : Box (Letters P f)) := ∏ j ∈ Finset.univ.erase i, point r t j (x j)
  have nz (x : Box (Letters P f)) : c x ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun j _ => pos_ne r t j _
  have rel (g : G) (x : Box (Letters P f)) (a : Letters P f i) :
      normalize r T e t m g h (Function.update x i a) =
        c x * point r t i a / denominator r t m (Function.update x i a) *
        h (e (T.site t (g,Function.update x i a))) := by
    change factor r t m _ * _ = _
    rw [factor,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
    have q : (∏ j ∈ Finset.univ.erase i, point r t j (Function.update x i a j)) = c x :=
      Finset.prod_congr rfl fun j hj => congrArg _ (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)
    rw [q]
  have eq (x : Box (Letters P f)) (a : Letters P f i) : (pair r t (Function.update x i a) i).2 /
      (pair r t (Function.update x i a) i).1 = point r t i a := by
    rw [(read r t _ _).2,Function.update_self]
  constructor
  · intro b g x
    obtain ⟨p,l,u⟩ := b g x
    refine ⟨Polynomial.C (c x) * p, Polynomial.natDegree_mul_le.trans
      (by simpa only [Polynomial.natDegree_C,zero_add] using l),fun a => ?_⟩
    dsimp only at u
    rw [rel,u a,eq,index_val,Polynomial.eval_mul,Polynomial.eval_C]
    change _ / denominator r t m _ * (denominator r t m _ * _) = _
    have n := unit r t m (Function.update x i a)
    field_simp
  intro b g x
  obtain ⟨p,l,u⟩ := b g x
  refine ⟨Polynomial.C (c x)⁻¹ * p, Polynomial.natDegree_mul_le.trans
    (by simpa only [Polynomial.natDegree_C,zero_add] using l),fun a => ?_⟩
  have w := u a
  rw [rel,index_val] at w
  rw [eq,Polynomial.eval_mul,Polynomial.eval_C]
  have n := unit r t m (Function.update x i a)
  have nc := nz x
  have np := pos_ne r t i a
  change _ = denominator r t m _ * _
  field_simp at w ⊢
  exact w

end Panel

namespace Coordinate
open Polynomial Grid.Sphere

/-- A quadratic extension already contains the required affine chart.
The construction needs no algebraically closed coefficient field. -/
theorem quadratic (F L : Type) [Field F] [Fintype F] [Field L] [Fintype L] [CharP L 2]
    (φ : F →+* L) {d : ℕ} (hf : Fintype.card F = 2^d)
    (hl : Fintype.card L = Fintype.card F * Fintype.card F) :
    Nonempty (Chart F L) := by
  let q := Fintype.card F
  have gt : 1 < q := Fintype.one_lt_card
  have el : ∃ x : L, x^q ≠ x := by
    by_contra! he
    let p : Polynomial L := X^q - X
    have dp : p.natDegree = q := by
      rw [show p = X^q-X from rfl,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
      rw [natDegree_X_pow,natDegree_X]
      exact gt
    have nz : p ≠ 0 := by
      intro h
      rw [h,natDegree_zero] at dp
      omega
    have z : (Finset.univ : Finset L).card ≤ p.natDegree :=
      Polynomial.card_le_degree_of_subset_roots (fun x _ => (mem_roots nz).mpr (by
        simp [IsRoot,p,he x]))
    rw [Finset.card_univ,hl,dp] at z
    exact (lt_mul_self gt).not_ge z
  obtain ⟨x,hx⟩ := el
  have u : x^q + x ≠ 0 := by
    intro he
    exact hx (by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left he)
  have v : (x^q + x)^q = x^q + x := by
    have p (a b : L) : (a+b)^q = a^q+b^q := by
      change (a+b)^Fintype.card F = a^Fintype.card F + b^Fintype.card F
      rw [hf,← iterateFrobenius_def,← iterateFrobenius_def,← iterateFrobenius_def,map_add]
    rw [p,← pow_mul,show q*q = Fintype.card L from hl.symm,FiniteField.pow_card,add_comm]
  refine ⟨φ,x/(x^q+x),?_⟩
  change (x/(x^q+x))^q = _
  rw [div_pow,v,← div_self u,← add_div,add_left_comm,CharTwo.add_self_eq_zero,add_zero]

abbrev Aux (d : ℕ) := GaloisField 2 ((d+d)+(d+d))

omit [CharP K 2] in
theorem exists_chart (F : Type) [Field F] [Fintype F] [CharP F 2] {d : ℕ}
    (pos : 0 < d) (hf : Fintype.card F = 2^(d+d)) (φ : Aux d →+* K) :
    Nonempty (Chart F K) := by
  have s : (d+d)+(d+d) ≠ 0 := by omega
  let : Algebra (ZMod 2) F := ZMod.algebra _ _
  let : Fintype (Aux d) := Fintype.ofFinite _
  have a : Module.finrank (ZMod 2) F = d+d := by
    apply Nat.pow_right_injective (a:=2) (by decide)
    exact (FiniteField.pow_finrank_eq_card 2 F).trans hf
  have b : Module.finrank (ZMod 2) (Aux d) = (d+d)+(d+d) := GaloisField.finrank _ s
  obtain ⟨j⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F:=ZMod 2) (K:=F) (L:=Aux d)
    (by rw [a,b]; exact dvd_add (dvd_refl _) (dvd_refl _))
  obtain ⟨t⟩ := quadratic F (Aux d) j.toRingHom hf (by
    rw [Fintype.card_eq_nat_card,GaloisField.card 2 _ s,hf,pow_add 2 (d+d)])
  exact ⟨φ.comp t.φ,φ t.c,by rw [← map_pow,t.step,map_add,map_one]⟩

end Coordinate

namespace Panel

/-- All scalar rows over fixed quadratic extension embeddings. -/
def instantiate (P : Alphabet D R) [∀ j, CharP (P.k j) 2] [∀ j, Fintype (P.k j)]
    (f : C ↪ D) (d e : D → ℕ) (pos : ∀ j, 0 < d j)
    (len : ∀ j, Fintype.card (P.k j) = 2^(d j + d j))
    (cycle : ∀ j, Fintype.card (P.k j)-1 ∣ (2^d j+1)*e j)
    (φ : ∀ j, Coordinate.Aux (d j) →+* K) : Rows P f K := fun i =>
  ⟨(Coordinate.exists_chart _ (pos (f i)) (len (f i)) (φ (f i))).some,
    d (f i),e (f i),len (f i),cycle (f i)⟩

theorem cycle {u e q : ℕ} (ratio : q+1 ∣ u+1) (size : (q+1)*e+1 = u*u) :
    u*u-1 ∣ (u+1)*e := by
  simp only [← size,Nat.add_sub_cancel]
  obtain ⟨c,h⟩ := ratio
  rw [h,mul_right_comm]
  exact dvd_mul_right _ _

end Panel
end FTQC.Lines
end
end
