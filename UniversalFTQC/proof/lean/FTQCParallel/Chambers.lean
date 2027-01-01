module

public import FTQCParallel.ScalarGeometry

/-! # Corner charts with parity-dependent transport

The point and face calculation of Geometry works over any system
of reversible steps with commuting squares. Here the transport
may depend on the entire parity vector. There is no assumed
transitivity or expansion on frozen spectator coordinates.
-/

@[expose] public section
noncomputable section
namespace FTQC.Chambers

open Scalar Scalar.Density Geometry.Walk.Counting
open scoped BigOperators Classical

variable {D G G' K : Type} {A : D → Type} [DecidableEq D]

namespace Point

def toggle (i : D) (t : D → Bool) : D → Bool :=
  fun j => if j = i then !(t j) else t j

end Point

open Point

structure Tile (G : Type) {D : Type} [DecidableEq D] (A : D → Type) where
  back : ∀ {i}, A i → A i
  move : ∀ {i j}, A i → A j → A j
  step : ∀ {i}, (D → Bool) → A i → G → G
  own : ∀ {i} (a : A i), move a a = back a
  reverse : ∀ {i j} (a : A i) (b : A j), move (back a) (move a b) = b
  undo : ∀ {i} t (a : A i) x, step (toggle i t) (back a) (step t a x) = x
  back_corner : ∀ {i j}, i ≠ j → (a : A i) → (b : A j) →
    move (move a b) (back a) = back (move b a)
  transverse : ∀ {i j k}, i ≠ j → i ≠ k → j ≠ k → (a : A i) → (b : A j) → (c : A k) →
    move (move a b) (move a c) = move (move b a) (move b c)
  square : ∀ {i j}, i ≠ j → ∀ t (a : A i) (b : A j) x,
    step (toggle i t) (move a b) (step t a x) = step (toggle j t) (move b a) (step t b x)

/-- A point of a face. Free choices are the entire vertex and exactly
one letter per active direction. -/
@[ext] structure Point (T : Tile G A) (I : Set D) where
  bit : D → Bool
  level : G
  letter : ∀ i : I, A i.val

namespace Point
variable {T : Tile G A} {I J : Set D}

def flip (i : I) (x : Point T I) : Point T I where
  bit := toggle i.val x.bit
  level := T.step x.bit (x.letter i) x.level
  letter j := T.move (x.letter i) (x.letter j)

def forget (h : J ⊆ I) (x : Point T I) : Point T J where
  bit := x.bit
  level := x.level
  letter j := x.letter ⟨j.val,h j.property⟩

theorem forget_flip (h : J ⊆ I) (i : J) (x : Point T I) :
    forget h (flip ⟨i.val,h i.property⟩ x) = flip i (forget h x) := rfl

@[simp] theorem bit_self (i : I) (x : Point T I) : (flip i x).bit i.val = !x.bit i.val := by
  simp [flip,toggle]

theorem bit_ne (i : I) (x : Point T I) {j : D} (h : j ≠ i.val) :
    (flip i x).bit j = x.bit j := by
  simp [flip,toggle,h]


@[simp] theorem flip_flip (i : I) (x : Point T I) : flip i (flip i x) = x := by
  apply Point.ext
  · funext j
    by_cases e : j = i.val <;> simp [flip,toggle,e]
  · simp only [flip,T.own,T.undo]
  · funext j
    simp only [flip,T.own,T.reverse]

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
  · simp only [flip,T.square h']
  · funext k
    by_cases e : i = k
    · subst k
      simp only [flip,T.own,T.back_corner h']
    by_cases f : j = k
    · subst k
      simp only [flip,T.own,T.back_corner h'.symm]
    exact T.transverse h' (fun s => e (Subtype.ext s)) (fun s => f (Subtype.ext s)) _ _ (x.letter k)

/-! Canonical corner and restriction. A sweep can contain repetitions.
It is invariant under every direction it visited. Thus neither the
definition of a face nor its charts need a choice of ordering. -/

def aim (z : I → Bool) (i : I) (x : Point T I) : Point T I :=
  if x.bit i.val = z i then x else flip i x

def seek (z : I → Bool) (l : List I) (x : Point T I) : Point T I :=
  l.foldl (fun p i => aim z i p) x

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

theorem seek_bit (z : I → Bool) (l : List I) (x : Point T I) (i : I) :
    (seek z l x).bit i.val = if i ∈ l then z i else x.bit i.val := by
  induction l generalizing x with
  | nil => simp [seek]
  | cons j l ih =>
    change (seek z l (aim z j x)).bit i.val = _
    rw [ih,aim_bit]
    by_cases h : i ∈ l <;> simp [h]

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

abbrev Face (T : Tile G A) (I : Set D) := {x : Point T I // ∀ i : I, x.bit i.val = false}

variable [Fintype I]

def setBits (z : I → Bool) (x : Point T I) : Point T I := seek z Finset.univ.toList x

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
variable {T : Tile G A} {I J H : Set D}

/-- With a specified parity (zero on active bits for the unpointed
representative), the type has all group and independent letter choices. -/
abbrev Fibre (T : Tile G A) (I : Set D) (t : D → Bool) := {x : Point T I // x.bit = t}

def describe (t : D → Bool) : Fibre T I t ≃ G × (∀ i : I, A i.val) where
  toFun p := (p.1.level,p.1.letter)
  invFun y := ⟨⟨t,y.1,y.2⟩,rfl⟩
  left_inv y := Subtype.ext (Point.ext y.property.symm rfl rfl)
  right_inv _ := rfl

/-- At a fixed corner the upper choices are exactly free missing letters. -/
def upper (h : J ⊆ I) (t : D → Bool) :
    Fibre T I t ≃ Fibre T J t × (∀ i : {i : I // i.val ∉ J}, A i.val.val) := by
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

variable [Fintype I] [Fintype J]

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


namespace Tile
variable (T : Tile G A) [Fintype D]

abbrev Top (G : Type) (A : D → Type) := G × Box A
abbrev All (T : Tile G A) := Point T Set.univ

def corner (t : D → Bool) (x : Top G A) : All T := ⟨t,x.1,fun j => x.2 j.val⟩

def read (p : All T) : Top G A := (p.level,fun j => p.letter ⟨j,Set.mem_univ _⟩)

omit [Fintype D] in
theorem reread (p : All T) : T.corner p.bit (T.read p) = p := rfl

def reindex (t : D → Bool) (p : All T) := setBits (fun j => t j.val) p

theorem parity (t : D → Bool) (p : All T) : (T.reindex t p).bit = t :=
  funext fun j => set_bits _ _ ⟨j,Set.mem_univ j⟩

theorem aim_read (t : D → Bool) (p : All T) :
    T.corner t (T.read (T.reindex t p)) = T.reindex t p :=
  Point.ext (T.parity _ _).symm rfl rfl

theorem arrive (t v : D → Bool) (x : Top G A) :
    T.read (T.reindex t (T.corner v (T.read (T.reindex v (T.corner t x))))) = x := by
  rw [aim_read,reindex,reindex,set_again]
  exact congrArg T.read (seek_match _ Finset.univ.toList (T.corner t x) fun _ => rfl)

def site (t : D → Bool) : Top G A ≃ Top G A where
  toFun x := T.read (T.reindex (fun _ => false) (T.corner t x))
  invFun x := T.read (T.reindex t (T.corner (fun _ => false) x))
  left_inv := T.arrive _ _
  right_inv := T.arrive _ _

theorem cross (i : D) (t : D → Bool) (g : G) (x : Box A) :
    T.site (toggle i t) (T.step t (x i) g,fun j => T.move (x i) (x j)) = T.site t (g,x) := by
  let p := T.corner t (g,x)
  exact congrArg (fun y : Face T Set.univ => T.read y.val)
    (base_flip ⟨i,Set.mem_univ i⟩ p)

theorem at_type (t : D → Bool) (x : Top G A) :
    base (T.corner t ((T.site t).symm x)) = base (T.corner (fun _ => false) x) := by
  change base (T.corner t (T.read (T.reindex t (T.corner _ x)))) = _
  rw [aim_read,reindex,setBits,base_seek]

theorem zero (x : Top G A) : T.site (fun _ => false) x = x :=
  congrArg T.read (seek_match _ Finset.univ.toList (T.corner (fun _ => false) x) fun _ => rfl)

end Tile

namespace Tile
variable (T : Tile G A) (U : Tile G' A)

structure Over (T : Tile G A) (U : Tile G' A) (π : G' → G) : Prop where
  move : ∀ {i j} (a : A i) (b : A j), U.move a b = T.move a b
  step : ∀ {i} t (a : A i) g, π (U.step t a g) = T.step t a (π g)

def project (π : G' → G) (p : All U) : All T :=
  ⟨p.bit,π p.level,p.letter⟩

namespace Over
variable {T U} {π : G' → G} (r : T.Over U π)
include r

theorem flip (i : (Set.univ : Set D)) (p : All U) :
    project T U π (Point.flip i p) = Point.flip i (project T U π p) :=
  Point.ext rfl (r.step _ _ _) (funext fun _ => r.move _ _)

theorem seek (z : ↥(Set.univ : Set D) → Bool) (w : List ↥(Set.univ : Set D)) (p : All U) :
    project T U π (Point.seek z w p) = Point.seek z w (project T U π p) := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    change project T U π (Point.seek z w (aim z i p)) = Point.seek z w (aim z i (project T U π p))
    rw [ih]
    simp only [aim,show (project T U π p).bit = p.bit from rfl]
    split
    · rfl
    rw [r.flip]

theorem site [Fintype D] (t : D → Bool) (g : G') (x : Box A) :
    (π (U.site t (g,x)).1,(U.site t (g,x)).2) = T.site t (π g,x) :=
  congrArg T.read (r.seek (fun _ => false) Finset.univ.toList (U.corner t (g,x)))

end Over
end Tile

/-- The raw marks depend on the corner data, independently of
the moving vertex label. -/
structure Marks (K : Type) [Field K] {D : Type} [DecidableEq D] (A : D → Type) where
  axis : (D → Bool) → ∀ i : D, Others A i → Mark K D (A i)
  size : D → ℕ

namespace Marks
open Tile
variable [Field K] [Fintype D] (r : Marks K A) (T : Tile G A) {Z H : Type}

def book (e : Top G A ≃ Z) : Book K Z G A where
  site t := (T.site t).trans e
  marks t i s := r.axis t i s.2
  size := r.size

def downstairs := r.book T (Equiv.refl _)

def split (φ : G' ≃ G × H) : Top G' A ≃ Top G A × H where
  toFun x := (((φ x.1).1,x.2),(φ x.1).2)
  invFun z := (φ.symm (z.1.1,z.2),z.1.2)
  left_inv x := Prod.ext (φ.symm_apply_apply _) rfl
  right_inv z := by simp

def upstairs (U : Tile G' A) (φ : G' ≃ G × H) := r.book U (split φ)

def above (U : Tile G' A) (φ : G' ≃ G × H) (h : T.Over U (fun g => (φ g).1)) :
    (r.downstairs T).Above (r.upstairs U φ) :=
  ⟨φ,rfl,fun t g x => h.site t g x,fun _ _ _ _ => rfl⟩

def parity (i : D) (b : Bool) (j : D) := if j = i then b else false

omit [Field K] [Fintype D] in
theorem toggle_parity (i : D) (b : Bool) : toggle i (parity i b) = parity i (!b) := by
  funext j
  by_cases e : j = i <;> simp [toggle,parity,e]

def link [Fintype G] [∀ i, Fintype (A i)] {i : D} {q : ℕ}
    (e : Top G A ≃ Z)
    (walk : ∀ t, Contracts (T.step (i:=i) t) q) (small : 1 ≤ (1/8:ℚ)^16 * q) :
    (r.book T e).Link i q where
  types := parity i
  step b := T.step (parity i b)
  changes b g x := by
    refine ⟨fun j => T.move (x i) (x j),?_⟩
    apply congrArg e
    rw [← toggle_parity]
    exact (T.cross _ _ _ _).symm
  walk b := walk _
  small := small

variable [Fintype G] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (e : Top G A ≃ Z)

theorem line (m : D → ℕ) (t : D → Bool) (i : D) (f : Z → K) :
    f ∈ ((r.book T e).band (t,i) m).code (m i) ↔
    ∀ g : G, ∀ x : Box A, (fun a => f (e (T.site t (g,Function.update x i a)))) ∈
      ((r.axis t i (fun j => x j.val)).atDegree m).code (m i) := by
  rw [Band.member]
  let c := r.book T e
  have id (g : G) (x : Box A) (a : A i) :
      e (T.site t (g,Function.update x i a)) = (c.band (t,i) m).point ((order G A i (g,x)).1,a) :=
    congrArg (c.site t) ((order G A i).eq_symm_apply.mpr (order_update i g x a))
  constructor
  · intro h g x
    simp only [id]
    exact h (order G A i (g,x)).1
  intro h y
  obtain ⟨⟨g,x⟩,hy⟩ := (order G A i).surjective (y,Classical.arbitrary (A i))
  have a := h g x
  simp only [id] at a
  rw [← show (order G A i (g,x)).1 = y from congrArg Prod.fst hy]
  exact a

theorem laws (m : D → ℕ) (f : Z → K) :
    f ∈ (r.book T e).laws m ↔
    ∀ t i (g : G) (x : Box A), (fun a => f (e (T.site t (g,Function.update x i a)))) ∈
      ((r.axis t i (fun j => x j.val)).atDegree m).code (m i) := by
  simp only [Book.laws,Submodule.mem_iInf,Book.Cell,Prod.forall,r.line T e m]

theorem preserved {π : G → G} (h : T.Over T π) {σ : Z → Z}
    (eq : ∀ g x, σ (e (g,x)) = e (π g,x)) {m : ℕ} {f : Z → K}
    (ok : f ∈ (r.book T e).sheet.space m) :
    (fun z => f (σ z)) ∈ (r.book T e).sheet.space m := by
  apply (r.laws T e _ _).mpr
  intro t i g x
  have go (x : Box A) : σ (e (T.site t (g,x))) = e (T.site t (π g,x)) :=
    (eq _ _).trans (congrArg e (h.site _ _ _))
  simp only [go]
  exact (r.laws T e _ _).mp ok t i (π g) x

end Marks

namespace Tile
variable (T : Tile G A) [Fintype D]

/-- Read a specified corner of a top in the zero chart. -/
def point (t : D → Bool) (z : Top G A) : All T :=
  T.corner t ((T.site t).symm z)

theorem same (t u : D → Bool) (z : Top G A) : base (T.point t z) = base (T.point u z) :=
  (T.at_type t z).trans (T.at_type u z).symm

abbrev Faces (T : Tile G A) := Σ I : Finset D, Face T I

def face (I : Finset D) (t : D → Bool) (z : Top G A) : Faces T :=
  ⟨I,base (forget (Set.subset_univ _) (T.point t z))⟩

theorem ignore (I : Finset D) {t u : D → Bool} (h : ∀ j ∉ I, t j = u j) (z : Top G A) :
    T.face I t z = T.face I u z := by
  apply congrArg (Sigma.mk I)
  exact (lower_iff (Set.subset_univ _) _ _ (T.same t u z)).mpr fun j hj => h j.val hj

/-- Agreement of the whole lower face obtained by removing i.
This statement allows all other parities to change. -/
theorem shared {i : D} {p t : D → Bool} (h : p i = t i)
    (g : G) (x : Box A) (a b : A i) :
    forget (Set.subset_univ {d | d ≠ i})
      (T.point t (T.site p (g,Function.update x i a))) =
    forget (Set.subset_univ {d | d ≠ i})
      (T.point t (T.site p (g,Function.update x i b))) := by
  let z (c : A i) := T.site p (g,Function.update x i c)
  let l := Set.subset_univ {d | d ≠ i}
  have e (c : A i) : base (forget l (T.point p (z c))) = base (forget l (T.point t (z c))) := by
    apply (lower_iff l _ _ (T.same p t _)).mpr
    intro j hj
    have eq : j.val = i := not_ne_iff.mp hj
    exact show p j.val = t j.val by rw [eq,h]
  change forget l (T.point t (z a)) = forget l (T.point t (z b))
  refine unique_corner ?_ (fun _ => rfl)
  rw [← e a,← e b]
  simp only [z,point,Equiv.symm_apply_apply]
  apply congrArg (base (T:=T) (I:={d | d ≠ i}))
  refine Point.ext rfl rfl ?_
  funext j
  exact (Function.update_of_ne j.property a x).trans (Function.update_of_ne j.property b x).symm

theorem along {I : Finset D} {i : D} (hi : i ∉ I)
    {p t : D → Bool} (h : p i = t i) (g : G) (x : Box A) (a b : A i) :
    T.face I t (T.site p (g,Function.update x i a)) =
    T.face I t (T.site p (g,Function.update x i b)) := by
  have sub : (I : Set D) ⊆ {d | d ≠ i} := by rintro j hj rfl; exact hi hj
  exact congrArg (fun y => (⟨I,base (forget sub y)⟩ : Faces T)) (T.shared h g x a b)

def endpoint (I : Finset D) (t : D → Bool) := fun i => if i ∈ I then false else t i

/-- This vertex is an address for the whole block. -/
theorem vertex (I : Finset D) (t : D → Bool) (z : Top G A) :
    (T.face I t z).2.val.level = ((T.site (endpoint I t)).symm z).1 := by
  rw [T.ignore I (u:=endpoint I t) (fun j hj => by simp [endpoint,hj])]
  let p := forget (Set.subset_univ (I : Set D)) (T.point (endpoint I t) z)
  have d : ∀ j : (I : Set D), p.bit j.val = false :=
    fun j => ite_eq_left j.property
  exact congrArg (Point.level (T:=T)) (seek_match _ Finset.univ.toList p d)

end Tile

namespace Marks
open Tile Scalar.Cube
variable [Field K] [Fintype D] [Fintype G] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : Marks K A} {T : Tile G A} {Z : Type}
    {e : Top G A ≃ Z} {m : D → ℕ} {k : ℕ}

def piece (T : Tile G A) (e : Top G A ≃ Z) (keep : T.Faces → Prop) (x : Data D Z K) :
    Data D Z K :=
  fun I t z => if keep (T.face I t (e.symm z)) then x I t z else 0

/-- Arbitrary face masks preserve the whole physical cochain space,
including cochains that are not cycles. -/
theorem localize (keep : T.Faces → Prop)
    {x : Data D Z K} (hx : x ∈ space (r.book T e) m k) :
    piece T e keep x ∈ space (r.book T e) m k := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro I t u ht
    funext z
    simp only [piece,T.ignore I ht,hx.1.lock I t u ht]
  · intro I t p i hi hp
    apply (r.line T e m p i _).mpr
    intro g y
    let f := T.face I t (T.site p (g,y))
    have eq (c : A i) : T.face I t (T.site p (g,Function.update y i c)) = f := by
      simpa only [f,Function.update_eq_self] using T.along hi hp g y c (y i)
    simp only [piece,Equiv.symm_apply_apply,eq]
    by_cases h : keep f
    · simp only [ite_eq_left h]
      exact (r.line T e m p i _).mp (hx.1.line I t p i hi hp) g y
    simp only [ite_eq_right h]
    exact Submodule.zero_mem _
  intro I h t
  funext z
  simp [piece,hx.2 I h]

end Marks

/-! ## Locality of arbitrary systematic coordinates -/

namespace Marks
open Tile Scalar.Cube
variable [Field K] [Fintype D] [Fintype G] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : Marks K A} {T : Tile G A} {Z : Type}
    {e : Top G A ≃ Z} {m : D → ℕ} {k d : ℕ} [Algebra Bit K]
    {B : K ≃ₗ[Bit] Word (Fin d)}
    (q : Layout (r.book T e) m k B)

def block (i : q.positions) :=
  T.face (q.slot i).1.1 (q.slot i).1.2.1 (e.symm (q.slot i).1.2.2)

def home (i : q.positions) : G := (block q i).2.val.level

omit [∀ i, Nonempty (A i)] in
theorem probe (x : Word q.positions) (i : q.positions) :
    x i = B ((q.words.symm x).val (q.slot i).1.1 (q.slot i).1.2.1 (q.slot i).1.2.2) (q.slot i).2 :=
  (congrFun (q.words.apply_symm_apply x).symm i).trans (q.read _ i)

def restrict (keep : T.Faces → Prop) (x : Word q.positions) : Bin (r.book T e) m k :=
  ⟨_,localize keep (show (q.words.symm x).val ∈ space (r.book T e) m k from (q.words.symm x).property)⟩

theorem mask (keep : T.Faces → Prop) (x : Word q.positions) (i : q.positions) :
    q.words (restrict q keep x) i = if keep (block q i) then x i else 0 := by
  rw [q.read]
  change B (if keep (block q i) then (q.words.symm x).val _ _ _ else 0) _ = _
  split
  · exact (probe q _ _).symm
  rw [map_zero]
  rfl

theorem expand (x y : Word q.positions) (I : Finset D) (t : D → Bool) (z : Z)
    (ok : ∀ i, block q i = T.face I t (e.symm z) → x i = y i) :
    (q.words.symm x).val I t z = (q.words.symm y).val I t z := by
  let keep := fun a => a = T.face I t (e.symm z)
  have h : restrict q keep x = restrict q keep y := by
    apply q.words.injective
    funext i
    rw [mask,mask]
    split
    · exact ok i ‹_›
    rfl
  have u := congrArg (fun p : Bin (r.book T e) m k => p.val I t z) h
  simpa only [restrict,piece,keep,ite_true] using u

end Marks

namespace Tile
variable (T : Tile G A) [Fintype D] [∀ i, Fintype (A i)]

/-- Vertices of a common top. The parameter set only uses walking
alphabets, even when the stationary group is arbitrarily large. -/
abbrev Path (A : D → Type) := (D → Bool) × (D → Bool) × Box A

def near (g : G) : Finset G :=
  Finset.univ.image fun u : Path A => ((T.site u.2.1).symm (T.site u.1 (g,u.2.2))).1

theorem size (g : G) : (T.near g).card ≤ Fintype.card (Path A) :=
  Finset.card_image_le.trans (le_of_eq Finset.card_univ)

theorem edge (t u : D → Bool) (z : Top G A) :
    ((T.site t).symm z).1 ∈ T.near ((T.site u).symm z).1 := by
  refine Finset.mem_image.mpr ⟨(u,t,((T.site u).symm z).2),Finset.mem_univ _,?_⟩
  simp

theorem symmetric {g h : G} (a : g ∈ T.near h) : h ∈ T.near g := by
  obtain ⟨⟨u,t,y⟩,_,rfl⟩ := Finset.mem_image.mp a
  simpa only [Equiv.symm_apply_apply] using T.edge u t (T.site u (h,y))

theorem refl (g : G) [∀ i, Nonempty (A i)] : g ∈ T.near g := by
  let x := Classical.arbitrary (Box A)
  let t : D → Bool := fun _ => false
  simpa only [Equiv.symm_apply_apply] using T.edge t t (T.site t (g,x))

end Tile

namespace Marks
open Tile Scalar.Cube
variable [Field K] [Fintype D] [Fintype G] [∀ i, Fintype (A i)]
    {r : Marks K A} {T : Tile G A} {Z : Type}
    {e : Top G A ≃ Z} {m : D → ℕ} {k d : ℕ} [Algebra Bit K]
    {B : K ≃ₗ[Bit] Word (Fin d)}
    (q : Layout (r.book T e) m k B)

abbrev Index (A : D → Type) (d : ℕ) := Finset D × (D → Bool) × Box A × Fin d

def number (i : q.positions) : Index A d :=
  let u := (q.slot i).1
  (u.1,u.2.1,((T.site (endpoint u.1 u.2.1)).symm (e.symm u.2.2)).2,(q.slot i).2)

theorem indexed (i : q.positions) :
    (q.slot i).1.2.2 =
      e (T.site (endpoint (number q i).1 (number q i).2.1) (home q i,(number q i).2.2.1)) := by
  simp only [number,home,block,T.vertex,Prod.mk.eta,Equiv.apply_symm_apply]

theorem unique {i j : q.positions} (a : number q i = number q j) (b : home q i = home q j) :
    i = j := by
  apply q.slot.injective
  apply Prod.ext
  · apply Prod.ext
    · exact congrArg (fun v : Index A d => v.1) a
    apply Prod.ext
    · exact congrArg (fun v => v.2.1) a
    rw [indexed q i,indexed q j,a,b]
  exact congrArg (fun v => v.2.2.2) a

def inside (s : Finset G) : Finset q.positions := Finset.univ.filter fun j => home q j ∈ s

theorem member (s : Finset G) (i : q.positions) :
    i ∈ inside q s ↔ home q i ∈ s := by simp [inside]

theorem volume (s : Finset G) : (inside q s).card ≤ s.card * Fintype.card (Index A d) := by
  rw [← Finset.card_univ,← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun i => (home q i,number q i)) ?_ ?_
  · intro i hi
    exact Finset.mem_product.mpr ⟨(member q _ _).mp hi,Finset.mem_univ _⟩
  intro i _ j _ h
  exact unique q (Prod.mk.inj h).2 (Prod.mk.inj h).1

theorem count : Fintype.card q.positions ≤ Fintype.card G * Fintype.card (Index A d) := by
  simpa [inside] using volume q Finset.univ

def cost (A : D → Type) [∀ i, Fintype (A i)] (d : ℕ) :=
  Fintype.card (Path A) * Fintype.card (Index A d)

def cone (g : G) := inside q (T.near g)

theorem cap (g : G) : (cone q g).card ≤ cost A d :=
  (volume q _).trans (Nat.mul_le_mul_right _ (T.size g))

theorem seen (i : q.positions) (g : G) : i ∈ cone q g ↔ home q i ∈ T.near g :=
  member _ _ _

variable {n : D → ℕ} {l : ℕ}
    (s : Layout (r.book T e) n l B)

theorem corner_near (j : s.positions) (I : Finset D) (t : D → Bool) :
    (T.face I t (e.symm (s.slot j).1.2.2)).2.val.level ∈ T.near (home s j) := by
  rw [home,block,vertex,vertex]
  exact T.edge _ _ _

variable [∀ i, Nonempty (A i)]

theorem same (j : s.positions) (x y : Word q.positions)
    (h : ∀ a ∈ cone q (home s j), x a = y a) (I : Finset D) (t : D → Bool) :
    (q.words.symm x).val I t (s.slot j).1.2.2 = (q.words.symm y).val I t (s.slot j).1.2.2 := by
  apply expand
  intro i hi
  apply h
  rw [seen]
  change (block q i).2.val.level ∈ T.near (home s j)
  rw [hi]
  exact corner_near s j _ _

def Depends (M : Check q.positions s.positions) :=
  ∀ j x y, (∀ a ∈ cone q (home s j), x a = y a) → M x j = M y j

omit [∀ i, Nonempty (A i)] in
theorem spread {M : Check q.positions s.positions} (h : Depends q s M) :
    Check.Spread M (cost A d) := by
  intro x
  let E := Finset.univ.filter fun j => x j ≠ 0
  have sub : Finset.univ.filter (fun j => M x j ≠ 0) ⊆ E.biUnion (fun i => cone s (home q i)) := by
    intro j hj
    by_contra hn
    apply (Finset.mem_filter.mp hj).2
    rw [h j x 0,map_zero]
    · rfl
    intro i hi
    by_contra ne
    exact hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,ne⟩,
      (seen _ _ _).mpr (T.symmetric ((seen q i _).mp hi))⟩)
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  have u := Finset.sum_le_sum (s:=E) (fun i _ => cap s (home q i))
  simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_comm,weight,E] using u

theorem differential (s : Layout (r.book T e) m (k+1) B) :
    Depends q s (matrix q s) := by
  intro j x y h
  rw [probe s (matrix q s x) j,probe s (matrix q s y) j]
  have eq (w) : (s.words.symm (matrix q s w)).val = δ (q.words.symm w).val := by
    change (s.words.symm (s.words (next (r.book T e) m k (q.words.symm w)))).val = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [eq,eq,enters,enters]
  simp only [Finset.sum_apply,Pi.add_apply,same q s j x y h]

/-- Section condition not used. The same edges serve a raw
word with arbitrary reported origins or inconsistent syndromes. -/
theorem raw {w : ℕ} (q : Layout (r.book T e) ((r.book T e).scalar w) 0 B)
    (profile : (r.book T e).scalar w + m = n)
    {v : Data D Z K} (ok : v ∈ space (r.book T e) m l) :
    Depends q s (applyRaw q s profile ok) := by
  intro j x y h
  rw [probe s (applyRaw q s profile ok x) j,probe s (applyRaw q s profile ok y) j,
    Scalar.Cube.act,Scalar.Cube.act,formula,formula]
  simp only [Finset.sum_apply,Pi.mul_apply,same q s j x y h]

omit [∀ i, Nonempty (A i)] in
theorem zero [DecidableEq q.positions] {M : Check q.positions s.positions} (h : Depends q s M)
    {i : q.positions} {j : s.positions} (hj : j ∉ cone s (home q i)) :
    M (Pi.single i 1) j = 0 := by
  rw [h j (Pi.single i 1) 0,map_zero]
  · rfl
  intro u hu
  have ne : u ≠ i := by
    rintro rfl
    exact hj ((seen s j _).mpr (T.symmetric ((seen q u _).mp hu)))
  exact Pi.single_eq_of_ne ne _

theorem other {w : ℕ} (u : Layout (r.book T e) ((r.book T e).scalar w) 0 B)
    (s : Layout (r.book T e) n k B)
    (profile : (r.book T e).scalar w + m = n)
    (j : s.positions) (x y : Word q.positions)
    (h : ∀ a ∈ cone q (home s j), x a = y a) (z : Word u.positions) :
    applyRaw u s profile
        (show (q.words.symm x).val ∈ space (r.book T e) m k from (q.words.symm x).property) z j =
    applyRaw u s profile
        (show (q.words.symm y).val ∈ space (r.book T e) m k from (q.words.symm y).property) z j := by
  have eq (x : Word q.positions) :
      applyRaw u s profile
        (show (q.words.symm x).val ∈ space (r.book T e) m k from (q.words.symm x).property) z j =
      B (cup (u.words.symm z).val (q.words.symm x).val (s.slot j).1.1 (s.slot j).1.2.1
        (s.slot j).1.2.2) (s.slot j).2 := s.read _ _
  rw [eq,eq,formula,formula]
  simp only [Finset.sum_apply,Pi.mul_apply,same q s j x y h]

end Marks

namespace Marks
open Tile Scalar.Cube
variable [Field K] [Fintype D] [Fintype G] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : Marks K A} {T : Tile G A} {Z H : Type} {e : Top G A ≃ Z × H}
    {I : Finset D} {Q p m d : ℕ} [Algebra Bit K] {B : K ≃ₗ[Bit] Word (Fin d)}

variable (u : Layout (r.book T e) ((r.book T e).scalar m) 0 B)
    (q : Layout (r.book T e) ((r.book T e).degree Q I p) I.card B)
    (s : Layout (r.book T e) ((r.book T e).degree Q I (p+m)) I.card B)

def load (A : D → Type) [∀ i, Fintype (A i)] (d : ℕ) := cost A d * cost A d + cost A d

def affected (i : u.positions) : Finset (q.positions ⊕ s.positions) :=
  let S := cone (B:=B) s (home (B:=B) u i)
  (S.biUnion fun j => cone q (home s j)).disjSum S

omit [∀ i, Nonempty (A i)] in
theorem envelope (i : u.positions) : (affected u q s i).card ≤ load A d := by
  rw [affected,Finset.card_disjSum]
  apply Nat.add_le_add _ (cap s _)
  refine Finset.card_biUnion_le.trans ?_
  apply le_trans (Finset.sum_le_sum (fun j _ => cap q (home s j)))
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (cap s _)

def localSign (x : Word (q.positions ⊕ s.positions)) :=
  phase (B:=B) (p:=p) (m:=m) (Q:=Q) (I:=I) u q s (fun j => x (.inl j)) (fun j => x (.inr j))

def touch [DecidableEq u.positions] : Scalar.Fourier.Touch (localSign u q s) (load A d) where
  support := affected u q s
  bound := envelope u q s
  same i x y h := by
    let profile : (r.book T e).scalar m + (r.book T e).degree Q I p = (r.book T e).degree Q I (p+m) :=
      (add_comm _ _).trans ((r.book T e).increment Q I p m).symm
    let get (x : Word (q.positions ⊕ s.positions)) := fun j => x (.inl j)
    let add (x : Word (q.positions ⊕ s.positions)) :=
      applyRaw u s profile (show (q.words.symm (get x)).val ∈ space (r.book T e) ((r.book T e).degree Q I p) I.card
        from (q.words.symm (get x)).property)
    change (∑ j, x (.inr j) * add x (Pi.single i 1) j) =
      (∑ j, y (.inr j) * add y (Pi.single i 1) j)
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ cone s (home u i)
    · rw [h _ (show Sum.inr j ∈ affected u q s i by simpa [affected] using hj)]
      apply congrArg (fun b => y (.inr j) * b)
      exact other q u s profile j (get x) (get y)
        (fun v hv => h (.inl v) (Finset.inl_mem_disjSum.mpr
          (Finset.mem_biUnion.mpr ⟨j,hj,hv⟩))) _
    have z (w) : add w (Pi.single i 1) j = 0 :=
      zero u s (raw s u profile (q.words.symm (get w)).property) hj
    rw [z,z,mul_zero,mul_zero]

end Marks

namespace Batch
open Scalar.Cube Scalar.Memory Scalar.Fourier

variable {X Y W L : Type} [Fintype X] [Fintype Y] [Fintype L] {b : ℕ}

omit [Fintype Y] in
theorem weights (x : Word (L × X)) : weight x = ∑ j, weight (fun i => x (j,i)) := by
  simp only [weight,Finset.card_filter,Fintype.sum_prod_type]

theorem spread {v : L → Check X Y} (h : ∀ j, Check.Spread (v j) b) :
    Check.Spread (batch v) b := by
  intro x
  rw [weights,weights,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h j (fun i => x (j,i))

variable [DecidableEq L] [DecidableEq W] (φ : Word X → Word Y → Word W →ₗ[Bit] Bit)

omit [Fintype X] [Fintype Y] in
theorem gate (x : Word (L × (X ⊕ Y))) (a : L) (i : W) :
    Scalar.Cube.together φ x (Pi.single (a,i) 1) =
      φ (fun j => x (a,.inl j)) (fun j => x (a,.inr j)) (Pi.single i 1) := by
  change (∑ j : L, φ (fun k => x (j,.inl k)) (fun k => x (j,.inr k))
    (fun k => (Pi.single (a,i) (1 : Bit) : Word (L × W)) (j,k))) = _
  rw [Finset.sum_eq_single a]
  · have eq : (fun k => (Pi.single (a,i) (1 : Bit) : Word (L × W)) (a,k)) = Pi.single i 1 := by
      funext k
      simp [Pi.single_apply]
    rw [eq]
  · intro j _ hj
    have eq : (fun k => (Pi.single (a,i) (1 : Bit) : Word (L × W)) (j,k)) = (0 : Word W) := by
      funext k
      simp [hj]
    rw [eq,map_zero]
  simp

def touch (h : Touch (fun x : Word (X ⊕ Y) => φ (fun j => x (.inl j)) (fun j => x (.inr j))) b) :
    Touch (Scalar.Cube.together (A:=L) φ) b where
  support i := (h.support i.2).image (Prod.mk i.1)
  bound i := Finset.card_image_le.trans (h.bound _)
  same i x y step := by
    rw [gate,gate]
    exact h.same i.2 (fun j => x (i.1,j)) (fun j => y (i.1,j))
      (fun j hj => step _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩))

end Batch

/-! ## Right systems, left actions and the projection of labels -/

namespace Tile
variable [Group G] [Group G'] (T : Tile G A)

structure Right (T : Tile G A) : Prop where
  commute : ∀ {i} t (a : A i) x y, T.step t a (x*y) = x * T.step t a y

namespace Right
variable {T} (h : T.Right)

theorem shift (h : T.Right) (x : G) : T.Over T (x * ·) := ⟨fun _ _ => rfl,fun _ a y => (h.commute _ a x y).symm⟩

variable (π : G →* G') 

def push (T : Tile G A) (π : G →* G') {i} (t : D → Bool) (a : A i) (x : G') :=
  x * π (T.step t a 1)

include h in
theorem desc (t : D → Bool) {i} (a : A i) (g : G) :
    push T π t a (π g) = π (T.step t a g) := by
  rw [push,← map_mul,← h.commute,mul_one]

/-- Preserve the parity dependence in the residue action. -/
def down (h : T.Right) (π : G →* G') : Tile G' A where
  back := T.back
  move := T.move
  own := T.own
  reverse := T.reverse
  back_corner := T.back_corner
  transverse := T.transverse
  step := push T π
  undo t a x := by
    rw [push,push,mul_assoc,← map_mul,← h.commute,mul_one,T.undo,map_one,mul_one]
  square ne t a b x := by
    rw [push,push,push,push,mul_assoc,mul_assoc,← map_mul,← map_mul,← h.commute,← h.commute,
      mul_one,mul_one,T.square ne]

theorem proj (h : T.Right) (π : G →* G') : (h.down π).Over T π :=
  ⟨fun _ _ => rfl,fun t a g => (h.desc π t a g).symm⟩

end Right

/- Restrict to selected walking axes. The discarded parities are
zero, so the same transport still determines every square. -/
namespace Select
variable {C : Type} [DecidableEq C] (f : C ↪ D)

def bits (t : C → Bool) (j : D) : Bool :=
  if h : ∃ i, f i = j then t h.choose else false

omit [DecidableEq C] [DecidableEq D] in
theorem chosen (t : C → Bool) (i : C) : bits f t (f i) = t i := by
  let h : ∃ k, f k = f i := ⟨i,rfl⟩
  rw [bits,dite_eq_left h,f.injective h.choose_spec]

theorem swap (i : C) (t : C → Bool) : bits f (toggle i t) = toggle (f i) (bits f t) := by
  funext j
  by_cases e : ∃ k, f k = j
  · obtain ⟨k,rfl⟩ := e
    rw [chosen]
    simp only [toggle,chosen,f.injective.eq_iff]
  have ne : j ≠ f i := fun h => e ⟨i,h.symm⟩
  simp [bits,e,toggle,ne]

def small (T : Tile G A) (f : C ↪ D) : Tile G (fun i => A (f i)) where
  back := T.back
  move := T.move
  own := T.own
  reverse := T.reverse
  back_corner h := T.back_corner (f.injective.ne h)
  transverse a b c := T.transverse (f.injective.ne a) (f.injective.ne b) (f.injective.ne c)
  step t := T.step (bits f t)
  undo t a x := by rw [swap,T.undo]
  square ne t a b x := by rw [swap,swap,T.square (f.injective.ne ne)]

theorem right (h : T.Right) : (small T f).Right := ⟨fun _ a x y => h.commute _ a x y⟩

end Select
end Tile

namespace Descent
variable {L X Y E : Type} [Fintype L] [Fintype X] [Fintype Y] [Fintype E]

omit [Fintype L] in
theorem mass (e : X ≃ Y × E) (f : Y → ℚ) :
    (∑ x, f (e x).1) = (Fintype.card E : ℚ) * ∑ y, f y := by
  rw [Equiv.sum_comp e (fun p => f p.1),Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]

omit [Fintype L] in
theorem size (e : X ≃ Y × E) (f : Y → ℚ) :
    energy (fun x => f (e x).1) = (Fintype.card E : ℚ) * energy f :=
  mass e (fun y => f y * f y)

theorem through [Nonempty E] {q : ℕ} (e : X ≃ Y × E) {u : L → X → X} (v : L → Y → Y)
    (h : Contracts u q) (comm : ∀ a x, (e (u a x)).1 = v a (e x).1) :
    Contracts v q := by
  intro f hf
  have a := h (fun x => f (e x).1) (by rw [mass,hf,mul_zero])
  simp only [comm] at a
  rw [size e (fun x => ∑ i, f (v i x)),size,mul_pow,mul_pow,mul_assoc,
    mul_left_comm _ ((Fintype.card E : ℚ)^8)] at a
  exact le_of_mul_le_mul_left a (by positivity)

end Descent

namespace Marks
open Tile

variable [Group G] [Fintype G] [Group G'] [Fintype G'] {H : Type} [Group H] [Fintype H]
    [Fintype D] [∀ i, Fintype (A i)] [Field K]
    {T : Tile G A} (h : T.Right) (π : G →* G') (φ : G ≃ G' × H)
    (atBase : ∀ x, (φ x).1 = π x)
    (r : Marks K A)

def over (h : T.Right) (π : G →* G') (φ : G ≃ G' × H)
    (atBase : ∀ x, (φ x).1 = π x) :
    (r.downstairs (h.down π)).Above (r.upstairs T φ) :=
  r.above (h.down π) T φ (by rw [show (fun g => (φ g).1) = π from funext atBase]; exact h.proj π)

include atBase in
omit [Fintype D] in
theorem inherits {i : D} {q : ℕ} (walk : ∀ t, Contracts (T.step (i:=i) t) q) (t : D → Bool) :
    Contracts ((h.down π).step (i:=i) t) q := by
  apply Descent.through φ _ (walk t)
  intro a x
  rw [atBase,atBase]
  exact (h.proj π).step _ _ _

include h in
omit [Fintype G'] [Fintype H] [Group G'] in
theorem translated [∀ i, Nonempty (A i)] (ψ : H → G)
    (uniform : ∀ a g, φ (ψ a * g) = ((φ g).1,a * (φ g).2))
    {m : ℕ} {f : Top G' A × H → K} (hf : f ∈ (r.upstairs T φ).sheet.space m)
    (a : H) : (fun w => f (w.1,a⁻¹*w.2)) ∈ (r.upstairs T φ).sheet.space m := by
  apply r.preserved T (split φ) (h.shift (ψ a⁻¹)) _ hf
  intro g x
  simp only [split,Equiv.coe_fn_mk,uniform]

end Marks

namespace Parameters

/-- The exponent in the base ledger is 2ν times an integer.
This proof works without a primality or a parity hypothesis on it. -/
theorem ratio {Q : ℕ} (h : 2 ≤ Q) (j : ℕ) :
    ∃ e, Q^(2*j) = (Q+1)*e + 1 := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
  have sq : Q^2 = (Q+1)*(u+1)+1 := by rw [hu]; ring
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e*Q^2+(u+1),?_⟩
    rw [Nat.mul_succ,pow_add,he]
    linear_combination (norm:=ring) sq

theorem counts {ν w n j : ℕ} (pos : 1 ≤ ν) (live : 1 ≤ j)
    (scale : w = 2*ν*j) (count : n = 2^w + 1) :
    0 < (2^w-1)/(2^ν+1) ∧ n = (2^ν+1)*((2^w-1)/(2^ν+1))+2 := by
  obtain ⟨a,ha⟩ := ratio (show 2 ≤ 2^ν from Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) pos) j
  rw [← pow_mul,show ν*(2*j) = w from by rw [scale]; ring] at ha
  have hw : 1 ≤ w := by rw [scale]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have nz : a ≠ 0 := by
    intro e
    rw [e,mul_zero,zero_add] at ha
    have : 2 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hw
    omega
  rw [count,ha,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by positivity)]
  exact ⟨Nat.pos_of_ne_zero nz,by omega⟩

theorem small {w : ℕ} (h : 48 ≤ w) : 1 ≤ (1/8:ℚ)^16 * (2^w : ℕ) := by
  have z : (2:ℚ)^48 ≤ (2^w : ℕ) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
  exact le_trans (by norm_num : 1 ≤ (1/8:ℚ)^16 * 2^48) (mul_le_mul_of_nonneg_left z (by positivity))

theorem four {ν : ℕ} (h : 18 ≤ ν) : 1522 * Book.charge (Fin 4) ≤ 2^ν := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h)
  simp only [Book.charge,Book.Cell,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin]
  decide

end Parameters

end FTQC.Chambers
end
end
