module

public import FTQCParallel.Service
public import FTQCParallel.Access

/-! # Protected subquotients and simultaneous preparations

The equation test acts on the full labels of the real blocks. Each
restriction changes the promised space and retains all syndrome work
and the original recovery radius.
-/

@[expose] public section
noncomputable section
namespace FTQC.Physical

open Compiler Matrix Ports
open scoped Classical Kronecker BigOperators

variable {m n D C R k w q d : ℕ} {g : Bank m n}
  {I J L S H P T : Type}
  [Fintype I] [Fintype J] [Fintype L] [Fintype S] [Fintype H] [Fintype P] [Fintype T]
  [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq S]
  [DecidableEq H] [DecidableEq P] [DecidableEq T]

/-- Basis reads of a block in front of any number of other live
registers. All site orders are specified by the single injection f. -/
def Readable (s : Bay I (Word L) D C R) : Prop :=
  ∀ {m n : ℕ} {P A : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
    (t : Bay P A D C R) (f : (I ⊕ P) ↪ Fin n), s.area + t.area ≤ n →
    Menu D C R (4*D) (fun g : Bank m n => ∀ x,
      g.Paths ((s.pair t).frame f) (t.frame (tailSites f)) 1 (CSS.measure x (Equiv.refl _)))

/-- A CSS presentation of the exposed register, possibly a subquotient
of a larger refreshable CSS memory. No preparation is assumed. -/
structure WordBlock (I L : Type) [Fintype I] [DecidableEq I]
    [Fintype L] [DecidableEq L] (D C R : ℕ) where
  bay : Bay I (Word L) D C R
  code : CSS I (Word L)
  flat : bay.flat = code.encode
  add : code.Additive
  read : Readable bay

namespace WordBlock

variable (s : WordBlock I L D C R)

abbrev area := s.bay.area

def full {c : CSS I (Word L)} {M : Checks c J J} (b : Block M D C R)
    (a : c.Additive) : WordBlock I L D C R where
  bay := Bay.full b
  code := c
  flat := Bay.flat_full b
  add := a
  read := by
    intro m n P A _ _ _ _ t f room
    exact (Bay.service b a t f room).map fun _ _ j x => (j x).2

theorem observe (v : CSS L (Word S)) (e : v.Additive) :
    Readable (s.bay.sub v.encode v.encode_isometry) := by
  intro m n P A _ _ _ _ t f room
  refine (s.read t f room).map ?_
  intro g _ h x
  have law := CSS.measured e x (Equiv.refl (Word S × A)) (Equiv.refl (Word L × A))
    (v.encode ⊗ₖ (1 : Mat A)) (1 : Mat A) (by ext z b; rw [wire_left,wire_mul_entry]; rfl)
  have j := (h x).sub (W:=fun z => CSS.measure x (Equiv.refl _) (v.outcome x z))
    (M:=v.encode ⊗ₖ (1 : Mat A))
    (by rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,v.encode_isometry,
        Matrix.one_mul,one_kronecker_one]) (by simp : (1 : Mat A)ᴴ * 1 = 1) law
  rw [Ready.identity] at j
  rw [Bay.sub_left]
  exact j.decode (v.outcome x) (fun z => ⟨1,(one_smul _ _).symm⟩)

def nested (v : CSS L (Word S)) (e : v.Additive) : WordBlock I S D C R where
  bay := s.bay.sub v.encode v.encode_isometry
  code := s.add.join v
  flat := by
    have j := s.add.encode v
    have hp : (fun a b : L => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq L) :=
      Subsingleton.elim _ _
    rw [hp] at j
    rw [j,← s.flat]
    exact (Matrix.mul_assoc s.bay.css.encode s.bay.input v.encode).symm
  add := s.add.linear _ e
  read := s.observe v e

theorem area_nested (v : CSS L (Word S)) (e : v.Additive) :
    (s.nested v e).area = s.area := rfl

/-- w counts all data and check work required in addition to the
retained block. k bounds both graph cost and number of intervals. -/
def Prepare (s : WordBlock I L D C R) (k w : ℕ)
    (U : ∀ A : Type, [Fintype A] → [DecidableEq A] → Op (Word L × A) A) : Prop :=
  ∀ {m n : ℕ} {P A : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
    (t : Bay P A D C R) (f : (I ⊕ P) ↪ Fin n), w + t.area ≤ n →
    Menu D C R k (fun g : Bank m n =>
      g.Lift (t.frame (tailSites f)) ((s.bay.pair t).frame f) k (U A))

abbrev Seed (k w : ℕ) (x : Bool) :=
  s.Prepare k w (fun _ _ _ => CSS.seed x (Equiv.refl _))

abbrev Uniform (k w : ℕ) (U : Submodule Bit (Word L)) :=
  s.Prepare k w (fun _ _ _ => CSS.uniform U (Equiv.refl _))

theorem seed_full {c : CSS I (Word L)} {M : Checks c J J} (b : Block M D C R)
    (a : c.Additive) (x : Bool) :
    (full b a).Seed (4*D+1) (full b a).area x := by
  intro m n P A _ _ _ _ t f room
  exact ((Bay.service b a t f room).more (Nat.le_add_right _ 1)).map
    fun _ _ j => (j x).1.weaken (Nat.le_add_left _ _)

theorem from_uniform {v : CSS L (Word S)} (e : v.Additive) {x : Bool}
    (a : s.Uniform k w (if x then v.words else v.shifts)) :
    (s.nested v e).Seed k w x := by
  intro m n P A _ _ _ _ t f room
  refine (a t f room).map ?_
  intro g _ p
  have law := CSS.paired e x (Equiv.refl (Word S × A)) (Equiv.refl (Word L × A))
    (v.encode ⊗ₖ (1 : Mat A)) (1 : Mat A) (by ext z b; rw [wire_left,wire_mul_entry]; rfl)
  have j := Compiler.Bank.Paths.sub p (W:=fun _ => CSS.seed x (Equiv.refl (Word S × A)))
    (by simp : (1 : Mat A)ᴴ * 1 = 1) (N:=v.encode ⊗ₖ (1 : Mat A))
    (by rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,v.encode_isometry,
        Matrix.one_mul,one_kronecker_one]) (fun _ => law)
  rw [Ready.identity] at j
  change g.Lift (t.frame (tailSites f)) (((s.bay.sub v.encode v.encode_isometry).pair t).frame f)
    k (CSS.seed x (Equiv.refl _))
  rw [Bay.sub_left]
  exact j

end WordBlock


namespace WordBlock

variable (s : WordBlock I L D C R)

theorem Prepare.more {U : ∀ A : Type, [Fintype A] → [DecidableEq A] → Op (Word L × A) A}
    {k' w' : ℕ} (h : s.Prepare k w U) (le : k ≤ k') (room : w ≤ w') :
    s.Prepare k' w' U := by
  intro m n P A _ _ _ _ t f sz
  exact ((h t f ((Nat.add_le_add_right room _).trans sz)).more le).map
    fun _ _ j => j.weaken le

theorem zero_uniform (h : s.Seed k w false) : s.Uniform k w ⊥ := by
  intro m n P A _ _ _ _ t f room
  refine (h t f room).map ?_
  intro g _ u
  have e : CSS.seed false (Equiv.refl (Word L × A)) =
      CSS.uniform ⊥ (Equiv.refl (Word L × A)) := by
    ext ⟨x,y⟩ i
    rw [CSS.seed_entry,CSS.uniform,wire_left]
    by_cases h : y = i <;> simp [CSS.basis,Matrix.one_apply,CSS.ketOn,h]
  dsimp only
  rw [← e]
  exact u

/-- An input zero for the narrower code is still the old zero when
the label subspace has trivial shifts. -/
theorem nested_zero (v : CSS L (Word S)) (e : v.Additive) (z : v.shifts = ⊥)
    (h : s.Seed k w false) : (s.nested v e).Seed k w false :=
  s.from_uniform e (x:=false) (by rw [ite_eq_right (by decide : ¬ (false = true)),z]; exact s.zero_uniform h)

/-- A useful slice needs only the two ordinary preparations, and
can still use the full-code reads. -/
structure Available (s : WordBlock I L D C R) (k w : ℕ) : Prop where
  room : s.area ≤ w
  zero : s.Seed k w false
  plus : s.Seed k w true

theorem Available.more {s : WordBlock I L D C R} {k' w' : ℕ}
    (h : s.Available k w) (le : k ≤ k') (a : w ≤ w') :
    s.Available k' w' :=
  ⟨h.room.trans a,Prepare.more _ h.zero le a,Prepare.more _ h.plus le a⟩

theorem available_full {c : CSS I (Word L)} {M : Checks c J J} (b : Block M D C R)
    (a : c.Additive) : (full b a).Available (4*D+1) (full b a).area :=
  ⟨le_rfl,seed_full b a false,seed_full b a true⟩

end WordBlock


namespace WordBlock
variable {s : CSS I (Word L)} {t : CSS J (Word S)} {M : Check I J}
  {U : Checks s H H} {V : Checks t P P} (a : Bay.Addition s t M)

def charge (D d : ℕ) := Bay.Addition.price D d + 5

theorem uniform_kernel (hs : Block U D C R) (ht : Block V D C R)
    (col : Check.Spread M d) (row : Check.Spread (Check.trans M) d) :
    (full hs a.source).Uniform (charge D d) ((Bay.full ht).area + (Bay.full hs).area)
      (LinearMap.ker a.map) := by
  intro m n K A _ _ _ _ u f room
  rw [add_assoc] at room
  have e := a.kernel (m:=m) hs ht u f room col row
  exact (e.more (Nat.le_add_right _ 5)).map fun _ _ p => p.weaken (Nat.le_add_left _ _)

omit [Fintype I] [Fintype J] [Fintype L] [Fintype S] [DecidableEq I] [DecidableEq J]
  [DecidableEq L] [DecidableEq S] in
theorem shifted (x : Word I) (hx : x ∈ s.words) :
    s.classOf x ∈ LinearMap.ker a.map ↔ M x ∈ t.shifts := by
  rw [LinearMap.mem_ker,a.zero]
  have e := a.shifts _ (s.rep_class hx)
  rw [map_add] at e
  exact (t.same_shift e).symm

omit [Fintype T] [DecidableEq T]
  [Fintype I] [Fintype J] [Fintype L] [Fintype S] [DecidableEq I] [DecidableEq J]
  [DecidableEq L] [DecidableEq S] in
theorem ambient {v : CSS L (Word T)} (eq : v.words = LinearMap.ker a.map)
    (zero : v.shifts = ⊥) :
    (∀ x, x ∈ (a.source.join v).words ↔ x ∈ s.words ∧ M x ∈ t.shifts) ∧
    (a.source.join v).shifts = s.shifts := by
  constructor
  · intro x
    change (x ∈ s.words ∧ s.classOf x ∈ v.words) ↔ _
    rw [eq]
    exact and_congr_right (shifted a x)
  ext x
  change (x ∈ s.words ∧ s.classOf x ∈ v.shifts) ↔ _
  rw [zero,Submodule.mem_bot]
  constructor
  · rintro ⟨h,e⟩
    have i := s.rep_class h
    rw [e] at i
    exact (s.shifts.add_mem_iff_left a.source.zero).mp i
  exact fun h => ⟨s.sub h,a.source.class_shift h⟩

include a in
/-- The resulting physical words are exactly the accepted words.
The original stabilizers and the correction period are preserved. -/
theorem selection (hs : Block U D C R) (ht : Block V D C R)
    (col : Check.Spread M d) (row : Check.Spread (Check.trans M) d) :
    ∃ (l : ℕ) (p : WordBlock I (Fin l) D C R),
      p.area = (Bay.full hs).area ∧
      p.Available (charge D d) ((Bay.full ht).area + (Bay.full hs).area) ∧
      (∀ x, x ∈ p.code.words ↔ x ∈ s.words ∧ M x ∈ t.shifts) ∧
      p.code.shifts = s.shifts := by
  obtain ⟨l,v,w,z,r⟩ := Recovery.Cube.System.present (LinearMap.ker a.map) ⊥ bot_le
  have e := Recovery.Cube.System.additive r
  let b := full hs a.source
  have plus : (b.nested v e).Seed (charge D d) ((Bay.full ht).area + b.area) true :=
    b.from_uniform e (x:=true) (by rw [ite_eq_left rfl,w]; exact uniform_kernel a hs ht col row)
  have seed : b.Seed (4*D+1) b.area false := seed_full hs a.source false
  have c : 4*D+1 ≤ charge D d := by unfold charge Bay.Addition.price; omega
  have room : b.area ≤ (Bay.full ht).area + b.area := Nat.le_add_left _ _
  exact ⟨l,b.nested v e,rfl,⟨room,b.nested_zero v e z (Prepare.more _ seed c room),plus⟩,
    ambient a w z⟩

end WordBlock


namespace WordBlock

open Clock.Triangle Check

variable {K Y : Type} [Fintype K] [DecidableEq K] [Fintype Y] [DecidableEq Y]
  {s : CSS I (Word L)} {t : CSS J (Word S)}
  {U : Checks s H H} {V : Checks t P P} {goal : Word I → Word J → Prop}

abbrev combined (s : CSS I (Word L)) (t : CSS J (Word S)) :=
  (plain I J).together s t (Equiv.sumArrowEquivProdArrow L S Bit)

omit [Fintype I] [Fintype J] [Fintype L] [Fintype S] [DecidableEq I] [DecidableEq J]
  [DecidableEq L] [DecidableEq S] in
theorem add_pair (a : s.Additive) (b : t.Additive) : (combined s t).Additive := by
  intro x y
  exact ⟨a (x ∘ Sum.inl) (y ∘ Sum.inl),b (x ∘ Sum.inr) (y ∘ Sum.inr)⟩

/-- Simultaneous membership on the original two physical registers.
Both choices of logical basis and the preparations use the same
quotient. No coherent decoding circuit is needed. -/
theorem joint (hs : Block U D C R) (ht : Block V D C R) (a : s.Additive) (b : t.Additive)
    (e : Cone.Recognizer I J K Y s.words s.shifts t.words t.shifts goal D C R) :
    ∃ (l : ℕ) (p : WordBlock (I ⊕ J) (Fin l) D C R),
      p.area = (Bay.full hs).area + (Bay.full ht).area ∧
      p.Available (charge D D) ((Bay.full e.block).area + p.area) ∧
      (∀ x y, both x y ∈ p.code.words ↔ (x ∈ s.words ∧ y ∈ t.words) ∧ goal x y) ∧
      (∀ x y, both x y ∈ p.code.shifts ↔ x ∈ s.shifts ∧ y ∈ t.shifts) := by
  have u := hs.product ht (plain I J) (plain H P) (Equiv.sumArrowEquivProdArrow L S Bit)
  have j : Bay.Addition (combined s t) e.css e.test := by
    refine ⟨add_pair a b,e.additive,?_,?_⟩
    · intro z hz
      obtain ⟨x,y,rfl⟩ := obtain_pair z
      exact e.words x hz.1 y hz.2
    intro z hz
    obtain ⟨x,y,rfl⟩ := obtain_pair z
    exact e.shifts x hz.1 y hz.2
  obtain ⟨l,p,size,k,w,z⟩ := selection j u e.block e.col e.row
  have price : (Bay.full u).area = (Bay.full hs).area + (Bay.full ht).area :=
    Bay.area_pair (Bay.full hs) (Bay.full ht)
  refine ⟨l,p,size.trans price,by rw [size]; exact k,?_,?_⟩
  · intro x y
    rw [w,e.accepts]
    rfl
  intro x y
  rw [z]
  rfl

/-- The same test also suffices for a single list when the other
placement is identically zero. No input sites for the second list. -/
theorem single {T T₀ : Submodule Bit (Word J)} (hs : Block U D C R) (a : s.Additive)
    (e : Cone.Recognizer I J K Y s.words s.shifts T T₀ goal D C R) :
    ∃ (l : ℕ) (p : WordBlock I (Fin l) D C R),
      p.area = (Bay.full hs).area ∧
      p.Available (charge D D) ((Bay.full e.block).area + p.area) ∧
      (∀ x, x ∈ p.code.words ↔ x ∈ s.words ∧ goal x 0) ∧ p.code.shifts = s.shifts := by
  let N := e.test.comp (Cone.left I J)
  have j : Bay.Addition s e.css N :=
    ⟨a,e.additive,fun x hx => e.words x hx _ T.zero_mem,
      fun x hx => e.shifts x hx _ T₀.zero_mem⟩
  have col : Spread N D := by
    intro x
    have q := e.col (both x 0)
    rwa [mass,weight_zero,add_zero] at q
  have row : Spread (trans N) D := by
    intro y
    obtain ⟨x,z,w⟩ := obtain_pair (trans e.test y)
    have q : trans N y = x := by
      apply pair_ext
      intro i
      rw [Check.paired,show N i = e.test (both i 0) from rfl,← Check.paired,w,Cone.dot,
        pair_zero,add_zero]
    have k := e.row y
    rw [w,mass] at k
    rw [q]
    exact (Nat.le_add_right _ _).trans k
  obtain ⟨l,p,size,k,w,z⟩ := selection j hs e.block col row
  refine ⟨l,p,size,by rw [size]; exact k,?_,z⟩
  intro x
  rw [w,show N x = e.test (both x 0) from rfl,e.accepts]

end WordBlock


namespace Bay
variable {A B E Z : Type} [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B]
  [DecidableEq E]

/-- All requests share the sites of one memory and one graph. The
work bound includes this memory, leaving the stated spectator alone. -/
def Family (s : Bay I A D C R) (k w : ℕ) (U : Z → Mat A) : Prop :=
  ∀ {m n : ℕ} {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
    (t : Bay P E D C R) (f : (I ⊕ P) ↪ Fin n), w + t.area ≤ n →
    Menu D C R k (fun g : Bank m n => ∀ z,
      g.Lift ((s.pair t).frame f) ((s.pair t).frame f) k (U z ⊗ₖ (1 : Mat E)))

abbrev Signs (s : Bay I A D C R) (k w : ℕ) (U : Z → A → Bit) :=
  s.Family k w (fun z => diagonal fun x => sgn (U z x))

namespace Family
variable {s : Bay I A D C R} {t : Bay J B D C R} {U : Z → Mat A}

theorem more {k' w' : ℕ} (p : s.Family k w U) (h : k ≤ k') (c : w ≤ w') :
    s.Family k' w' U := by
  intro m n P E _ _ _ _ u f r
  exact ((p u f ((Nat.add_le_add_right c _).trans r)).more h).map
    fun _ _ a z => (a z).weaken h

theorem local_run {V : Z → Mat (Word I)} (pattern : Pattern d V)
    (law : ∀ z, V z * s.flat = s.flat * U z) :
    s.Family (4*D+d+1) s.area U := by
  intro m n P E _ _ _ _ u f r
  exact ((s.paired_run s u f r pattern U law).more (Nat.le_add_right _ 1)).map
    fun _ _ a z => (a z).weaken (Nat.le_add_left _ _)

theorem sub {M : Op A B} {V : Z → Mat B} (p : s.Family k w U)
    (h : Mᴴ * M = 1) (e : ∀ z, U z * M = M * V z) :
    (s.sub M h).Family k w V := by
  intro m n P E _ _ _ _ u f r
  exact (p u f r).map fun _ _ a z => s.restrict_left s u h h f (a z) (e z)

theorem head {V : Z → Mat (A × B)} (p : (s.pair t).Family k w V)
    (u : Bay P E D C R) (f : (I ⊕ J ⊕ P) ↪ Fin n) (r : w + u.area ≤ n)
    (W : Z → Mat (A × B × E)) (e : ∀ z,
      wire (Equiv.prodAssoc A B E) * ((V z ⊗ₖ (1 : Mat E)) * wire (Equiv.prodAssoc A B E).symm)
        = W z) :
    Menu D C R k (fun g : Bank m n => ∀ z,
      g.Lift ((s.pair (t.pair u)).frame f) ((s.pair (t.pair u)).frame f) k (W z)) := by
  refine (p u (relabel f (Equiv.sumAssoc _ _ _)) r).map ?_
  intro g h a z
  obtain ⟨i,j⟩ := s.group t u f h.room
  exact i.adapt j (a z) h.margin (fun _ => ⟨1,by rw [one_smul,e]⟩)

end Family

namespace Signs
variable {s : Bay I A D C R} {t : Bay J B D C R}
  {F : Z → A × B → Bit}

theorem head (p : (s.pair t).Signs k w F)
    (u : Bay P E D C R) (f : (I ⊕ J ⊕ P) ↪ Fin n) (r : w + u.area ≤ n) :
    Menu D C R k (fun g : Bank m n => ∀ z,
      g.Signs ((s.pair (t.pair u)).frame f) k (fun x => F z (x.1,x.2.1))) := by
  refine Family.head p u f r (fun z => diagonal (fun x => sgn (F z (x.1,x.2.1)))) ?_
  intro z
  ext ⟨x,y,v⟩ ⟨a,b,d⟩
  rw [wire_left,wire_mul_entry]
  by_cases h : x = a <;> by_cases i : y = b <;> simp [diagonal,Matrix.one_apply,h,i]

theorem inside {H : Z → A → Bit} (p : s.Signs k w H) (u : Bay P E D C R)
    (f : (I ⊕ P) ↪ Fin n) (r : w + u.area ≤ n) :
    Menu D C R k (fun g : Bank m n => ∀ z,
      g.Signs ((s.pair u).frame f) k (fun x => H z x.1)) := by
  refine (p u f r).map ?_
  intro g _ a z
  have e : diagonal (fun x => sgn (H z x)) ⊗ₖ (1 : Mat E) =
      diagonal (fun x : A × E => sgn (H z x.1)) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases h : x = y <;> simp [diagonal,Matrix.one_apply,h]
  have b := a z
  rw [e] at b
  exact b

end Signs

end Bay


namespace Test
variable {A : Type} [Fintype A] [DecidableEq A]

def phase (M : Check L S) (A : Type) [DecidableEq A] :=
  diagonal (fun z : Word S × Word L × A => sgn (pair z.1 (M z.2.1)))

theorem stored (M : Check L S) :
    phase M A * CSS.seed true (Equiv.refl (Word S × Word L × A)) =
      (fourier S ⊗ₖ (1 : Mat (Word L × A))) *
        (wire (add M A) * CSS.seed false (Equiv.refl (Word S × Word L × A))) := by
  rw [CSS.seed_zero,wire_mul]
  ext ⟨y,z⟩ x
  rw [phase,diagonal_mul,CSS.seed_entry,wire_mul_entry]
  by_cases h : z = x
  · subst z
    simp [CSS.basis,fourier,add,Matrix.one_apply,mul_comm]
  simp [CSS.basis,Matrix.one_apply,add,h]

theorem report (M : Check L S) (b : Word S) :
    CSS.measure true (Equiv.refl (Word S × Word L × A)) b *
      (phase M A * CSS.seed true (Equiv.refl (Word S × Word L × A))) =
        diagonal (fun x : Word L × A => if M x.1 = b then (1:ℂ) else 0) := by
  rw [stored,← measured,← Matrix.mul_assoc]
  have e : wire (Equiv.refl (Word S × Word L × A)) = 1 := by
    ext x y
    by_cases h : x = y <;> simp [wire,Matrix.one_apply,h]
  simp only [CSS.measure,CSS.basis,Bool.false_eq_true,↓reduceIte,e,Matrix.mul_one]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (read _ b),← mul_kronecker_mul,fourier_sq,Matrix.one_mul,Matrix.mul_assoc]

/-- The sign against another unrestricted plus state tests exactly
the induced logical functional. -/
theorem by_sign {q₁ q₂ q₃ : ℕ} (M : Check L S)
    (s : Frame n A) (t : Frame n (Word L × A)) (v : Frame n (Word S × Word L × A))
    (w : g.Margin)
    (first : g.Lift s t q₁ (CSS.seed true (Equiv.refl _)))
    (second : g.Lift t v q₂ (CSS.seed true (Equiv.refl _)))
    (move : g.Lift v v q₃ (phase M A))
    (free : g.Paths v t 1 (CSS.measure true (Equiv.refl _)))
    (offset : ∀ y : Word L, g.Lift t t 1 (wire fun z => (z.1+y,z.2))) :
    g.Lift s t (q₁+(q₂+q₃)+1+1) (CSS.uniform (LinearMap.ker M) (Equiv.refl _)) := by
  have stage := first.seq (second.seq move w) w
  have h : g.Paths s t (q₁+(q₂+q₃)+1) (fun b : Word S =>
      (diagonal (fun x : Word L × A => if M x.1 = b then (1:ℂ) else 0)) *
        CSS.seed true (Equiv.refl (Word L × A))) := by
    refine Compiler.Bank.Paths.bind stage (W:=fun _ => CSS.measure true (Equiv.refl _))
      (fun _ => free) w ?_
    intro _ b
    refine ⟨1,?_⟩
    rw [one_smul,← Matrix.mul_assoc,report]
  exact Compiler.Bank.Paths.bind h (W:=fun b (_ : Unit) => wire (shift A (Check.lift M b)))
    (fun b => offset _) w (fun b _ => centered M b)

end Test

namespace WordBlock
variable {k₁ k₂ k₃ w₁ w₂ w₃ : ℕ} {s : WordBlock I L D C R} {t : WordBlock J S D C R}

def testPrice (D k₁ k₂ k₃ : ℕ) := k₁ + k₂ + k₃ + 4*D + (4*D+10) + 2
def testSpace (a b c : ℕ) := a+b+c

/-- The kernel of a pairing with the second register restricted to
its own label space. It suffices to expose this pairing on the two
promised subspaces, even for the corrections. -/
theorem via_pairing (hs : s.Available k₁ w₁) (ht : t.Available k₂ w₂) (M : Check L S)
    (couple : (t.bay.pair s.bay).Signs k₃ w₃
      (fun _ : Unit => fun z => pair z.1 (M z.2))) :
    s.Uniform (testPrice D k₁ k₂ k₃) (testSpace w₁ w₂ w₃) (LinearMap.ker M) := by
  intro m n P A _ _ _ _ u f room
  have ra := hs.room
  have rb := ht.room
  unfold testSpace at room
  have h : t.bay.area + (s.bay.pair u).area ≤ n := by
    rw [Bay.area_pair]
    unfold area at ra rb
    omega
  obtain ⟨v,hv⟩ := extendSites f (show Fintype.card J + Fintype.card (I ⊕ P) ≤ n from
    (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans h)
  have i := hs.plus (m:=m) u f (by omega)
  have j := ht.plus (m:=m) (s.bay.pair u) v (by rw [Bay.area_pair]; unfold area at ra; omega)
  have p := t.read (m:=m) (s.bay.pair u) v h
  have a := Bay.Signs.head (m:=m) couple u v (by omega)
  have b := s.bay.offset (m:=m) s.flat s.add u f (by unfold area at ra; omega)
  rw [hv] at j p
  have work := ((i.both j).both (a.both p)).both b
  refine (work.more (show _ ≤ testPrice D k₁ k₂ k₃ by unfold testPrice; omega)).map ?_
  rintro g ok ⟨⟨⟨z,x⟩,y,w⟩,v⟩
  exact (Test.by_sign M _ _ _ ok.margin z x (y ()) (w true) v).weaken (by unfold testPrice; omega)

end WordBlock


namespace WordBlock
variable {s : WordBlock I L D C R}

theorem all_uniform (h : s.Seed k w true) : s.Uniform k w ⊤ := by
  intro m n P A _ _ _ _ t f room
  refine (h t f room).map ?_
  intro g _ u
  refine Compiler.Bank.Paths.decode u id (fun _ => ⟨amp (Fintype.card (Word L)),?_⟩)
  dsimp only
  ext ⟨x,y⟩ i
  rw [CSS.seed_entry,Matrix.smul_apply,CSS.uniform,wire_left]
  by_cases h : y = i <;> simp [CSS.basis,fourier,CSS.ketOn,pair_zero,Matrix.one_apply,h]

/-- Discard the rejected labels while retaining precisely the old
stabilizers. The label coordinates here are arbitrary. -/
theorem restrict {U : Submodule Bit (Word L)}
    (room : s.area ≤ w) (start : s.Seed k w false) (test : s.Uniform k w U) :
    ∃ (l : ℕ) (p : WordBlock I (Fin l) D C R),
      p.area = s.area ∧ p.Available k w ∧
      (∀ x, x ∈ p.code.words ↔ x ∈ s.code.words ∧ s.code.classOf x ∈ U) ∧
      p.code.shifts = s.code.shifts := by
  obtain ⟨l,v,a,b,r⟩ := Recovery.Cube.System.present U ⊥ bot_le
  have e := Recovery.Cube.System.additive r
  refine ⟨l,s.nested v e,rfl,⟨room,s.nested_zero v e b start,
    s.from_uniform e (x:=true) (by rw [ite_eq_left rfl,a]; exact test)⟩,?_,?_⟩
  · intro x
    change (x ∈ s.code.words ∧ s.code.classOf x ∈ v.words) ↔ _
    rw [a]
  ext x
  change (x ∈ s.code.words ∧ s.code.classOf x ∈ v.shifts) ↔ _
  rw [b,Submodule.mem_bot]
  constructor
  · rintro ⟨h,z⟩
    have j := s.code.rep_class h
    rw [z] at j
    exact (s.code.shifts.add_mem_iff_left s.add.zero).mp j
  exact fun h => ⟨s.code.sub h,s.add.class_shift h⟩

omit [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] in
theorem project (M : Check L S) (onto : Function.Surjective M) :
    ∃ v : CSS L (Word S), v.Additive ∧ v.words = ⊤ ∧
      v.shifts = LinearMap.ker M ∧ ∀ y, M (v.rep y) = y := by
  choose r h using onto
  let v : CSS L (Word S) := {
    words := ⊤
    shifts := LinearMap.ker M
    sub := le_top
    rep := r
    word := fun _ => Submodule.mem_top
    distinct := fun x y e => by
      rw [LinearMap.mem_ker,map_add,h,h] at e
      exact add_right_cancel (e.trans (twiceWord y).symm)
    onto := fun x _ => ⟨M x,by rw [LinearMap.mem_ker,map_add,h,twiceWord]⟩ }
  refine ⟨v,?_,rfl,rfl,h⟩
  intro x y
  change r (x+y) + (r x + r y) ∈ LinearMap.ker M
  rw [LinearMap.mem_ker,map_add,map_add,h,h,h,twiceWord]

/-- Forget all invisible coordinates. Here we prescribe the label map
itself, so a second use of this result can refer to the same displayed
binary positions. -/
theorem quotient (M : Check L S) (onto : Function.Surjective M)
    (room : s.area ≤ w) (start : s.Seed k w true)
    (test : s.Uniform k w (LinearMap.ker M)) :
    ∃ p : WordBlock I S D C R, p.area = s.area ∧ p.Available k w ∧
      p.code.words = s.code.words ∧
      (∀ x, x ∈ p.code.shifts ↔ x ∈ s.code.words ∧ M (s.code.classOf x) = 0) ∧
      (∀ x ∈ s.code.words, p.code.classOf x = M (s.code.classOf x)) := by
  obtain ⟨v,e,a,b,r⟩ := project M onto
  refine ⟨s.nested v e,rfl,⟨room,
    s.from_uniform e (x:=false) (by rw [ite_eq_right (by decide : ¬ (false = true)),b]; exact test),
    s.from_uniform e (x:=true) (by rw [ite_eq_left rfl,a]; exact all_uniform start)⟩,?_,?_,?_⟩
  · ext x
    change (x ∈ s.code.words ∧ s.code.classOf x ∈ v.words) ↔ _
    simp [a]
  · intro x
    change (x ∈ s.code.words ∧ s.code.classOf x ∈ v.shifts) ↔ _
    rw [b,LinearMap.mem_ker]
  intro x h
  apply CSS.class_eq
  let y := M (s.code.classOf x)
  refine ⟨s.code.words.add_mem h (s.code.word _),?_⟩
  change s.code.classOf (x + s.code.rep (v.rep y)) ∈ v.shifts
  rw [s.add.class_add h (s.code.word _),CSS.Additive.class_rep,b,LinearMap.mem_ker,map_add,r]
  exact twiceWord y

end WordBlock


namespace WordBlock

variable {k₁ k₂ k₃ w₁ w₂ w₃ : ℕ} {s : WordBlock I L D C R} {t : WordBlock J S D C R}
  (F : Word L →ₗ[Bit] Word S →ₗ[Bit] Bit)

def evaluations : Check L S where
  toFun x i := F x (Pi.single i 1)
  map_add' x y := by ext i; rw [map_add]; rfl
  map_smul' a x := by ext i; rw [map_smul]; rfl

omit [Fintype L] [DecidableEq L] in
theorem reads (x : Word L) (y : Word S) : pair y (evaluations F x) = F x y :=
  (pair_comm _ _).trans (pair_dual (F x) y)

omit [Fintype L] [DecidableEq L] in
theorem vanishes (x : Word L) :
    x ∈ LinearMap.ker (evaluations F) ↔ ∀ y, F x y = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h y
    rw [← reads,h,pair_zero]
  exact fun h => funext fun i => h (Pi.single i 1)

/-- Project to the subspace annihilated by every available test in
one coherent round, without postselection on the report. -/
theorem impose (hs : s.Available k₁ w₁) (ht : t.Available k₂ w₂)
    (couple : (t.bay.pair s.bay).Signs k₃ w₃
      (fun _ : Unit => fun z => F z.2 z.1)) :
    ∃ (l : ℕ) (p : WordBlock I (Fin l) D C R), p.area = s.area ∧
      p.Available (testPrice D k₁ k₂ k₃) (testSpace w₁ w₂ w₃) ∧
      (∀ x, x ∈ p.code.words ↔ x ∈ s.code.words ∧ ∀ y, F (s.code.classOf x) y = 0) ∧
      p.code.shifts = s.code.shifts := by
  have k : k₁ ≤ testPrice D k₁ k₂ k₃ := by unfold testPrice; omega
  have w : w₁ ≤ testSpace w₁ w₂ w₃ := by unfold testSpace; omega
  obtain ⟨l,p,a,b,c,d⟩ := restrict (hs.room.trans w) (Prepare.more _ hs.zero k w)
    (via_pairing hs ht (evaluations F) (by simp_rw [reads]; exact couple))
  exact ⟨l,p,a,b,fun x => by rw [c,vanishes],d⟩

/-- Discard precisely the invisible part of the placed sections.
The probes need only separate the retained value, and may be highly
redundant. -/
theorem display (hs : s.Available k₁ w₁) (ht : t.Available k₂ w₂)
    (M : Check L T) (onto : Function.Surjective M)
    (separates : ∀ x, (∀ y, F x y = 0) ↔ M x = 0)
    (couple : (t.bay.pair s.bay).Signs k₃ w₃
      (fun _ : Unit => fun z => F z.2 z.1)) :
    ∃ p : WordBlock I T D C R, p.area = s.area ∧
      p.Available (testPrice D k₁ k₂ k₃) (testSpace w₁ w₂ w₃) ∧
      p.code.words = s.code.words ∧
      (∀ x, x ∈ p.code.shifts ↔ x ∈ s.code.words ∧ M (s.code.classOf x) = 0) ∧
      (∀ x ∈ s.code.words, p.code.classOf x = M (s.code.classOf x)) := by
  have k : k₁ ≤ testPrice D k₁ k₂ k₃ := by unfold testPrice; omega
  have w : w₁ ≤ testSpace w₁ w₂ w₃ := by unfold testSpace; omega
  have e : LinearMap.ker M = LinearMap.ker (evaluations F) := by
    ext x
    rw [vanishes,separates,LinearMap.mem_ker]
  refine quotient M onto (hs.room.trans w) (Prepare.more _ hs.plus k w) ?_
  rw [e]
  exact via_pairing hs ht _ (by simp_rw [reads]; exact couple)

end WordBlock

end FTQC.Physical
end
end
