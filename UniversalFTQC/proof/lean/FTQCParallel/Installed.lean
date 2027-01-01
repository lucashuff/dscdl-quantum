module

public import FTQCParallel.Cells
public import FTQCParallel.Jets

/-! # Installation on the same pair of prime powers

The right restriction uses four walking places. The suspended array
uses the fifth on the left. The two occurrence estimates are on
exactly the coefficient spaces read by the scalar compiler.
-/

@[expose] public section
noncomputable section
open FTQC FTQC.Chambers
open scoped Classical BigOperators

namespace FTQC.Walking
open Geometry.Walk JetWalk
variable {M ν : ℕ} {B : Base 5 2 M ν} (p : B.Stationary) (e g : ℕ)

def all : Tile (p.Labels e g) B.model.Letter where
  back := B.model.back
  move := B.model.move
  step t a x := x * p.letter e g t a
  own a := B.model.own a a
  reverse := B.model.reverse
  undo t a x := by
    rw [mul_assoc]
    exact (congrArg (x * ·) (Faces.back B.w B.unique p.s (Base.Stationary.depth e g)
      p.apart (p.π e g) t a)).trans (mul_one x)
  back_corner := B.model.back_corner
  transverse := B.model.transverse
  square ne t a b x := by
    rw [mul_assoc,mul_assoc]
    exact congrArg (x * ·) (Faces.square B.w B.unique p.s (Base.Stationary.depth e g)
      p.apart (p.π e g) t ne a b)

theorem right_all : (all p e g).Right :=
  ⟨fun _ _ _ _ => mul_assoc _ _ _⟩

def keep : Fin 4 ↪ Fin 5 := Fin.castSuccEmb
abbrev Letters (B : Base 5 2 M ν) := fun i => B.model.Letter (keep i)

def right : Tile (p.Labels e g) (Letters B) := Tile.Select.small (all p e g) keep

theorem commutes : (right p e g).Right :=
  Tile.Select.right (all p e g) keep (right_all p e g)

abbrev Fixed := JetWalk.Cover.Base₂ p.x p.y
abbrev H := JetWalk.Cover.Deck₂ e p.x p.y g
abbrev Tops := Tile.Top (Fixed p) (Letters B)

variable [NeZero e] [NeZero g]
abbrev split := JetWalk.Cover.region e p.x p.y g
abbrev reduce := JetWalk.Cover.base e p.x p.y g
def residue := (commutes p e g).down (reduce p e g)
theorem first (x : p.Labels e g) : (split p e g x).1 = reduce p e g x := rfl

variable {K : Type} [Field K] (r : Marks K (Letters B))

abbrev base := r.downstairs (residue p e g)
abbrev top := r.upstairs (right p e g) (split p e g)

def above : (base p e g r).Above (top p e g r) :=
  r.over (commutes p e g) (reduce p e g) (split p e g) (first p e g)

variable [∀ i, Fintype (Letters B i)] [Fintype (p.Labels e g)]

omit [NeZero e] [NeZero g] in
theorem mixing (i : Fin 4) (t : Fin 4 → Bool) :
    Counting.Contracts ((right p e g).step (i:=i) t) (B.w (keep i)).size := by
  let : Fintype (B.model.Letter (keep i)) := inferInstanceAs (Fintype (Letters B i))
  exact p.mixing e g (Tile.Select.bits keep t) (i:=keep i)

omit [NeZero e] [NeZero g] [Fintype (p.Labels e g)] [∀ i, Fintype (Letters B i)] in
theorem long (B : Base 5 2 M ν) (large : 18 ≤ ν) (i : Fin 4) :
    48 ≤ (B.w (keep i)).width := by
  have u := B.gap
  have a : 18*2 ≤ ν * (M + 2 * ((keep i).val+1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [Place.width,B.spacing]
  omega

def up (large : 18 ≤ ν) (i : Fin 4) :
    (top p e g r).Link i (B.w (keep i)).size :=
  r.link (right p e g) (Marks.split (split p e g)) (mixing p e g i)
    (Parameters.small (long B large i))

variable [Fintype (Fixed p)] [Fintype (H p e g)]

def down (large : 18 ≤ ν) (i : Fin 4) :
    (base p e g r).Link i (B.w (keep i)).size :=
  r.link (residue p e g) (Equiv.refl _)
    (Marks.inherits (commutes p e g) (reduce p e g) (split p e g) (first p e g) (mixing p e g i))
    (Parameters.small (long B large i))

omit [Fintype (H p e g)] [Fintype (Fixed p)] [Fintype (p.Labels e g)] in
theorem scale (large : 18 ≤ ν) (grades : ∀ i, r.size i =
    ((B.w (keep i)).size-1)/(2^ν+1)) : (base p e g r).Scale (2^ν) := by
  have count (i : Fin 4) := Parameters.counts (ν:=ν) (w:=(B.w (keep i)).width)
    (n:=Fintype.card (Letters B i)) (j:=M+2*((keep i).val+1)) (by omega) (by omega)
    (by rw [Place.width,B.spacing]; ring)
    (by
      rw [← Nat.card_eq_fintype_card,Place.width,B.spacing,← two_mul,← mul_assoc]
      exact Base.Cover.letter_count (B:=B) (keep i))
  exact ⟨Parameters.four large,fun i => by change 0 < r.size i; rw [grades]; exact (count i).1,
    fun i => by change _ = _ * r.size i + 2; rw [grades]; exact (count i).2⟩

omit [Fintype (H p e g)] [Fintype (Fixed p)] in
theorem acts [∀ i, Nonempty (Letters B i)] (m : ℕ) (f : Tops p × H p e g → K)
    (hf : f ∈ (top p e g r).sheet.space m) (a : H p e g) :
    (fun w => f (w.1,a⁻¹*w.2)) ∈ (top p e g r).sheet.space m :=
  Marks.translated (commutes p e g) (split p e g) r (JetWalk.Cover.translate e p.x p.y g)
    (JetWalk.Cover.uniform e p.x p.y g) hf a

end FTQC.Walking


namespace FTQC.Walking
open Geometry Geometry.Walk Lines
variable {M ν : ℕ} {B : Base 5 2 M ν} (p : B.Stationary)

local instance finite (B : Base 5 2 M ν) (i : Fin 5) : Fintype (B.model.k i) :=
  (B.w i).finite

local instance binary (B : Base 5 2 M ν) (i : Fin 5) : CharP (B.model.k i) 2 :=
  (B.w i).binary

abbrev WalkField (B : Base 5 2 M ν) (i : Fin 5) := Lines.Coordinate.Aux (B.w i).d

def source : Fin 5 ⊕ Bool → Type
  | .inl a => WalkField B a
  | .inr j => (p.s j).k

local instance structureAt : ∀ i, Field (source p i)
  | .inl a => inferInstanceAs (Field (WalkField B a))
  | .inr j => (p.s j).field

local instance finiteAt : ∀ i, Finite (source p i)
  | .inl a => by
    have pos := (B.w a).pos
    let : NeZero (((B.w a).d+(B.w a).d)+((B.w a).d+(B.w a).d)) := ⟨by omega⟩
    exact inferInstanceAs (Finite (WalkField B a))
  | .inr j => inferInstanceAs (Finite (p.s j).k)

local instance binaryAt : ∀ i, CharP (source p i) 2
  | .inl a => inferInstanceAs (CharP (WalkField B a) 2)
  | .inr j => (p.s j).binary

/-- The two stationary fields and all quadratic walking charts can
be taken in one finite field of arbitrary prescribed minimum size. -/
theorem finiteField (limit : ℕ) :
    ∃ (a : ℕ) (_ : NeZero a), limit < Nat.card (GaloisField 2 a) ∧
      Nonempty (∀ i, WalkField B i →+* GaloisField 2 a) ∧
      Nonempty (∀ i, (p.s i).k →+* GaloisField 2 a) := by
  obtain ⟨a,h,n,⟨f⟩⟩ := Jets.Extension.common (source p) limit
  exact ⟨a,h,n,⟨fun i => f (.inl i)⟩,⟨fun i => f (.inr i)⟩⟩

variable {K : Type} [Field K] [CharP K 2] (odd : Odd M) (φ : ∀ i, WalkField B i →+* K)
include odd in
theorem powers (B : Base 5 2 M ν) (i : Fin 5) :
    Fintype.card (B.model.k i) - 1 ∣ (2^(B.w i).d+1)*Grid.Jets.unitDegree B i := by
  change Fintype.card (B.w i).k - 1 ∣ _
  rw [(B.w i).card,pow_add]
  exact Panel.cycle (Grid.Jets.progression B odd i) (Grid.Jets.index B odd i)

def rows (B : Base 5 2 M ν) (o : Odd M) (a : ∀ i, WalkField B i →+* K) :
    Panel.Rows B.model keep K :=
  Panel.instantiate B.model keep (fun j => (B.w j).d) (Grid.Jets.unitDegree B)
    (fun i => (B.w i).pos) (fun i => (B.w i).card) (powers o B) a

def marks (B : Base 5 2 M ν) (o : Odd M) (a : ∀ i, WalkField B i →+* K) :=
  Panel.marks (rows B o a)

variable (e g : ℕ)
theorem matchRight : Panel.Matches (P:=B.model) (f:=keep) (right p e g) := fun _ _ => rfl

variable [NeZero e] [NeZero g]
theorem matchResidue : Panel.Matches (P:=B.model) (f:=keep) (residue p e g) := fun _ _ => rfl

variable [∀ i, Fintype (Letters B i)]

theorem installedScale (large : 18 ≤ ν) :
    (base p e g (marks B odd φ)).Scale (2^ν) :=
  scale p e g (marks B odd φ) large (fun _ => rfl)

variable [∀ i, Nonempty (Letters B i)] [Fintype (p.Labels e g)]

theorem section_of_two {n : ℕ} (h : Tops p × H p e g → K)
    (zero : ∀ i, Panel.Test (rows B odd φ) (right p e g) (Marks.split (split p e g))
      ((top p e g (marks B odd φ)).scalar n) h (fun _ => false) i)
    (one : ∀ i, Panel.Test (rows B odd φ) (right p e g) (Marks.split (split p e g))
      ((top p e g (marks B odd φ)).scalar n) h (Chambers.Point.toggle i (fun _ => false)) i) :
    h ∈ (top p e g (marks B odd φ)).sheet.space n :=
  Panel.two (matchRight p e g) (fun _ => dvd_mul_left _ _) zero one

end FTQC.Walking


namespace FTQC.Walking
open Recovery JetWalk Geometry.Walk Geometry.Walk.Counting
variable {M ν : ℕ} {B : Base 5 2 M ν} (p : B.Stationary) (e g : ℕ)

abbrev directions (B : Base 5 2 M ν) := Recovery.Walking.dirs B.model keep

def actual : Family (directions B) :=
  ⟨p.Labels e g,1,right p e g⟩

abbrev last : Fin 5 := Fin.last 4

def leftWalk (b : Bool) (a : B.model.Letter last) (x : p.Labels e g) :=
  if b then p.letter e g (fun _ => false) a * x else p.left e g a * x

def suspension : Extra.Left (actual p e g) (B.model.Letter last) where
  seed := B.model.letter last none
  walk := leftWalk p e g
  undo b a x := by
    change leftWalk p e g (!b) a (leftWalk p e g b a x) = x
    let w := p.letter e g (fun _ => false) a
    cases b
    · exact (mul_assoc w w⁻¹ x).symm.trans
        ((congrArg (fun r : p.Labels e g => r * (show p.Labels e g from x)) (mul_inv_cancel w)).trans
          (one_mul (show p.Labels e g from x)))
    exact (mul_assoc w⁻¹ w x).symm.trans
      ((congrArg (fun r : p.Labels e g => r * (show p.Labels e g from x)) (inv_mul_cancel w)).trans
        (one_mul (show p.Labels e g from x)))
  comm := by
    intro i t a b u x
    change leftWalk p e g b u x * p.letter e g (Tile.Select.bits keep t) (i:=keep i) a = _
    cases b
    · exact mul_assoc (p.left e g u) x _
    exact mul_assoc (p.letter e g (fun _ => false) u) x _

variable [∀ i, Fintype (B.model.Letter i)] [Fintype (p.Labels e g)]

local instance dirFin (B : Base 5 2 M ν) [∀ i, Fintype (B.model.Letter i)] (i : Fin 4) :
    Fintype ((directions B).Letter i) :=
  inferInstanceAs (Fintype (B.model.Letter (keep i)))

local instance labelFin : Fintype (actual p e g).Group :=
  inferInstanceAs (Fintype (p.Labels e g))

theorem selected (I : Finset (Fin 4)) (i : Fin 4) (h : i ∉ I) (t : Fin 4 → Bool) :
    Contracts (Components.across (actual p e g) I (i:=i) t) (B.w (keep i)).size := by
  have ht : keep i ∉ (I.map keep : Set (Fin 5)) := by simpa using h
  let f := p.letter e g (Tile.Select.bits keep t) (i:=keep i)
  let : Fintype (p.Side e g (I.map keep : Set (Fin 5))) := inferInstanceAs
    (Fintype (p.Labels e g × (∀ j : ↥(I.map keep), B.model.Letter j.val)))
  exact Components.select (G:=p.Labels e g) (L:=B.model.Letter) keep I
    (fun a x => x * f a) (fun _ a b => B.model.move a b)
    (p.right e g (i:=keep i) (I.map keep : Set (Fin 5)) ht (Tile.Select.bits keep t))

theorem leftBoth (b : Bool) :
    Contracts ((suspension p e g).walk b) (B.w last).size := by
  cases b
  · exact p.frozen e g (i:=last)
  let j : Equiv.Perm (B.model.Letter last) :=
    ⟨B.model.back,B.model.back,B.model.back_back,B.model.back_back⟩
  let t := Geometry.Point.toggle last (fun _ : Fin 5 => false)
  have m := JetWalk.Faces.opposite (p.mixing e g t (i:=last))
  refine Components.reindex j.symm (Equiv.refl (p.Labels e g)) ?_ m
  intro a x
  have h : p.letter e g (fun _ => false) (j.symm a) * p.letter e g t a = 1 := by
    have u := JetWalk.Faces.back B.w B.unique p.s (Base.Stationary.depth e g)
      p.apart (p.π e g) (fun _ => false) (j.symm a)
    change p.letter e g (fun _ => false) (j.symm a) * p.letter e g t (j (j.symm a)) = 1 at u
    rw [j.apply_symm_apply] at u
    exact u
  exact congrArg (· * x) (inv_eq_of_mul_eq_one_left h)

open Geometry.Grid
abbrev rate (ν : ℕ) := ((2 : ℚ) ^ (ν * Scale.mixing 5))⁻¹

theorem installed (big : 8 * Scale.mixing 5 ≤ M) :
    Mixing (actual p e g) (rate ν) ∧
    Mixing (Extra.family (suspension p e g)) (rate ν) := by
  have h : 0 < rate ν := by unfold rate; positivity
  exact ⟨Recovery.mixing h (fun I i hi =>
    ⟨Components.full (selected p e g I i hi) (B.decay (keep i) big)⟩),
    Extra.mixing _ h (B.decay last big) (leftBoth p e g)
      (fun I i hi => ⟨_,B.decay (keep i) big,selected p e g I i hi⟩)⟩

end FTQC.Walking



namespace FTQC.Recovery.Cube
open Geometry Geometry.Grid
open scoped Classical BigOperators
variable {D K : Type} [Fintype D] [DecidableEq D] [Field K] [CharP K 2]
    {P : Letters D} {T : Recovery.Family P} [∀ i, Fintype (P.Letter i)]
    [Fintype T.Group] [Fintype (Faces T)] [DecidableEq (Faces T)] {E : D → Finset K}
    {n M ν : ℕ}

theorem on_grid (B : Walk.Base n 2 M ν) (ρ : D ↪ Fin n) (odd : Odd M)
    (big : 8 * Grid.Scale.mixing n ≤ M)
    (len : ∀ i, (E i).card = (B.w (ρ i)).size+1)
    (a : ScalarPair.Scale P E) (h : ScalarPair.Roots E) (m : D → ℕ)
    (g : a.atlas.Consistent (Tensor.rows (h.codes m) Unit) T)
    (low : ∀ i, Grid.Scale.rate B (ρ i) ≤ m i + 1)
    (high : ∀ i, Grid.Scale.rate B (ρ i) + m i < (E i).card)
    (mix : Mixing T (((2:ℚ) ^ (ν * Grid.Scale.mixing n))⁻¹)) :
    (a.atlas.code (h.codes m) g).system.Solved (Grid.factor D (Grid.Scale.bins n ν)) := by
  have t := subgrid B odd ρ (space E) (fun w hw i => by rw [← len]; exact h.law i _ (hw i))
  have dim : Fintype.card D ≤ n :=
    (Fintype.card_le_of_injective ρ ρ.injective).trans_eq (Fintype.card_fin n)
  have pos : 1 ≤ Grid.Scale.bins n ν := Nat.succ_le_of_lt (by unfold Grid.Scale.bins; positivity)
  obtain ⟨s,p⟩ := subset_bounds (c:=(2^ν)^Grid.Scale.a n) (l:=(2^ν)^Grid.Scale.depth n M) pos dim
  refine scalar a.atlas h m g (v:=fun i => Grid.Scale.rate B (ρ i)) low high
    (l:=(2^ν)^Grid.Scale.depth n M) t (by positivity) ?_ ?_ pos (by positivity) mix ?_
  · intro i
    apply s.trans
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 8*2^ν)).mpr
      (by rw [mul_comm]; exact Grid.Scale.cap B (ρ i) big)
  · intro i; rw [len]; exact Grid.Scale.cover B (ρ i)
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  have e : 2 * Grid.factor D (Grid.Scale.bins n ν) * Fintype.card D ≤ 2^(ν * Grid.Scale.mixing n) := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2 p).trans (by rw [← mul_assoc]; exact Grid.Scale.margin B.pos n)
  exact_mod_cast e

end FTQC.Recovery.Cube


namespace FTQC.Walking
open Geometry Geometry.Walk Lines Recovery
attribute [local instance] finite binary dirFin labelFin

variable {M ν : ℕ} {B : Base 5 2 M ν} (p : B.Stationary) (e g : ℕ)
    {K : Type} [Field K] [CharP K 2] (o : Odd M) (φ : ∀ i, WalkField B i →+* K)

def five : Option (Fin 4) ↪ Fin 5 where
  toFun
    | none => last
    | some i => keep i
  inj' := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact False.elim (Fin.castSucc_ne_last j h.symm)
    · exact False.elim (Fin.castSucc_ne_last i h)
    exact congrArg some (keep.injective h)

def panel (B : Base 5 2 M ν) (o : Odd M) (φ : ∀ i, WalkField B i →+* K) :
    Panel.Rows B.model (Function.Embedding.refl _) K :=
  Panel.instantiate B.model _ (fun j => (B.w j).d) (Grid.Jets.unitDegree B)
    (fun i => (B.w i).pos) (fun i => (B.w i).card) (powers o B) φ

abbrev leftGrid := Panel.grid (panel B o φ) last
abbrev orderLeft := Panel.index (panel B o φ) (fun _ => false) last
theorem unity : ∀ x ∈ leftGrid o φ, x ^ (leftGrid o φ).card = 1 := Panel.unity (panel B o φ) last

theorem sizeRight (i : Fin 4) :
    (Panel.grid (rows B o φ) i).card = (B.w (keep i)).size+1 :=
  (Panel.size _ _).trans (congrArg (· + 1) (B.w (keep i)).card)

theorem sizeLeft :
    (leftGrid o φ).card = (B.w last).size+1 :=
  (Panel.size _ _).trans (congrArg (· + 1) (B.w last).card)

def height (B : Base 5 2 M ν) := ((B.w last).size+1)/4

theorem enough (B : Base 5 2 M ν) : 3 ≤ (B.w last).size := by
  have v : 2 ≤ (B.w last).width := by
    unfold Place.width
    have := (B.w last).pos
    omega
  exact (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide : 0 < 2) v)

theorem room (B : Base 5 2 M ν) :
    0 < height B ∧ height B + height B < (B.w last).size + 1 :=
  (Window.quarter (q:=2^ν) (by positivity) (enough B)).2

def levels (B : Base 5 2 M ν) (f : Fin 4 → ℕ) (i : Fin 4) :=
  f i * Grid.Jets.unitDegree B (keep i)

def Narrow (ν : ℕ) (f : Fin 4 → ℕ) := ∀ i, 1 ≤ f i ∧ f i ≤ 2^ν

theorem sections {j : ℕ} (large : 18 ≤ ν) (lo : 1 ≤ j) (hi : j ≤ 40) :
    Narrow ν (fun _ => 2*j) := by
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) large
  intro i
  dsimp only
  omega

theorem memories {j : ℕ} (large : 18 ≤ ν) (hi : j ≤ 40) (I : Finset (Fin 4)) :
    Narrow ν (fun i => Scalar.Book.base (2^ν) I i + 2*j) := by
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) large
  intro i
  dsimp only [Scalar.Book.base]
  split <;> omega

variable (f : Fin 4 → ℕ)

omit [CharP K 2] in
theorem degree (i : Fin 4) : (rows B o φ i).grade ∣ levels B f i :=
  dvd_mul_left _ _

theorem window (B : Base 5 2 M ν) (f : Fin 4 → ℕ) (large : 18 ≤ ν) (fits : Narrow ν f) (i : Fin 4) (o : Odd M) :
    Window.Fits (2^ν) (B.w (keep i)).size (levels B f i) := by
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) large
  exact Window.between (by omega)
    ((Grid.Jets.square B _).trans (Grid.Jets.index B o _).symm)
    (fits i).1 (fits i).2

def memory := Recovery.Walking.code (rows B o φ) (levels B f) (actual p e g)
  (matchRight p e g) (degree o φ f)

def raised (w : Bool → B.model.Letter last → Kˣ) :=
  Extra.code (suspension p e g) (orderLeft o φ) w
    (Recovery.Walking.scale (rows B o φ) (levels B f)) (Recovery.Walking.roots (rows B o φ))
    (unity o φ) (levels B f) (height B - 1)
    (Recovery.Walking.consistent (rows B o φ) (levels B f) (actual p e g)
      (matchRight p e g) (degree o φ f))

variable [∀ i, Fintype (B.model.Letter i)] [Fintype (p.Labels e g)]

local instance faceFin {D : Type} [Fintype D] [DecidableEq D] {P : Recovery.Letters D}
    (T : Family P) [∀ i, Fintype (P.Letter i)] [Fintype T.Group] : Fintype (Recovery.Faces T) :=
  @Fintype.ofFinite _ (Recovery.finite (T:=T))

theorem recovered (large : 18 ≤ ν) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (fits : Narrow ν f) :
    (memory p e g o φ f).system.Solved (Grid.factor (Fin 4) (Grid.Scale.bins 5 ν)) := by
  refine Recovery.Cube.on_grid B keep o big (sizeRight o φ)
    (Recovery.Walking.scale (rows B o φ) (levels B f)) (Recovery.Walking.roots (rows B o φ))
    (levels B f) (Recovery.Walking.consistent (rows B o φ) (levels B f) (actual p e g)
      (matchRight p e g) (degree o φ f))
    (fun i => (window B f large fits i o).1) ?_ (installed p e g big).1
  intro i
  rw [sizeRight]
  exact (window B f large fits i o).2

theorem suspended (large : 18 ≤ ν) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (fits : Narrow ν f) (w : Bool → B.model.Letter last → Kˣ) :
    (raised p e g o φ f w).system.Solved
      (Grid.factor (Option (Fin 4)) (Grid.Scale.bins 5 ν)) := by
  let E := Extra.grid (leftGrid o φ) (Panel.grid (rows B o φ))
  let m := Extra.profile (height B-1) (levels B f)
  have len (i) : (E i).card = (B.w (five i)).size + 1 := by
    cases i with
    | none => exact sizeLeft o φ
    | some i => exact sizeRight o φ i
  have d (i) : Window.Fits (2^ν) (B.w (five i)).size (m i) := by
    cases i with
    | none => exact (Window.quarter (q:=2^ν) (by positivity) (enough B)).1
    | some i => exact window B f large fits i o
  let a := Recovery.Walking.scale (rows B o φ) (levels B f)
  have h := Recovery.Walking.roots (rows B o φ)
  have c := Recovery.Walking.consistent (rows B o φ) (levels B f) (actual p e g)
    (matchRight p e g) (degree o φ f)
  refine Recovery.Cube.on_grid B five o big len
    (Extra.scale (suspension p e g) (orderLeft o φ) w a) (Extra.roots h (unity o φ))
    m (Extra.consistent (suspension p e g) (orderLeft o φ) w a h (unity o φ)
      (levels B f) (height B-1) c) (fun i => (d i).1) ?_ (installed p e g big).2
  intro i
  rw [len]
  exact (d i).2

end FTQC.Walking
end
end
