module

public import FTQCParallel.Recovery
public import FTQCParallel.ScalarLines

/-! # Coefficient-field charts for the two local recovery problems

A point of a star specifies the active letters. The retained slice
of the product grid records the rest. All local changes of coordinates
take place before restriction of scalars.
-/

@[expose] public section
noncomputable section
namespace FTQC.Recovery
open Chambers Matrix Geometry.Grid
open scoped BigOperators
variable {D : Type}

section
/-! ## From local line coordinates to the weighted star inequality

The complementary degrees use the original list of axes. The already
specified coordinates are held on one slice, rather than introducing a
multiplicity that depends on the face type. -/
open Geometry.Transfer
open scoped Classical
variable [Fintype D] [DecidableEq D] {P : Letters D} {T : Family P}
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

/-- Coordinates for the differential and a retraction, using
the same field throughout. Only equations, grade membership
and blockwise support are required here. -/
structure Chart (C : Row T A) (I : Finset D) (z : Flag T) (E : D → Finset K)
    (L : D → Submodule K (Stack E U)) extends Coordinates E I z where
  send : A → Sheets E U
  back : ℕ → Sheets E U → A
  send_zero : send 0 = 0
  back_zero : ∀ r, back r 0 = 0
  ext : ∀ {r y w}, Rel Iᶜ r y w → back r y = back r w
  encode : ∀ {j r x}, j+r = Fintype.card D → x ∈ C.grade j → Over C.blocks I z x →
    Geometry.Grid.Family L Iᶜ (space E) r (send x)
  decode : ∀ {j r y}, j+r = Fintype.card D → Geometry.Grid.Family L Iᶜ (space E) r y →
    back r y ∈ C.grade j ∧ Over C.blocks I z (back r y)
  retract : ∀ {j r x}, j+r = Fintype.card D → x ∈ C.grade j → Over C.blocks I z x →
    back r (send x) = x
  forward : ∀ {j r x}, j+(r+1) = Fintype.card D → x ∈ C.grade j → Over C.blocks I z x →
    Rel Iᶜ r (bd Iᶜ (send x)) (send (C.δ x))
  reverse : ∀ {r y}, r ≤ Fintype.card D → Geometry.Grid.Family L Iᶜ (space E) (r+1) y →
    C.δ (back (r+1) y) = back r (bd Iᶜ y)
  upper : ∀ {j r x}, j+r = Fintype.card D → x ∈ C.grade j → Over C.blocks I z x →
    ∀ J ∈ (Iᶜ).powersetCard r, footprint (send x) J ⊆ toCoordinates.seen C.blocks x J
  lower : ∀ {j r y}, j+r = Fintype.card D → Geometry.Grid.Family L Iᶜ (space E) r y →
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
    (hy : Geometry.Grid.Family L Iᶜ (space E) (r+1) y) :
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
      high (occ C.blocks y) I z ≤ (Geometry.Grid.factor D k : ℚ) * high (occ C.blocks (C.δ x)) I z := by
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
  rw [mul_left_comm (fibre _ _) (Geometry.Grid.factor D k : ℚ),← c.toCoordinates.total_eq _ _ (C.pure v) e,
    ← c.toCoordinates.total_eq _ _ (C.pure (C.up a)) t]
  exact_mod_cast l.trans (u.trans (Nat.mul_le_mul_left _ m))

end Chart

variable [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [Fintype U] [CharP K 2]

/-- Concrete consumer of the graded charts. The symbol index type can
absorb arbitrary systems on the fixed axes and any spectator. -/
theorem from_charts
    (h : ∀ I z, ∃ L : D → Submodule K (Stack E U),
      Nonempty (Chart C I z E L) ∧ Nonempty (Data E L k)) :
    C.Local (Geometry.Grid.factor D k) where
  exactBelow hj I _ z x a b u := by
    obtain ⟨_,⟨c⟩,⟨d⟩⟩ := h I z
    exact c.exactBelow d hj a b u
  filling hj I _ z x a b := by
    obtain ⟨_,⟨c⟩,⟨d⟩⟩ := h I z
    exact c.filling d hj a b

end Row

end

section
open Geometry.Grid
open scoped Classical
variable [Fintype D] [DecidableEq D] {P : Letters D} {T : Family P}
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


end

namespace Coordinates
open Geometry.Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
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

end Coordinates

namespace Cube.System
open Geometry.Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    {K : Type} [Field K] {A : Type} [Fintype A] (C : System T A K) {I J : Finset D} {z : Flag T}

def slot (I : Finset D) (z : Flag T) (J : Finset D) (i : A) :=
  Star I z (C.face i) ∧ (C.face i).1ᶜ = J

theorem slot_type {i : A} (h : C.slot I z J i) :
    J ⊆ Iᶜ ∧ C.shape i + J.card = Fintype.card D := by
  rw [← h.2]
  exact ⟨Finset.compl_subset_compl.mpr h.1.1,Finset.card_add_card_compl _⟩


omit [Fintype D] in
theorem propagates {a b : A} (h : Star I z (C.face a)) (e : C.M b a ≠ 0) :
    Star I z (C.face b) := star.mpr ((star.mp h).trans (C.incidence e))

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

end Cube.System

namespace Cube.System
open Geometry.Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    {K : Type} [Field K] {A : Type} [Fintype A] {C : System T A K} {I J : Finset D} {z : Flag T}
    {U : Type} {E : D → Finset K} {V : D → Type}

def colSum (G : A → Stack E U) : (A → K) →ₗ[K] Stack E U where
  toFun x := ∑ i, x i • G i
  map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [Finset.smul_sum,mul_smul]

def supported (C : System T A K) (I : Finset D) (z : Flag T) (J : Finset D)
    (x : A → K) := ∀ i, ¬C.slot I z J i → x i = 0

def agrees (c : Coordinates E I z) (R₀ : D → Submodule K (Stack E U))
    (J : Finset D) (y : Stack E U) := y ∈ On E U c.slice ∧ ∀ i ∈ J, y ∈ R₀ i

def select (C : System T A K) (I : Finset D) (z : Flag T) (J : Finset D) :
    (A → K) →ₗ[K] (A → K) where
  toFun x a := if C.slot I z J a then x a else 0
  map_add' x y := by funext a; by_cases h : C.slot I z J a <;> simp [h]
  map_smul' c x := by funext a; by_cases h : C.slot I z J a <;> simp [h]


def render (C : System T A K) (I : Finset D) (z : Flag T)
    (G : A → Stack E U) (x : A → K) : Sheets E U :=
  fun J => colSum G (C.select I z J x)

def Pure (C : System T A K) (I : Finset D) (z : Flag T)
    (r : ℕ) (x : A → K) :=
  ∀ a, x a ≠ 0 → Star I z (C.face a) ∧ ((C.face a).1ᶜ).card = r

/-- Field columns over a specified corner. Each column expands
only into its complementary flat. For each type the columns give
a basis of the local tensor product on the corner slice. Only the
single-column incidence rule is needed to intertwine all arrows. -/
structure Table (C : System T A K) (c : Coordinates E I z)
    (R₀ : D → Submodule K (Stack E U)) where
  G : A → Stack E U
  localize : ∀ a, Star I z (C.face a) → ∀ w u, G a (w,u) ≠ 0 →
    w.val ∈ c.slice ∧ c.label (C.face a).1ᶜ w.val = C.face a
  rows : ∀ a, Star I z (C.face a) → ∀ i ∈ (C.face a).1ᶜ, G a ∈ R₀ i
  independent : ∀ J ⊆ Iᶜ, ∀ x y, C.supported I z J x → C.supported I z J y →
    colSum G x = colSum G y → x = y
  span : ∀ J ⊆ Iᶜ, ∀ w, agrees c R₀ J w → ∃ x, C.supported I z J x ∧ colSum G x = w
  restrict : ∀ a, Star I z (C.face a) → ∀ i ∈ (C.face a).1ᶜ,
    colSum G (C.select I z (((C.face a).1ᶜ).erase i) (fun b => C.M b a)) = G a

variable {c : Coordinates E I z} {R₀ : D → Submodule K (Stack E U)}

namespace Table
variable (p : Table C c R₀) {r : ℕ} {x y : A → K}

theorem selected (C : System T A K) (I : Finset D) (z : Flag T) (J : Finset D) (x : A → K) :
    C.supported I z J (C.select I z J x) := fun _ n => ite_eq_right n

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
  have u : C.select I z J (p.unpack r y) = h.choose := by
    funext b
    by_cases w : C.slot I z J b
    · rw [show C.select I z J (p.unpack r y) b = p.unpack r y b from ite_eq_left w]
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
    C.render I z p.G (fun b => C.M b a) J =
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
  have r : C.select I z J (fun b => C.M b a) = 0 := by
    funext b
    by_cases e : C.slot I z J b
    · rw [show C.select I z J (fun b => C.M b a) b = C.M b a from ite_eq_left e]
      have v : C.M b a = 0 := by
        by_contra n
        obtain ⟨i,g,w⟩ := C.slot_step u n
        rw [e.2] at g w
        exact h ⟨i,g,w⟩
      rw [v,Pi.zero_apply]
    exact selected _ _ _ _ _ _ e
  rw [render,r,map_zero,Finset.sum_eq_zero (fun i hi => ite_eq_right (fun e => h ⟨i,hi,e⟩))]

theorem transition (a : C.Pure I z r x) :
    C.render I z p.G (C.diff x) = bd Iᶜ (C.render I z p.G x) := by
  funext J
  have e : C.diff x = ∑ i : A, x i • (fun b => (C.M b i : K)) := by
    funext b
    simp [diff_at,Finset.sum_apply,mul_comm]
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


theorem derivative {r : ℕ} (h : C.Pure I z (r+1) x) :
    C.Pure I z r (C.diff x) := by
  intro b n
  rw [diff_at] at n
  obtain ⟨a,_,v⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  obtain ⟨u,w⟩ := mul_ne_zero_iff.mp v
  have e : C.M b a ≠ 0 := u
  have y := C.rise e
  have t := (h a w).2
  rw [Finset.card_compl] at t
  refine ⟨C.propagates (h a w).1 e,?_⟩
  rw [Finset.card_compl]
  unfold shape at y
  omega

def Stable (c : Coordinates E I z) (L : D → Submodule K (Stack E U)) : Prop :=
  ∀ {i}, i ∈ Iᶜ → ∀ {x}, x ∈ L i → c.keep U x ∈ L i

theorem read (p' : Table C c R₀) (a : Stable c R₀)
    {y : Sheets E U} (g : Geometry.Grid.Family R₀ Iᶜ (space E) r y)
    (j : J ⊆ Iᶜ) (h : J.card = r) :
    C.render I z p'.G (p'.unpack r y) J = c.keep _ (y J) :=
  p'.unpack_image _ j h ⟨c.keep_on _,fun i hi => a (j hi)
    ((g J j h).2 i hi)⟩

theorem commute (p' : Table C c R₀) (a : Stable c R₀)
    {y : Sheets E U} (g : Geometry.Grid.Family R₀ Iᶜ (space E) (r+1) y) :
    C.diff (p'.unpack (r+1) y) = p'.unpack r (bd Iᶜ y) := by
  refine p'.unique (derivative (p'.unpack_pure _ _)) (p'.unpack_pure _ _) ?_
  rw [p'.transition (p'.unpack_pure _ _)]
  intro J j h
  rw [p'.read a g.bd j h,bd,bd,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨b,d⟩ := Finset.mem_sdiff.mp hi
  exact p'.read a g (Finset.insert_subset b j) (by rw [Finset.card_insert_of_notMem d,h])

theorem witness {w : Site E} {u : U} (n : C.render I z p.G x J (w,u) ≠ 0) :
    ∃ i, C.slot I z J i ∧ x i ≠ 0 ∧ w.val ∈ c.slice ∧ c.label J w.val = C.face i := by
  change (∑ i, C.select I z J x i • p.G i) (w,u) ≠ 0 at n
  rw [Finset.sum_apply] at n
  obtain ⟨i,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  have m : C.slot I z J i := by
    by_contra a
    exact h (by rw [selected _ _ _ _ _ _ a,zero_smul]; rfl)
  change C.select I z J x i * p.G i (w,u) ≠ 0 at h
  rw [show C.select I z J x i = x i from ite_eq_left m] at h
  have r := p.localize i m.1 w u (mul_ne_zero_iff.mp h).2
  rw [m.2] at r
  exact ⟨i,m,(mul_ne_zero_iff.mp h).1,r⟩

theorem present {a : A} (h : C.slot I z J a) (n : x a ≠ 0) :
    ∃ w : Site E, w.val ∈ c.slice ∧ c.label J w.val = C.face a ∧
      ∃ u, C.render I z p.G x J (w,u) ≠ 0 := by
  by_contra g
  let y := fun b => if C.face b = C.face a then C.select I z J x b else 0
  have hy : C.supported I z J y := by
    intro b e
    simp [y,selected _ _ _ _ _ b e]
  have e : colSum p.G y = colSum p.G 0 := by
    rw [map_zero]
    funext ⟨w,u⟩
    have l : colSum p.G y (w,u) =
        if w.val ∈ c.slice ∧ c.label J w.val = C.face a then
          C.render I z p.G x J (w,u) else 0 := by
      change (∑ i, y i • p.G i) (w,u) = if _ then (∑ i, C.select I z J x i • p.G i) (w,u) else 0
      rw [Finset.sum_apply,Finset.sum_apply]
      trans ∑ i : A, if w.val ∈ c.slice ∧ c.label J w.val = C.face a then
        (C.select I z J x i • p.G i) (w,u) else 0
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
end Cube.System

namespace Coordinates
open Geometry.Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
  {I J : Finset D} {z : Flag T} {K : Type} {E : D → Finset K}

def Resolves (c : Coordinates E I z) : Prop :=
  ∀ J, ∀ v ∈ space E, ∀ w ∈ space E, v ∈ c.slice → w ∈ c.slice →
    c.label J v = c.label J w → ∀ i ∉ J, v i = w i

theorem resolves {c : Coordinates E I z} (a : ∀ i, P.Letter i ≃ ↥(E i))
    (e : c = ofLetters I z a) : c.Resolves := by
  subst c
  intro J v hv w hw _ _ r i hi
  unfold label at r
  have g := (agree.mp (specified r (by
    simp [ofLetters,hv,hw]))).2.2 i (Finset.mem_compl.mpr hi)
  simp only [ofLetters,dite_eq_left hv,dite_eq_left hw] at g
  exact congrArg Subtype.val ((a i).symm.injective g)

end Coordinates

namespace Cube.System
open Geometry.Grid
open scoped Classical
variable {K : Type} [Field K]
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    {A : Type} [Fintype A] {C : System T A K} {I J : Finset D} {z : Flag T}
    {U : Type} {E : D → Finset K} {V : D → Type}
    {j r : ℕ} {x : Vec A K} {y : A → K}

theorem embed (e : j + r = Fintype.card D) (v : x ∈ C.grade j)
    (w : Over C.faceBlocks I z x) : C.Pure I z r x := by
  intro a h
  have n : x a ≠ 0 := h
  have t := (C.live x (C.face a)).mpr ⟨a,rfl,n⟩
  refine ⟨w _ t,?_⟩
  rw [Finset.card_compl,C.pure v _ t]
  omega

theorem project (e : j + r = Fintype.card D) (h : C.Pure I z r y) :
    y ∈ C.grade j ∧ Over C.faceBlocks I z y := by
  have a (i : A) (n : y i ≠ 0) := h i n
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
    {R₀ : D → Submodule K (Stack E U)}

/-- Primal chart. Independence on a single type ensures that a
local primitive cannot create a new occupied flat in the retraction. -/
def primalFor (p : Table C c R₀) (keep : Stable c R₀) (a : c.FlatLabels) (b : c.Resolves) :
    Row.Chart C.row I z E R₀ where
  toCoordinates := c
  send x := C.render I z p.G x
  back r y := p.unpack r y
  send_zero := by funext; simp [render,select,colSum]
  back_zero r := p.unpack_zero r
  ext e := by rw [p.unpack_congr e]
  encode := by
    intro j r x _ _ _ J _ _
    refine ⟨?_,(p.image _ _).2⟩
    intro w n
    exact (n ⟨site_in w,fun _ h => hold_mem _ h (site_in w)⟩).elim
  decode := by
    intro j r y h _
    exact project h (p.unpack_pure _ _)
  retract := by
    intro j r x e v w
    exact p.decode_render (embed e v w)
  forward := by
    intro j r x e v w J _ _
    change bd Iᶜ _ J = C.render I z p.G (C.diff x) J
    rw [← p.transition (embed e v w)]
  reverse := by
    intro r y _ g
    exact p.commute keep g
  upper := by
    intro j r x e v u J t w h
    obtain ⟨hw,d,g,k,n⟩ := Finset.mem_filter.mp h
    obtain ⟨i,f,s,m,q⟩ := p.witness n
    have l := Coordinates.same a (Finset.mem_powersetCard.mp t).1 (site_in d)
      (Fintype.mem_piFinset.mp hw) g
    refine Finset.mem_filter.mpr ⟨hw,l.2.mp m,(C.live x _).mpr ⟨i,q.symm.trans l.1,?_⟩⟩
    exact s
  lower := by
    intro j r y e f J t w h
    obtain ⟨hw,d,k⟩ := Finset.mem_filter.mp h
    obtain ⟨i,l,n⟩ := (C.live _ _).mp k
    have u : p.unpack r y i ≠ 0 := n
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
end Cube.System

namespace Cube.System.Table
open Geometry.Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    {K : Type} [Field K] {A : Type} [Fintype A] {C : System T A K} {I J : Finset D} {z : Flag T}
    {U : Type} {E : D → Finset K} {V : D → Type}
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
      have q := (Geometry.Grid.duality φ (p.readOut w (Pi.single u 1))).trans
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
  rw [← Geometry.Grid.duality φ v]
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

end Cube.System.Table

namespace Coordinates
open Geometry.Grid Cube
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    {I J : Finset D} {z : Flag T} {K : Type} {E : D → Finset K}
    {c : Coordinates E I z} {v : D → K} {f : Faces T}

theorem follow {J L : Finset D} (a : J ⊆ L) (c : Coordinates E I z) (v : D → K) :
    Under (c.label L v) (c.label J v) := along (Finset.compl_subset_compl.mpr a) _


omit [Fintype D] in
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

theorem realize (c : Coordinates E I z) (s : Star I z f) :
    ∃ w : Site E, w.val ∈ c.slice ∧ c.label f.1ᶜ w.val = f := by
  obtain ⟨_,d,h,a⟩ := s
  obtain ⟨v,m,b⟩ := c.cover d h
  exact ⟨⟨v,Fintype.mem_piFinset.mpr m⟩,by simpa only [slice,Set.mem_ofPred_eq,b] using h,
    by simpa only [label,compl_compl,b] using a⟩

theorem top (c : Coordinates E I z) (s : Star I z f) (e : f.1.card = Fintype.card D) :
    ∃ w : Site E, w.val ∈ c.slice ∧ c.label ∅ w.val = f := by
  obtain ⟨w,t,q⟩ := c.realize s
  rw [Finset.eq_univ_of_card _ e] at q
  exact ⟨w,t,by simpa using q⟩

end Coordinates

namespace Cube.System
open Geometry.Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    {K : Type} [Field K] {A : Type} [Fintype A] {C : System T A K} {I J : Finset D} {z : Flag T}
    {U : Type} {E : D → Finset K} {V : D → Type}
    {c : Coordinates E I z} {R₀ : D → Submodule K (Stack E U)}
    {w : Site E} {a : A} {f : Faces T} {r : ℕ} {x y : Faces T → A → K}

def Narrow (C : System T A K) (I : Finset D) (z : Flag T) (r : ℕ)
    (x : Faces T → A → K) :=
  ∀ f a, x f a ≠ 0 → Star I z f ∧ (f.1ᶜ).card = r ∧ C.shape a = Fintype.card D ∧ Under f (C.face a)

def Test (C : System T A K) (x : Faces T → A → K) :=
  ∀ f i, Under f (C.face i) → ∑ u, C.M u i * x f u = 0


theorem find_top {W : Type} {F : D → Finset W} (c : Coordinates F I z) (u : C.Narrow I z r x) (h : x f a ≠ 0) :
    ∃ w : Site F, w.val ∈ c.slice ∧ C.face a = c.label ∅ w.val ∧ c.label f.1ᶜ w.val = f := by
  obtain ⟨m,_,q,g⟩ := u _ _ h
  obtain ⟨w,t,e⟩ := c.top (star.mpr ((star.mp m).trans g)) q
  exact ⟨w,t,e.symm,Coordinates.chain t m (by rw [e]; exact g)⟩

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

theorem visible (s : c.Resolves) (j : J ⊆ Iᶜ) (e : J.card = r) (y : Sheets E U) :
    p.dress (p.strip r y) J = c.keep U (y J) := by
  funext ⟨w,u⟩
  by_cases t : w.val ∈ c.slice
  · have g := p.determines t (p.showAt w (p.strip r y (c.label J w.val))) (fun z => y J (w,z))
      (fun a b => (p.showAt_val s t _ b).trans (p.strip_val s j e _ t b))
    exact (ite_eq_left t).trans ((congrFun g u).trans (ite_eq_left t).symm)
  exact (ite_eq_right t).trans (ite_eq_right t).symm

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
    p.G a ⬝ᵥ p.dress x f.1ᶜ = ∑ b, C.M b a * x f b := by
  have l := p.restrict a d.1 i (by rw [d.2]; simp)
  rw [d.2,Finset.erase_singleton] at l
  rw [← l]
  change (∑ b, C.select I z ∅ (fun b => C.M b a) b • p.G b) ⬝ᵥ _ = _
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
    (h : Geometry.Grid.Family S₀ Iᶜ (space E) r y) :
    C.Test (p.strip r y) := by
  intro f d g
  by_contra n
  obtain ⟨b,_,l⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  obtain ⟨t,q⟩ := mul_ne_zero_iff.mp l
  have m : C.M b d ≠ 0 := t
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

variable {l : Lists T A K}

theorem Narrow.right (g : C.Narrow I z (r+1) l) : C.Narrow I z r (C.H l) := by
  intro f a h
  obtain ⟨u,i,v,q,e⟩ := C.side_live h
  obtain ⟨t,d,m,_⟩ := g _ _ e
  refine ⟨star.mpr ((star.mp t).trans (side_le _ _ _)),?_,m,u⟩
  rw [side_type,Finset.card_compl,Finset.card_erase_of_mem v] at d
  have := Finset.card_pos.mpr (show f.1.Nonempty from ⟨i,v⟩)
  rw [Finset.card_compl]
  omega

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

variable [CharP K 2] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [Fintype (Faces T)] {k : ℚ}
    {j : ℕ}

theorem top_data (s : C.row.Local k) (e : j + r = Fintype.card D)
    (g : l ∈ (Kernel.row (C.stair s) (C.charts s)).grade j)
    (u : Over (listBlocks (K:=K) T A) I z l) :
    C.Narrow I z r l ∧ C.Test l := by
  obtain ⟨a,b⟩ := (C.top_iff s j l).mp g
  constructor
  · intro f i n
    obtain ⟨v,t,m⟩ := a _ _ n
    exact ⟨u f (fun h => n (congrFun (show l f = 0 from h) i)),
      by rw [Finset.card_compl,v]; omega,t,m⟩
  exact b

theorem from_data (s : C.row.Local k) (e : j + r = Fintype.card D)
    (g : C.Narrow I z r x) (u : C.Test x) :
    x ∈ (Kernel.row (C.stair s) (C.charts s)).grade j ∧
      Over (listBlocks (K:=K) T A) I z x := by
  have a := g
  constructor
  · apply (C.top_iff s j _).mpr
    refine ⟨?_,u⟩
    intro f i n
    obtain ⟨_,m,t,h⟩ := a _ _ n
    refine ⟨?_,t,h⟩
    rw [Finset.card_compl] at m
    have := Finset.card_le_univ f.1
    omega
  intro f n
  obtain ⟨i,b⟩ := Function.ne_iff.mp (show x f ≠ 0 from n)
  exact (a _ _ b).1

end Cube.System

namespace Cube.System.Table
open Geometry.Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    {K : Type} [Field K] {A : Type} [Fintype A] {C : System T A K} {I J : Finset D} {z : Flag T}
    {U : Type} {E : D → Finset K} {V : D → Type}
    {c : Coordinates E I z} {R₀ : D → Submodule K (Stack E U)}
    {w : Site E} {a : A} {f : Faces T} {r : ℕ} {l : Lists T A K}
    [Fintype U] (p : Table C c R₀)

theorem eval_bd (w : Site E) (a : A) (y : Sheets E U) :
    p.evalAt w a (fun u => bd Iᶜ y J (w,u)) =
      ∑ i ∈ Iᶜ \ J, p.evalAt w a (fun u => y (insert i J) (w,u)) := by
  simp only [evalAt,bd,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]


theorem forth (s : c.Resolves) (g : C.Narrow I z r l) :
    bd Iᶜ (p.dress l) = p.dress (C.H l) := by
  funext J ⟨w,u⟩
  by_cases t : w.val ∈ c.slice
  · refine congrFun (p.determines t (fun u => bd Iᶜ (p.dress l) J (w,u)) (fun u =>
      p.dress (C.H l) J (w,u)) ?_) u
    intro a b
    rw [p.eval_bd]
    simp only [dress,ite_eq_left t,p.showAt_val s t _ b,g.value t b]
  simp [bd,Finset.sum_apply,dress,t]

theorem back_arrow (s : c.Resolves) (r : ℕ) (y : Sheets E U) :
    C.H (p.strip (r+1) y) = p.strip r (bd Iᶜ y) := by
  have v := p.strip_in (r+1) y
  refine n_ext (K:=K) c (Narrow.right v) (p.strip_in r (bd Iᶜ y)) ?_
  intro J j e w t a b
  rw [v.value t b]
  simp only [p.strip_val s j e _ t b,p.eval_bd]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hi
  rw [p.strip_val s (Finset.insert_subset m j) (by rw [Finset.card_insert_of_notMem n,e]) _ t b]

theorem strip_congr {u v : Sheets E U} (e : Rel Iᶜ r u v) :
    p.strip r u = p.strip r v := by
  funext f a
  unfold strip
  split
  · rename_i h
    rw [e _ (Finset.compl_subset_compl.mpr h.1.1) h.2.1]
  rfl

theorem shows (s : c.Resolves) (h : c.FlatLabels) (x : Lists T A K) (j : J ⊆ Iᶜ) :
    footprint (p.dress x) J ⊆ c.seen (listBlocks (K:=K) T A) x J := by
  intro v n
  simp only [footprint,Finset.mem_filter] at n
  obtain ⟨m,w,e,u,g⟩ := n
  have t : w.val ∈ c.slice := by by_contra a; exact g (ite_eq_right a)
  obtain ⟨l,r⟩ := Coordinates.same h j (site_in w) (Fintype.mem_piFinset.mp m) e
  refine Finset.mem_filter.mpr ⟨m,r.mp t,?_⟩
  change x (c.label J v) ≠ 0
  rw [← l]
  intro q
  have b := (p.showAt_zero s t (x (c.label J w.val))).mpr (by simp [q])
  exact g ((ite_eq_left t).trans (congrFun b u))

theorem used_flat (s : c.Resolves) (y : Sheets E U)
    (j : J ⊆ Iᶜ) (e : J.card = r) :
    c.seen (listBlocks (K:=K) T A) (p.strip r y) J ⊆ footprint y J := by
  intro v n
  obtain ⟨m,t,u⟩ := Finset.mem_filter.mp n
  obtain ⟨a,b⟩ := Function.ne_iff.mp (show p.strip r y (c.label J v) ≠ 0 from u)
  have q : p.strip r y (c.label J v) a ≠ 0 := b
  obtain ⟨w,h,g,l⟩ := find_top c (p.strip_in r y) q
  rw [show (c.label J v).1ᶜ = J from compl_compl _] at l
  rw [← l,p.strip_val s j e _ h g] at q
  obtain ⟨o,_,a⟩ := Finset.exists_ne_zero_of_sum_ne_zero q
  simp only [footprint,Finset.mem_filter]
  exact ⟨m,w,s _ _ (site_in w) _ (Fintype.mem_piFinset.mp m) h t l,
    o,(mul_ne_zero_iff.mp a).2⟩

variable [CharP K 2] {L : Tensor.Codes E V} [∀ i, Fintype (V i)] [Fintype T.Group]
    [∀ i, Fintype (P.Letter i)] [Fintype (Faces T)] {k : ℚ}

/-- The transpose corner chart uses the very same table as the
primal one. No separate top exactness or rank assumption. -/
def oppositeFor {S₀ : D → Submodule K (Stack E U)} (p : Table C c R₀)
    (s : c.Resolves) (a : c.FlatLabels) (h : Paired c R₀ S₀)
    (g : C.row.Local k) :
    Row.Chart (Kernel.row (C.stair g) (C.charts g)) I z E
      S₀ where
  toCoordinates := c
  send x := p.dress x
  back r y := p.strip r y
  send_zero := by
    funext J ⟨w,o⟩
    by_cases t : w.val ∈ c.slice
    · exact (ite_eq_left t).trans (congrFun
        ((p.showAt_zero s t ((0 : Lists T A K) (c.label J w.val))).mpr (by simp)) o)
    exact ite_eq_right t
  back_zero r := by
    funext f i
    unfold strip
    split
    · split <;> simp [evalAt]
    rfl
  ext e := by rw [p.strip_congr e]
  encode := by
    intro j r x e v u J b _
    refine ⟨?_,fun i hi => p.lines s h (top_data (K:=K) g e v u).2 b hi⟩
    intro w n
    exact (n ⟨site_in w,fun _ a => hold_mem _ a (site_in w)⟩).elim
  decode := by
    intro j r y e a
    exact from_data g e (p.strip_in _ _) (p.holds s h a)
  retract := by
    intro j r x e v u
    have t := (top_data (K:=K) g e v u).1
    exact p.undo s t
  forward := by
    intro j r x e v u J _ _
    exact congrFun (p.forth s (top_data (K:=K) g e v u).1) J
  reverse := by
    intro r y _ _
    exact p.back_arrow s _ _
  upper := by
    intro _ _ x _ _ _ J t
    exact p.shows s a x (Finset.mem_powersetCard.mp t).1
  lower := by
    intro _ _ y _ _ J t
    obtain ⟨b,a⟩ := Finset.mem_powersetCard.mp t
    exact p.used_flat s _ b a

def opposite (p : Table C c (Tensor.rows L U)) (s : c.Resolves) (h : c.FlatLabels)
    (g : C.row.Local k) :
    Row.Chart (Kernel.row (C.stair g) (C.charts g)) I z E
      (Tensor.rows (Tensor.orth L) U) :=
  p.oppositeFor s h ⟨fun {_} j {_} t => Coordinates.keep_rows h j t,
    fun {_} j {_} t => Coordinates.keep_rows h j t,fun _ _ => Tensor.dual_rows⟩ g

end Cube.System.Table

namespace Cube.System.Table
open Geometry.Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    {K : Type} [Field K] {A : Type} [Fintype A] {C : System T A K} {I : Finset D} {z : Flag T}
    {U : Type} {E : D → Finset K} {V : D → Type}
    {L : Tensor.Codes E V} [Fintype U] [∀ i, Fintype (V i)]

variable (a : ∀ i, P.Letter i ≃ ↥(E i))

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

end Cube.System.Table

namespace Cube.System
open Geometry.Grid.Tensor
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    {K A : Type} [Field K] [CharP K 2] [Fintype A] (C : System T A K)
    [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [Fintype (Faces T)]
    {E : D → Finset K} {V : D → Type} {U : Type} [Fintype U] [∀ i, Fintype (V i)]
    {v : D → ℕ} {m k l : ℕ} {r : ℚ}

/-- The derivative and its transpose may use distinct monomial
normalizations. Their actual coordinates, face incidences and matrix
coefficients must all come from the one table. -/
theorem paired
    (t : Twists (space E) m) (hl : 0 < l)
    (roots : ∀ i, ∀ a ∈ E i, a ^ (E i).card = 1)
    (hv : ∀ i, threshold D m l ≤ v i) (len : ∀ i, v i ≤ (E i).card)
    (size : ∀ i, (E i).card ≤ k*(l+1))
    (hk : 1 ≤ k) (hr : 0 ≤ r) (mix : Mixing T r)
    (gap : 2 * (Geometry.Grid.factor D k : ℚ) * Fintype.card D * r ≤ 1)
    (h : ∀ I z, ∃ (a : ∀ i, P.Letter i ≃ ↥(E i)) (L : Codes E V) (d : Changes E),
      Nonempty (Table C (Coordinates.ofLetters I z a) (rows L U)) ∧
      Entry L v ∧ Entry (orth (d.alter L)) v) :
    C.Solved (Geometry.Grid.factor D k) := by
  have one : 1 ≤ Geometry.Grid.factor D k := by
    apply Nat.succ_le_of_lt
    unfold Geometry.Grid.factor
    positivity
  have u : C.row.Valid (Geometry.Grid.factor D k) := by
    refine ⟨one,Row.from_charts (E:=E) (U:=Labels V U) ?_,r,hr,mix,gap⟩
    intro I z
    obtain ⟨a,L,_,⟨p⟩,e,_⟩ := h I z
    exact ⟨_,⟨p.primal (Coordinates.flat_ofLetters _ _ _) (Coordinates.resolves a rfl)⟩,
      ⟨data L U t hl roots hv len size e⟩⟩
  refine ⟨u,one,Row.from_charts (E:=E) (U:=Labels V U) ?_,r,hr,mix,gap⟩
  intro I z
  obtain ⟨a,L,d,⟨p⟩,_,e⟩ := h I z
  let b := fun i => (a i).trans (d.perm i)
  exact ⟨_,⟨(Table.reframe a p d).opposite (Coordinates.resolves b rfl)
    (Coordinates.flat_ofLetters b I z) u.localData⟩,⟨data _ U t hl roots hv len size e⟩⟩

end Cube.System


/-! ## The scalar pair

Multiply by the grid coordinate on every axis for the primal chart.
Remove this factor before dualizing the table. The first chart then
has no constant mode, and the second table contains all the low
monomials used to test its annihilator.
-/
namespace ScalarPair

open Geometry.Grid.Tensor Polynomial
open scoped Classical
variable {K : Type} [Field K]

abbrev One (D : Type) := fun _ : D => Unit
abbrev Symbols (D : Type) := Labels (One D) Unit

def place (s : Finset K) : (↥s × Unit) ↪ K where
  toFun a := a.1.val
  inj' := fun _ _ h => Prod.ext (Subtype.ext h) (Subsingleton.elim _ _)

variable [Fintype D] [DecidableEq D] {E : D → Finset K}

structure Roots (E : D → Finset K) : Prop where
  law : ∀ i, ∀ x ∈ E i, x ^ (E i).card = 1

namespace Roots
variable (h : Roots E) (m : D → ℕ) {v : D → ℕ}

include h in
omit [Fintype D] [DecidableEq D] in
theorem nonzero (i : D) (a : E i) : a.val ≠ 0 := by
  have p := h.law i _ a.property
  have t : 0 < (E i).card := Finset.card_pos.mpr ⟨_,a.property⟩
  intro e
  rw [e,zero_pow t.ne'] at p
  exact zero_ne_one p

def axis (i : D) : Scalar.Axis K (↥(E i) × Unit) :=
  ⟨place _,fun a => a.1.val,fun a => h.nonzero i a.1⟩

def codes : Codes E (One D) := fun i => (h.axis i).code (m i)

def adjust : Changes E where
  perm _ := Equiv.refl _
  val _ a := a.val⁻¹
  nz i a := inv_ne_zero (h.nonzero i a)

include h in
omit [Fintype D] [DecidableEq D] in
theorem moment (i : D) {p : K[X]} (l : p.natDegree ≤ m i) {n : ℕ} (b : n + m i + 1 < (E i).card) :
    ∑ a : E i, a.val ^ n * (a.val * p.eval a.val) = 0 := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le l),Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have j' := Finset.mem_range.mp hj
  have r : ∑ a : E i, a.val ^ (n+j+1) = 0 := by
    rw [Finset.univ_eq_attach,Finset.sum_attach _ (fun u => u^(n+j+1))]
    exact Geometry.Grid.orthogonal _ (h.law i) (by omega) (by omega)
  refine Eq.trans ?_ ((congrArg (p.coeff j * ·) r).trans (mul_zero _))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [pow_succ,pow_add]
  ring

omit [Fintype D] [DecidableEq D] in
theorem primal (high : ∀ i, v i + m i < (E i).card) : Entry (h.codes m) v := by
  intro i f hf u n hn
  obtain ⟨p,l,e⟩ := ((h.axis i).member).mp hf
  simp_rw [e]
  exact h.moment m i l (by have := high i; omega)

omit [Fintype D] [DecidableEq D] in
theorem dual (low : ∀ i, v i ≤ m i + 1) :
    Entry (orth (h.adjust.alter (h.codes m))) v := by
  intro i f hf u n hn
  let w := fun a : ↥(E i) × Unit => a.1.val ^ n
  have t : w ∈ h.adjust.alter (h.codes m) i := by
    let y := fun a : ↥(E i) × Unit => a.1.val * w a
    refine ⟨y,((h.axis i).member).mpr ⟨X ^ n,?_,?_⟩,?_⟩
    · rw [natDegree_X_pow]
      have := low i
      omega
    · intro a
      rw [eval_pow,eval_X]
      rfl
    funext a
    change a.1.val⁻¹ * (a.1.val * w a) = w a
    rw [inv_mul_cancel_left₀ (h.nonzero i a.1)]
  cases u
  simpa [w,One] using hf w t

end Roots
end ScalarPair

/-! ## A basis on each face and its common coefficient matrix -/

namespace Cube
open scoped Classical
variable [DecidableEq D] {P : Letters D} {T : Family P}
    {K Z : Type} [Field K] [Fintype D]

abbrev Samples (T : Family P) (Z K : Type) := Faces T → Z → K

def aboveTop (f y : Faces T) := y.1 = Finset.univ ∧ Under f y

def retain (f : Faces T) : Samples T Z K →ₗ[K] Samples T Z K where
  toFun x y := if aboveTop f y then x y else 0
  map_add' x y := by funext u; by_cases h : aboveTop f u <;> simp [h]
  map_smul' b x := by funext u; by_cases h : aboveTop f u <;> simp [h]

theorem retain_val (f y : Faces T) (x : Samples T Z K) :
    retain f x y = if aboveTop f y then x y else 0 := rfl

structure Code (T : Family P) (Z K : Type) [Field K] where
  space : Faces T → Submodule K (Samples T Z K)
  measured : ∀ f x, x ∈ space f → retain f x = x
  puncture : ∀ f g, Under f g → ∀ x ∈ space f, retain g x ∈ space g

namespace Code
variable (B : Code T Z K)

theorem nested {f g : Faces T} (q : Under f g) (x : Samples T Z K) :
    retain g (retain f x) = retain g x := by
  funext y
  by_cases h : aboveTop g y
  · have e : aboveTop f y := ⟨h.1,q.trans h.2⟩
    simp [retain_val,h,e]
  simp [retain_val,h]

abbrev Values (T : Family P) (Z K : Type) := Faces T → Samples T Z K

def boundary : Values T Z K →ₗ[K] Values T Z K where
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

theorem enter (x : Values T Z K) (f : Faces T) :
    boundary x f = ∑ i ∈ f.1, retain f (x (side f i false) + x (side f i true)) := rfl


theorem measure (x : Values T Z K) (f y : Faces T) (z : Z) (h : aboveTop f y) :
    boundary x f y z = δ (fun g => x g y z) f := by
  rw [enter,delta_at]
  simp only [Finset.sum_apply,retain_val,ite_eq_left h,Pi.add_apply]

theorem measured_boundary (x : Values T Z K) (f : Faces T) :
    retain f (boundary x f) = boundary x f := by
  rw [enter,map_sum]
  exact Finset.sum_congr rfl fun _ _ => nested (Under.refl f) _

theorem twice [CharP K 2] (x : Values T Z K) : boundary (boundary x) = 0 := by
  funext f y z
  by_cases h : aboveTop f y
  · rw [measure _ _ _ _ h]
    let v := fun f => x f y z
    suffices δ (fun g => boundary x g y z) f = δ (δ v) f by
      exact this.trans (congrFun (delta_delta v) f)
    rw [delta_at,delta_at]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg₂ (· + ·) (measure _ _ _ _ ⟨h.1,(side_le _ _ _).trans h.2⟩)
      (measure _ _ _ _ ⟨h.1,(side_le _ _ _).trans h.2⟩)
  rw [← measured_boundary (boundary x) f,retain_val,ite_eq_right h]
  rfl

theorem closed (x : Values T Z K) (u : ∀ f, x f ∈ B.space f) (f : Faces T) :
    boundary x f ∈ B.space f := by
  rw [enter]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_add]
  exact (B.space f).add_mem (B.puncture _ _ (side_le _ _ false) _ (u _))
    (B.puncture _ _ (side_le _ _ true) _ (u _))

variable [Fintype (Faces T)] [Fintype Z]

abbrev Rank (f : Faces T) := Fin (Module.finrank K (B.space f))

abbrev Label := Σ f, B.Rank f

def basis (f : Faces T) := Module.finBasis K (B.space f)

def load : (B.Label → K) →ₗ[K] Values T Z K where
  toFun x f := ((B.basis f).equivFun.symm (fun i => x ⟨f,i⟩)).val
  map_add' x y := by
    funext f
    rw [Pi.add_apply,← Submodule.coe_add,← map_add]
    rfl
  map_smul' b x := by
    funext f
    rw [Pi.smul_apply,RingHom.id_apply,← SetLike.val_smul,← map_smul]
    rfl

theorem in_space (x : B.Label → K) (f : Faces T) : B.load x f ∈ B.space f :=
  Subtype.property ((B.basis f).equivFun.symm (fun i => x ⟨f,i⟩))

theorem faithful : Function.Injective B.load := by
  intro x y h
  funext ⟨f,i⟩
  exact congrFun ((B.basis f).equivFun.symm.injective (Subtype.ext (congrFun h f))) i

def diff : (B.Label → K) →ₗ[K] (B.Label → K) where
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

theorem realizes (x : B.Label → K) : B.load (B.diff x) = boundary (B.load x) := by
  funext f
  exact congrArg Subtype.val ((B.basis f).equivFun.symm_apply_apply
    ⟨boundary (B.load x) f,B.closed _ (B.in_space _) _⟩)

theorem load_eq {x y : B.Label → K} (f : Faces T) :
    B.load x f = B.load y f ↔ ∀ i, x ⟨f,i⟩ = y ⟨f,i⟩ := by
  constructor
  · intro h i
    exact congrFun ((B.basis f).equivFun.symm.injective (Subtype.ext h)) i
  intro h
  exact congrArg Subtype.val (congrArg (B.basis f).equivFun.symm (funext h))

theorem load_zero (x : B.Label → K) (f : Faces T) :
    B.load x f = 0 ↔ ∀ i, x ⟨f,i⟩ = 0 := by
  simpa only [map_zero,Pi.zero_apply] using B.load_eq (x:=x) (y:=0) f

variable [DecidableEq (Faces T)]

theorem missing (a : B.Label) (f : Faces T) (h : f ≠ a.1) :
    B.load (Pi.single a 1) f = 0 := by
  apply (B.load_zero _ _).mpr
  intro i
  exact Pi.single_eq_of_ne (fun e => h (congrArg Sigma.fst e)) _

omit [DecidableEq (Faces T)] in
theorem fill (f : Faces T) (x : Samples T Z K) (h : x ∈ B.space f) :
    ∃ v, B.load v f = x := by
  let v : B.Label → K := fun a =>
    if e : a.1 = f then (B.basis a.1).equivFun ⟨x,e.symm ▸ h⟩ a.2 else 0
  refine ⟨v,?_⟩
  change ((B.basis f).equivFun.symm (fun i => v ⟨f,i⟩)).val = x
  simpa only [v,dite_eq_left (rfl : f = f)] using congrArg Subtype.val ((B.basis f).equivFun.symm_apply_apply ⟨x,h⟩)


variable [CharP K 2]


def system : System T B.Label K where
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

theorem apply_system (x : B.Label → K) : B.system.diff x = B.diff x :=
  LinearMap.toMatrix'_mulVec B.diff x

omit [Fintype D] [Fintype (Faces T)] [DecidableEq (Faces T)] [CharP K 2] in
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

omit [CharP K 2] in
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
end Cube

namespace Cube
open Geometry.Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    {Z K U : Type} [Field K] {E : D → Finset K} {I J : Finset D}
    {z : Flag T} {c : Coordinates E I z} {f : Faces T}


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

theorem view_val (x : Samples T Z K) (w : Site E) (h : w.val ∈ c.slice) :
    (fun u => view c b x (w,u)) = b w (x (c.label ∅ w.val)) :=
  funext fun _ => ite_eq_left h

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


omit [Field K] in
theorem above_iff {w : Site E} (t : w.val ∈ c.slice) (m : Star I z f) :
    aboveTop f (c.label ∅ w.val) ↔ c.label f.1ᶜ w.val = f := by
  refine ⟨fun h => Coordinates.chain t m h.2,fun e => ⟨by simp [Coordinates.label,addr],?_⟩⟩
  exact e ▸ Coordinates.follow (Finset.empty_subset _) c w.val

theorem view_cut (m : Star I z f) (x : Samples T Z K) :
    view c b (retain f x) = piece c f.1ᶜ f (view c b x) := by
  funext ⟨w,u⟩
  by_cases t : w.val ∈ c.slice
  · by_cases e : c.label f.1ᶜ w.val = f <;> simp [view,t,retain_val,above_iff t m,piece,e]
  simp [view,piece,t]

theorem view_inj (m : Star I z f) {x y : Samples T Z K}
    (hx : retain f x = x) (hy : retain f y = y) (e : view c b x = view c b y) : x = y := by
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


namespace Code
variable [Fintype (Faces T)] [DecidableEq (Faces T)] [Fintype Z] (B : Code T Z K)

def pack (f : Faces T) : (B.Label → K) →ₗ[K] Samples T Z K where
  toFun x := B.load x f
  map_add' x y := by simp
  map_smul' d x := by simp

theorem pack_eq (f : Faces T) (x : B.Label → K) :
    B.pack f x = ∑ a, x a • B.load (Pi.single a 1) f := by
  have e : x = ∑ a, x a • (Pi.single a 1 : B.Label → K) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  exact (congrArg (B.pack f) e).trans (by simp [pack])

omit [DecidableEq (Faces T)] in
theorem pack_spec (x : B.Label → K) (f : Faces T) :
    B.pack f x = 0 ↔ ∀ a, a.1 = f → x a = 0 := by
  rw [show B.pack f x = B.load x f by rfl,B.load_zero]
  exact ⟨by rintro h ⟨_,i⟩ rfl; exact h i,fun h i => h ⟨_,i⟩ rfl⟩

omit [DecidableEq (Faces T)] in
theorem pack_congr (f : Faces T) {x y : B.Label → K} (h : ∀ a, a.1 = f → x a = y a) :
    B.pack f x = B.pack f y := (B.load_eq f).mpr fun i => h ⟨_,i⟩ rfl

omit [DecidableEq (Faces T)] in
theorem pack_mem (f : Faces T) (x : B.Label → K) : B.pack f x ∈ B.space f :=
  B.in_space x f

theorem step [CharP K 2] (a : B.Label) {f : Faces T} {i : D} (h : i ∈ f.1) {q : Bool}
    (e : a.1 = side f i q) :
    B.pack f (fun b => B.system.M b a) = retain f (B.load (Pi.single a 1) a.1) := by
  have u : (fun b => B.system.M b a) = B.diff (Pi.single a 1) := by
    funext b
    exact LinearMap.toMatrix'_apply _ _ _
  rw [u]
  exact B.single_step a h e

end Code

namespace Code
variable [Fintype (Faces T)] [DecidableEq (Faces T)] [Fintype Z]
    (B : Code T Z K) (c : Coordinates E I z) (b : Frame E Z U)

def col (a : B.Label) :=
  view c b (B.load (Pi.single a 1) a.1)

theorem column_mem (a : B.Label) :
    B.load (Pi.single a 1) a.1 ∈ B.space a.1 :=
  B.in_space _ _

variable {c}

theorem location (a : B.Label) (h : Star I z a.1) (w : Site E) (u : U)
    (n : B.col c b a (w,u) ≠ 0) : w.val ∈ c.slice ∧ c.label a.1.1ᶜ w.val = a.1 := by
  have r := view_cut (c:=c) b h (B.load (Pi.single a 1) a.1)
  rw [B.measured _ _ (B.column_mem a)] at r
  exact ⟨by by_contra e; exact n (ite_eq_right e),by
    by_contra e
    exact n ((congrFun r (w,u)).trans (ite_eq_right e))⟩

variable [CharP K 2]

theorem focus (m : Star I z f) (e : f.1ᶜ = J) (x : B.Label → K) :
    piece c J f (B.system.render I z (B.col c b) x J) =
      view c b (B.pack f x) := by
  simp only [System.render,System.colSum,pack_eq,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases d : f = a.1
  · subst f
    have q : B.system.slot I z J a := ⟨m,e⟩
    rw [show B.system.select I z J x a = x a from ite_eq_left q]
    rw [col,← e,← view_cut b m,B.measured _ _ (B.column_mem _)]

  rw [B.missing a f d]
  rw [map_zero,smul_zero]
  by_cases l : B.system.slot I z J a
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
theorem by_face (j : J ⊆ Iᶜ) (x : B.Label → K) {y : Stack E U}
    (h : y ∈ On E U c.slice)
    (eq : ∀ f, Star I z f → f.1ᶜ = J → view c b (B.pack f x) = piece c J f y) :
    B.system.render I z (B.col c b) x J = y := by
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
    (x y : B.Label → K)
    (h : B.system.supported I z J x) (g : B.system.supported I z J y)
    (e : System.colSum (B.col c b) x = System.colSum (B.col c b) y) : x = y := by
  have keep (x : B.Label → K) (h : B.system.supported I z J x) :
      B.system.select I z J x = x := by
    funext a
    by_cases l : B.system.slot I z J a
    · exact ite_eq_left l
    exact (ite_eq_right l).trans (h _ l).symm
  have r : B.system.render I z (B.col c b) x J =
      B.system.render I z (B.col c b) y J := by rw [System.render,System.render,keep _ h,keep _ g,e]
  funext a
  by_cases m : B.system.slot I z J a
  · have l := B.focus (c:=c) b m.1 m.2 x
    rw [r,B.focus b m.1 m.2] at l
    have u : B.pack a.1 x = B.pack a.1 y := view_inj b m.1 (B.measured _ _ (B.pack_mem _ x)) (B.measured _ _ (B.pack_mem _ y)) l.symm
    have t := (B.pack_spec (x-y) a.1).mp (by rw [map_sub,u,sub_self]) a rfl
    exact sub_eq_zero.mp t
  exact (h _ m).trans (g _ m).symm

theorem restrict (a : B.Label) (m : Star I z a.1) (i : D) (t : i ∈ a.1.1ᶜ) :
    System.colSum (B.col c b)
      (B.system.select I z ((a.1.1ᶜ).erase i) (fun u => B.system.M u a)) =
      B.col c b a := by
  let J := (a.1.1ᶜ).erase i
  have j : J ⊆ Iᶜ := (Finset.erase_subset _ _).trans (Finset.compl_subset_compl.mpr m.1)
  refine B.by_face b j (fun u => B.system.M u a)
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
  have o : B.pack f (K:=K) (fun u => B.system.M u a) = 0 := by
    apply (B.pack_spec _ _).mpr
    intro u g
    have q : B.system.M u a = 0 := by
      by_contra l
      exact h (g ▸ (show Under a.1 u.1 from B.system.incidence l))
    rw [q]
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
  ∀ f, Star I z f → ∀ x : Samples T Z K, retain f x = x →
    (x ∈ B.space f ↔ ∀ i ∈ f.1ᶜ, view c b x ∈ L i)

theorem span {L : D → Submodule K (Stack E U)} (s : c.Resolves) (h : B.Matches b c L)
    (flat : ∀ f, Star I z f → ∀ i ∈ f.1ᶜ, ∀ y ∈ L i, piece c f.1ᶜ f y ∈ L i)
    (j : J ⊆ Iᶜ) (y : Stack E U) (g : System.agrees c L J y) :
    ∃ x, B.system.supported I z J x ∧ System.colSum (B.col c b) x = y := by
  have r (f : Faces T) : ∃ x : B.Label → K, Star I z f → f.1ᶜ = J →
      B.pack f x = retain f (unview c b y) := by
    by_cases t : Star I z f ∧ f.1ᶜ = J
    · have l : retain f (unview c b y) ∈ B.space f := by
        apply (h _ t.1 _ (by
          funext z; by_cases a : aboveTop f z <;> simp [retain_val,a])).mpr
        intro i v
        rw [view_cut b t.1,view_full b s g.1]
        exact flat f t.1 i v _ (g.2 i (t.2 ▸ v))
      obtain ⟨x,m⟩ := B.fill f _ l
      exact ⟨x,fun _ _ => m⟩
    exact ⟨0,fun m n => (t ⟨m,n⟩).elim⟩
  choose v hv using r
  let w := fun a : B.Label => v a.1 a
  refine ⟨_,System.Table.selected B.system I z J w,?_⟩
  apply B.by_face b j w g.1
  intro f t e
  have q : B.pack f w = B.pack f (v f) :=
    B.pack_congr _ (fun a l => by simp [w,l])
  rw [q,hv _ t e,view_cut b t,e,view_full b s g.1]

def table {L : D → Submodule K (Stack E U)} (s : c.Resolves) (h : B.Matches b c L)
    (flat : ∀ f, Star I z f → ∀ i ∈ f.1ᶜ, ∀ y ∈ L i, piece c f.1ᶜ f y ∈ L i) :
    System.Table B.system c L where
  G := B.col c b
  localize := B.location b
  rows a m := (h _ m _ (B.measured _ _ (B.column_mem a))).mp (B.column_mem a)
  independent J _ := B.independent b c J
  span _ j := B.span b s h flat j
  restrict := B.restrict b

end Code

end Cube

namespace Cube
open Geometry.Grid
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    {Z K U : Type} [Field K] {E : D → Finset K} {I J : Finset D}
    {z w : Flag T} {f : Faces T} {i : D}
    (a : ∀ i, P.Letter i ≃ ↥(E i)) (b : Frame E Z U)

omit [Field K] in
theorem grid_key (s : Site E) :
    key ∅ ((Coordinates.ofLetters I z a).atGrid s.val) = key ∅ z := by
  apply agree.mpr
  simp [Coordinates.ofLetters,site_in s]


theorem vertex_view (m : Star I z f) {x : Samples T Z K} (h : retain f x = x) :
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

/-- All dependence on moving levels is in the incidence data. The
within-symbol frame is chosen on the base at a fixed parity. -/
structure Atlas (P : Letters D) (E : D → Finset K) (Z U : Type) where
  letters : (D → Bool) → ∀ i, P.Letter i ≃ ↥(E i)
  frame : (D → Bool) → Frame E Z U

namespace Atlas
variable (A : Atlas P E Z U) (L : D → Submodule K (Stack E U))

def read (z : Flag T) := view (Coordinates.ofLetters ∅ z (A.letters z.1)) (A.frame z.1)

def test (z : Flag T) (i : D) : Submodule K (Samples T Z K) :=
  (L i).comap (A.read z)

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

/-- The test at parity t uses every vertex of that parity. -/
def band (T : Family P) (t : D → Bool) (i : D) : Submodule K (Samples T Z K) :=
  ⨅ z : Flag T, ⨅ _ : z.1 = t, A.test L z i

theorem check (t : D → Bool) (i : D) (x : Samples T Z K) :
    x ∈ A.band L T t i ↔ ∀ z : Flag T, z.1 = t → A.read z x ∈ L i := by
  simp only [band,Submodule.mem_iInf,test,Submodule.mem_comap]

def Consistent (T : Family P) :=
  ∀ (t u : D → Bool) (i : D), t i = u i → A.band L T t i ≤ A.band L T u i

def cell (f : Faces T) : Submodule K (Samples T Z K) where
  carrier := {x | retain f x = x ∧ ∀ i ∈ f.1ᶜ, x ∈ A.band L T (bits f) i}
  zero_mem' := ⟨map_zero _,fun _ _ => Submodule.zero_mem _⟩
  add_mem' h g := ⟨by rw [map_add,h.1,g.1],fun i t =>
    Submodule.add_mem _ (h.2 i t) (g.2 i t)⟩
  smul_mem' d _ h := ⟨by rw [map_smul,h.1],fun i t => Submodule.smul_mem _ d (h.2 i t)⟩

/-- If a retained top can be read, it gives a flag through this face
with the specified inactive parity. -/
theorem absent (e : ∀ j ∉ f.1, z.1 j = bits f j) (n : ¬Star ∅ z f) (x : Samples T Z K) :
    A.read z (retain f x) = 0 := by
  funext ⟨s,u⟩
  let c := Coordinates.ofLetters ∅ z (A.letters z.1)
  have h : s.val ∈ c.slice := grid_key _ _
  have r : ¬aboveTop f (c.label ∅ s.val) := by
    intro y
    have w := grid_key (I:=∅) (z:=z) (A.letters z.1) s
    refine n ⟨Finset.empty_subset _,_,w,?_⟩
    refine (sub_addr y.2.1 (w:=c.atGrid s.val) rfl (t:=bits f) ?_).symm.trans y.2.sub_eq
    intro i _ m
    exact (e i m).symm.trans (congrFun (agree.mp w).1.symm i)
  change view c _ _ _ = _
  rw [show view c (A.frame z.1) (retain f x) (s,u) = _ from
    congrFun (view_val (A.frame z.1) _ s h) u,retain_val,ite_eq_right r,map_zero]
  rfl

omit [Fintype D] in
theorem parity (h : Star I z f) (hi : i ∉ f.1) : z.1 i = bits f i := by
  obtain ⟨_,w,a,b⟩ := h
  exact (congrFun (agree.mp a).1.symm i).trans (outside b hi).symm

theorem on_face (g : A.Consistent L T) (h : Star I z f) (hi : i ∈ f.1ᶜ)
    {x : Samples T Z K} (e : retain f x = x) :
    x ∈ A.band L T (bits f) i ↔ A.read z x ∈ L i := by
  have p := parity h (Finset.mem_compl.mp hi)
  refine ⟨fun a => (A.check L _ _ _).mp (g _ _ i p.symm a) z rfl,?_⟩
  intro a
  apply g _ _ i p
  apply (A.check L _ _ _).mpr
  intro w hw
  by_cases k : Star ∅ w f
  · obtain ⟨_,u,b,d⟩ := k
    obtain ⟨_,v,r,t⟩ := h
    have q := specified (d.trans t.symm) (fun j _ =>
      congrFun ((agree.mp b).1.trans (hw.trans (agree.mp r).1.symm)) j)
    have m : key ∅ w = key ∅ z := by
      apply agree.mpr
      exact ⟨hw,(agree.mp b).2.1.symm.trans
        ((agree.mp q).2.1.trans (agree.mp r).2.1),by simp⟩
    rwa [A.at_key m]
  rw [← e,A.absent (fun j hj => (congrFun hw j).trans (parity h hj)) k]
  exact (L i).zero_mem

theorem at_face (g : A.Consistent L T) (I : Finset D) (z : Flag T)
    (f : Faces T) (h : Star I z f) (x : Samples T Z K) (e : retain f x = x) :
    x ∈ A.cell L f ↔ ∀ i ∈ f.1ᶜ,
      view (Coordinates.ofLetters I z (A.letters z.1)) (A.frame z.1) x ∈ L i := by
  rw [vertex_view _ _ h e]
  exact ⟨fun b i hi => (A.on_face L g h hi e).mp (b.2 i hi),
    fun b => ⟨e,fun i hi => (A.on_face L g h hi e).mpr (b i hi)⟩⟩

end Atlas

open Geometry.Grid.Tensor

theorem flat {c : Coordinates E I z} {V : D → Type} {L : Codes E V}
    (a : c.FlatLabels) (f : Faces T) (h : Star I z f) (i : D) (e : i ∈ f.1ᶜ)
    (y : Stack E (Labels V U)) (d : y ∈ rows L U i) :
    piece c f.1ᶜ f y ∈ rows L U i := by
  intro t
  have g : line t i (piece c f.1ᶜ f y) =
      if c.label f.1ᶜ t.1.val = f then line t i y else 0 := by
    funext b
    have q := (Coordinates.same a (Finset.compl_subset_compl.mpr h.1)
      (site_in (put t.1 i b.1)) (site_in t.1)
      (fun j n => Function.update_of_ne (by intro v; exact n (v.symm ▸ e)) _ _)).1
    rw [put_val] at q
    by_cases m : c.label f.1ᶜ t.1.val = f <;> simp [m,Tensor.line,piece,Tensor.replace,q]
  rw [g]
  split
  · exact d t
  exact (L i).zero_mem



namespace Atlas

variable {V : D → Type} (A : Atlas P E Z (Labels V U)) (L : Codes E V)

theorem puncture (g : A.Consistent (rows L U) T)
    (f y : Faces T) (k : Under f y) (x : Samples T Z K) (e : x ∈ A.cell (rows L U) f) :
    retain y x ∈ A.cell (rows L U) y := by
  refine ⟨Code.nested (Under.refl y) _,?_⟩
  intro i hi
  have h := Finset.mem_compl.mp hi
  have eq : bits f i = bits y i := by
    obtain ⟨sub,w,r,s⟩ := k
    exact (outside r (fun n => h (sub n))).trans (outside s h).symm
  have l := g _ _ i eq (e.2 i (Finset.compl_subset_compl.mpr k.1 hi))
  apply (A.check _ _ _ _).mpr
  intro w hw
  by_cases m : Star ∅ w y
  · have r := (A.check _ _ _ _).mp l w hw
    rw [read,view_cut _ m]
    exact flat (Coordinates.flat_ofLetters _ _ _) _ m _ hi _ r
  rw [A.absent (fun j _ => congrFun hw j) m]
  exact Submodule.zero_mem _

def code (g : A.Consistent (rows L U) T) : Code T Z K where
  space := A.cell (rows L U)
  measured _ _ h := h.1
  puncture := A.puncture L g

variable [CharP K 2] [Fintype (Faces T)] [DecidableEq (Faces T)] [Fintype Z]

def table (g : A.Consistent (rows L U) T) (I : Finset D) (z : Flag T) :
    System.Table (A.code L g).system (Coordinates.ofLetters I z (A.letters z.1)) (rows L U) :=
  (A.code L g).table (A.frame z.1) (Coordinates.resolves _ rfl)
    (A.at_face _ g I z) (flat (Coordinates.flat_ofLetters _ _ _))

end Atlas

open ScalarPair
variable [CharP K 2] [Fintype (Faces T)] [DecidableEq (Faces T)]
  [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [Fintype Z]

theorem scalar (A : Atlas P E Z (Symbols D)) (h : Roots E) (m : D → ℕ)
    (g : A.Consistent (rows (h.codes m) Unit) T) {v : D → ℕ}
    (low : ∀ i, v i ≤ m i + 1) (high : ∀ i, v i + m i < (E i).card)
    {c l k : ℕ} (t : Twists (space E) c) (hl : 0 < l) (hv : ∀ i, threshold D c l ≤ v i)
    (size : ∀ i, (E i).card ≤ k*(l+1)) (hk : 1 ≤ k)
    {r : ℚ} (hr : 0 ≤ r) (mix : Mixing T r)
    (gap : 2 * (Geometry.Grid.factor D k : ℚ) * Fintype.card D * r ≤ 1) :
    (A.code (h.codes m) g).system.Solved (Geometry.Grid.factor D k) := by
  apply System.paired _ (V:=One D) (U:=Unit) t hl h.law hv
    (fun i => (Nat.le_add_right _ _).trans (high i).le) size hk hr mix gap
  exact fun I z => ⟨A.letters z.1,h.codes m,h.adjust,⟨A.table _ g I z⟩,h.primal m high,h.dual m low⟩

end Cube


namespace ScalarPair
open Cube Geometry.Grid.Tensor
open scoped Classical
variable [DecidableEq D] {K : Type} [Field K] {P : Letters D}
    {E : D → Finset K} {T : Family P}

structure Scale (P : Letters D) (E : D → Finset K) where
  index : (D → Bool) → ∀ i, P.Letter i ≃ ↥(E i)
  factor : (D → Bool) → (∀ i, P.Letter i) → K
  nz : ∀ t x, factor t x ≠ 0

namespace Scale
variable (a : Scale P E) [Fintype D]

def atSite (t : D → Bool) (w : Site E) := fun i => (a.index t i).symm (atAxis w i)

def atFlag (t : D → Bool) (x : ∀ i, P.Letter i) : Site E :=
  ⟨fun i => (a.index t i (x i)).val,Fintype.mem_piFinset.mpr fun i => (a.index t i (x i)).property⟩

theorem back (t : D → Bool) (x : ∀ i, P.Letter i) : a.atSite t (a.atFlag t x) = x := by
  funext i
  exact (a.index t i).symm_apply_apply (x i)

theorem along (t : D → Bool) (w : Site E) (i : D) (r : E i) :
    a.atSite t (put w i r) = Function.update (a.atSite t w) i ((a.index t i).symm r) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [atSite]
  rw [Function.update_of_ne e]
  exact congrArg (a.index t j).symm (Subtype.ext (Function.update_of_ne e _ _))

def frame (t : D → Bool) : Frame E Unit (Symbols D) := fun w =>
  let d := a.factor t (a.atSite t w)
  let nz : d ≠ 0 := a.nz _ _
  { toFun := fun x _ => d * x ()
    invFun := fun x _ => d⁻¹ * x (fun _ => (),())
    map_add' := by intro x y; funext u; simp [mul_add]
    map_smul' := by intro b x; funext u; simp [mul_left_comm]
    left_inv := by
      intro x
      funext u
      cases u
      exact inv_mul_cancel_left₀ nz _
    right_inv := by
      intro x
      funext u
      exact (mul_inv_cancel_left₀ nz _).trans (congrArg x (Subsingleton.elim _ _)) }

def atlas : Atlas P E Unit (Symbols D) := ⟨a.index,a.frame⟩


def normalized (t : D → Bool) (g : T.Group) (x : Samples T Unit K) (y : ∀ i, P.Letter i) :=
  a.factor t y * x (addr (T:=T) Finset.univ (t,g,y)) ()

theorem value (z : Flag T) (x : Samples T Unit K) (w : Site E) (u : Symbols D) :
    a.atlas.read z x (w,u) = a.normalized z.1 z.2.1 x (a.atSite z.1 w) := by
  let c := Coordinates.ofLetters ∅ z (a.index z.1)
  have b : w.val ∈ c.slice := grid_key _ _
  have h : c.label ∅ w.val = addr (T:=T) Finset.univ (z.1,z.2.1,a.atSite z.1 w) := by
    simp only [c,Coordinates.label,Finset.compl_empty,Coordinates.ofLetters,dite_eq_left (site_in w)]
    rfl
  change view c (a.frame z.1) x (w,u) = _
  rw [show view _ _ _ (w,u) = _ from congrFun (view_val (a.frame z.1) x w b) u,h]
  rfl

def Independent (t : D → Bool) (i : D) (m : ℕ) (v : (∀ j, P.Letter j) → K) :=
  ∀ y, ∃ p : Polynomial K, p.natDegree ≤ m ∧ ∀ r,
    v (Function.update y i r) = (a.index t i r).val * p.eval (a.index t i r).val

theorem by_line (h : Roots E) (m : D → ℕ) (z : Flag T) (x : Samples T Unit K) (i : D) :
    a.atlas.read z x ∈ rows (h.codes m) Unit i ↔
      a.Independent z.1 i (m i) (a.normalized z.1 z.2.1 x) := by
  constructor
  · intro d y
    let t : Block E (One D) Unit := (a.atFlag z.1 y,fun _ => (),())
    obtain ⟨p,l,r⟩ := ((h.axis i).member).mp (d t)
    refine ⟨p,l,fun e => ?_⟩
    have v := r (a.index z.1 i e,())
    simp only [Tensor.line,Tensor.replace,a.value,a.along,t,a.back,Equiv.symm_apply_apply] at v
    exact v
  intro d t
  obtain ⟨p,l,r⟩ := d (a.atSite z.1 t.1)
  apply ((h.axis i).member).mpr
  refine ⟨p,l,?_⟩
  rintro ⟨e,u⟩
  simp only [Tensor.line,Tensor.replace,a.value,a.along,r,Equiv.apply_symm_apply]
  rfl

theorem at_parity (h : Roots E) (m : D → ℕ) (t : D → Bool) (x : Samples T Unit K) (i : D) :
    x ∈ a.atlas.band (rows (h.codes m) Unit) T t i ↔
      ∀ g : T.Group, a.Independent t i (m i) (a.normalized t g x) := by
  rw [Atlas.check]
  constructor
  · intro b g
    exact (a.by_line h m (t,g,fun j => P.seed j) x i).mp (b _ rfl)
  rintro b ⟨u,g,y⟩ e
  change u = t at e
  subst u
  exact (a.by_line h m _ x i).mpr (b g)

end Scale
end ScalarPair


namespace Cube.Atlas
open Chambers.Point
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
  {Z K U : Type} [Field K] {E : D → Finset K}

theorem by_steps {A : Atlas P E Z U} {L : D → Submodule K (Stack E U)}
    (step : ∀ (t : D → Bool) (i j : D), i ≠ j →
      A.band L T (toggle i t) j ≤ A.band L T t j) :
    A.Consistent L T := by
  intro t u j h
  suffices ∀ s : Finset D, ∀ w : D → Bool, w j = t j →
      (∀ k ∉ s, w k = t k) → A.band L T t j ≤ A.band L T w j from
    this Finset.univ u h.symm (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w _ hw
    rw [show w = t from funext fun k => hw k (Finset.notMem_empty _)]
  | @insert i s _ ih =>
    intro w p hw
    by_cases v : w i = t i
    · apply ih w p
      intro k hk
      by_cases l : k = i
      · subst k; exact v
      exact hw k (by simp [l,hk])
    have n : i ≠ j := by rintro rfl; contradiction
    refine le_trans (ih _ (by simp [toggle,n.symm,p]) ?_) (step w i j n)
    intro k hk
    by_cases l : k = i
    · subst k
      cases a : w i <;> cases b : t i <;> simp [toggle,a,b] at v ⊢
    simpa [toggle,l] using hw k (by simp [l,hk])

end Cube.Atlas

theorem subset_bounds {n k c l : ℕ} [Fintype D] (p : 1 ≤ k) (h : Fintype.card D ≤ n) :
    threshold D c l ≤ threshold (Fin n) c l ∧
    Geometry.Grid.factor D k * Fintype.card D ≤ Geometry.Grid.factor (Fin n) k * n := by
  simp only [threshold,budget,Fintype.card_finset,Fintype.card_fin,Geometry.Grid.factor]
  constructor <;> gcongr


namespace Cube.Code
open scoped Classical
variable [Fintype D] [DecidableEq D] {P : Letters D} [∀ i, Fintype (P.Letter i)]
    {T : Family P} [Fintype (Faces T)] {K Z : Type} [Field K] [Fintype Z] (B : Code T Z K)

/-- Both the matrix dimension and the size of an individual stalk
are controlled before choosing the two tower depths. -/
theorem rank (f : Faces T) : Fintype.card (B.Rank f) ≤ cap P * Fintype.card Z := by
  let p : B.space f →ₗ[K] (↥(upper f) × Z → K) :=
    { toFun := fun x t => x.val t.1.val t.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective p := by
    intro x y e
    apply Subtype.ext
    funext u z
    by_cases h : Under f u
    · exact congrFun e (⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,z)
    have v : ¬aboveTop f u := fun a => h a.2
    rw [← B.measured _ _ x.property,← B.measured _ _ y.property,retain_val,retain_val,
      ite_eq_right v,ite_eq_right v]
  have m := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_coe] at m
  unfold Rank
  rw [Fintype.card_fin]
  exact m.trans (Nat.mul_le_mul_right _ (upper_bound f))

theorem size [Fintype T.Group] :
    Fintype.card B.Label ≤ (cap P * Fintype.card Z) * cap P * Fintype.card T.Group := by
  have m : Fintype.card (Faces T) ≤ cap P * Fintype.card T.Group := by
    apply (Fintype.card_le_of_surjective _ (onto (T:=T))).trans
    simp only [Fintype.card_prod,Flag,cap,copies]
    exact le_of_eq (by ring)
  unfold Label
  rw [Fintype.card_sigma]
  apply (Finset.sum_le_sum (fun f _ => B.rank f)).trans
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm (Fintype.card (Faces T)),
    mul_assoc (cap P * Fintype.card Z) (cap P)]
  exact Nat.mul_le_mul_left _ m

end Cube.Code
end FTQC.Recovery
end
end
