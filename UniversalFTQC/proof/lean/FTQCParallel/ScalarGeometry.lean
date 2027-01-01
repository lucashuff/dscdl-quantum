module

public import FTQCParallel.Product
public import FTQCParallel.Geometry
public import FTQCParallel.Entrance

/-! # The scalar domain and fixed-residue detection

The same top word is read at two opposite types. Test only one
walking direction. Local polynomial distance and the contraction
of that walk suffice, uniformly through both jet towers.
-/

@[expose] public section
noncomputable section
namespace FTQC.Scalar

open Geometry.Walk.Counting JetFlags
open scoped BigOperators Classical

namespace Density
variable {G A : Type} [Fintype G] [Fintype A]

def states (s : Finset G) (x : G) : ℚ := if x ∈ s then 1 else 0

theorem mass (s : Finset G) : ∑ x, states s x = (s.card : ℚ) := by
  simp [states]

omit [Fintype G] in
theorem possible (s : Finset G) (x : G) :
    0 ≤ states s x ∧ states s x ≤ 1 := by
  unfold states
  split <;> norm_num

/-- At least seven eighths of a nonzero line survive. Multiplicity
is retained on the alphabet of steps. -/
def Keeps (step : A → G → G) (s t : Finset G) : Prop :=
  ∀ x ∈ s, 7 * Fintype.card A ≤ 8 * (Finset.univ.filter fun a => step a x ∈ t).card

theorem edge {s t : Finset G} {step : A → G → G} (h : Keeps step s t) :
    (s.card : ℚ) * (Fintype.card A * (7/8:ℚ)) ≤
      ∑ x, states s x * ∑ a, states t (step a x) := by
  rw [← mass,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ s
  · have le : (7:ℚ) * Fintype.card A ≤ 8 * (Finset.univ.filter fun a => step a x ∈ t).card :=
      by exact_mod_cast h x hx
    have e : ∑ a, states t (step a x) =
        ((Finset.univ.filter fun a => step a x ∈ t).card : ℚ) := by
      simp [states]
    rw [e,states,ite_eq_left hx,one_mul,one_mul]
    linarith
  simp [states,hx]

private theorem large {n a s t c : ℚ} (hn : 0 < n) (ha : 0 < a) (hs : 0 < s)
    (le : t ≤ s) (lo : s * (a * (7/8)) ≤ c)
    (mix : (c - s * (a * (t/n)))^2 ≤ s * ((a*(1/8))^2 * t)) :
    3*n ≤ 4*t := by
  by_contra! h
  have e : t / n < 3/4 := (div_lt_iff₀ hn).mpr (by linarith)
  have b := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left e ha) hs
  have d : s * (a * (1/8)) < c - s * (a * (t/n)) := by linarith only [lo,b]
  have a1 := (pow_lt_pow_left₀ d (by positivity) (by decide : (2:ℕ) ≠ 0)).trans_le mix
  have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le
    (sq_nonneg (a*(1/8)))) hs.le
  linarith only [a1,a2]

theorem lower [Nonempty G] [Nonempty A] {s t : Finset G} {step : A → G → G}
    {Q : ℕ} (walk : Contracts step Q) (scale : 1 ≤ (1/8:ℚ)^16 * Q)
    (h : Keeps step s t) (hs : s.Nonempty) (le : t.card ≤ s.card) :
    3 * Fintype.card G ≤ 4 * t.card := by
  have mix := walk.correlation (possible s) (possible t) scale
  rw [mass,mass] at mix
  have pos := Finset.card_pos.mpr hs
  exact_mod_cast large (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast le) (edge h) mix

/-- Use the larger side as the source. No stationarity claim
between the two parity types is needed. -/
theorem both [Nonempty G] [Nonempty A] {s t : Finset G}
    {step back : A → G → G} {Q : ℕ}
    (walk : Contracts step Q) (rev : Contracts back Q) (scale : 1 ≤ (1/8:ℚ)^16 * Q)
    (h : Keeps step s t) (k : Keeps back t s) (hs : s.Nonempty) :
    3 * Fintype.card G ≤ 4 * s.card ∧ 3 * Fintype.card G ≤ 4 * t.card := by
  rcases le_total t.card s.card with le|le
  · have := lower walk scale h hs le
    omega
  have := lower rev scale k (Finset.card_pos.mp ((Finset.card_pos.mpr hs).trans_le le)) le
  omega

end Density

namespace Density

variable {D K T : Type} [Field K] [Fintype D] [DecidableEq D] {A : D → Type}
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

abbrev Box (A : D → Type) := ∀ i, A i
def alive (x : K) := if x = 0 then 0 else 1

/-- The local distance assertion is invariant under any pointwise
normalizations of the rows. -/
def Thin (f : Box A → K) : Prop :=
  ∀ (x : Box A), f x ≠ 0 → ∀ i : D, 8 * Fintype.card D *
    (Finset.univ.filter fun a => f (Function.update x i a) = 0).card ≤ Fintype.card (A i)

variable (i : D)

omit [Fintype D] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] in
theorem exchange : Function.Involutive
    (fun p : Box A × A i => (Function.update p.1 i p.2,p.1 i)) := by
  intro p
  simp

omit [∀ i, Nonempty (A i)] in
theorem again (f : Box A → ℕ) :
    ∑ x : Box A, ∑ a : A i, f (Function.update x i a) =
      Fintype.card (A i) * ∑ x, f x := by
  have e := Equiv.sum_comp ((exchange (A:=A) i).toPerm _) (fun p => f p.1)
  change ∑ x : Box A × A i, f (Function.update x.1 i x.2) = ∑ p : Box A × A i, f p.1 at e
  simpa [Fintype.sum_prod_type,Finset.mul_sum] using e

def changeAt (I : Finset D) (w x : Box A) : Box A := fun j => if j ∈ I then x j else w j

omit [Fintype D] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] in
theorem point (I : Finset D) (w x : Box A) (a : A i) :
    Function.update (changeAt I w x) i a =
      changeAt (insert i I) w (Function.update x i a) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [changeAt]
  simp [changeAt,e]

omit [∀ i, Nonempty (A i)] in
theorem balance (f : Box A → K) (h : Thin f) (x : Box A) :
    (8*Fintype.card D) * (Fintype.card (A i) * alive (f x)) ≤
      (8*Fintype.card D) * (∑ a, alive (f (Function.update x i a))) + Fintype.card (A i) := by
  by_cases e : f x = 0
  · simp [e,alive]
  have count : (Finset.univ.filter fun a => f (Function.update x i a) = 0).card +
      ∑ a, alive (f (Function.update x i a)) = Fintype.card (A i) := by
    have e (a : A i) : (if f (Function.update x i a) = 0 then 1 else 0) +
        alive (f (Function.update x i a)) = 1 := by
      unfold alive
      split <;> rfl
    simpa [Finset.sum_add_distrib] using
      (Finset.sum_congr (s₁:=Finset.univ) rfl fun a _ => e a)
  rw [show alive (f x) = 1 by simp [alive,e],mul_one]
  exact (show 8 * Fintype.card D * Fintype.card (A i) =
      8 * Fintype.card D * (∑ a, alive (f (Function.update x i a))) +
        8 * Fintype.card D *
          (Finset.univ.filter fun a => f (Function.update x i a) = 0).card by
      rw [← mul_add,add_comm (∑ a, _),count]).le.trans (Nat.add_le_add_left (h x e i) _)

theorem single (f : Box A → K) (h : Thin f) (w : Box A) (I : Finset D) :
    (8*Fintype.card D) * (∑ x, alive (f (changeAt I w x))) ≤
    (8*Fintype.card D) * (∑ x, alive (f (changeAt (insert i I) w x))) +
      Fintype.card (Box A) := by
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun x _ => balance i f h (changeAt I w x)
  simp only [point,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,smul_eq_mul] at sum
  rw [again i (fun x => alive (f (changeAt (insert i I) w x))),
    mul_left_comm (8*_),mul_left_comm (8*_),mul_comm (Fintype.card (Box A)),
    ← mul_add] at sum
  exact Nat.le_of_mul_le_mul_left sum Fintype.card_pos

theorem box (f : Box A → K) (h : Thin f) (w : Box A) (hw : f w ≠ 0) [Nonempty D] :
    7 * Fintype.card (Box A) ≤ 8 * ∑ x, alive (f x) := by
  have all (I : Finset D) : 8 * Fintype.card D * Fintype.card (Box A) ≤
      8 * Fintype.card D * (∑ x, alive (f (changeAt I w x))) + I.card * Fintype.card (Box A) := by
    induction I using Finset.induction_on with
    | empty =>
      have e (x : Box A) : changeAt ∅ w x = w := by funext j; simp [changeAt]
      simp [e,alive,hw]
    | @insert j I hj ih =>
      rw [Finset.card_insert_of_notMem hj,add_mul I.card,one_mul]
      have b := single j f h w I
      omega
  have e (x : Box A) : changeAt Finset.univ w x = x := by funext j; simp [changeAt]
  have z := all Finset.univ
  simp only [e,Finset.card_univ] at z
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=D))
  linarith only [z]

variable {G : Type} [Fintype G] [Nonempty G] {Q : ℕ} {j : D}

/-- The two parametrizations enumerate the very same tops.
Only incidence in the tested direction is used. -/
structure Views (T G : Type) (A : D → Type) (j : D) (Q : ℕ)
    [Fintype G] [∀ i, Fintype (A i)] where
  site : Bool → G × Box A ≃ T
  step : Bool → A j → G → G
  changes : ∀ b g x, ∃ y, site b (g,x) = site (!b) (step b (x j) g,y)
  walk : ∀ b, Contracts (step b) Q
  small : 1 ≤ (1/8:ℚ)^16 * Q

namespace Views
variable (c : Views T G A j Q) (f : T → K)

def row (b : Bool) (g : G) (x : Box A) := f (c.site b (g,x))

def live (b : Bool) := Finset.univ.filter fun g => ∃ x, c.row f b g x ≠ 0

def Lines : Prop := ∀ b g, Thin (c.row f b g)

omit [Nonempty G] [∀ i, Nonempty (A i)] in
theorem mem {b : Bool} {g : G} : g ∈ c.live f b ↔ ∃ x, c.row f b g x ≠ 0 := by
  simp [live]

omit [Nonempty G] [∀ i, Nonempty (A i)] in
theorem nonempty (h : f ≠ 0) (b : Bool) : (c.live f b).Nonempty := by
  by_contra bad
  apply h
  funext t
  obtain ⟨⟨g,x⟩,rfl⟩ := (c.site b).surjective t
  by_contra z
  exact bad ⟨g,(c.mem f).mpr ⟨x,z⟩⟩

omit [Nonempty G] [∀ i, Nonempty (A i)] in
theorem keeps (h : c.Lines f) (b : Bool) :
    Keeps (c.step b) (c.live f b) (c.live f (!b)) := by
  intro g hg
  obtain ⟨x,hx⟩ := (c.mem f).mp hg
  let s := Finset.univ.filter fun a => c.row f b g (Function.update x j a) = 0
  let t := Finset.univ.filter fun a => c.step b a g ∈ c.live f (!b)
  have small : 8*s.card ≤ Fintype.card (A j) := by
    have d : 1 ≤ Fintype.card D := @Fintype.card_pos _ _ ⟨j⟩
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 8 d)).trans (h b g x hx j)
  have all : Finset.univ ⊆ s ∪ t := by
    intro a _
    by_cases ha : c.row f b g (Function.update x j a) = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    obtain ⟨y,e⟩ := c.changes b g (Function.update x j a)
    rw [Function.update_self] at e
    exact ⟨Finset.mem_univ _,(c.mem f).mpr ⟨y,by unfold row; rw [← e]; exact ha⟩⟩
  have len : Fintype.card (A j) ≤ s.card + t.card :=
    (Finset.card_le_card all).trans (Finset.card_union_le _ _)
  change 7 * Fintype.card (A j) ≤ 8 * t.card
  omega

theorem charts (h : c.Lines f) (nz : f ≠ 0) (b : Bool) :
    3 * Fintype.card G ≤ 4 * (c.live f b).card :=
  (both (c.walk b) (c.walk (!b)) c.small (c.keeps f h b)
    (by simpa only [Bool.not_not] using c.keeps f h (!b)) (c.nonempty f nz b)).1

variable [Fintype T]

theorem total (h : c.Lines f) (nz : f ≠ 0) :
    21 * Fintype.card T ≤ 32 * ∑ t, alive (f t) := by
  let : Nonempty D := ⟨j⟩
  have atChart (g : G) :
      (if g ∈ c.live f false then 7 * Fintype.card (Box A) else 0) ≤
          8 * ∑ x, alive (c.row f false g x) := by
    split
    · obtain ⟨w,hw⟩ := (c.mem f).mp ‹_›
      exact box _ (h false g) w hw
    · exact Nat.zero_le _
  have cnt := Finset.sum_le_sum (s:=Finset.univ) fun g _ => atChart g
  simp only [← Finset.mul_sum,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,smul_eq_mul] at cnt
  have sz := Nat.mul_le_mul_right (7 * Fintype.card (Box A)) (c.charts f h nz false)
  rw [← (c.site false).sum_comp (fun t => alive (f t)),
    ← Fintype.card_congr (c.site false),Fintype.card_prod,Fintype.sum_prod_type]
  unfold row at cnt
  linarith only [cnt,sz]

end Views

def weight [Fintype T] (f : T → K) := (Finset.univ.filter fun t => f t ≠ 0).card

theorem samples [Fintype T] (f : T → K) : ∑ t, alive (f t) = weight f := by
  have e (t : T) : alive (f t) = if f t ≠ 0 then 1 else 0 := by simp [alive]
  simp only [weight,e,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

theorem domain [Fintype T] [Algebra Bit K] {S : Sheet K T}
    (c : Views T G A j Q)
    (lines : ∀ m ≤ 40, ∀ f ∈ S.space m, c.Lines f) : Domain S := by
  intro m n le x y hx hy
  have a := c.total x.val (lines m (by omega) _ x.property) (fun h => hx (Subtype.ext h))
  have b := c.total y.val (lines n (by omega) _ y.property) (fun h => hy (Subtype.ext h))
  intro zero
  have e (t : T) : alive (x.val t) + alive (y.val t) ≤ 1 := by
    have h : x.val t * y.val t = 0 := congrArg (fun u : Space S (m+n) => u.val t) zero
    rcases mul_eq_zero.mp h with h|h <;> simp [alive,h] <;> split <;> decide
  have u := Finset.sum_le_sum (s:=Finset.univ) fun t _ => e t
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at u
  have : 0 < Fintype.card T := by
    rw [← Fintype.card_congr (c.site false)]
    exact Fintype.card_pos
  omega

end Density

open Polynomial Module

variable {K T U I : Type} [Field K]

/-- A single generalized Reed–Solomon row at a given profile. -/
structure Axis (K U : Type) [Field K] where
  place : U ↪ K
  base : U → K
  ok : ∀ i, base i ≠ 0

namespace Axis
variable (z : Axis K U) {m n : ℕ}

def ev (m : ℕ) : (degreeLT K (m+1)) →ₗ[K] U → K where
  toFun p a := z.base a * p.val.eval (z.place a)
  map_add' p q := by
    funext a
    simp [mul_add]
  map_smul' c p := by
    funext a
    simp [mul_left_comm]

def code (m : ℕ) := LinearMap.range (z.ev m)

theorem low {p : K[X]} : p ∈ degreeLT K (m+1) ↔ p.natDegree ≤ m := by
  rw [degreeLT_succ_eq_degreeLE,mem_degreeLE,natDegree_le_iff_degree_le]

theorem member {f : U → K} :
    f ∈ z.code m ↔ ∃ p : K[X], p.natDegree ≤ m ∧
      ∀ i, f i = z.base i * p.eval (z.place i) := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,low.mp p.property,fun i => rfl⟩
  rintro ⟨p,l,h⟩
  exact ⟨⟨_,low.mpr l⟩,funext fun i => (h i).symm⟩


variable [Fintype U]

theorem roots {p : degreeLT K (m+1)} (hp : p ≠ 0) :
    (Finset.univ.filter fun i => z.ev m p i = 0).card ≤ m := by
  let t := Finset.univ.filter fun i => z.ev m p i = 0
  have h : p.val ≠ 0 := fun e => hp (Subtype.ext e)
  rw [← Finset.card_map (f:=z.place) (s:=t)]
  refine le_trans (Polynomial.card_le_degree_of_subset_roots ?_) (low.mp p.property)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (show x ∈ t.map z.place from hx)
  have e : z.base i * p.val.eval (z.place i) = 0 := (Finset.mem_filter.mp hi).2
  exact (Polynomial.mem_roots h).mpr ((mul_eq_zero.mp e).resolve_left (z.ok i))

theorem zeros {f : U → K} (hf : f ∈ z.code m) {i : U} (hi : f i ≠ 0) :
    (Finset.univ.filter fun a => f a = 0).card ≤ m := by
  obtain ⟨p,rfl⟩ := hf
  exact z.roots (fun e => hi (by rw [e,map_zero]; rfl))

theorem faithful (h : m < Fintype.card U) : Function.Injective (z.ev m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  by_contra nz
  have le := z.roots nz
  simp only [hp,Pi.zero_apply,Finset.filter_true,Finset.card_univ] at le
  omega

end Axis

/-- At a top the change of frame can have a factor from
*every* direction. The mark contains the affine point and all
homogeneous factors including the line's own denominator. -/
structure Mark (K D U : Type) [Field K] where
  place : U ↪ K
  scale : U → D → Kˣ

namespace Mark
variable {D : Type} [Fintype D] (z : Mark K D U)

def atDegree (m : D → ℕ) : Axis K U where
  place := z.place
  base a := ∏ j, (z.scale a j : K)^m j
  ok a := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (z.scale a j).ne_zero

theorem times {m n : D → ℕ} (a : U) :
    (z.atDegree (m+n)).base a = (z.atDegree m).base a * (z.atDegree n).base a := by
  simp only [atDegree,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

theorem multiply {m n : D → ℕ} {f g : U → K} {i : D}
    (hf : f ∈ (z.atDegree m).code (m i)) (hg : g ∈ (z.atDegree n).code (n i)) :
    (fun a => f a * g a) ∈ (z.atDegree (m+n)).code ((m+n) i) := by
  obtain ⟨p,hp,a⟩ := (Axis.member _).mp hf
  obtain ⟨q,hq,b⟩ := (Axis.member _).mp hg
  refine (Axis.member _).mpr ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun u => ?_⟩
  rw [a,b,z.times,eval_mul]
  simp only [atDegree]
  ring

end Mark

namespace Density
variable {D G : Type} [Fintype D] [DecidableEq D] {A : D → Type}
  [∀ i, Fintype (A i)] {j : D} {Q : ℕ} [Fintype G]

theorem thin (f : Box A → K)
    (rows : ∀ x i, ∃ (z : Axis K (A i)) (m : ℕ), 8*Fintype.card D*m ≤ Fintype.card (A i) ∧
      (fun a => f (Function.update x i a)) ∈ z.code m) : Thin f := by
  intro x hx i
  obtain ⟨z,m,sz,h⟩ := rows x i
  have le := z.zeros h (i:=x i) (by simpa only [Function.update_eq_self] using hx)
  exact (Nat.mul_le_mul_left _ le).trans sz

end Density

/-- A parallel set of disjoint chart lines covering all tops.
Different lines may carry different homogeneous normalizations. -/
structure Band (K T : Type) [Field K] where
  letter : Type
  line : Type
  letters : Fintype letter
  lines : Fintype line
  point : line × letter ≃ T
  axis : line → Axis K letter

attribute [instance] Band.letters Band.lines

namespace Band

variable (b : Band K T) {m n : ℕ}

def sample (m : ℕ) : (b.line → degreeLT K (m+1)) →ₗ[K] T → K where
  toFun p t := (b.axis (b.point.symm t).1).ev m (p (b.point.symm t).1) (b.point.symm t).2
  map_add' p q := by funext t; simp
  map_smul' c p := by funext t; simp

def code (m : ℕ) := LinearMap.range (b.sample m)

theorem read (m : ℕ) (p : b.line → degreeLT K (m+1)) (i : b.line) (a : b.letter) :
    b.sample m p (b.point (i,a)) = (b.axis i).ev m (p i) a := by
  simp [sample]

theorem member {f : T → K} :
    f ∈ b.code m ↔ ∀ i, (fun a => f (b.point (i,a))) ∈ (b.axis i).code m := by
  constructor
  · rintro ⟨p,rfl⟩ i
    exact ⟨p i,funext fun a => (b.read m p i a).symm⟩
  intro all
  choose p hp using all
  refine ⟨p,?_⟩
  funext t
  obtain ⟨⟨i,a⟩,rfl⟩ := b.point.surjective t
  exact (b.read m p i a).trans (congrFun (hp i) a)


theorem faithful (h : m < Fintype.card b.letter) : Function.Injective (b.sample m) := by
  intro p q e
  funext i
  apply (b.axis i).faithful h
  funext a
  rw [← b.read,← b.read,e]

theorem rank (h : m < Fintype.card b.letter) :
    finrank K (b.code m) = Fintype.card b.line * (m+1) := by
  have : FiniteDimensional K (degreeLT K (m+1)) :=
    FiniteDimensional.of_injective (degreeLTEquiv K (m+1)).toLinearMap
      (degreeLTEquiv K (m+1)).injective
  rw [code,LinearMap.finrank_range_of_inj (b.faithful h),Module.finrank_pi_fintype,
    (degreeLTEquiv K (m+1)).finrank_eq,Module.finrank_pi,Fintype.card_fin,
    Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem size [Fintype T] : Fintype.card T = Fintype.card b.line * Fintype.card b.letter :=
  (Fintype.card_congr b.point).symm.trans (Fintype.card_prod _ _)

end Band

namespace Test
variable [Fintype T]

def prod (K T : Type) [Field K] [Fintype T] : (T → K) →ₗ[K] (T → K) →ₗ[K] K :=
  { toFun := fun f =>
      { toFun := fun g => ∑ t, f t * g t
        map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
        map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm] }
    map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [Finset.mul_sum,mul_assoc] }

def test (V : Submodule K (T → K)) : (T → K) →ₗ[K] Module.Dual K V :=
  (LinearMap.lcomp K K V.subtype).comp (prod K T)

def orth (V : Submodule K (T → K)) := LinearMap.ker (test V)

theorem evaluate {V : Submodule K (T → K)} {x : T → K} :
    x ∈ orth V ↔ ∀ y ∈ V, ∑ t, x t * y t = 0 := by
  constructor
  · intro h y hy
    exact DFunLike.congr_fun (show test V x = 0 from h) ⟨y,hy⟩
  intro h
  change test V x = 0
  ext y
  exact h _ y.property

theorem surjective (V : Submodule K (T → K)) :
    Function.Surjective (test V) := by
  apply LinearMap.flip_injective_iff₂.mp
  rw [← LinearMap.ker_eq_bot]
  apply bot_unique
  intro x hx
  change x = 0
  apply Subtype.ext
  funext i
  have e : ∑ t, (Pi.single i 1 : T → K) t * x.val t = 0 :=
    DFunLike.congr_fun (show (test V).flip x = 0 from hx) (Pi.single i 1)
  simpa [Pi.single_apply,ite_mul] using e

theorem rank (V : Submodule K (T → K)) :
    finrank K (orth V) + finrank K V = Fintype.card T := by
  have h := (test V).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surjective V),finrank_top,Subspace.dual_finrank_eq,
    Module.finrank_pi] at h
  rw [add_comm]
  exact h

def cost (V : Submodule K (T → K)) := Fintype.card T - finrank K V

theorem budget (V : Submodule K (T → K)) :
    finrank K V + cost V = Fintype.card T := by
  unfold cost
  have := rank V
  omega

theorem dual_cost (V : Submodule K (T → K)) : cost (orth V) = finrank K V := by
  have := budget (orth V)
  have := rank V
  omega

theorem joint (V W : Submodule K (T → K)) :
    cost (V ⊓ W) ≤ cost V + cost W := by
  have a := V.finrank_sup_add_finrank_inf_eq W
  have b := budget (V ⊔ W)
  have c := budget (V ⊓ W)
  have d := budget V
  have e := budget W
  omega

theorem all [Fintype I] (v : I → Submodule K (T → K)) :
    cost (⨅ i, v i) ≤ ∑ i, cost (v i) := by
  suffices aux : ∀ s : Finset I, cost (⨅ i ∈ s, v i) ≤ ∑ i ∈ s, cost (v i) by
    simpa using aux Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have e : (⨅ i ∈ (∅ : Finset I), v i) = ⊤ :=
      top_unique (le_iInf fun i => le_iInf fun hi => False.elim (Finset.notMem_empty i hi))
    rw [e]
    simp [cost]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.iInf_insert]
    exact (joint _ _).trans (Nat.add_le_add_left ih _)

/-- Vanishing against two arbitrary constraint lists would force
the support of the multiplier to fit in their total codimension. -/
theorem separates (V W : Submodule K (T → K)) (f : T → K)
    (many : cost V + cost W < Density.weight f) :
    ∃ v ∈ V, ∃ w ∈ W, (∑ t, f t * v t * w t) ≠ 0 := by
  by_contra! bad
  let mul : V →ₗ[K] orth W :=
    { toFun v := ⟨fun t => f t * v.val t,evaluate.mpr (bad _ v.property)⟩
      map_add' := by
        intro x y
        exact Subtype.ext (funext fun i => mul_add _ _ _)
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext i
        exact mul_smul_comm c _ _ }
  let z := Finset.univ.filter fun t => f t = 0
  let r : LinearMap.ker mul →ₗ[K] (↥z → K) :=
    { toFun x t := x.val.val t.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective r := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    apply Subtype.ext
    apply Subtype.ext
    funext t
    by_cases e : f t = 0
    · exact congrFun h ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    have ze : mul x.val = 0 := x.property
    have a : f t * x.val.val t = 0 := congrArg (fun y : orth W => y.val t) ze
    exact (mul_eq_zero.mp a).resolve_left e
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Fintype.card_coe] at dim
  have rankm := mul.finrank_range_add_finrank_ker
  have image := (LinearMap.range mul).finrank_le
  have full : z.card + Density.weight f = Fintype.card T := by
    have diff : Density.weight f = (Finset.univ.filter fun t => ¬ f t = 0).card := by
      unfold Density.weight
      congr 1
    rw [diff]
    exact (Finset.card_filter_add_card_filter_not (s:=Finset.univ) fun t => f t = 0).trans
      Finset.card_univ
  have a := budget V
  have b := budget W
  have c := rank W
  omega

/-- Charge one parallel set of constraints. On passive high
directions the tests lie in the code, on active low directions
they lie in its annihilator. -/
def select (b : Band K T) (m : ℕ) (dual : Bool) :=
  if dual then orth (b.code m) else b.code m

def removed (n m : ℕ) (dual : Bool) :=
  if dual then m+1 else n-(m+1)

theorem price (b : Band K T) (m : ℕ) (dual : Bool)
    (h : m < Fintype.card b.letter) :
    cost (select b m dual) = Fintype.card b.line * removed (Fintype.card b.letter) m dual := by
  cases dual
  · rw [show select b m false = b.code m by simp [select],cost,b.rank h,b.size]
    simp [removed,Nat.mul_sub]
  · simp only [select,removed,ite_true,dual_cost,b.rank h]

structure ListOf (K T I : Type) [Field K] where
  rows : I → Band K T
  deg : I → ℕ
  dual : I → Bool
  fits : ∀ i, deg i < Fintype.card (rows i).letter

namespace ListOf
variable (a : ListOf K T I)
def side (d : Bool) := ⨅ i, if a.dual i = d then select (a.rows i) (a.deg i) d else ⊤
def bill (i : I) :=
  Fintype.card (a.rows i).line * removed (Fintype.card (a.rows i).letter) (a.deg i) (a.dual i)

theorem member {d : Bool} {f : T → K} : f ∈ a.side d ↔
    ∀ i, a.dual i = d → f ∈ select (a.rows i) (a.deg i) d := by
  rw [side,Submodule.mem_iInf]
  constructor
  · intro h i e
    simpa only [e,ite_true] using h i
  intro h i
  split
  · exact h _ ‹_›
  · exact Submodule.mem_top

variable [Fintype I]

theorem total :
    cost (a.side false) + cost (a.side true) ≤ ∑ i, a.bill i := by
  apply le_trans (Nat.add_le_add (all _) (all _))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have e : cost (select (a.rows i) (a.deg i) (a.dual i)) = a.bill i :=
    price _ _ _ (a.fits i)
  have top : cost (⊤ : Submodule K (T → K)) = 0 := by simp [cost]
  cases h : a.dual i <;> rw [h] at e <;> simp [top,e]

theorem under {L : ℕ} (size : 2*Fintype.card I ≤ L)
    (rate : ∀ i, L*removed (Fintype.card (a.rows i).letter) (a.deg i) (a.dual i) ≤
      Fintype.card (a.rows i).letter) :
    2 * (cost (a.side false) + cost (a.side true)) ≤ Fintype.card T := by
  by_cases empty : Fintype.card I = 0
  · have : IsEmpty I := Fintype.card_eq_zero_iff.mp empty
    have v := a.total
    simp only [Finset.univ_eq_empty,Finset.sum_empty] at v
    omega
  have per (i : I) : L * a.bill i ≤ Fintype.card T := by
    rw [bill,mul_left_comm,(a.rows i).size]
    exact Nat.mul_le_mul_left _ (rate i)
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => per i
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul] at sum
  apply Nat.le_of_mul_le_mul_left _ (show 0 < L by omega)
  calc
    L * (2 * _) ≤ L * (2 * ∑ i, a.bill i) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a.total)
    _ = 2 * (L * ∑ i, a.bill i) := mul_left_comm _ _ _
    _ ≤ 2 * (Fintype.card I * Fintype.card T) := Nat.mul_le_mul_left _ sum
    _ ≤ L * Fintype.card T := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ size

abbrev Pairs := a.side false × a.side true

variable [Algebra Bit K] (cut : K →ₗ[Bit] Bit)

def read (p : a.Pairs) : (T → K) →ₗ[Bit] Bit :=
  cut.comp ((prod K T (fun t => p.1.val t * p.2.val t)).restrictScalars Bit)

omit [Fintype I] in
theorem detects (unit : cut 1 = 1) (f : T → K)
    (many : cost (a.side false) + cost (a.side true) < Density.weight f) :
    ∃ p, a.read cut p f ≠ 0 := by
  obtain ⟨v,hv,w,hw,nz⟩ := separates _ _ f many
  let c := ∑ t, f t * v t * w t
  refine ⟨(⟨c⁻¹ • v,(a.side false).smul_mem _ hv⟩,⟨w,hw⟩),?_⟩
  change cut (∑ t, c⁻¹ * v t * w t * f t) ≠ 0
  have e : (∑ t, c⁻¹ * v t * w t * f t) = c⁻¹ * c := by
    conv_rhs => arg 2; unfold c
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e,inv_mul_cancel₀ nz,unit]
  exact one_ne_zero

end ListOf
end Test

/-! ## One global sheet in common top coordinates -/

namespace Density
variable {D G : Type} [Fintype D] [DecidableEq D] {A : D → Type}
  [∀ i, Fintype (A i)] [Fintype G]

abbrev Others (A : D → Type) (i : D) := ∀ j : {d // d ≠ i}, A j.val

def order (G : Type) (A : D → Type) (i : D) :
    G × Box A ≃ (G × Others A i) × A i :=
  ((Equiv.refl G).prodCongr ((Equiv.piSplitAt i A).trans (Equiv.prodComm _ _))).trans
    (Equiv.prodAssoc _ _ _).symm

omit [Fintype D] [∀ i, Fintype (A i)] [Fintype G] in
theorem order_update (i : D) (g : G) (x : Box A) (a : A i) :
    order G A i (g,Function.update x i a) = ((order G A i (g,x)).1,a) := by
  refine Prod.ext (Prod.ext rfl ?_) (Function.update_self _ _ _)
  funext j
  exact Function.update_of_ne j.property _ _

end Density
open Density

structure Book (K T G : Type) [Field K] {D : Type} [DecidableEq D] (A : D → Type) where
  site : (D → Bool) → G × Box A ≃ T
  marks : (D → Bool) → ∀ i : D, G × Others A i → Mark K D (A i)
  size : D → ℕ

namespace Book
variable {G D : Type} [Fintype D] [DecidableEq D] {A : D → Type}
    [∀ i, Fintype (A i)] [Fintype G] (b : Book K T G A)

abbrev Cell (D : Type) := (D → Bool) × D

abbrev band (p : Cell D) (m : D → ℕ) : Band K T where
  letter := A p.2
  line := G × Others A p.2
  letters := inferInstance
  lines := inferInstance
  point := (order G A p.2).symm.trans (b.site p.1)
  axis x := (b.marks p.1 p.2 x).atDegree m

def laws (p : D → ℕ) := ⨅ i : Cell D, (b.band i p).code (p i.2)

def scalar (m : ℕ) (i : D) := 2*m*b.size i

theorem multiply (p : Cell D) {m n : D → ℕ} {f g : T → K}
    (hf : f ∈ (b.band p m).code (m p.2)) (hg : g ∈ (b.band p n).code (n p.2)) :
    (fun a => f a * g a) ∈ (b.band p (m+n)).code ((m+n) p.2) := by
  exact (b.band p (m+n)).member.mpr fun x =>
    (b.marks p.1 p.2 x).multiply (i:=p.2) (m:=m) (n:=n)
      ((b.band p m).member.mp hf x) ((b.band p n).member.mp hg x)

theorem product {m n : D → ℕ} {f g : T → K} (hf : f ∈ b.laws m) (hg : g ∈ b.laws n) :
    (fun t => f t * g t) ∈ b.laws (m+n) := by
  simp only [laws,Submodule.mem_iInf] at *
  exact fun i => b.multiply i (m:=m) (n:=n) (hf i) (hg i)

def sheet : Sheet K T where
  space m := b.laws (b.scalar m)
  mul := by
    intro m n f g hf hg
    have e : b.scalar (m+n) = b.scalar m + b.scalar n := by
      funext i
      simp [scalar,mul_add,add_mul]
    rw [e]
    exact b.product hf hg

theorem on_line {m : D → ℕ} {f : T → K} (hf : f ∈ b.laws m)
    (t : D → Bool) (g : G) (x : Box A) (i : D) :
    (fun a => f (b.site t (g,Function.update x i a))) ∈
      ((b.marks t i (order G A i (g,x)).1).atDegree m).code (m i) := by
  rw [laws,Submodule.mem_iInf] at hf
  have h := (b.band (t,i) m).member.mp (hf (t,i)) (order G A i (g,x)).1
  have e (a : A i) : b.site t (g,Function.update x i a) =
      (b.band (t,i) m).point ((order G A i (g,x)).1,a) := by
    change _ = b.site t ((order G A i).symm _)
    exact congrArg (b.site t) ((order G A i).eq_symm_apply.mpr (order_update i g x a))
  simp only [e]
  exact h

/-- One of the pairs of types used for correlation. -/
structure Link (b : Book K T G A) (i : D) (q : ℕ) where
  types : Bool → D → Bool
  step : Bool → A i → G → G
  changes : ∀ a g x, ∃ y, b.site (types a) (g,x) =
    b.site (types (!a)) (step a (x i) g,y)
  walk : ∀ a, Contracts (step a) q
  small : 1 ≤ (1/8:ℚ)^16 * q

variable {b} {q : ℕ} {i : D}

def Link.views (e : b.Link i q) : Views T G A i q :=
  ⟨fun a => b.site (e.types a),e.step,e.changes,e.walk,e.small⟩

def charge (D : Type) [Fintype D] [DecidableEq D] := 2 * Fintype.card (Cell D) + 8 * Fintype.card D + 1

/-- The common scale, independent of the number of lifts. -/
structure Scale (b : Book K T G A) (Q : ℕ) : Prop where
  gap : 1522 * charge D ≤ Q
  pos : ∀ j, 0 < b.size j
  length : ∀ j, Fintype.card (A j) = (Q+1)*b.size j + 2

namespace Scale

variable {Q : ℕ} (s : b.Scale Q)
include s

omit [Fintype G] in
theorem large : 1522 ≤ Q := (Nat.le_mul_of_pos_right _ (by unfold charge; omega)).trans s.gap

omit [Fintype G] in
theorem loss {d : ℕ} (j : D) (hd : d ≤ 1522 * b.size j) :
    charge D * d ≤ Fintype.card (A j) := by
  rw [s.length]
  calc
    charge D * d ≤ charge D * (1522*b.size j) := Nat.mul_le_mul_left _ hd
    _ = 1522 * charge D * b.size j := by ring
    _ ≤ (Q+1)*b.size j := Nat.mul_le_mul_right _ (by have := s.gap; omega)
    _ ≤ _ := by omega

theorem low (e : b.Link i q) (m : ℕ) (hm : m ≤ 40) (f : T → K) (hf : f ∈ b.sheet.space m) :
    e.views.Lines f := by
  intro a g
  apply thin
  intro x j
  refine ⟨_,b.scalar m j,?_,b.on_line (m:=b.scalar m) hf (e.types a) g x j⟩
  exact (Nat.mul_le_mul_right (b.scalar m j) (show 8*Fintype.card D ≤ charge D by
    unfold charge; omega)).trans (s.loss j (Nat.mul_le_mul_right _ (by omega)))

variable [Fintype T] [Nonempty G] [∀ i, Nonempty (A i)]

theorem support (e : b.Link i q) (f : T → K) (hf : f ∈ b.sheet.space 40) (ne : f ≠ 0) :
    21 * Fintype.card T ≤ 32 * Density.weight f := by
  rw [← Density.samples]
  exact e.views.total f (s.low e _ le_rfl _ hf) ne

theorem domain [Algebra Bit K] (e : b.Link i q) : Domain b.sheet :=
  Density.domain e.views (s.low e)

end Scale

/-- Starting at p = 0 in the ordinary scalar memory of H2.
Only the two low directions are active. The same family accepts
the intermediate weights needed for a product and its cap. -/
def base (Q : ℕ) (active : Finset D) (j : D) :=
  if j ∈ active then 1441 else Q-1440

def degree (b : Book K T G A) (Q : ℕ) (active : Finset D) (m : ℕ) (j : D) :=
  (base Q active j + 2*m)*b.size j

omit [Fintype D] [Fintype G] [∀ j, Fintype (A j)] in
theorem increment (b : Book K T G A) (Q : ℕ) (active : Finset D) (m n : ℕ) :
    b.degree Q active (m+n) = b.degree Q active m + b.scalar n := by
  funext j
  simp only [degree,scalar,Pi.add_apply]
  ring

namespace Scale
variable {Q : ℕ} (s : b.Scale Q)
include s

omit [Fintype G] in
theorem fits (I : Finset D) {m : ℕ} (h : m ≤ 40) (j : D) :
    b.degree Q I m j < Fintype.card (A j) := by
  rw [s.length,degree]
  have u := s.large
  have le : base Q I j + 2*m ≤ Q+1 := by
    unfold base
    split <;> omega
  exact (Nat.mul_le_mul_right _ le).trans_lt (by omega)

open Test

def list (I : Finset D) : ListOf K T (Cell D) where
  rows p := b.band p (b.degree Q I (if p.2 ∈ I then 40 else 0))
  deg p := b.degree Q I (if p.2 ∈ I then 40 else 0) p.2
  dual p := decide (p.2 ∈ I)
  fits p := s.fits I (by split <;> decide) p.2

theorem rate (I : Finset D) (p : Cell D) :
    charge D * removed (Fintype.card ((s.list I).rows p).letter)
      ((s.list I).deg p) ((s.list I).dual p) ≤ Fintype.card ((s.list I).rows p).letter := by
  change _ ≤ Fintype.card (A p.2)
  apply s.loss
  change removed (Fintype.card (A p.2))
    (b.degree Q I (if p.2 ∈ I then 40 else 0) p.2) (decide (p.2 ∈ I)) ≤ _
  rw [s.length,degree]
  have pos := s.pos p.2
  by_cases hp : p.2 ∈ I
  · simp only [hp,decide_true,removed,ite_true,base]
    omega
  have e : (Q+1)*b.size p.2 = (Q-1440)*b.size p.2 + 1441*b.size p.2 := by
    rw [← add_mul,show Q - 1440 + 1441 = Q+1 by have := s.large; omega]
  simp only [hp,decide_false,removed,Bool.false_eq_true,ite_false,base,mul_zero,add_zero]
  omega

end Scale

variable {Q : ℕ} [Fintype T]

open Test

theorem Scale.primal (s : b.Scale Q) {I : Finset D} {v : T → K}
    (h : v ∈ (s.list I).side false) (t : D → Bool) {j : D} (hj : j ∉ I) :
    v ∈ (b.band (t,j) (b.degree Q I 0)).code (b.degree Q I 0 j) := by
  have e := (s.list I).member.mp h (t,j) (by simp [Scale.list,hj])
  simpa [Scale.list,select,hj] using e

theorem Scale.dual (s : b.Scale Q) {I : Finset D} {z : T → K}
    (h : z ∈ (s.list I).side true) (t : D → Bool) {j : D} (hj : j ∈ I) :
    z ∈ orth ((b.band (t,j) (b.degree Q I 40)).code (b.degree Q I 40 j)) := by
  have e := (s.list I).member.mp h (t,j) (by simp [Scale.list,hj])
  simpa [Scale.list,select,hj] using e

theorem Scale.detect [Algebra Bit K] [Nonempty G] [∀ i, Nonempty (A i)]
    (s : b.Scale Q) (l : b.Link i q) (I : Finset D)
    (cut : K →ₗ[Bit] Bit) (unit : cut 1 = 1)
    (f : T → K) (mem : f ∈ b.sheet.space 40) (nz : f ≠ 0) :
    ∃ a, (s.list I).read cut a f ≠ 0 := by
  apply (s.list I).detects cut unit
  have den := s.support l f mem nz
  have bill := (s.list I).under (by unfold charge; omega : 2 * Fintype.card (Cell D) ≤ charge D)
    (s.rate I)
  have t : 0 < Fintype.card T := by rw [← Fintype.card_congr (b.site (l.types false))]; exact Fintype.card_pos
  omega

variable {H G' : Type} [Fintype H] [Fintype G'] {u : Book K (T × H) G' A}

/-- Coordinates on the upper chart may translate the fibre
differently at each top. No equivariance of a section selector. -/
structure Above (b : Book K T G A) (u : Book K (T × H) G' A) where
  vertices : G' ≃ G × H
  size : u.size = b.size
  base : ∀ t g x, (u.site t (g,x)).1 = b.site t ((vertices g).1,x)
  marks : ∀ t j g y, u.marks t j (g,y) = b.marks t j ((vertices g).1,y)

namespace Above
variable (r : b.Above u)

include r in
omit [Fintype T] [Fintype G] [Fintype G'] [Fintype H] in
theorem scale (s : b.Scale Q) : u.Scale Q := by
  exact ⟨s.gap,by rw [r.size]; exact s.pos,by rw [r.size]; exact s.length⟩

def lift (p : Cell D) (m : D → ℕ) (y : (b.band p m).line) (h : H) : (u.band p m).line :=
  (r.vertices.symm (y.1,h),y.2)

omit [Fintype T] [Fintype H] in
theorem axis (p : Cell D) (m : D → ℕ) (y : (b.band p m).line) (h : H) :
    (u.band p m).axis (r.lift p m y h) = (b.band p m).axis y := by
  change (u.marks p.1 p.2 (r.vertices.symm (y.1,h),y.2)).atDegree m = (b.marks p.1 p.2 _).atDegree m
  rw [r.marks,Equiv.apply_symm_apply]

omit [Fintype T] [Fintype H] in
theorem point (p : Cell D) (m : D → ℕ) (y : (b.band p m).line) (h : H) (a : A p.2) :
    ((u.band p m).point (r.lift p m y h,a)).1 = (b.band p m).point (y,a) := by
  change (u.site p.1 (r.vertices.symm (y.1,h),((order G A p.2).symm (y,a)).2)).1 =
    b.site p.1 (y.1,((order G A p.2).symm (y,a)).2)
  rw [r.base,Equiv.apply_symm_apply]

def reindex (p : Cell D) (m : D → ℕ) (y : (b.band p m).line) (a : A p.2) : H ≃ H :=
  let f := fun h => ((u.band p m).point (r.lift p m y h,a)).2
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro h k e
    have t := (u.band p m).point.injective
      (Prod.ext ((r.point p m y h a).trans (r.point p m y k a).symm) e)
    exact (Prod.mk.inj (r.vertices.symm.injective (Prod.mk.inj (Prod.mk.inj t).1).1)).2))

include r in
omit [Fintype T] [Fintype H] in
theorem pull {p : Cell D} {m : D → ℕ} {f : T → K} (hf : f ∈ (b.band p m).code (m p.2)) :
    (fun x : T × H => f x.1) ∈ (u.band p m).code (m p.2) := by
  apply (u.band p m).member.mpr
  rintro ⟨g,y⟩
  obtain ⟨⟨a,h⟩,rfl⟩ := r.vertices.symm.surjective g
  change (fun t => f ((u.band p m).point (r.lift p m (a,y) h,t)).1) ∈
    ((u.band p m).axis (r.lift p m (a,y) h)).code (m p.2)
  rw [r.axis]
  simp only [r.point]
  exact (b.band p m).member.mp hf (a,y)

include r in
omit [Fintype T] in
theorem sum {p : Cell D} {m : D → ℕ} {f : T × H → K} (hf : f ∈ (u.band p m).code (m p.2)) :
    Sheet.total K T H f ∈ (b.band p m).code (m p.2) := by
  apply (b.band p m).member.mpr
  intro y
  have e : (fun a => Sheet.total K T H f ((b.band p m).point (y,a))) =
      ∑ h, fun a => f ((u.band p m).point (r.lift p m y h,a)) := by
    funext a
    change (∑ h, f ((b.band p m).point (y,a),h)) = _
    rw [← (r.reindex p m y a).sum_comp (fun h => f ((b.band p m).point (y,a),h)),Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro h _
    exact congrArg f (Prod.ext (r.point p m y h a).symm rfl)
  rw [e]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [← r.axis p m y h]
  exact (u.band p m).member.mp hf _

include r in
omit [Fintype T] in
theorem trace {m : ℕ} {f : T × H → K} (hf : f ∈ u.sheet.space m) :
    Sheet.total K T H f ∈ b.sheet.space m := by
  change f ∈ u.laws (u.scalar m) at hf
  change Sheet.total K T H f ∈ b.laws (b.scalar m)
  rw [laws,Submodule.mem_iInf] at hf ⊢
  intro p
  have hp := hf p
  rw [show u.scalar m = b.scalar m by funext j; rw [scalar,r.size]; rfl] at hp
  exact r.sum hp

include r in
/-- The same fixed pairs test both dual maps at every thickness. -/
theorem probe [Algebra Bit K] [Fintype K] [Nonempty G] [Nonempty G'] [Nonempty H]
    [∀ j, Nonempty (A j)] {j : D} {q' : ℕ}
    (s : b.Scale Q) (l : b.Link i q) (l' : u.Link j q') (I : Finset D)
    (cut : K →ₗ[Bit] Bit) (unit : cut 1 = 1)
    (a : T → K) (ha : (fun w => a w.1) ∈ u.sheet.space 1) (nz : ∃ z, a z ≠ 0)
    (give : ∀ z, a z ≠ 0 → ∀ v : H → K, ∃ f ∈ u.sheet.space 8, ∀ i, f (z,i) = v i) :
    ∃ p : Probe u.sheet (s.list I).Pairs,
      p.read = (s.list I).read cut ∧ Function.Surjective p.erase ∧ Function.Surjective p.cap := by
  let p := Probe.ofPair ((r.scale s).domain l') a ha nz give ((s.list I).read cut)
    (fun f h => s.detect l I cut unit _ (r.trace f.property) h)
  exact ⟨p,rfl,p.onto_erase,p.onto_cap⟩

end Above
end Book

/-! ## The unreduced scalar complex

For an active set I, endpoint string t and top z we record the
restriction of the unique (I,t) subface under z. The active bits
of t are ignored. All rows use the fixed top trivialization.
-/
namespace Cube

variable {D : Type} [DecidableEq D]

abbrev Data (D T K : Type) := Finset D → (D → Bool) → T → K

def step (i : D) : Data D T K →ₗ[K] Data D T K where
  toFun x I t := if i ∈ I then
    x (I.erase i) (Function.update t i false) + x (I.erase i) (Function.update t i true) else 0
  map_add' x y := by
    funext I t
    by_cases h : i ∈ I <;> simp [h,add_add_add_comm]
  map_smul' c x := by
    funext I t
    by_cases h : i ∈ I <;> simp [h,smul_add]

theorem part (i : D) (x : Data D T K) (I : Finset D) (t : D → Bool) :
    step i x I t = if i ∈ I then
    x (I.erase i) (Function.update t i false) + x (I.erase i) (Function.update t i true) else 0 := rfl

theorem once (i : D) (x : Data D T K) : step i (step i x) = 0 := by
  funext I t
  simp [part]

theorem commute (i j : D) (x : Data D T K) : step i (step j x) = step j (step i x) := by
  by_cases e : i = j
  · rw [e]
  funext I t
  by_cases a : i ∈ I
  · by_cases b : j ∈ I
    · simp only [part,Finset.mem_erase,e,Ne.symm e,a,b,ne_eq,true_and,not_false_eq_true,
        ite_true,Function.update_comm e,Finset.erase_right_comm]
      rw [add_add_add_comm]
    simp [part,b]
  simp [part,a]

variable [Fintype D]

def δ : Data D T K →ₗ[K] Data D T K := ∑ i : D, step i

theorem enters (x : Data D T K) (I : Finset D) (t : D → Bool) :
    δ x I t = ∑ i ∈ I, (x (I.erase i) (Function.update t i false) +
      x (I.erase i) (Function.update t i true)) := by
  simp only [δ,LinearMap.sum_apply,Finset.sum_apply,part,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem square [CharP K 2] (x : Data D T K) : δ (δ x) = 0 := by
  simp only [δ,LinearMap.sum_apply,map_sum]
  rw [Finset.sum_comm]
  refine (Fintype.sum_prod_type (fun p : D × D => step p.1 (step p.2 x))).symm.trans ?_
  refine Finset.sum_involution (fun u _ => u.swap) ?_ ?_ (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
  · intro u _
    funext I t a
    simp only [Prod.fst_swap,Prod.snd_swap,commute u.1 u.2 x,Pi.add_apply,Pi.zero_apply,
      CharTwo.add_self_eq_zero]
  rintro ⟨i,j⟩ _ e h
  have a : j = i := congrArg Prod.fst h
  subst j
  exact e (once _ _)

variable {G : Type} {A : D → Type} [Fintype G] [∀ i, Fintype (A i)] {b : Book K T G A}
    {x y : Data D T K} {m n : D → ℕ} {k l : ℕ}

structure Admits (b : Book K T G A) (m : D → ℕ) (x : Data D T K) : Prop where
  lock : ∀ (I : Finset D) (t u : D → Bool), (∀ j ∉ I, t j = u j) → x I t = x I u
  line : ∀ I t p i, i ∉ I → p i = t i → x I t ∈ (b.band (p,i) m).code (m i)

def Pure (x : Data D T K) (k : ℕ) := ∀ I : Finset D, I.card ≠ k → ∀ t, x I t = 0

def space (b : Book K T G A) (m : D → ℕ) (k : ℕ) : Submodule K (Data D T K) where
  carrier := {x | Admits b m x ∧ Pure x k}
  add_mem' := by
    rintro x y ⟨a,c⟩ ⟨d,e⟩
    exact ⟨⟨fun I t u h => congrArg₂ (·+·) (a.lock I t u h) (d.lock I t u h),
      fun I t p i hi h => Submodule.add_mem _ (a.line I t p i hi h) (d.line I t p i hi h)⟩,
      fun I h t => by simp [c I h,e I h]⟩
  zero_mem' := ⟨⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ _ => Submodule.zero_mem _⟩,fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨a,d⟩
    exact ⟨⟨fun I t u h => congrArg (c • ·) (a.lock I t u h),
      fun I t p i hi h => Submodule.smul_mem _ c (a.line I t p i hi h)⟩,
      fun I h t => by simp [d I h]⟩

theorem Admits.delta (h : Admits b m x) : Admits b m (δ x) := by
  constructor
  · intro I t u eq
    rw [enters,enters]
    refine Finset.sum_congr rfl fun i _ => congrArg₂ (·+·) ?_ ?_ <;>
      apply h.lock <;> intro j hj
    all_goals
      by_cases e : j = i
      · subst j; simp
      simp [e,eq j (fun h => hj (Finset.mem_erase.mpr ⟨e,h⟩))]
  intro I t p i hi e
  rw [enters]
  apply Submodule.sum_mem
  intro j hj
  have ne : i ≠ j := by rintro rfl; contradiction
  exact Submodule.add_mem _
    (h.line _ _ p i (by simp [hi]) (by simpa [ne] using e))
    (h.line _ _ p i (by simp [hi]) (by simpa [ne] using e))

omit [Fintype G] [∀ i, Fintype (A i)] in
theorem Pure.delta (h : Pure x k) : Pure (δ x) (k+1) := by
  intro I hi t
  rw [enters]
  apply Finset.sum_eq_zero
  intro i hmem
  have ne : (I.erase i).card ≠ k := by
    rw [Finset.card_erase_of_mem hmem]
    have := Finset.card_pos.mpr (show I.Nonempty from ⟨i,hmem⟩)
    omega
  simp [h _ ne]

theorem rise (h : x ∈ space b m k) : δ x ∈ space b m (k+1) :=
  ⟨h.1.delta,h.2.delta⟩

/-- One top pattern on every passive endpoint. -/
def diagonal (I : Finset D) : (T → K) →ₗ[K] Data D T K where
  toFun v J _ := if J = I then v else 0
  map_add' v w := by funext J t; by_cases h : J = I <;> simp [h]
  map_smul' c v := by funext J t; by_cases h : J = I <;> simp [h]

omit [Fintype D] [Fintype G] [∀ i, Fintype (A i)] in
theorem value (I J : Finset D) (t : D → Bool) (v : T → K) :
    diagonal I v J t = if J = I then v else 0 := rfl

omit [Fintype G] [∀ i, Fintype (A i)] in
theorem closed [CharP K 2] (I : Finset D) (v : T → K) : δ (diagonal I v) = 0 := by
  funext J t a
  simp only [enters,value,Finset.sum_apply,Pi.add_apply,CharTwo.add_self_eq_zero,
    Finset.sum_const_zero,Pi.zero_apply]

theorem valid {I : Finset D} {v : T → K}
    (h : ∀ t j, j ∉ I → v ∈ (b.band (t,j) m).code (m j)) :
    diagonal I v ∈ space b m I.card := by
  refine ⟨⟨fun _ _ _ _ => rfl,?_⟩,?_⟩
  · intro J t p i hi _
    rw [value]
    split
    · subst J; exact h p i hi
    exact Submodule.zero_mem _
  intro J ne t
  rw [value,ite_eq_right (fun e => ne (congrArg Finset.card e))]

/-- Use a *single* passive pattern to evaluate a dual word. -/
def read [Fintype T] (I : Finset D) (a : D → Bool) (z : T → K) :
    Data D T K →ₗ[K] K where
  toFun x := ∑ t, z t * x I a t
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm]

theorem kill [Fintype T] {I : Finset D} {z : T → K}
    (h : ∀ t j, j ∈ I → z ∈ Test.orth ((b.band (t,j) m).code (m j)))
    (a : D → Bool) (hx : Admits b m x) : read I a z (δ x) = 0 := by
  simp only [read,LinearMap.coe_mk,AddHom.coe_mk,enters,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have side (w : Bool) : ∑ t, z t * x (I.erase i) (Function.update a i w) t = 0 :=
    Test.evaluate.mp (h (Function.update a i w) i hi) _
      (hx.line _ _ _ i (Finset.notMem_erase _ _) rfl)
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,side,add_zero]

/-- Multiplication by a top word on the unreduced complex. -/
def mult (f : T → K) : Data D T K →ₗ[K] Data D T K where
  toFun x I a := x I a * f
  map_add' x y := by funext I t z; simp [add_mul]
  map_smul' c x := by funext I t z; simp [mul_assoc]

omit [Fintype D] [DecidableEq D] [Fintype G] [∀ i, Fintype (A i)] in
theorem mult_at (f : T → K) (x : Data D T K) (I : Finset D) (a : D → Bool) :
    mult f x I a = x I a * f := rfl

omit [Fintype D] [DecidableEq D] [Fintype G] [∀ i, Fintype (A i)] in
theorem twice (f g : T → K) (x : Data D T K) : mult g (mult f x) = mult (f*g) x := by
  funext I t
  rw [mult_at,mult_at,mult_at,mul_assoc]

omit [Fintype G] [∀ i, Fintype (A i)] in
theorem chain (f : T → K) (x : Data D T K) : δ (mult f x) = mult f (δ x) := by
  funext I a
  simp only [mult_at,enters,Finset.sum_mul,add_mul]

theorem move {f : T → K} (hf : f ∈ b.laws n) (hx : x ∈ space b m k) :
    mult f x ∈ space b (m+n) k := by
  rw [Book.laws,Submodule.mem_iInf] at hf
  refine ⟨⟨fun I a t e => by rw [mult_at,mult_at,hx.1.lock I a t e],?_⟩,?_⟩
  · intro I a p i hi e
    exact b.multiply (p,i) (m:=m) (n:=n) (hx.1.line I a p i hi e) (hf (p,i))
  intro I ne t
  rw [mult_at,hx.2 I ne,zero_mul]

variable {H G' : Type} [Fintype H] [Fintype G'] {u : Book K (T × H) G' A}
variable [Fintype T] {Q : ℕ} (r : b.Above u) (s : b.Scale Q) {I : Finset D}

def left (p : (s.list I).Pairs) : Data D (T × H) K :=
  diagonal I (fun t => p.1.val t.1)

def right (a : D → Bool) (p : (s.list I).Pairs) : Data D (T × H) K →ₗ[K] K :=
  read I a (fun t => p.2.val t.1)

include r in
omit [Fintype H] in
theorem left_mem (p : (s.list I).Pairs) :
    left s p ∈ space u (u.degree Q I 0) I.card := by
  apply valid
  intro t j hj
  have h := r.pull (p:=(t,j)) (s.primal p.1.property t hj)
  rw [show u.degree Q I 0 = b.degree Q I 0 by funext i; rw [Book.degree,r.size]; rfl]
  exact h

include r in
theorem right_zero (a : D → Bool) (p : (s.list I).Pairs) {x : Data D (T × H) K}
    (hx : Admits u (u.degree Q I 40) x) : right s a p (δ x) = 0 := by
  refine kill ?_ a hx
  intro t j hj
  apply Test.evaluate.mpr
  intro y hy
  have good := r.sum (p:=(t,j)) hy
  rw [show u.degree Q I 40 = b.degree Q I 40 by funext i; rw [Book.degree,r.size]; rfl] at good
  have e := Test.evaluate.mp (s.dual p.2.property t hj) _ good
  rw [Fintype.sum_prod_type]
  simpa only [Sheet.total,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum] using e

omit [Fintype G'] in
theorem pairing [Algebra Bit K] (cut : K →ₗ[Bit] Bit) (a : D → Bool) (p : (s.list I).Pairs)
    (f : T × H → K) :
    cut (right s a p (mult f (left s p))) =
      (s.list I).read cut p (Sheet.total K T H f) := by
  change cut (∑ t : T × H, p.2.val t.1 *
    (diagonal I (fun t : T × H => p.1.val t.1) I a t * f t)) =
    cut (∑ t, p.1.val t * p.2.val t * ∑ h, f (t,h))
  rw [Fintype.sum_prod_type,value,ite_eq_left rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by ring

include r in
/-- A degree-|I| cycle with a nonzero test on the quotient.
For I the low pair these are the required degree-two classes. -/
theorem survives [Algebra Bit K] [CharP K 2] [Nonempty G] [∀ j, Nonempty (A j)] {i : D} {q : ℕ}
    (l : b.Link i q) (I : Finset D) (cut : K →ₗ[Bit] Bit) (unit : cut 1 = 1) (a : D → Bool)
    {f : T × H → K} (hf : f ∈ u.sheet.space 40) (ne : Sheet.total K T H f ≠ 0) :
    ∃ p : (s.list I).Pairs,
      left s p ∈ space u (u.degree Q I 0) I.card ∧ δ (left (H:=H) s p) = 0 ∧
      mult f (left s p) ∈ space u (u.degree Q I 40) I.card ∧ δ (mult f (left s p)) = 0 ∧
      cut (right s a p (mult f (left s p))) ≠ 0 ∧
      ∀ y, Admits u (u.degree Q I 40) y → δ y ≠ mult f (left s p) := by
  obtain ⟨p,hp⟩ := s.detect l I cut unit _ (r.trace hf) ne
  rw [← pairing s cut a p f] at hp
  have mem := left_mem r s p
  have cl : δ (left s (H:=H) p) = 0 := closed _ _
  refine ⟨p,mem,cl,?_,by rw [chain,cl,map_zero],hp,?_⟩
  · have e : u.degree Q I 40 = u.degree Q I 0 + u.scalar 40 := u.increment Q I 0 40
    rw [e]
    exact move hf mem
  intro y hy eq
  exact hp (by rw [← eq,right_zero r s a p hy,map_zero])

end Cube

namespace Cube

variable {D : Type} [DecidableEq D]

def setOn (I : Finset D) (a : D → Bool) (v : Bool) : D → Bool :=
  fun j => if j ∈ I then v else a j

def cup : Data D T K →ₗ[K] Data D T K →ₗ[K] Data D T K where
  toFun x :=
    { toFun := fun y I a => ∑ J ∈ I.powerset,
        x J (setOn I a false) * y (I \ J) (setOn I a true)
      map_add' := by
        intro y z
        funext I t
        simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c y
        funext I t
        simp only [Pi.smul_apply,mul_smul_comm,Finset.smul_sum,RingHom.id_apply] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    funext I t
    simp only [Pi.add_apply,LinearMap.add_apply,add_mul,Finset.sum_add_distrib,LinearMap.coe_mk,
      AddHom.coe_mk]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    funext I t
    simp only [Pi.smul_apply,LinearMap.smul_apply,smul_mul_assoc,Finset.smul_sum,
      LinearMap.coe_mk,AddHom.coe_mk,RingHom.id_apply]

theorem formula (x y : Data D T K) (I : Finset D) (a : D → Bool) :
    cup x y I a = ∑ J ∈ I.powerset, x J (setOn I a false) * y (I \ J) (setOn I a true) := rfl

variable {x y : Data D T K} {k l : ℕ}

theorem Pure.cup (hx : Pure x k) (hy : Pure y l) : Pure (cup x y) (k+l) := by
  intro I h a
  rw [formula]
  apply Finset.sum_eq_zero
  intro J hJ
  by_cases e : J.card = k
  · have ne : (I \ J).card ≠ l := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hJ)
      omega
    rw [hy _ ne,mul_zero]
  rw [hx _ e,zero_mul]

variable {G : Type} {A : D → Type} [Fintype G] [Fintype D] [∀ i, Fintype (A i)]
    {b : Book K T G A} {m n : D → ℕ}

theorem Admits.cup (hx : Admits b m x) (hy : Admits b n y) :
    Admits b (m+n) (cup x y) := by
  constructor
  · intro I a t e
    have eq (v : Bool) : setOn I a v = setOn I t v := by
      funext j
      by_cases h : j ∈ I <;> simp [setOn,h,e j]
    rw [formula,formula,eq,eq]
  intro I a p i hi e
  rw [formula]
  refine Submodule.sum_mem _ fun J hJ => ?_
  have hn : i ∉ J := fun h => hi (Finset.mem_powerset.mp hJ h)
  exact b.multiply (p,i) (m:=m) (n:=n)
    (hx.line J (setOn I a false) p i hn (by simpa [setOn,hi] using e))
    (hy.line (I \ J) (setOn I a true) p i (by simp [hi]) (by simpa [setOn,hi] using e))

theorem enters_cup (hx : x ∈ space b m k) (hy : y ∈ space b n l) :
    cup x y ∈ space b (m+n) (k+l) := ⟨hx.1.cup hy.1,hx.2.cup hy.2⟩

end Cube

namespace Cube
variable {D : Type} [DecidableEq D]

theorem corners (I : Finset D) (i : D) (a : D → Bool) (q w : Bool) :
    Function.update (setOn (insert i I) a q) i w =
      setOn (I.erase i) (Function.update a i w) q := by
  funext j
  by_cases h : j = i <;> simp [setOn,h]

theorem side (I : Finset D) (i : D) (a : D → Bool) (q : Bool) :
    setOn (insert i I) a q = setOn (I.erase i) (Function.update a i q) q := by
  funext j
  by_cases h : j = i <;> simp [setOn,h]

/-- Binary signs disappear, including the two terms at the
middle cut of the diagonal. -/
theorem part_cup [CharP K 2] (i : D) (x y : Data D T K) :
    step i (cup x y) = cup (step i x) y + cup x (step i y) := by
  funext I a
  by_cases hi : i ∈ I
  · obtain ⟨U,hu,rfl⟩ : ∃ U : Finset D, i ∉ U ∧ I = insert i U :=
      ⟨I.erase i,Finset.notMem_erase _ _,(Finset.insert_erase hi).symm⟩
    rw [part,ite_eq_left (Finset.mem_insert_self _ _),
      Finset.erase_insert hu,Pi.add_apply,Pi.add_apply,formula,formula,formula,formula,
      Finset.sum_powerset_insert hu,Finset.sum_powerset_insert hu]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J hJ
    have hj : i ∉ J := fun h => hu (Finset.mem_powerset.mp hJ h)
    have e : insert i U \ J = insert i (U \ J) := by
      ext j
      by_cases h : j = i <;> simp [h,hj]
    have d : insert i U \ insert i J = U \ J := by
      ext j
      by_cases h : j = i <;> simp [h,hu]
    have n : i ∉ U \ J := by simp [hu]
    simp only [e,d,part,hj,n,Finset.mem_insert_self,ite_true,ite_false,
      Finset.erase_insert hj,Finset.erase_insert n,corners,Finset.erase_eq_of_notMem hu,
      zero_mul,mul_zero,add_zero,zero_add]
    rw [side U i a false,side U i a true,Finset.erase_eq_of_notMem hu]
    funext t
    simp only [Pi.add_apply,Pi.mul_apply,mul_add,add_mul]
    have cancel (r s u : K) : r + s = u + s + (r + u) := by
      rw [add_comm r u,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,add_comm s r]
    exact cancel _ _ _
  rw [part,ite_eq_right hi,Pi.add_apply,Pi.add_apply,formula,formula,← Finset.sum_add_distrib]
  symm
  apply Finset.sum_eq_zero
  intro J hJ
  have hj : i ∉ J := fun h => hi (Finset.mem_powerset.mp hJ h)
  simp [part,hj,hi]

variable [Fintype D]
theorem leibniz [CharP K 2] (x y : Data D T K) :
    δ (cup x y) = cup (δ x) y + cup x (δ y) := by
  simp only [δ,LinearMap.sum_apply,part_cup,Finset.sum_add_distrib,map_sum]

variable {G : Type} {A : D → Type} [Fintype G] [∀ i, Fintype (A i)]
    {b : Book K T G A} {m n : D → ℕ} {k l : ℕ}

theorem scalar_cup (f : T → K) (x : Data D T K) (hx : Admits b m x) :
    cup (diagonal ∅ f) x = mult f x := by
  funext I a
  rw [formula,Finset.sum_eq_single ∅]
  · rw [value,ite_eq_left rfl,Finset.sdiff_empty,mult_at]
    rw [hx.lock I _ a (by intro j hj; simp [setOn,hj]),mul_comm]
  · intro J _ ne
    rw [value,ite_eq_right ne,zero_mul]
  simp

omit [Fintype G] [∀ i, Fintype (A i)] in
theorem zero_step [CharP K 2] {x : Data D T K} (h : δ x = 0) (a : D → Bool) (i : D) (v : Bool) :
    x ∅ (Function.update a i v) = x ∅ a := by
  have e : δ x {i} a = 0 := by rw [h]; rfl
  simp only [enters,Finset.sum_singleton,Finset.erase_singleton] at e
  have eq : x ∅ (Function.update a i false) = x ∅ (Function.update a i true) := by
    funext t
    apply CharTwo.add_eq_zero.mp
    exact congrFun e t
  calc
    _ = x ∅ (Function.update a i (a i)) := by cases v <;> cases a i <;> first | rfl | exact eq | exact eq.symm
    _ = x ∅ a := by rw [Function.update_eq_self]

omit [Fintype G] [∀ i, Fintype (A i)] in
theorem flat [CharP K 2] {x : Data D T K} (h : δ x = 0) (a t : D → Bool) : x ∅ t = x ∅ a := by
  have aux (I : Finset D) : x ∅ (fun j => if j ∈ I then t j else a j) = x ∅ a := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      have e : (fun j => if j ∈ insert i I then t j else a j) =
          Function.update (fun j => if j ∈ I then t j else a j) i (t i) := by
        funext j
        by_cases h : j = i <;> simp [h]
      rw [e,zero_step h,ih]
  simpa only [Finset.mem_univ,ite_true] using aux Finset.univ

theorem degree_zero [CharP K 2] (x : Data D T K) :
    x ∈ space b m 0 ∧ δ x = 0 ↔ ∃ f ∈ b.laws m, diagonal ∅ f = x := by
  constructor
  · rintro ⟨⟨a,p⟩,h⟩
    refine ⟨x ∅ (fun _ => false),?_,?_⟩
    · rw [Book.laws,Submodule.mem_iInf]
      intro u
      rw [flat h u.1]
      exact a.line _ _ u.1 u.2 (Finset.notMem_empty _) rfl
    funext I t
    rw [value]
    by_cases e : I = ∅
    · subst I
      rw [ite_eq_left rfl,flat h t]
    rw [ite_eq_right e,p I (by simpa using e)]
  rintro ⟨f,hf,rfl⟩
  rw [Book.laws,Submodule.mem_iInf] at hf
  exact ⟨valid (I:=∅) (fun a j _ => hf (a,j)),closed _ _⟩

theorem right_map [CharP K 2] {x y : Data D T K}
    (hx : x ∈ space b m k) (hy : y ∈ space b n l) (cl : δ y = 0) :
    cup x y ∈ space b (m+n) (k+l) ∧ δ (cup x y) = cup (δ x) y :=
  ⟨enters_cup hx hy,by rw [leibniz,cl,map_zero,add_zero]⟩

/-- Reversal to the dual complex needs only vanishing on
boundaries. There is no inverse on classes. -/
theorem transpose_map [CharP K 2] {x y : Data D T K}
    (hx : x ∈ space b m k) (hy : y ∈ space b n l)
    (z : Data D T K →ₗ[K] K) (hz : ∀ u ∈ space b (m+n) (k+l), z (δ u) = 0) :
    z (cup (δ x) y) = z (cup x (δ y)) := by
  have eq := hz _ (enters_cup hx hy)
  rw [leibniz,map_add] at eq
  exact CharTwo.add_eq_zero.mp eq

end Cube

/-! ## Binary physical coordinates taken from top evaluations -/

namespace Bits

variable {V Y : Type} [AddCommGroup V] [Module Bit V]

structure Info (ask : Y → V →ₗ[Bit] Bit) where
  positions : Type
  count : Fintype positions
  slot : positions ↪ Y
  words : V ≃ₗ[Bit] Word positions
  read : ∀ x i, words x i = ask (slot i) x

attribute [instance] Info.count

theorem choose [FiniteDimensional Bit V] [Finite Y] (ask : Y → V →ₗ[Bit] Bit)
    (sees : ∀ x, (∀ i, ask i x = 0) → x = 0) : Nonempty (Info ask) := by
  obtain ⟨I,f,inj,sp,li⟩ := exists_linearIndependent' Bit ask
  have : Finite I := Finite.of_injective f inj
  let : Fintype I := Fintype.ofFinite I
  let E : V →ₗ[Bit] Word I := LinearMap.pi (ask ∘ f)
  have u : Function.Injective E := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply sees
    let L := (LinearMap.id : Module.Dual Bit V →ₗ[Bit] Module.Dual Bit V).flip x
    have ker : Submodule.span Bit (Set.range ask) ≤ LinearMap.ker L := by
      rw [← sp]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun hx i
    intro j
    exact ker (Submodule.subset_span (Set.mem_range_self j))
  have dim : finrank Bit V = finrank Bit (Word I) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective u)
    have h := li.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq] at h
    rwa [Module.finrank_pi]
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp u
  exact ⟨⟨I,inferInstance,⟨f,inj⟩,LinearEquiv.ofBijective E ⟨u,onto⟩,fun _ _ => rfl⟩⟩

end Bits

namespace Cube

variable {G D : Type} [Fintype D] [DecidableEq D] {A : D → Type}
    [∀ i, Fintype (A i)] [Fintype G] (b : Book K T G A) [Algebra Bit K]

abbrev Bin (m : D → ℕ) (k : ℕ) :=
  ↥((space b m k).restrictScalars Bit)

abbrev Place (D T : Type) := Finset D × (D → Bool) × T

variable {b} {m : D → ℕ} {k d : ℕ}

def ask (b : Book K T G A) (m : D → ℕ) (k : ℕ) (B : K ≃ₗ[Bit] Word (Fin d))
    (i : Place D T × Fin d) : Bin b m k →ₗ[Bit] Bit where
  toFun x := B (x.val i.1.1 i.1.2.1 i.1.2.2) i.2
  map_add' := by intros; simp
  map_smul' := by intros; simp

abbrev Layout (b : Book K T G A) (m : D → ℕ) (k : ℕ) (B : K ≃ₗ[Bit] Word (Fin d)) :=
  Bits.Info (ask b m k B)

theorem layout [Fintype T] [Finite K] (b : Book K T G A) (m : D → ℕ) (k : ℕ)
    (B : K ≃ₗ[Bit] Word (Fin d)) : Nonempty (Layout b m k B) := by
  apply Bits.choose
  intro x h
  apply Subtype.ext
  funext I t a
  apply B.injective
  change B (x.val I t a) = B 0
  rw [map_zero]
  exact funext fun j => h ((I,t,a),j)

def liftSection [CharP K 2] (b : Book K T G A) (n : ℕ) :
    Space b.sheet n →ₗ[Bit] Bin b (b.scalar n) 0 where
  toFun f := ⟨diagonal ∅ f.val,((degree_zero (b:=b) (m:=b.scalar n)
    (diagonal ∅ f.val)).mpr ⟨_,f.property,rfl⟩).1⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smul ((diagonal (∅ : Finset D) (T:=T) (K:=K)).restrictScalars Bit) c x.val)

def next (b : Book K T G A) (m : D → ℕ) (k : ℕ) :
    Bin b m k →ₗ[Bit] Bin b m (k+1) where
  toFun x := ⟨δ x.val,rise x.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smul ((δ (T:=T) (D:=D) (K:=K)).restrictScalars Bit) c x.val)

theorem section_test [CharP K 2] (b : Book K T G A) (n : ℕ) :
    LinearMap.range (liftSection b n) = LinearMap.ker (next b (b.scalar n) 0) := by
  ext x
  constructor
  · rintro ⟨f,rfl⟩
    exact Subtype.ext (closed _ _)
  intro hx
  have e : δ x.val = 0 :=
    congrArg Subtype.val (show next b (b.scalar n) 0 x = 0 from hx)
  obtain ⟨f,hf,eq⟩ := (degree_zero (b:=b) (m:=b.scalar n) x.val).mp ⟨x.property,e⟩
  exact ⟨⟨f,hf⟩,Subtype.ext eq⟩

variable {B : K ≃ₗ[Bit] Word (Fin d)} [CharP K 2]

def matrix (p : Layout b m k B) (q : Layout b m (k+1) B) : Check p.positions q.positions :=
  q.words.toLinearMap.comp ((next b m k).comp p.words.symm.toLinearMap)

def send {n : ℕ} (p : Layout b (b.scalar n) 0 B) :
    Space b.sheet n →ₗ[Bit] Word p.positions :=
  p.words.toLinearMap.comp (liftSection _ _)

theorem full {n : ℕ} (p : Layout b (b.scalar n) 0 B) (q : Layout b (b.scalar n) 1 B) :
    LinearMap.range (send p) = LinearMap.ker (matrix p q) := by
  ext x
  change (∃ f, p.words (liftSection b n f) = x) ↔ q.words
    (next b (b.scalar n) 0 (p.words.symm x)) = 0
  rw [map_eq_zero_iff q.words q.words.injective,← LinearMap.mem_ker,← section_test]
  exact exists_congr fun f => p.words.eq_symm_apply.symm

omit [CharP K 2] in
theorem origin {n : ℕ} (p : Layout b (b.scalar n) 0 B) (i : p.positions) :
    (p.slot i).1.1 = ∅ := by
  by_contra ne
  obtain ⟨x,hx⟩ := p.words.surjective (fun _ => 1)
  have h := p.read x i
  have pure : Pure x.val 0 := x.property.2
  change p.words x i = B (x.val (p.slot i).1.1 (p.slot i).1.2.1 (p.slot i).1.2.2) (p.slot i).2 at h
  rw [pure _ (by simpa using ne),Pi.zero_apply,map_zero,Pi.zero_apply,hx] at h
  exact one_ne_zero h

theorem get {n : ℕ} (p : Layout b (b.scalar n) 0 B) (i : p.positions) (f : Space b.sheet n) :
    send p f i = B (f.val (p.slot i).1.2.2) (p.slot i).2 := by
  rw [send,LinearMap.comp_apply,LinearEquiv.coe_coe,p.read]
  change B (diagonal ∅ f.val (p.slot i).1.1 _ _) _ = _
  rw [origin p,value,ite_eq_left rfl]

def tuple {n : ℕ} (p : Layout b (b.scalar n) 0 B) (L : Type) :
    (L → Space b.sheet n) →ₗ[Bit] Word (L × p.positions) where
  toFun x j := send p (x j.1) j.2
  map_add' x y := by funext j; simp
  map_smul' c x := by funext j; simp

def checks (p : Layout b m k B) (q : Layout b m (k+1) B) (L : Type) :
    Check (L × p.positions) (L × q.positions) where
  toFun x j := matrix p q (fun i => x (j.1,i)) j.2
  map_add' x y := by
    funext j
    exact congrFun (map_add (matrix p q) (fun i => x (j.1,i)) (fun i => y (j.1,i))) _
  map_smul' c x := by
    funext j
    exact congrFun (map_smul (matrix p q) c (fun i => x (j.1,i))) _

theorem tuples {n : ℕ} (p : Layout b (b.scalar n) 0 B) (q : Layout b (b.scalar n) 1 B)
    (L : Type) : LinearMap.range (tuple p L) = LinearMap.ker (checks p q L) := by
  ext x
  constructor
  · rintro ⟨f,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    have h : send p (f j.1) ∈ LinearMap.ker (matrix p q) :=
      full p q ▸ LinearMap.mem_range_self _ _
    exact congrFun (LinearMap.mem_ker.mp h) j.2
  intro h
  have each (a : L) : (fun i => x (a,i)) ∈ LinearMap.range (send p) := by
    rw [full p q,LinearMap.mem_ker]
    exact funext fun j => congrFun (LinearMap.mem_ker.mp h) (a,j)
  choose f hf using each
  exact ⟨f,funext fun j => congrFun (hf j.1) j.2⟩

def peek {n : ℕ} (p : Layout b (b.scalar n) 0 B) (i : p.positions) :
    Space b.sheet 8 →ₗ[Bit] Word (Fin d) where
  toFun f := B (f.val (p.slot i).1.2.2)
  map_add' x y := by simp
  map_smul' c x := by simp

variable {Z H : Type} {u : Book K (Z × H) G A}

/-- The raw control tuple uses the differential of *this* same
binary presentation. One field value per bad bit suffices. -/
def charts (p : Layout u (u.scalar 24) 0 B) (q : Layout u (u.scalar 24) 1 B) (L : Type) :
    Charts u.sheet L (L × p.positions) (L × q.positions) d where
  send := tuple p L
  δ := checks p q L
  full := tuples p q L
  view i := peek p i.2
  localize := by
    intro i w h a l r
    have z : w.val (p.slot i.2).1.2.2 = 0 :=
      B.injective (h.trans (map_zero B).symm)
    change send p (entry a w l r i.1) i.2 = 0
    by_cases e : i.1 = a
    · rw [entry,e,Pi.single_eq_same,get]
      change B ((times w (times l r)).val _) _ = 0
      rw [at_site,z,zero_mul,map_zero]
      rfl
    rw [entry,Pi.single_eq_of_ne e,map_zero]
    rfl

def fibre (u : Book K (Z × H) G A) (n : ℕ) (z : Z) : Space u.sheet n →ₗ[Bit] (H → K) where
  toFun f h := f.val (z,h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharP K 2] in
theorem binary (u : Book K (Z × H) G A) (z : Z)
    (onto : Function.Surjective (fibre u 8 z)) :
    ∃ lift : Word H →ₗ[Bit] Space u.sheet 8, ∀ x h, (lift x).val (z,h) = algebraMap Bit K (x h) := by
  obtain ⟨s,hs⟩ := (fibre u 8 z).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)
  let v : Word H →ₗ[Bit] (H → K) := LinearMap.pi fun h =>
    (Algebra.linearMap Bit K).comp (LinearMap.proj h)
  exact ⟨s.comp v,fun x h => congrFun (DFunLike.congr_fun hs (v x)) h⟩

def place (p : Layout u (u.scalar 16) 0 B) (z : Z) : Word p.positions →ₗ[Bit] H → K where
  toFun x h := (p.words.symm x).val ∅ (fun _ => false) (z,h)
  map_add' x y := by funext h; simp
  map_smul' c x := by funext h; simp

def mulSend {V : Type} {S : Sheet K (Z × H)} (s : Space S 16 →ₗ[Bit] Word V) :
    Space S 8 →ₗ[Bit] Space S 8 →ₗ[Bit] Word V :=
  (LinearMap.llcomp Bit _ _ _ s).comp (combine (S:=S) (show 8+8=16 from rfl))

omit [CharP K 2] [DecidableEq D] [Fintype D] [Fintype G] [∀ i, Fintype (A i)] in
theorem mulSend_apply {V : Type} {S : Sheet K (Z × H)} (s : Space S 16 →ₗ[Bit] Word V)
    (x y : Space S 8) : mulSend s x y = s (combine (S:=S) (show 8+8=16 from rfl) x y) := rfl

abbrev pairWord (p : Layout u (u.scalar 16) 0 B) := mulSend (send p)

theorem send_pair (p : Layout u (u.scalar 16) 0 B) (x y : Space u.sheet 8) :
    pairWord p x y = send p (combine (S:=u.sheet) (show 8+8=16 from rfl) x y) :=
  mulSend_apply (S:=u.sheet) (send p) x y

theorem eval_send (p : Layout u (u.scalar 16) 0 B) (z : Z) (x : Space u.sheet 16) (h : H) :
    place p z (send p x) h = x.val (z,h) := by
  change (p.words.symm (p.words (liftSection u 16 x))).val ∅ (fun _ => false) (z,h) = _
  rw [LinearEquiv.symm_apply_apply]
  change diagonal (∅ : Finset D) x.val ∅ (fun _ => false) (z,h) = _
  rw [value,ite_eq_left rfl]

theorem evaluate (p : Layout u (u.scalar 16) 0 B) (z : Z) (f g : Space u.sheet 8) (h : H) :
    place p z (pairWord p f g) h = f.val (z,h) * g.val (z,h) := by
  rw [send_pair,eval_send,Scalar.value]

theorem paired (p : Layout u (u.scalar 16) 0 B) (q : Layout u (u.scalar 16) 1 B)
    (x y : Space u.sheet 8) : matrix p q (pairWord p x y) = 0 := by
  rw [send_pair,← LinearMap.mem_ker,← full p q]
  exact LinearMap.mem_range_self _ _

theorem localPair (p : Layout u (u.scalar 16) 0 B) (i : p.positions)
    (x y : Space u.sheet 8) (e : peek p i x = peek p i y) (a : Space u.sheet 8) :
    pairWord p a x i = pairWord p a y i := by
  have h : x.val (p.slot i).1.2.2 = y.val (p.slot i).1.2.2 := B.injective e
  rw [send_pair,send_pair,get,get,Scalar.value,Scalar.value]
  exact congrArg (fun z => B (a.val (p.slot i).1.2.2 * z) (p.slot i).2) h

open Entrance

def entrance [DecidableEq H] (p : Layout u (u.scalar 16) 0 B) (q : Layout u (u.scalar 16) 1 B)
    (z : Z) (onto : Function.Surjective (fibre u 8 z))
    (cut : K →ₗ[Bit] Bit) (unit : cut 1 = 1) :
    Raw.Tests H p.positions q.positions d :=
  let f := binary u z onto
  Raw.ofProducts (matrix p q) (Raw.plane cut (place p z)) f.choose (pairWord p)
    (paired p q)
    (Raw.plane_pair cut unit (place p z) f.choose (pairWord p)
      (fun x h => x.val (z,h)) (evaluate p z) f.choose_spec)
    (fun i => peek p i) (localPair p)

end Cube

/-! ## Selecting binary entries *after* the full-field product -/

namespace Plane

variable {H Z L : Type} [Fintype H] [Fintype L] [Algebra Bit K]
    {S : Sheet K (Z × H)} (z : Z) (cut : K →ₗ[Bit] Bit)

def sum (S : Sheet K (Z × H)) (n : ℕ) (z : Z) (cut : K →ₗ[Bit] Bit) :
    Space S n →ₗ[Bit] Bit where
  toFun x := ∑ i, cut (x.val (z,i))
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

omit [Algebra Bit K] in
theorem binary [CharP K 2] (x : K) :
    x*x+x = 0 ↔ (x = 0 ∨ x = 1) := by
  rw [show x*x+x = x*(x+1) by ring,mul_eq_zero,CharTwo.add_eq_zero]

theorem test [CharP K 2] (one : cut 1 = 1)
    (x : H → K) :
    (∀ y : H → K, ∑ i, cut ((x i*x i+x i) * y i) = 0) ↔
      ∀ i, x i = 0 ∨ x i = 1 := by
  constructor
  · intro eq i
    apply (binary _).mp
    by_contra e
    have h := eq (Pi.single i (x i*x i+x i)⁻¹)
    rw [Finset.sum_eq_single i] at h
    · rw [Pi.single_eq_same,mul_inv_cancel₀ e,one] at h
      exact one_ne_zero h
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  intro h y
  exact Finset.sum_eq_zero fun i _ => by rw [(binary _).mpr (h i),zero_mul,map_zero]

/-- Every surviving expression depends only on the chosen fibre.
The two copies agree there and may even be unrelated elsewhere. -/
theorem restrict [CharP K 2] [Finite K] [Finite Z] (p : Probe S L) (one : cut 1 = 1)
    (onto : Function.Surjective (fun x : Space S 8 => fun i => x.val (z,i))) :
    ∃ r s, ∀ x x' : Space S 8, (∀ i, x.val (z,i) = x'.val (z,i)) →
      ((∀ y : Space S 8, p.cap r (times (times x x') y) + p.erase s (times x y) = 0) ↔
        ∀ i, x.val (z,i) = 0 ∨ x.val (z,i) = 1) := by
  obtain ⟨r,hr⟩ := p.onto_cap (sum S 24 z cut)
  obtain ⟨s,hs⟩ := p.onto_erase (sum S 16 z cut)
  refine ⟨r,s,?_⟩
  intro x x' same
  have e (y : Space S 8) :
      p.cap r (times (times x x') y) + p.erase s (times x y) =
        ∑ i, cut ((x.val (z,i)*x.val (z,i)+x.val (z,i)) * y.val (z,i)) := by
    rw [hr,hs]
    change (∑ i, cut (x.val (z,i) * x'.val (z,i) * y.val (z,i))) +
      (∑ i, cut (x.val (z,i) * y.val (z,i))) = _
    simp only [← same,add_mul,map_add,Finset.sum_add_distrib]
  simp only [e]
  rw [← test cut one (fun i => x.val (z,i))]
  constructor
  · intro h y
    obtain ⟨w,rfl⟩ := onto y
    exact h w
  exact fun h y => h _

end Plane

namespace Memory
variable {V J L R U W : Type} [Fintype V] [Fintype L]

def batch (f : L → Check R V) : Check (L × R) (L × V) where
  toFun x j := f j.1 (fun i => x (j.1,i)) j.2
  map_add' x y := by
    funext j
    exact congrFun (map_add (f j.1) (fun i => x (j.1,i)) (fun i => y (j.1,i))) _
  map_smul' c x := by
    funext j
    exact congrFun (map_smul (f j.1) c (fun i => x (j.1,i))) _

def columns {Y : Type} [AddCommGroup Y] [Module Bit Y] (f : L → Y →ₗ[Bit] Word V) :
    Y →ₗ[Bit] Word (L × V) where
  toFun x j := f j.1 x j.2
  map_add' x y := by funext j; simp
  map_smul' c x := by funext j; simp

def represent [DecidableEq V] : Module.Dual Bit (Word V) →ₗ[Bit] Word V where
  toFun φ i := φ (Pi.single i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype L] in
theorem repr [DecidableEq V] (φ : Module.Dual Bit (Word V)) (w : Word V) :
    pair (represent φ) w = φ w := pair_dual _ _

theorem together (x y : Word (L × V)) :
    pair x y = ∑ i, pair (fun j => x (i,j)) (fun j => y (i,j)) := Fintype.sum_prod_type _

variable {Z H : Type} [Fintype H] [Algebra Bit K] {S : Sheet K (Z × H)} {d : ℕ}

theorem erase (p : Probe S L) (r : L → Space S 24) (x : Space S 16) :
    p.erase r x = ∑ i, p.test i (combine (S:=S) (show 24+16=40 from rfl) (r i) x) := by
  simp only [Probe.erase,Probe.family,Probe.collect,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,LinearMap.llcomp_apply]

/-- Keep one copy of the middle memory for each fixed pair.
The physical shifts are the annihilator of the whole primal
cycle space, including unused logical directions. -/
def assemble (p : Probe S L) (t : Charts S L (L × R) J d)
    (send : Space S 24 →ₗ[Bit] Word R) (cycle : Check V W)
    (single : ∀ r i j, t.send r (i,j) = send (r i) j)
    (add : L → Check R V) (N : L → Space S 16 →ₗ[Bit] Word V)
    (closed : ∀ i r, cycle (add i (send r)) = 0)
    (agree : ∀ i r x, pair (N i x) (add i (send r)) =
      p.test i (combine (S:=S) (show 24+16=40 from rfl) r x)) :
    Register t p (L × V) where
  shifts := perp (LinearMap.ker (batch (fun _ : L => cycle)))
  place := columns N
  addRaw := batch add
  descends := by
    intro z h
    have hz : z ∈ LinearMap.range t.send := by rw [t.full]; exact h
    obtain ⟨r,rfl⟩ := hz
    intro v hv
    rw [pair_comm]
    apply hv
    apply LinearMap.mem_ker.mpr
    funext j
    change cycle (add j.1 (fun i => t.send r (j.1,i))) j.2 = 0
    simp only [single,closed,Pi.zero_apply]
  pairing := by
    intro r x
    rw [together,erase]
    apply Finset.sum_congr rfl
    intro i _
    change pair (N i x) (add i (fun j => t.send r (i,j))) = _
    simp only [single,agree]

end Memory

namespace Cube
open Memory

variable {D G T H : Type} [Fintype D] [DecidableEq D] {A : D → Type}
    [∀ i, Fintype (A i)] [Fintype G] {b : Book K T G A} [Algebra Bit K] [CharP K 2]
    {d n k : ℕ} {B : K ≃ₗ[Bit] Word (Fin d)} {m : D → ℕ}

/-- Formula for the stage acting on arbitrary physical raw words.
A cup with the input cocycle. Only use multiplication by a section
after adding back an origin. -/
def applyRaw (p : Layout b (b.scalar n) 0 B) {M : D → ℕ} (q : Layout b M k B)
    (profile : b.scalar n + m = M) {y : Data D T K} (ok : y ∈ space b m k) :
    Check p.positions q.positions where
  toFun x := q.words ⟨cup (p.words.symm x).val y, by
    have h := enters_cup (show (p.words.symm x).val ∈ space b (b.scalar n) 0 from
      (p.words.symm x).property) ok
    rw [profile,zero_add] at h
    exact h⟩
  map_add' x z := by
    rw [← map_add q.words]
    apply congrArg q.words
    apply Subtype.ext
    simp only [map_add,Submodule.coe_add,LinearMap.add_apply]
  map_smul' c x := by
    rw [← map_smul q.words]
    apply congrArg q.words
    apply Subtype.ext
    simp only [map_smul,Submodule.coe_smul_of_tower]
    exact DFunLike.congr_fun (map_smul (cup.restrictScalars Bit) c (p.words.symm x).val) y

omit [CharP K 2] in
theorem act (p : Layout b (b.scalar n) 0 B) {M : D → ℕ} (q : Layout b M k B)
    (profile : b.scalar n + m = M) {y : Data D T K} (ok : y ∈ space b m k)
    (x : Word p.positions) :
    (q.words.symm (applyRaw p q profile ok x)).val = cup (p.words.symm x).val y := by
  simp only [applyRaw,LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.symm_apply_apply]

theorem act_section (p : Layout b (b.scalar n) 0 B) {M : D → ℕ} (q : Layout b M k B)
    (profile : b.scalar n + m = M) {y : Data D T K} (ok : y ∈ space b m k)
    (x : Space b.sheet n) :
    (q.words.symm (applyRaw p q profile ok (send p x))).val = mult x.val y := by
  rw [act,send,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact scalar_cup _ y ok.1

theorem act_cycle (p : Layout b (b.scalar n) 0 B) {M : D → ℕ}
    (q : Layout b M k B) (s : Layout b M (k+1) B)
    (profile : b.scalar n + m = M) {y : Data D T K} (ok : y ∈ space b m k)
    (cl : δ y = 0) (x : Space b.sheet n) :
    matrix q s (applyRaw p q profile ok (send p x)) = 0 := by
  change s.words (next b M k (q.words.symm _)) = 0
  rw [map_eq_zero_iff s.words s.words.injective]
  apply Subtype.ext
  change δ (q.words.symm (applyRaw p q profile ok (send p x))).val = 0
  rw [act_section,chain,cl,map_zero]

def functional (q : Layout b m k B) (cut : K →ₗ[Bit] Bit) (z : Data D T K →ₗ[K] K) (n : ℕ) :
    Space b.sheet n →ₗ[Bit] Word q.positions →ₗ[Bit] Bit where
  toFun x :=
    { toFun y := cut (z (mult x.val (q.words.symm y).val))
      map_add' := by intros; simp
      map_smul' := by
        intro c y
        rw [map_smul,Submodule.coe_smul_of_tower,LinearMap.map_smul_of_tower,
          LinearMap.map_smul_of_tower,map_smul]
        rfl }
  map_add' x y := by
    apply LinearMap.ext
    intro v
    change cut (z (mult (x+y).val _)) = cut (z (mult x.val _)) + cut (z (mult y.val _))
    rw [← map_add,← map_add]
    congr 2
    funext I t
    simp only [mult_at,Submodule.coe_add,Pi.add_apply,mul_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    change cut (z (mult (c • x).val _)) = c • cut (z (mult x.val _))
    rw [← map_smul,← LinearMap.map_smul_of_tower]
    congr 2
    funext I t
    simp only [mult_at,Submodule.coe_smul_of_tower,Pi.smul_apply,mul_smul_comm]

def label (q : Layout b m k B) (cut : K →ₗ[Bit] Bit) (z : Data D T K →ₗ[K] K) (n : ℕ) :=
  represent.comp (functional q cut z n)

omit [CharP K 2] in
theorem label_pair (q : Layout b m k B) (cut : K →ₗ[Bit] Bit) (z : Data D T K →ₗ[K] K)
    {n : ℕ} (x : Space b.sheet n) (y : Word q.positions) :
    pair (label q cut z n x) y = cut (z (mult x.val (q.words.symm y).val)) :=
  Memory.repr (functional q cut z n x) y

theorem product_pair (p : Layout b (b.scalar n) 0 B) {M : D → ℕ} (q : Layout b M k B)
    (profile : b.scalar n + m = M) {y : Data D T K} (ok : y ∈ space b m k)
    (cut : K →ₗ[Bit] Bit) (z : Data D T K →ₗ[K] K) {w : ℕ}
    (r : Space b.sheet n) (x : Space b.sheet w) :
    pair (label q cut z w x) (applyRaw p q profile ok (send p r)) =
      cut (z (mult (r.val * x.val) y)) := by
  rw [label_pair,act_section,twice]

end Cube
namespace Cube
open Memory

variable {D G G' Z H : Type} [Fintype D] [DecidableEq D] {A : D → Type}
    [∀ i, Fintype (A i)] [Fintype G] [Fintype G'] [Fintype Z] [Fintype H]
    [Algebra Bit K] [CharP K 2] [Fintype K] {b : Book K Z G A} {u : Book K (Z × H) G' A}
    {d Q : ℕ} {B : K ≃ₗ[Bit] Word (Fin d)}
    (r : b.Above u) (s : b.Scale Q) (I : Finset D)

omit [Fintype G] [Fintype G'] [Fintype Z] [Fintype H] [Algebra Bit K] [CharP K 2]
    [Fintype K] [∀ i, Fintype (A i)] [Fintype D] in
theorem add_profile (u : Book K (Z × H) G' A) (Q : ℕ) (I : Finset D) (v : ℕ) :
    u.scalar v + u.degree Q I 0 = u.degree Q I v := by
  rw [add_comm,← u.increment,zero_add]

variable (cut : K →ₗ[Bit] Bit) (a : D → Bool)
    (p : Layout u (u.scalar 24) 0 B) (p' : Layout u (u.scalar 24) 1 B)
    (q : Layout u (u.degree Q I 24) I.card B) (q' : Layout u (u.degree Q I 24) (I.card+1) B)

def control (j : (s.list I).Pairs) : Check p.positions q.positions :=
  applyRaw p q (add_profile u Q I 24) (left_mem r s j)

def output (j : (s.list I).Pairs) : Space u.sheet 16 →ₗ[Bit] Word q.positions :=
  label q cut (right s a j) 16

omit [Fintype K] in
theorem memory_pair (j : (s.list I).Pairs) (f : Space u.sheet 24) (x : Space u.sheet 16) :
    pair (output s I cut a q j x) (control r s I p q j (send p f)) =
    (s.list I).read cut j (Sheet.total K Z H
      (combine (S:=u.sheet) (show 24+16=40 from rfl) f x).val) := by
  rw [output,control,product_pair,← pairing s cut a j]
  have eq : (combine (S:=u.sheet) (show 24+16=40 from rfl) f x).val = f.val * x.val :=
    funext fun t => Scalar.value _ f x t
  rw [eq]

def register (P : Probe u.sheet (s.list I).Pairs) (eq : P.read = (s.list I).read cut) :
    Register (charts p p' (s.list I).Pairs) P ((s.list I).Pairs × q.positions) :=
  assemble P _ (send p) (matrix q q') (fun _ _ _ => rfl)
    (control r s I p q) (output s I cut a q)
    (fun j => act_cycle p q q' (add_profile u Q I 24) (left_mem r s j) (closed _ _))
    (fun j f x => by
      rw [memory_pair]
      simp only [Probe.test,LinearMap.comp_apply,LinearMap.coe_restrictScalars,
        Submodule.subtype_apply,eq])

end Cube

namespace Cube
variable {D G Z H : Type} [Fintype D] [DecidableEq D] {A : D → Type}
    [∀ i, Fintype (A i)] [Fintype G] [Algebra Bit K] [CharP K 2]
    {b : Book K (Z × H) G A} {d Q : ℕ} {I : Finset D} {B : K ≃ₗ[Bit] Word (Fin d)}
    {p m n : ℕ}

omit [CharP K 2] in
theorem moves {k : ℕ} {f : Space b.sheet n} {x : Data D (Z × H) K}
    (h : x ∈ space b (b.degree Q I m) k) :
    mult f.val x ∈ space b (b.degree Q I (m+n)) k := by
  rw [b.increment]
  exact move f.property h

omit [CharP K 2] in
theorem check (q : Layout b (b.degree Q I m) I.card B)
    (q' : Layout b (b.degree Q I m) (I.card+1) B)
    (x : Word q.positions) : matrix q q' x = 0 ↔ δ (q.words.symm x).val = 0 := by
  change q'.words (next b (b.degree Q I m) I.card (q.words.symm x)) = 0 ↔ _
  rw [map_eq_zero_iff q'.words q'.words.injective]
  exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩

omit [CharP K 2] [Algebra Bit K] [Fintype D] [DecidableEq D] [Fintype G] [∀ i, Fintype (A i)] in
theorem shift {X : Type} [Fintype X] {w a b : Word X} {U : Submodule Bit (Word X)}
    (h : a+b ∈ perp U) (hw : w ∈ U) : pair a w = pair b w := by
  have e : pair (a+b) w = 0 := h w hw
  rw [add_pair] at e
  exact CharTwo.add_eq_zero.mp e

/-- The controlled phase on two *raw physical representatives*,
linear in the measured word even on impossible reports. -/
def phase (R : Layout b (b.scalar m) 0 B)
    (P : Layout b (b.degree Q I p) I.card B)
    (N : Layout b (b.degree Q I (p+m)) I.card B)
    (x : Word P.positions) (y : Word N.positions) : Word R.positions →ₗ[Bit] Bit :=
  let add := applyRaw R N
    ((add_comm _ _).trans (b.increment Q I p m).symm)
    (show (P.words.symm x).val ∈ space b (b.degree Q I p) I.card from (P.words.symm x).property)
  { toFun := fun r => pair y (add r)
    map_add' := fun u v => by rw [map_add,pair_add]
    map_smul' := fun c u => by rw [map_smul,pair_comm,pair_smul,pair_comm]; rfl }

/-- The left coordinate has an arbitrary boundary and the right
one an arbitrary annihilator shift. No canonical lift is selected. -/
theorem physical (R : Layout b (b.scalar m) 0 B)
    (P : Layout b (b.degree Q I p) I.card B)
    (N : Layout b (b.degree Q I (p+m)) I.card B)
    (N' : Layout b (b.degree Q I (p+m)) (I.card+1) B)
    (x : Word P.positions) (y : Word N.positions)
    (v : Data D (Z × H) K) (cl : δ v = 0)
    (z : Data D (Z × H) K →ₗ[K] K)
    (cut : K →ₗ[Bit] Bit)
    (f : Space b.sheet p) (g : Space b.sheet n) (h : Space b.sheet m)
    (cancel : ∀ a, Admits b (b.degree Q I (p+m+n)) a → z (δ a) = 0)
    {k : ℕ} (w : Data D (Z × H) K) (hw : w ∈ space b (b.degree Q I p) k)
    (hx : (P.words.symm x).val = mult f.val v + δ w)
    (hy : y + label N cut z n g ∈ perp (LinearMap.ker (matrix N N'))) :
    phase R P N x y (send R h) =
      cut (z (mult (f.val*h.val*g.val) v)) := by
  have info : (P.words.symm x).val ∈ space b (b.degree Q I p) I.card := (P.words.symm x).property
  let profile := (add_comm _ _).trans (b.increment Q I p m).symm
  let output := applyRaw R N profile info (send R h)
  have source : δ (P.words.symm x).val = 0 := by rw [hx,map_add,square,chain,cl,map_zero,add_zero]
  have word : output ∈ LinearMap.ker (matrix N N') := act_cycle _ _ _ _ info source h
  change pair y output = _
  rw [shift hy word,label_pair,show (N.words.symm output).val = _ from
    act_section R N profile info h,hx,map_add,map_add,twice,twice,map_add]
  have legal := (moves (f:=g) (moves (f:=h) hw)).1
  rw [← chain,← chain,cancel _ legal,add_zero,mul_assoc]


/-- The phase on a whole bunch of controls. Both input memories
are present in each copy. The control is allowed to be off-code. -/
def together {A X Y W : Type} [Fintype A] (φ : Word X → Word Y → Word W →ₗ[Bit] Bit)
    (z : Word (A × (X ⊕ Y))) : Word (A × W) →ₗ[Bit] Bit where
  toFun r := ∑ j, φ (fun i => z (j,.inl i)) (fun i => z (j,.inr i)) (fun w => r (j,w))
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact map_add _ (fun w => x (j,w)) (fun w => y (j,w))
  map_smul' c x := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact map_smul _ c (fun w => x (j,w))

variable {G' : Type} [Fintype G'] [Fintype Z] [Fintype H] [Fintype K]
    {base : Book K Z G' A} (lift : base.Above b) (s : base.Scale Q) (a : D → Bool)
    (cut : K →ₗ[Bit] Bit) (P : Probe b.sheet (s.list I).Pairs)
    (R : Layout b (b.scalar m) 0 B)
    (X : Layout b (b.degree Q I p) I.card B)
    (Y : Layout b (b.degree Q I (p+m)) I.card B)
    (Y' : Layout b (b.degree Q I (p+m)) (I.card+1) B)

def Holds (z : Word ((s.list I).Pairs × (X.positions ⊕ Y.positions)))
    (f : Space b.sheet p) (g : Space b.sheet n) : Prop :=
  ∀ j : (s.list I).Pairs,
    (∃ k w, w ∈ space b (b.degree Q I p) k ∧
      (X.words.symm (fun i => z (j,.inl i))).val = mult f.val (left s j) + δ w) ∧
    (fun i => z (j,.inr i)) + label Y cut (right s a j) n g ∈
      perp (LinearMap.ker (matrix Y Y'))

include lift in
/-- Works for the loading phase and the terminal cap, in either
order of the factors up to commutation in the scalar sheet. -/
theorem sign {e : ℕ} (sum : p+n=e) (endpt : m+e=40)
    (eq : P.read = (s.list I).read cut)
    {z : Word ((s.list I).Pairs × (X.positions ⊕ Y.positions))}
    {f : Space b.sheet p} {g : Space b.sheet n}
    (hz : Holds s a cut X Y Y' z f g) (h : (s.list I).Pairs → Space b.sheet m) :
    together (phase R X Y) z (tuple R _ h) =
      P.family endpt h (combine (S:=b.sheet) sum f g) := by
  simp only [together,LinearMap.coe_mk,AddHom.coe_mk,Probe.family,Probe.collect,LinearMap.sum_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.llcomp_apply]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨⟨k,w,hw,hx⟩,hy⟩ := hz j
  have cancel : ∀ x, Admits b (b.degree Q I (p+m+n)) x → right s a j (δ x) = 0 := by
    rw [show p+m+n=40 by omega]
    exact fun _ hx => right_zero lift s a j hx
  have val : (combine (S:=b.sheet) endpt (h j) (combine (S:=b.sheet) sum f g)).val =
      f.val * (h j).val * g.val := by
    funext t
    rw [Scalar.value,Scalar.value,Pi.mul_apply,Pi.mul_apply]
    ring
  change phase R X Y _ _ (send R (h j)) = _
  rw [physical R X Y Y' _ _ (left s j) (closed _ _) _ cut f g (h j) cancel w hw hx hy,
    pairing s cut a j]
  simp only [Probe.test,LinearMap.comp_apply,LinearMap.coe_restrictScalars,
    Submodule.subtype_apply,eq,val]

include lift in
omit [Fintype K] [CharP K 2] [Fintype H] in
theorem primal (j : (s.list I).Pairs) (f : Space b.sheet p) :
    mult f.val (left s j) ∈ space b (b.degree Q I p) I.card := by
  have hx := moves (f:=f) (left_mem lift s j)
  rwa [zero_add] at hx

def state (j : (s.list I).Pairs) : Space b.sheet p →ₗ[Bit] Word X.positions where
  toFun f := X.words ⟨_,primal lift s j f⟩
  map_add' f g := by
    rw [← map_add]
    apply congrArg X.words
    apply Subtype.ext
    funext J t
    simp only [mult_at,Submodule.coe_add,Pi.add_apply,mul_add]
  map_smul' c f := by
    rw [← map_smul]
    apply congrArg X.words
    apply Subtype.ext
    funext J t
    simp only [mult_at,Submodule.coe_smul_of_tower,Pi.smul_apply,mul_smul_comm]
    rfl

omit [Fintype K] [CharP K 2] [Fintype H] in
theorem source (j : (s.list I).Pairs) (f : Space b.sheet p) :
    (X.words.symm (state lift s X j f)).val = mult f.val (left s j) := by
  simp only [state,LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.symm_apply_apply]

/- Every pair of section values admits raw representatives.
Choices in the two memories are independent. -/
include lift in
omit [Fintype K] [CharP K 2] in
theorem allowed (f : Space b.sheet p) (g : Space b.sheet n) :
    ∃ z, Holds s a cut X Y Y' z f g := by
  refine ⟨fun j => Sum.elim (state lift s X j.1 f) (label Y cut (right s a j.1) n g) j.2,?_⟩
  intro j
  constructor
  · exact ⟨0,0,Submodule.zero_mem _,by rw [map_zero,add_zero]; exact source lift s X j f⟩
  · change label Y cut (right s a j) n g + label Y cut (right s a j) n g ∈ _
    rw [show ∀ x : Word Y.positions, x + x = 0 from fun x => funext fun i => CharTwo.add_self_eq_zero _]
    exact Submodule.zero_mem _

end Cube
end FTQC.Scalar
end
end
