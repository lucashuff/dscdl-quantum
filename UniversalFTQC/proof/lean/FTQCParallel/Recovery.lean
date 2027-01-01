module

public import FTQCParallel.Chambers

/-! # Recovery with moving parities and frozen components

We use the occurrence argument from Geometry.Shadow. Steps here
depend on the parity, and a frozen letter may determine a whole
component of the link. The mixing denominator is the number of
vertex labels. No expansion between components is assumed.
-/

@[expose] public section
noncomputable section
namespace FTQC.Recovery

open Chambers Matrix Geometry.Walk.Counting
open scoped BigOperators

structure Letters (D : Type) where
  Letter : D → Type
  seed : ∀ i, Letter i

variable {D : Type}

structure Family {D : Type} [DecidableEq D] (P : Letters D) where
  Group : Type
  init : Group
  tile : Tile Group P.Letter

instance nonempty [DecidableEq D] {P : Letters D} (T : Family P) : Nonempty T.Group := ⟨T.init⟩

theorem Family.back [DecidableEq D] {P : Letters D} (T : Family P) {i : D} (a : P.Letter i) :
    T.tile.back (T.tile.back a) = a := by
  have h := T.tile.reverse a a
  rwa [T.tile.own,T.tile.own] at h

section
variable {A X : Type} [Fintype A] [Nonempty A] [Fintype X] [Nonempty X]
    {Q : ℕ}

theorem paired {U : Type} [Fintype U] (e : U ≃ U)
    {step : U → A → X → X} (h : ∀ t, Contracts (step t) Q) {r : ℚ} (hr : 0 < r) (hQ : 1 ≤ r^16 * Q)
    (f : U → X → ℚ) (hf : ∀ t x, 0 ≤ f t x) :
    (∑ t, ∑ x, f t x * ∑ a, f (e t) (step t a x)) ≤ (Fintype.card A : ℚ) *
      ((∑ t, ∑ x, f t x)^2 / Fintype.card X + r * ∑ t, energy (f t)) := by
  let p t := (∑ x, f t x)^2 / Fintype.card X + r * energy (f t)
  have z : ∑ t, 2 * (∑ x, f t x * ∑ a, f (e t) (step t a x)) ≤
      ∑ t, (Fintype.card A : ℚ) * (p t + p (e t)) :=
    Finset.sum_le_sum (fun t _ => Geometry.Shadow.pair (h t) hr hQ _ _)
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


variable [DecidableEq D] {P : Letters D} {T : Family P}

abbrev State (T : Family P) (I : Finset D) :=
  T.Group × (∀ j : ↥I, P.Letter j.val)

abbrev Flag (T : Family P) := (D → Bool) × T.Group × (∀ i, P.Letter i)

def flip (i : D) (z : Flag T) : Flag T :=
  (Point.toggle i z.1,T.tile.step z.1 (z.2.2 i) z.2.1,fun j => T.tile.move (z.2.2 i) (z.2.2 j))

def bits (i : D) : (D → Bool) ≃ (D → Bool) :=
  Function.Involutive.toPerm (Point.toggle i) (by
    intro t; funext j; by_cases e : j = i <;> simp [Point.toggle,e])

theorem flip_flip (i : D) (z : Flag T) : flip i (flip i z) = z := by
  have b : Point.toggle i (Point.toggle i z.1) = z.1 := (bits i).symm_apply_apply _
  simp only [flip,b,T.tile.own,T.tile.undo,T.tile.reverse]

def key (I : Finset D) (z : Flag T) : (D → Bool) × State T I :=
  (z.1,z.2.1,fun j => z.2.2 j.val)

def Reads (I : Finset D) (f : Flag T → ℚ) : Prop :=
  ∀ x y, key I x = key I y → f x = f y

theorem agree {I : Finset D} {z w : Flag T} :
    key I z = key I w ↔ z.1 = w.1 ∧ z.2.1 = w.2.1 ∧ ∀ j ∈ I, z.2.2 j = w.2.2 j := by
  simp only [key,Prod.mk.injEq,funext_iff,Subtype.forall]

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

def pack (T : Family P) (I : Finset D) {i : D} (hi : i ∉ I) :
    Flag T ≃ (((D → Bool) × State T I) × P.Letter i) ×
      (∀ j : {k : {d // d ∉ I} // k ≠ ⟨i,hi⟩}, P.Letter j.val.val) :=
  let e := Equiv.piEquivPiSubtypeProd (· ∈ I) P.Letter
  let u := Equiv.piSplitAt (⟨i,hi⟩ : {d // d ∉ I}) (fun k => P.Letter k.val)
  ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr
    (e.trans ((Equiv.refl _).prodCongr u)))).trans
    (((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodAssoc _ _ _).symm))


section
variable {A X U E Z : Type} [Fintype A] [Nonempty A] [Fintype X] [Nonempty X]
  [Fintype U] [Fintype E] [Nonempty E] [Fintype Z] {step : U → A → X → X} {Q : ℕ}

/-- Include arbitrary spectator coordinates. No equidistribution between
the bit fibres is required. -/
theorem lift (e : U ≃ U) (p : Z ≃ ((U × X) × A) × E)
    (h : ∀ t, Contracts (step t) Q) {r n : ℚ} (hr : 0 < r) (hQ : 1 ≤ r^16 * Q)
    (hn : 0 < n) (size : n ≤ Fintype.card X)
    (f : U → X → ℚ) (hf : ∀ t x, 0 ≤ f t x)
    (g : Z → ℚ) (u : Z → Z)
    (a : ∀ z, g z = f (p z).1.1.1 (p z).1.1.2)
    (b : ∀ z, g (u z) = f (e (p z).1.1.1) (step (p z).1.1.1 (p z).1.2 (p z).1.1.2)) :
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
  rw [transfer (fun t x y => f t x * f (e t) (step t y x))]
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

def Mixing (T : Family P) [Fintype T.Group] (r : ℚ) : Prop :=
  ∀ (I : Finset D) (i : D), i ∉ I → ∀ f : Flag T → ℚ, Reads I f → (∀ z, 0 ≤ f z) →
    (∑ z, f z * f (flip i z)) ≤ (∑ z, f z)^2 / Fintype.card T.Group + r * energy f


/-- The frozen state splits as spectators and an expanding state.
The size inequality is applied only to the expanding part. -/
structure Components (T : Family P) [Fintype T.Group] (I : Finset D) (i : D) (r : ℚ) where
  U : Type
  X : Type
  finU : Fintype U
  finX : Fintype X
  nz : Nonempty X
  enough : Fintype.card T.Group ≤ Fintype.card X
  view : ((D → Bool) × State T I) ≃ U × X
  perm : U ≃ U
  walk : U → P.Letter i → X → X
  step : ∀ z : Flag T, view (key I (flip i z)) =
    (perm (view (key I z)).1,walk (view (key I z)).1 (z.2.2 i) (view (key I z)).2)
  Q : ℕ
  norm : ∀ u, Contracts (walk u) Q
  small : 1 ≤ r^16 * Q

attribute [instance] Components.finU Components.finX Components.nz

theorem mixing {r : ℚ} (hr : 0 < r)
    (step : ∀ (I : Finset D) (i : D), i ∉ I → Nonempty (Components T I i r)) :
    Mixing T r := by
  intro I i hi g h hg
  let : ∀ j, Nonempty (P.Letter j) := fun j => ⟨P.seed j⟩
  obtain ⟨c⟩ := step I i hi
  let p := (pack T I hi).trans
    ((c.view.prodCongr (Equiv.refl (P.Letter i))).prodCongr (Equiv.refl _))
  let f (t : c.U) (x : c.X) :=
    g (p.symm (((t,x),P.seed i),fun j => P.seed j.val.val))
  have a (z : Flag T) : g z = f (c.view (key I z)).1 (c.view (key I z)).2 := by
    apply h
    apply c.view.injective
    change c.view (key I z) = (p (p.symm ((c.view (key I z),P.seed i),_))).1.1
    rw [Equiv.apply_symm_apply]
  refine lift c.perm p c.norm hr c.small (by positivity) ?_ f (fun _ _ => hg _) g (flip i) a ?_
  · exact_mod_cast c.enough
  intro z
  rw [a (flip i z),c.step]
  rfl

def blend (I : Finset D) (z w : Flag T) : Flag T :=
  (z.1,z.2.1,fun j => if j ∈ I then z.2.2 j else w.2.2 j)

def aver (I : Finset D) (f : Flag T → ℚ) (z : Flag T) :=
  (∑ w : Flag T, f (blend I z w)) / Fintype.card (Flag T)

theorem volume : (0:ℚ) < Fintype.card (Flag T) := by
  let : Nonempty (Flag T) := ⟨(fun _ => false),T.init,fun i => P.seed i⟩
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

abbrev Pattern (T : Family P) := Finset D → Flag T → ℚ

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

theorem high_flip {I : Finset D} {i : D} (hi : i ∈ I) (z : Flag T) :
    high f I (flip i z) = high f I z := by
  let a := z.2.2 i
  let e : Flag T ≃ Flag T :=
    { toFun := fun y => (y.1,y.2.1,fun j => T.tile.move a (y.2.2 j))
      invFun := fun y => (y.1,y.2.1,fun j => T.tile.move (T.tile.back a) (y.2.2 j))
      left_inv := fun y => by simp only [T.tile.reverse]
      right_inv := fun y => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        funext j
        exact (congrArg (fun b => T.tile.move b (T.tile.move (T.tile.back a) (y.2.2 j)))
          (Family.back T a)).symm.trans (T.tile.reverse (T.tile.back a) (y.2.2 j)) }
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

theorem boundary {r : ℚ} (mix : Mixing T r) (I : Finset D) (i : D) :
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
variable {j : ℕ} {f : Pattern T} {v : Flag T → ℚ} {k r : ℚ}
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

abbrev Faces (T : Family P) := Σ J : Finset D, Point.Face T.tile J

def point (J : Finset D) (z : Flag T) : Point T.tile J := ⟨z.1,z.2.1,fun i => z.2.2 i.val⟩

def addr (J : Finset D) (z : Flag T) : Faces T := ⟨J,Point.base (point J z)⟩

def Star (I : Finset D) (z : Flag T) (a : Faces T) :=
  I ⊆ a.1 ∧ ∃ w, key I w = key I z ∧ addr a.1 w = a

omit [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem addr_eq {J : Finset D} {z w : Flag T} (h : key J z = key J w) : addr J z = addr J w := by
  obtain ⟨a,b,c⟩ := agree.mp h
  have e : point J z = point J w := Point.ext a b (funext fun j => c j.val j.property)
  rw [addr,addr,e]


omit [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem addr_flip {J : Finset D} {i : D} (hi : i ∈ J) (z : Flag T) :
    addr J (flip i z) = addr J z :=
  congrArg (Sigma.mk J) (Point.base_flip (I := (J : Set D)) ⟨i,hi⟩ (point J z))

omit [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem specified {J : Finset D} {z w : Flag T} (h : addr J z = addr J w)
    (a : ∀ i ∈ J, z.1 i = w.1 i) : key J z = key J w := by
  have e : point J z = point J w :=
    Point.unique_corner (eq_of_heq (Sigma.mk.inj h).2) (fun j => a j.val j.property)
  exact congrArg (fun p : Point T.tile J => (p.bit,p.level,p.letter)) e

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

omit [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem onto : Function.Surjective (fun x : Finset D × Flag T => addr x.1 x.2) := by
  rintro ⟨J,x⟩
  let z : Flag T := (x.val.bit,x.val.level,fun i =>
    if h : i ∈ J then x.val.letter ⟨i,h⟩ else P.seed i)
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

theorem fibre_pos (I : Finset D) (z : Flag T) : 0 < fibre I z :=
  Finset.sum_pos' (fun w _ => by unfold mark; split <;> norm_num)
    ⟨z,Finset.mem_univ _,by simp [mark]⟩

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

open Geometry.Transfer

namespace Components
variable {I : Finset D} {i : D} {r : ℚ} {Q : ℕ}

/-- Motion of the frozen slots. -/
def across (T : Family P) (I : Finset D) (t : D → Bool) (a : P.Letter i) (x : State T I) :
    State T I := (T.tile.step t a x.1,fun j => T.tile.move a (x.2 j))

def full (h : ∀ t, Contracts (across T I (i:=i) t) Q) (s : 1 ≤ r^16 * Q) :
    Components T I i r where
  U := D → Bool
  X := State T I
  finU := inferInstance
  finX := inferInstance
  nz := ⟨T.init,fun j => P.seed j.val⟩
  enough := Fintype.card_le_of_injective (fun t : T.Group =>
    ((t,fun j => P.seed j.val) : State T I)) fun _ _ e => congrArg Prod.fst e
  view := Equiv.refl _
  perm := bits i
  walk := across T I
  step _ := rfl
  Q := Q
  norm := h
  small := s

/-- Decompose a walk with fixed spectators. Neither their number
nor the number of changing parities affects the spectral error. -/
def split {S Y : Type} [Fintype S] [Fintype Y] [Nonempty Y]
    (n : Fintype.card T.Group ≤ Fintype.card Y)
    (p : State T I ≃ S × Y) (v : (D → Bool) → P.Letter i → Y → Y)
    (a : ∀ t u x, p (across T I t u x) = ((p x).1,v t u (p x).2))
    (h : ∀ t, Contracts (v t) Q) (s : 1 ≤ r^16 * Q) :
    Components T I i r where
  U := (D → Bool) × S
  X := Y
  finU := inferInstance
  finX := inferInstance
  nz := inferInstance
  enough := n
  view := ((Equiv.refl _).prodCongr p).trans (Equiv.prodAssoc _ _ _).symm
  perm := (bits i).prodCongr (Equiv.refl _)
  walk u := v u.1
  step z := by
    have b := a z.1 (z.2.2 i) (key I z).2
    have r₁ := congrArg Prod.fst b
    have r₂ := congrArg Prod.snd b
    exact Prod.ext (Prod.ext rfl r₁) r₂
  Q := Q
  norm u := h u.1
  small := s

def frozen (same : ∀ {j}, j ∈ I → ∀ (a : P.Letter i) (b : P.Letter j), T.tile.move a b = b)
    (h : ∀ t, Contracts (T.tile.step (i:=i) t) Q) (s : 1 ≤ r^16 * Q) :
    Components T I i r :=
  split le_rfl (Equiv.prodComm _ _) (T.tile.step (i:=i))
    (fun _ _ _ => Prod.ext (funext fun j => same j.property _ _) rfl) h s

end Components

variable {A : Type} [AddCommGroup A]

/-- Inactive letters and corner bits give a bound before choosing any
covering levels. -/
def copies (P : Letters D) [∀ i, Fintype (P.Letter i)] :=
  Fintype.card ((D → Bool) × (∀ i, P.Letter i))

def cap (P : Letters D) [∀ i, Fintype (P.Letter i)] :=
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

theorem counted (B : Blocks (Faces T) A) (x : A) :
    mass (occ B x) = (weight B x : ℚ) := by
  simp only [mass,above,Finset.empty_subset,Finset.filter_true,weight,Finset.card_filter,
    Nat.cast_sum,Fintype.sum_prod_type (α₁ := Finset D) (α₂ := Flag T),occ]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun z _ => by
    by_cases h : x ∈ B.off (addr J z) <;> simp [h]

theorem weight_add (B : Blocks (Faces T) A) (x y : A) :
    weight B (x+y) ≤ weight B x + weight B y := by
  unfold weight
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro p hp
  simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and] at *
  by_contra! h
  exact hp ((B.off _).add_mem h.1 h.2)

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

omit [Fintype T.Group] in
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


omit [Fintype D] [Fintype (Faces T)] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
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
omit [Fintype D] [Fintype (Faces T)] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem terms (B : Blocks (Faces T) A) (x : A) (I J : Finset D) (i : D) (z : Flag T) :
    0 ≤ bill (occ B x) I J i z := by
  unfold bill
  split
  · refine add_nonneg (occ_nonneg _ _ _ _) ?_
    split
    · exact occ_nonneg _ _ _ _
    · exact le_rfl
  · exact le_rfl

omit [Fintype (Faces T)] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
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

omit [Fintype (Faces T)] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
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
structure Row (T : Family P) (A : Type) [AddCommGroup A] where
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
    [Fintype (Faces T)] in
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

def scale (P : Letters D) [∀ i, Fintype (P.Letter i)] (k : ℕ) :=
  twice D k * copies P

def bound (P : Letters D) [∀ i, Fintype (P.Letter i)] (k : ℕ) :=
  (cap P + 1) * copies P + cap P * scale P k

def promised (P : Letters D) [∀ i, Fintype (P.Letter i)] (k : ℕ) :=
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
    [Fintype (Faces T)] [DecidableEq D] in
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


end FTQC.Recovery

namespace FTQC.Recovery

open Chambers Matrix
open scoped BigOperators
variable {D K : Type} [Field K]

namespace Cube
open scoped Classical
variable [DecidableEq D] {P : Letters D} {T : Family P}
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


/-- Select a corner by the active bits and extend its letters arbitrarily. -/
def corner (y : Faces T) (t : D → Bool) : Flag T :=
  let p := Point.setBits (fun i : ↥(y.1) => t i.val) y.2.val
  (p.bit,p.level,fun i => if h : i ∈ y.1 then p.letter ⟨i,h⟩ else P.seed i)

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

theorem Under.eq_of_size (h : Under f y) (a : y.1.card ≤ f.1.card) : f = y := by
  obtain ⟨u,z,a',b⟩ := h
  exact a'.symm.trans ((congrArg (fun J => addr J z) (Finset.eq_of_subset_of_card_le u a)).trans b)

theorem sub_frozen (y : Faces T) (h : J ⊆ y.1) {t u : D → Bool}
    (a : ∀ i ∈ y.1, i ∉ J → t i = u i) : sub y J t = sub y J u :=
  sub_addr h (corner_addr y _) (fun _ hi n => (a _ hi n).trans (corner_bit y _ hi).symm)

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


abbrev Cochain (T : Family P) (K : Type) := Faces T → K

def term (i : D) : Cochain T K →ₗ[K] Cochain T K where
  toFun x f := if i ∈ f.1 then x (side f i false) + x (side f i true) else 0
  map_add' x y := by
    funext f
    by_cases h : i ∈ f.1 <;> simp [h,add_add_add_comm]
  map_smul' c x := by
    funext f
    by_cases h : i ∈ f.1 <;> simp [h,mul_add]

theorem term_apply (i : D) (x : Cochain T K) (f : Faces T) :
    term i x f = if i ∈ f.1 then x (side f i false) + x (side f i true) else 0 := rfl

@[simp] theorem side_type (f : Faces T) (i : D) (b : Bool) :
    (side f i b).1 = f.1.erase i := rfl

theorem repeat_term (i : D) (x : Cochain T K) : term i (term i x) = 0 := by
  funext f
  simp [term_apply]

theorem commute (i j : D) (x : Cochain T K) : term i (term j x) = term j (term i x) := by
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

def δ : Cochain T K →ₗ[K] Cochain T K := ∑ i : D, term i

theorem delta_at (x : Cochain T K) (f : Faces T) : δ x f =
    ∑ i ∈ f.1, (x (side f i false) + x (side f i true)) := by
  simp only [δ,LinearMap.sum_apply,Finset.sum_apply,term_apply,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem delta_delta [CharP K 2] (x : Cochain T K) : δ (δ x) = 0 := by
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
def step (y : Faces T) (i : D) : Cochain T K →ₗ[K] Cochain T K where
  toFun x f := if i ∈ f.1 then 0 else
    if bits f i then x (sub y (insert i f.1) (bits f)) else 0
  map_add' u v := by funext f; split <;> simp [*,Pi.add_apply]; split <;> simp
  map_smul' c u := by funext f; split <;> simp [*]

def push (y : Faces T) (i : D) : Cochain T K →ₗ[K] Cochain T K where
  toFun x f := if i ∈ f.1 then 0 else x (sub y f.1 (Function.update (bits f) i false))
  map_add' u v := by funext f; by_cases a : i ∈ f.1 <;> simp [a]
  map_smul' c u := by funext f; by_cases a : i ∈ f.1 <;> simp [a]

omit [Fintype D] in
theorem step_at (hi : i ∈ y.1) (h : J ⊆ y.1) (x : Cochain T K) (t : D → Bool) :
    step y i x (sub y J t) = if i ∈ J then 0 else
      if t i then x (sub y (insert i J) t) else 0 := by
  change (if i ∈ J then (0:K) else if bits (sub y J t) i then
    x (sub y (insert i J) (bits (sub y J t))) else 0) = _
  by_cases a : i ∈ J
  · rw [ite_eq_left a,ite_eq_left a]
  have e : sub y (insert i J) (bits (sub y J t)) = sub y (insert i J) t :=
    sub_frozen _ (Finset.insert_subset hi h) (fun _ hj m =>
      bit_sub _ _ hj (fun n => m (Finset.mem_insert_of_mem n)))
  rw [ite_eq_right a,ite_eq_right a,e,bit_sub _ _ hi a]

omit [Fintype D] in
theorem push_at (h : J ⊆ y.1) (i : D) (x : Cochain T K) (t : D → Bool) :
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
theorem step_own [CharP K 2] (hi : i ∈ y.1) (h : J ⊆ y.1) (x : Cochain T K) (t : D → Bool) :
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
theorem step_other (hi : i ∈ y.1) (h : J ⊆ y.1) (e : j ≠ i) (x : Cochain T K) (t : D → Bool) :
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

theorem homotopy [CharP K 2] (hi : i ∈ y.1) (h : Under f y) (x : Cochain T K) :
    δ (step y i x) f + step y i (δ x) f = x f + push y i x f := by
  simp only [δ,LinearMap.sum_apply,map_sum,Finset.sum_apply,← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simpa only [h.sub_eq] using step_own hi h.1 x (bits f)
  intro j _ e
  have t := step_other hi h.1 e x (bits f)
  rw [h.sub_eq] at t
  rw [t,CharTwo.add_self_eq_zero]


variable {x u : Cochain T K}

def Closed (y : Faces T) (x : Cochain T K) := ∀ f, Under f y → δ x f = 0

theorem delta_congr (f : Faces T) (e : ∀ i ∈ f.1, ∀ q, x (side f i q) = u (side f i q)) :
    δ x f = δ u f := by
  rw [delta_at,delta_at]
  exact Finset.sum_congr rfl fun i hi => congrArg₂ (· + ·) (e i hi false) (e i hi true)

theorem Closed.step [CharP K 2] (h : Closed y x) (hi : i ∈ y.1) (a : Under f y) :
    δ (Cube.step y i x) f = x f + push y i x f := by
  have z : Cube.step y i (δ x) f = 0 := by
    have m := step_at hi a.1 (δ x) (bits f)
    rw [a.sub_eq,h _ (below y (Finset.insert_subset hi a.1) _)] at m
    simpa using m
  simpa only [z,add_zero] using homotopy hi a x

theorem Closed.push [CharP K 2] (h : Closed y x) (hi : i ∈ y.1) : Closed y (Cube.push y i x) := by
  intro f a
  have e (g) (b : Under g y) :
      Cube.push y i x g = (x + δ (Cube.step y i x)) g := by
    rw [Pi.add_apply,h.step hi b,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw [delta_congr (u:=x + δ (Cube.step y i x)) f
    (fun _ _ q => e _ ((side_le _ _ q).trans a)),map_add,Pi.add_apply,delta_delta,
      Pi.zero_apply,h _ a,add_zero]


def collapse (y : Faces T) : List D → Cochain T K →ₗ[K] Cochain T K
  | [] => LinearMap.id
  | i::l => (collapse y l).comp (push y i)

def contract (y : Faces T) : List D → Cochain T K →ₗ[K] Cochain T K
  | [] => 0
  | i::l => step y i + (contract y l).comp (push y i)

theorem Closed.contract [CharP K 2] (h : Closed y x) (a : Under f y)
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

theorem collapse_at (h : J ⊆ y.1) (l : List D) (x : Cochain T K) (t : D → Bool) :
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

def back (y : Faces T) := contract (K:=K) y y.1.toList

theorem identity [CharP K 2] (h : Closed y x) (a : Under f y) :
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

theorem Closed.vertices [CharP K 2] (h : Closed y x) (a : Under f y) (e : f.1 = ∅) :
    x f = x (origin y) := by
  have g := identity h a
  rw [delta_at,e,Finset.sum_empty,ite_eq_left rfl] at g
  exact add_right_cancel (g.symm.trans (CharTwo.add_self_eq_zero _).symm)

section
variable [Fintype (Faces T)]

def upper (f : Faces T) := Finset.univ.filter (Under f)
def lower (y : Faces T) := Finset.univ.filter (fun f => Under f y)
def near (f : Faces T) := (upper f).biUnion lower

omit [Fintype D] in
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

def fan (P : Letters D) [∀ i, Fintype (P.Letter i)] :=
  cap P * Fintype.card (Finset D × (D → Bool))

theorem near_bound (f : Faces T) : (near f).card ≤ fan P := by
  apply Finset.card_biUnion_le.trans
  apply le_trans (Finset.sum_le_sum fun y _ => lower_bound y)
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (upper_bound f)
end

/-! ## Field coordinates for the two differentials

The matrix is the actual field coboundary on all degrees, with a
face assigned to each coordinate. Adjacent matrices will be extracted by
restriction to one degree and its successor. -/
open Geometry.Transfer

structure System (T : Family P) (A K : Type) [Field K] [Fintype A] where
  face : A → Faces T
  M : Matrix A A K
  square : M * M = 0
  entry : ∀ i j, M i j ≠ 0 → ∃ d ∈ (face i).1, ∃ q, face j = side (face i) d q

namespace System
variable {A : Type} [Fintype A] (C : System T A K)
abbrev Vec (A K : Type) := A → K
abbrev Lists (T : Family P) (A K : Type) := Faces T → Vec A K

def shape (i : A) := (C.face i).1.card

def faceBlocks : Blocks (Faces T) (Vec A K) where
  off f := {
    carrier := {x | ∀ i, C.face i = f → x i = 0}
    add_mem' h g i e := by rw [Pi.add_apply,h i e,g i e,add_zero]
    zero_mem' _ _ := rfl
    neg_mem' h i e := by rw [Pi.neg_apply,h i e,neg_zero] }
  detects x h := funext fun i => h _ i rfl

def listBlocks (T : Family P) (A : Type) : Blocks (Faces T) (Lists T A K) where
  off f := ((LinearMap.proj f : Lists T A K →ₗ[K] Vec A K).toAddMonoidHom).ker
  detects _ h := funext h

def grade (t : ℕ) : AddSubgroup (Vec A K) where
  carrier := {x | ∀ i, C.shape i ≠ t → x i = 0}
  add_mem' h g i e := by rw [Pi.add_apply,h i e,g i e,add_zero]
  zero_mem' _ _ := rfl
  neg_mem' h i e := by rw [Pi.neg_apply,h i e,neg_zero]

def diff := C.M.mulVecLin
def down := C.M.transpose.mulVecLin

omit [Fintype D] in
theorem live (x : Vec A K) (f : Faces T) :
    x ∉ C.faceBlocks.off f ↔ ∃ i, C.face i = f ∧ x i ≠ 0 := by
  change (¬∀ i, C.face i = f → x i = 0) ↔ _
  simp

omit [Fintype D] in
theorem pure {x : Vec A K} {r : ℕ} (h : x ∈ C.grade r) :
    Grade C.faceBlocks r x := by
  intro f u
  obtain ⟨i,rfl,k⟩ := (C.live x f).mp u
  by_contra e
  exact k (h i e)

omit [Fintype D] in
theorem rise {i j : A} (a : C.M i j ≠ 0) : C.shape i = C.shape j + 1 := by
  obtain ⟨d,hd,q,e⟩ := C.entry _ _ a
  rw [shape,shape,e,side_type,Finset.card_erase_of_mem hd]
  have := Finset.card_pos.mpr (show (C.face i).1.Nonempty from ⟨d,hd⟩)
  omega

omit [Fintype D] in
theorem incidence {i j : A} (a : C.M i j ≠ 0) : Under (C.face j) (C.face i) := by
  obtain ⟨d,_,q,e⟩ := C.entry _ _ a
  rw [e]; exact side_le _ _ _

omit [Fintype D] in
theorem diff_at (x : Vec A K) (i : A) : C.diff x i = ∑ j, C.M i j * x j := rfl

omit [Fintype D] in
theorem down_at (x : Vec A K) (i : A) : C.down x i = ∑ j, C.M j i * x j := rfl

omit [Fintype D] in
theorem dd (x : Vec A K) : C.diff (C.diff x) = 0 := by
  change C.M *ᵥ (C.M *ᵥ x) = _
  rw [Matrix.mulVec_mulVec,C.square,Matrix.zero_mulVec]

omit [Fintype D] in
theorem bb (x : Vec A K) : C.down (C.down x) = 0 := by
  change C.M.transpose *ᵥ (C.M.transpose *ᵥ x) = _
  rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,C.square,Matrix.transpose_zero,
    Matrix.zero_mulVec]

omit [Fintype D] in
theorem moves {r : ℕ} {x : Vec A K} (h : x ∈ C.grade r) : C.diff x ∈ C.grade (r+1) := by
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

def cut (p : A → Prop) : Vec A K →ₗ[K] Vec A K where
  toFun x i := if p i then x i else 0
  map_add' x y := by funext i; by_cases a : p i <;> simp [a]
  map_smul' c x := by funext i; by_cases a : p i <;> simp [a]

def above (f : Faces T) := cut (K:=K) (fun i => Under f (C.face i))
def part (r : ℕ) := cut (K:=K) (fun i => C.shape i = r)

omit [Fintype D] in
theorem over_iff {x : Vec A K} {I : Finset D} {z : Flag T} :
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

def row : Row T (Vec A K) where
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


omit [Fintype D] in
theorem above_at (f : Faces T) (x : Vec A K) (i : A) :
    C.above f x i = if Under f (C.face i) then x i else 0 := rfl

omit [Fintype D] in
theorem part_at (r : ℕ) (x : Vec A K) (i : A) :
    C.part r x i = if C.shape i = r then x i else 0 := by
  by_cases h : C.shape i = r <;> simp [part,cut,h]

omit [Fintype D] in
theorem part_grade (r : ℕ) (x : Vec A K) : C.part r x ∈ C.grade r :=
  fun _ a => ite_eq_right a

omit [Fintype D] in
theorem part_move (r : ℕ) (x : Vec A K) :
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

omit [Fintype D] in
theorem pair (x z : Vec A K) : C.diff x ⬝ᵥ z = x ⬝ᵥ C.down z := by
  change (C.M *ᵥ x) ⬝ᵥ z = x ⬝ᵥ C.M.transpose *ᵥ z
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,dotProduct_comm]

omit [Fintype D] in
theorem adjoint (p : A → Prop) (x z : Vec A K) :
    cut p x ⬝ᵥ z = x ⬝ᵥ cut p z := by
  exact Finset.sum_congr rfl fun i _ => by by_cases e : p i <;> simp [cut,e]

def vertical (f : Faces T) := (C.above f).comp C.down

omit [Fintype D] in
theorem v_local (f : Faces T) (x : Vec A K) :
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
theorem vv (f : Faces T) (x : Vec A K) : C.vertical f (C.vertical f x) = 0 := by
  change C.vertical f (C.above f (C.down x)) = 0
  rw [C.v_local,vertical,LinearMap.comp_apply,C.bb,map_zero]

omit [Fintype D] in
theorem dot_zero {x : Vec A K} (h : ∀ y, x ⬝ᵥ y = 0) : x = 0 := by
  funext i
  simpa using h (Pi.single i 1)

variable [Fintype T.Group] [∀ i, Fintype (P.Letter i)]

/-- Derive the localized vertical lift by separating from the image
and applying primal exactness to the separating functional. -/
theorem vertical_exact {k : ℚ} (h : C.row.Local k)
    (f : Faces T) {t : ℕ} (ht : t < Fintype.card D) {x : Vec A K}
    (grade : x ∈ C.grade t) (supp : C.above f x = x)
    (cycle : C.vertical f x = 0) : x ∈ LinearMap.range (C.vertical f) := by
  by_contra n
  obtain ⟨φ,e,le⟩ := Submodule.exists_le_ker_of_notMem n
  let z : Vec A K := fun i => φ (Pi.single i 1)
  have a (y : Vec A K) : z ⬝ᵥ y = φ y := Geometry.Grid.duality φ y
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


omit [Fintype A] [Fintype D] [Fintype T.Group] [∀ i, Fintype (P.Letter i)] in
theorem split_map (d : Vec A K →ₗ[K] Vec A K) :
    ∃ g : Vec A K →ₗ[K] Vec A K, ∀ x ∈ LinearMap.range d, d (g x) = x := by
  obtain ⟨P,hP⟩ := (LinearMap.range d).exists_isCompl
  obtain ⟨g,hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  refine ⟨g.comp ((LinearMap.range d).projectionOnto P hP),fun x hx => ?_⟩
  rw [LinearMap.comp_apply,Submodule.projectionOnto_apply_of_mem_left _ hx]
  exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨x,hx⟩)

def lift (f : Faces T) : Vec A K →ₗ[K] Vec A K :=
  let g := (split_map (C.vertical f)).choose
  (C.above f).comp
    ({
      toFun := fun x i => if C.shape i = 0 then 0 else g (C.part (C.shape i-1) x) i
      map_add' := by
        intro x y; funext i
        by_cases h : C.shape i = 0 <;> simp [h]
      map_smul' := by
        intro c x; funext i
        by_cases h : C.shape i = 0 <;> simp [h] } : Vec A K →ₗ[K] Vec A K)

theorem lifted {k : ℚ} (h : C.row.Local k)
    (f : Faces T) {t : ℕ} (ht : t < Fintype.card D) {x : Vec A K}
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
end Cube
namespace Cube.System
open Geometry.Transfer
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    {A : Type} [Fintype A] (C : System T A K)

def cell (r t : ℕ) : AddSubgroup (Lists T A K) where
  carrier := {x | ∀ f, (f.1.card ≠ r → x f = 0) ∧ x f ∈ C.grade t ∧ C.above f (x f) = x f}
  zero_mem' := fun _ => ⟨fun _ => rfl,(C.grade t).zero_mem,map_zero _⟩
  add_mem' := fun h g f => ⟨fun n => by rw [Pi.add_apply,(h f).1 n,(g f).1 n,add_zero],
    (C.grade t).add_mem (h f).2.1 (g f).2.1,
    by rw [Pi.add_apply,map_add,(h f).2.2,(g f).2.2]⟩
  neg_mem' := fun h f => ⟨fun n => by rw [Pi.neg_apply,(h f).1 n,neg_zero],
    (C.grade t).neg_mem (h f).2.1,by rw [Pi.neg_apply,map_neg,(h f).2.2]⟩

def V : Lists T A K →ₗ[K] Lists T A K where
  toFun x f := C.vertical f (x f)
  map_add' x y := by funext; simp
  map_smul' a x := by funext; simp

def up : Lists T A K →ₗ[K] Lists T A K where
  toFun x f := C.lift f (x f)
  map_add' x y := by funext; simp
  map_smul' a x := by funext; simp

def column (x : Lists T A K) (i : A) : Cochain T K := fun f => x f i

def horiz (L : A → Cochain T K →ₗ[K] Cochain T K) : Lists T A K →ₗ[K] Lists T A K where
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

def copy : Vec A K →ₗ[K] Lists T A K where
  toFun x f := if f.1 = ∅ then C.above f x else 0
  map_add' x y := by funext f; by_cases a : f.1 = ∅ <;> simp [a]
  map_smul' c x := by funext f; by_cases a : f.1 = ∅ <;> simp [a]

def read : Lists T A K →ₗ[K] Vec A K where
  toFun x i := x (origin (C.face i)) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {x : Lists T A K} {r t : ℕ} {f : Faces T} {i : A}

omit [Fintype D] in
theorem V_at (x : Lists T A K) (f : Faces T) (i : A) :
    C.V x f i = if Under f (C.face i) then ∑ j, C.M j i * x f j else 0 :=
  C.above_at f (C.down (x f)) i

theorem H_at (x : Lists T A K) (f : Faces T) (i : A) :
    C.H x f i = if Under f (C.face i) then δ (column x i) f else 0 :=
  rfl

omit [Fintype D] in
theorem B_at (x : Lists T A K) (f : Faces T) (i : A) :
    C.back x f i = if Under f (C.face i) then Cube.back (C.face i) (column x i) f else 0 :=
  rfl

omit [Fintype D] in
theorem copy_at (x : Vec A K) (f : Faces T) (i : A) :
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


theorem hh [CharP K 2] (x : Lists T A K) : C.H (C.H x) = 0 := by
  funext f i
  rw [H_at]
  split
  · rename_i a
    refine (delta_congr (u:=δ (column x i)) f ?_).trans (congrFun (delta_delta _) f)
    intro j _ q
    rw [column,H_at,ite_eq_left ((side_le _ _ _).trans a)]
  exact rfl

theorem vh (x : Lists T A K) : C.V (C.H x) = C.H (C.V x) := by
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


omit [Fintype D] in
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

omit [Fintype D] in
theorem include_chain {x : Vec A K} (h : x ∈ C.grade t) : C.copy x ∈ C.cell 0 t := by
  apply C.cell_of
  intro f i a
  rw [copy_at] at a
  split at a
  · rename_i e
    exact ⟨by rw [e.1]; rfl,by by_contra n; exact a (h i n),e.2⟩
  contradiction

omit [Fintype D] in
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

theorem closed (e : C.H x = 0) (i : A) : Closed (C.face i) (column x i) := by
  intro f a
  exact (ite_eq_left a).symm.trans (show C.H x f i = 0 from congrFun (congrFun e f) i)

theorem local_H [CharP K 2] (h : x ∈ C.cell (r+1) t) (e : C.H x = 0) :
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
theorem retract (x : Vec A K) : C.read (C.copy x) = x := by
  funext i
  exact (C.copy_at x (origin (C.face i)) i).trans (ite_eq_left ⟨rfl,origin_le _⟩)

theorem vertices [CharP K 2] (h : x ∈ C.cell 0 t) (e : C.H x = 0) :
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
theorem vc (x : Vec A K) : C.V (C.copy x) = C.copy (C.down x) := by
  funext f
  change C.vertical f (C.copy x f) = _
  by_cases e : f.1 = ∅
  · rw [show C.copy x f = C.above f x from ite_eq_left e,C.v_local]
    exact (show C.copy (C.down x) f = C.above f (C.down x) from ite_eq_left e).symm
  rw [show C.copy x f = 0 from ite_eq_right e,map_zero]
  exact (show C.copy (C.down x) f = 0 from ite_eq_right e).symm

theorem hc [CharP K 2] (x : Vec A K) : C.H (C.copy x) = 0 := by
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
def stair [CharP K 2] (s : C.row.Local k) : Stair (Faces T) (Vec A K) (Lists T A K) where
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


theorem charts [CharP K 2] (s : C.row.Local k) : Kernel.Charts (C.stair s) where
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


end Cube.System
namespace Cube.System
open Geometry.Transfer
open scoped Classical
variable [DecidableEq D] {P : Letters D} {T : Family P}
    {A : Type} [Fintype A] (C : System T A K) [Fintype D]
    [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [Fintype (Faces T)]

/-- The second differential operates on the top entries of the same
coefficient matrix, retaining only the containing faces. -/
theorem top_iff [CharP K 2] {k : ℚ} (s : C.row.Local k) (j : ℕ) (x : Lists T A K) :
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

end Cube.System

/-! ## A commuting left axis

The frozen letters are split off explicitly. This is why the
spectral hypothesis here need only be imposed on the right walk
on its own active directions and the left walk on the group.
-/

open Geometry.Walk.Counting

namespace Extra
open Chambers.Point
variable [DecidableEq D] {P : Letters D} {T : Family P} {U : Type}

structure Left (T : Family P) (U : Type) where
  seed : U
  walk : Bool → U → T.Group → T.Group
  undo : ∀ b a g, walk (!b) a (walk b a g) = g
  comm : ∀ {i} t (a : P.Letter i) b u g,
    T.tile.step t a (walk b u g) = walk b u (T.tile.step t a g)

def Alphabet (P : Letters D) (U : Type) : Option D → Type
  | none => U
  | some i => P.Letter i

variable (l : Left T U)

def letters : Letters (Option D) where
  Letter := Alphabet P U
  seed
    | none => l.seed
    | some i => P.seed i

def back (T : Family P) : ∀ {i : Option D}, Alphabet P U i → Alphabet P U i
  | none, a => a
  | some _, a => T.tile.back a

def move (T : Family P) : ∀ {i j : Option D},
    Alphabet P U i → Alphabet P U j → Alphabet P U j
  | none, _, _, b => b
  | some _, none, _, b => b
  | some _, some _, a, b => T.tile.move a b

def restrict (t : Option D → Bool) (i : D) := t (some i)

def step : ∀ {i : Option D}, (Option D → Bool) → Alphabet P U i → T.Group → T.Group
  | none, t, a => l.walk (t none) a
  | some _, t, a => T.tile.step (restrict t) a

theorem toggle_right (i : D) (t : Option D → Bool) :
    restrict (toggle (some i) t) = toggle i (restrict t) := by
  funext j
  simp [toggle,restrict]

theorem toggle_left (t : Option D → Bool) : restrict (toggle none t) = restrict t := by
  funext i
  simp [toggle,restrict]

def tile : Tile T.Group (letters l).Letter where
  back := back T
  move := move T
  step := step l
  own := by
    intro i a
    cases i
    · rfl
    exact T.tile.own a
  reverse := by
    intro i j a b
    cases i
    · rfl
    cases j
    · rfl
    exact T.tile.reverse a b
  undo := by
    intro i t a x
    cases i with
    | none =>
      change l.walk (toggle none t none) a (l.walk (t none) a x) = x
      rw [show toggle none t none = !t none by simp [toggle]]
      exact l.undo _ _ _
    | some i =>
      change T.tile.step (restrict (toggle (some i) t)) (T.tile.back (i:=i) a)
        (T.tile.step (restrict t) a x) = x
      rw [toggle_right]
      exact T.tile.undo (restrict t) (i:=i) a x
  back_corner := by
    intro i j n a b
    cases i
    · cases j <;> rfl
    cases j
    · rfl
    exact T.tile.back_corner (fun e => n (congrArg some e)) a b
  transverse := by
    intro i j k n v w a b c
    cases i <;> cases j <;> cases k <;> try rfl
    exact T.tile.transverse (fun e => n (congrArg some e)) (fun e => v (congrArg some e))
      (fun e => w (congrArg some e)) a b c
  square := by
    intro i j n t a b x
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (n rfl)
      | some j =>
        change T.tile.step (i:=j) (restrict (toggle none t)) b (l.walk (t none) a x) =
          l.walk (toggle (some j) t none) a (T.tile.step (i:=j) (restrict t) b x)
        rw [toggle_left,show toggle (some j) t none = t none by simp [toggle]]
        exact l.comm _ _ _ _ _
    | some i =>
      cases j with
      | none =>
        change l.walk (toggle (some i) t none) b (T.tile.step (i:=i) (restrict t) a x) =
          T.tile.step (i:=i) (restrict (toggle none t)) a (l.walk (t none) b x)
        rw [toggle_left,show toggle (some i) t none = t none by simp [toggle]]
        exact (l.comm _ _ _ _ _).symm
      | some j =>
        change T.tile.step (restrict (toggle (some i) t)) (T.tile.move (i:=i) (j:=j) a b)
            (T.tile.step (i:=i) (restrict t) a x) =
          T.tile.step (restrict (toggle (some j) t)) (T.tile.move (i:=j) (j:=i) b a)
            (T.tile.step (i:=j) (restrict t) b x)
        rw [toggle_right,toggle_right]
        exact T.tile.square (fun e => n (congrArg some e)) _ _ _ _

def family : Family (letters l) := ⟨T.Group,T.init,tile l⟩

variable [Fintype D]

def keep (I : Finset (Option D)) := Finset.univ.filter fun i => some i ∈ I

@[simp] theorem mem (I : Finset (Option D)) (i : D) : i ∈ keep I ↔ some i ∈ I := by
  simp [keep]

def extend (I : Finset (Option D)) (u : (none ∈ I) → U)
    (v : ∀ i : ↥(keep I), P.Letter i.val) : ∀ i : ↥I, (letters l).Letter i.val
  | ⟨none,h⟩ => u h
  | ⟨some i,h⟩ => v ⟨i,(mem I i).mpr h⟩

def identify (I : Finset (Option D)) :
    State (family l) I ≃ ((none ∈ I) → U) × State T (keep I) where
  toFun x := (fun h => x.2 ⟨none,h⟩,x.1,fun i => x.2 ⟨some i.val,(mem I i.val).mp i.property⟩)
  invFun x := (x.2.1,extend l I x.1 x.2.2)
  left_inv x := by
    refine Prod.ext rfl ?_
    funext i
    rcases i with ⟨i,h⟩
    cases i <;> rfl
  right_inv _ := rfl

variable [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [Fintype U]

instance alphabetFinite : ∀ i, Fintype ((letters l).Letter i)
  | none => inferInstanceAs (Fintype U)
  | some i => inferInstanceAs (Fintype (P.Letter i))

instance groupFinite : Fintype (family l).Group := inferInstanceAs (Fintype T.Group)

theorem mixing {r : ℚ} (hr : 0 < r) {q : ℕ} (small : 1 ≤ r^16 * q)
    (left : ∀ b, Contracts (l.walk b) q)
    (right : ∀ I : Finset D, ∀ i, i ∉ I → ∃ Q : ℕ, 1 ≤ r^16 * Q ∧
      ∀ t, Contracts (Components.across T I (i:=i) t) Q) :
    Mixing (family l) r := by
  apply Recovery.mixing hr
  intro I i hi
  cases i with
  | none =>
    refine ⟨Components.frozen ?_ (fun t => left (t none)) small⟩
    intro j _ a b
    rfl
  | some i =>
    have h : i ∉ keep I := fun a => hi ((mem I i).mp a)
    obtain ⟨Q,s,u⟩ := right (keep I) i h
    let : ∀ i, Nonempty (P.Letter i) := fun i => ⟨P.seed i⟩
    have n : Fintype.card (family l).Group ≤ Fintype.card (State T (keep I)) :=
      Fintype.card_le_of_injective (fun x : T.Group =>
        ((x,fun j => P.seed j.val) : State T (keep I))) fun _ _ e => congrArg Prod.fst e
    refine ⟨Components.split n (identify l I)
      (fun t => Components.across T (keep I) (i:=i) (restrict t)) ?_ (fun t => u (restrict t)) s⟩
    intro t a x
    rfl

end Extra


namespace Components
variable {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y] {Q : ℕ}

theorem reindex (p : A ≃ B) (q : X ≃ Y) {a : A → X → X} {b : B → Y → Y}
    (e : ∀ i x, q (a i x) = b (p i) (q x)) (h : Contracts a Q) : Contracts b Q := by
  intro f hf
  have m := h (fun x => f (q x)) ((Equiv.sum_comp q f).trans hf)
  have z (g : Y → ℚ) : energy (fun x => g (q x)) = energy g :=
    Equiv.sum_comp q (fun y => g y * g y)
  have s (x : X) : (∑ i, f (q (a i x))) = ∑ j, f (b j (q x)) := by
    simp only [e]
    exact Equiv.sum_comp p (fun j => f (b j (q x)))
  simp only [s,z f,Fintype.card_congr p] at m
  rwa [← z (fun y => ∑ j, f (b j y))]

def labelView {C : Type} (ρ : C ↪ D) (I : Finset C) (L : D → Type) (G : Type) :
    (G × (∀ j : ↥(I.map ρ), L j.val)) ≃ G × (∀ i : ↥I, L (ρ i.val)) :=
  (Equiv.refl _).prodCongr
    (Equiv.piCongrLeft (fun j : ↥(I.map ρ) => L j.val) (Finset.equivMap ρ I)).symm

theorem select {C G : Type} [DecidableEq C] [DecidableEq D] (ρ : C ↪ D) (I : Finset C) {L : D → Type}
    [Fintype G] [∀ j, Fintype (L j)]
    (s : A → G → G) (m : ∀ j, A → L j → L j)
    (h : Contracts (fun a (w : G × (∀ j : ↥(I.map ρ), L j.val)) =>
      (s a w.1,fun j => m j.val a (w.2 j))) Q) :
    Contracts (fun a (w : G × (∀ i : ↥I, L (ρ i.val))) =>
      (s a w.1,fun i => m (ρ i.val) a (w.2 i))) Q :=
  reindex (Equiv.refl _) (labelView ρ I L G) (fun _ _ => rfl) h

end Components


namespace Cube
open Geometry.Transfer
open Geometry.Shadow.Cube (cost_up cost_decode upPrice price)
open scoped Classical
variable [DecidableEq D] [Fintype D] {P : Letters D} [∀ i, Fintype (P.Letter i)]
  {T : Family P} [Fintype T.Group] [Fintype (Faces T)] {A : Type} [Fintype A]
  [CharP K 2]

/-- The hidden representative is used in the existence proof for the last arrow only. -/
def hidden (m : ℕ) : ℕ → ℕ
  | 0 => upPrice m 0 * m + m
  | d+1 => upPrice m (d+1) * m + m * (m * hidden m d)

theorem cost_hidden {F X Y : Type} [Fintype F] [AddCommGroup X] [AddCommGroup Y]
    (s : Stair F X Y) (d : ℕ) : s.hiddenCost d = hidden s.fan d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Stair.hiddenCost,hidden,ih,cost_up]

namespace System
variable (C : System T A K)

/-- A single matrix, two sets of local estimates. The transpose uses
the top kernel of this matrix on exactly the same upper intervals. -/
structure Solved (k : ℕ) : Prop where
  forward : C.row.Valid k
  reverse : (Kernel.row (C.stair forward.localData) (C.charts forward.localData)).Valid k

variable {C} {k p d : ℕ}

theorem Solved.backward (a : C.Solved k) (hd : p+d+1 = Fintype.card D)
    (mid : 0 < p) :
    (∀ x ∈ C.grade (p+1), ∃ u ∈ C.grade (p+1), C.down u = C.down x ∧
      C.faceBlocks.count u ≤ price (fan P) d (Row.bound P k) * C.faceBlocks.count (C.down x)) ∧
    (∀ x ∈ C.grade p, C.down x = 0 →
      Row.scale P k * (fan P * upPrice (fan P) d * C.faceBlocks.count x) ≤ Fintype.card T.Group →
      ∃ u ∈ C.grade (p+1), C.down u = x) := by
  let L := C.stair a.forward.localData
  have e : p+d+1 = L.dim := hd
  have m : d+1 < Fintype.card D := by omega
  constructor
  · intro x hx
    have u := L.unrestricted (C:=Row.bound P k) e (fun _ b => a.reverse.fills m b) (x:=x) hx
    rw [cost_decode] at u
    exact u
  intro x hx hz hw
  apply L.distance (s:=x) (radius:=L.fan * L.climbCost d * L.faces.count x) e _ hx hz le_rfl
  intro z ht hc h
  rw [cost_up] at h
  obtain ⟨y,hy,he,_⟩ := a.reverse.cycles m ht hc ((Nat.mul_le_mul_left _ h).trans hw)
  rw [Row.Before,ite_eq_right (by omega),Nat.add_sub_cancel] at hy
  exact ⟨y,hy,he⟩

/-- Even when p = 0 there is one selector for all inputs with small
preimage. This is the adjacent check on the corrupted report. -/
theorem Solved.promised (a : C.Solved k) (hd : p+d+1 = Fintype.card D) :
    ∃ select : Vec A K → Vec A K, ∀ x ∈ C.grade (p+1),
      Row.scale P k * (hidden (fan P) d * C.faceBlocks.count x) ≤ Fintype.card T.Group →
      select (C.down x) ∈ C.grade (p+1) ∧ C.down (select (C.down x)) = C.down x ∧
      C.faceBlocks.count (select (C.down x)) ≤
        price (fan P) d (Row.promised P k) * C.faceBlocks.count (C.down x) := by
  let L := C.stair a.forward.localData
  have e : p+d+1 = L.dim := hd
  obtain ⟨g,hg⟩ := a.reverse.trial (j:=d) (by omega)
  refine ⟨L.solve d g,?_⟩
  intro x hx hw
  have b : L.Small d (L.hiddenCost d * L.faces.count x) (Row.promised P k) g := by
    rw [cost_hidden]
    exact fun z hz hs => hg z hz ((Nat.mul_le_mul_left _ hs).trans hw)
  have hs := L.small (x:=x) e b hx le_rfl
  rw [cost_decode] at hs
  exact hs

end System
end Cube
end FTQC.Recovery
end
end
