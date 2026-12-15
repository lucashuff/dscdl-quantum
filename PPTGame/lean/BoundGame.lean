import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Bound entanglement and a two-player perfect game

Finite rational arrays suffice. A measurement is a finite positive weighted
resolution by rank-one effects. The state is specified by an ensemble of
bipartite amplitude arrays, up to a common normalizing factor.
-/

namespace BoundGame

open Finset
noncomputable section
set_option maxHeartbeats 2000000

abbrev V (I : Type) := I → ℚ
abbrev M (I : Type) := I → I → ℚ
def ket {I : Type} (x : V I) : M I := fun i j => x i * x j
def diag {I : Type} [DecidableEq I] : M I := fun i j => if i = j then 1 else 0
def basis {I : Type} [DecidableEq I] (i : I) : V I := fun j => if j = i then 1 else 0

section Cones
variable {I : Type} {P R : V I → Prop} {A B : M I}

/-- This inductive definition deliberately uses finite sums only. -/
inductive Cone (P : V I → Prop) : M I → Prop
  | zero : Cone P 0
  | gen (v : V I) (h : P v) : Cone P (ket v)
  | add {X Y : M I} (hx : Cone P X) (hy : Cone P Y) : Cone P (X + Y)
  | scale (c : ℚ) (hc : 0 ≤ c) {X : M I} (hx : Cone P X) : Cone P (c • X)

theorem Cone.mono (h : Cone P A) (f : ∀ v, P v → R v) : Cone R A := by
  induction h with
  | zero => exact .zero
  | gen v h => exact .gen v (f v h)
  | add _ _ x y => exact .add x y
  | scale c hc _ x => exact .scale c hc x

theorem Cone.sum {K : Type} (s : Finset K) (f : K → M I)
    (h : ∀ k ∈ s, Cone P (f k)) : Cone P (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (h _ (mem_insert_self ..)) (ih fun k hk => h _ (mem_insert_of_mem hk))

theorem sum_at {K : Type} (s : Finset K) (f : K → M I) (i j : I) :
    (∑ k ∈ s, f k) i j = ∑ k ∈ s, f k i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih => simp [sum_insert hk, ih]

theorem diag_sum [DecidableEq I] [Fintype I] : (diag : M I) = ∑ i : I, ket (basis i) := by
  funext i j
  rw [sum_at]
  simp [ket, basis, diag]

theorem Cone.all [DecidableEq I] [Fintype I] : Cone (fun _ : V I => True) diag := by
  rw [diag_sum]
  exact Cone.sum _ _ (fun k _ => .gen _ trivial)

def Signed (P : V I → Prop) (A : M I) : Prop :=
  ∃ X Y, Cone P X ∧ Cone P Y ∧ A = X - Y

theorem Signed.gen (v : V I) (hv : P v) : Signed P (ket v) :=
  ⟨ket v, 0, .gen v hv, .zero, (sub_zero _).symm⟩

theorem Signed.add (h : Signed P A) (g : Signed P B) : Signed P (A + B) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,d,hc,hd,rfl⟩ := g
  refine ⟨a+c,b+d,.add ha hc,.add hb hd, ?_⟩
  funext i j
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

theorem Signed.neg (h : Signed P A) : Signed P (-A) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact ⟨b,a,hb,ha,neg_sub ..⟩

theorem Signed.zero : Signed P (0 : M I) :=
  ⟨0,0,.zero,.zero,(sub_zero _).symm⟩

theorem Signed.smul (c : ℚ) (h : Signed P A) : Signed P (c • A) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  rcases le_total 0 c with hc | hc
  · refine ⟨c • a,c • b,.scale c hc ha,.scale c hc hb,?_⟩
    funext i j
    simp [mul_sub]
  · refine ⟨(-c) • b,(-c) • a,.scale _ (neg_nonneg.mpr hc) hb,.scale _ (neg_nonneg.mpr hc) ha,?_⟩
    funext i j
    simp [mul_sub]
    ring

theorem Signed.sum {K : Type} (s : Finset K) (f : K → M I)
    (h : ∀ k ∈ s, Signed P (f k)) : Signed P (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (h _ (mem_insert_self ..)) (ih fun k hk => h _ (mem_insert_of_mem hk))

end Cones

section Expansion

/-- A list of rays with nonnegative weights. We allow zero effects. -/
structure Frame (I : Type) where
  L : Type
  fin : Fintype L
  x : L → V I
  w : L → ℚ
  hw : ∀ l, 0 ≤ w l

attribute [instance] Frame.fin

variable {I K : Type} {A : M I} {P : V I → Prop}

def Frame.gives (F : Frame I) (A : M I) : Prop :=
  ∀ i j, (∑ l, F.w l * (F.x l i * F.x l j)) = A i j

theorem Cone.frame (h : Cone P A) :
    ∃ F : Frame I, F.gives A ∧ ∀ l, P (F.x l) := by
  induction h with
  | zero =>
    refine ⟨⟨Empty, inferInstance, Empty.elim, Empty.elim, fun l => l.elim⟩, ?_, fun l => l.elim⟩
    intro i j
    simp
  | gen v hv =>
    refine ⟨⟨Unit, inferInstance, fun _ => v, fun _ => 1, fun _ => zero_le_one⟩,
      ?_, fun _ => hv⟩
    intro i j
    simp [ket]
  | @add A B _ _ ha hb =>
    obtain ⟨F, hF, hP⟩ := ha
    obtain ⟨G, hG, hQ⟩ := hb
    refine ⟨⟨F.L ⊕ G.L, inferInstance, Sum.elim F.x G.x,
      Sum.elim F.w G.w, ?_⟩, ?_, ?_⟩
    · intro l
      cases l with
      | inl a => exact F.hw a
      | inr a => exact G.hw a
    · intro i j
      rw [Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) (hF i j) (hG i j)
    · intro l
      cases l with
      | inl a => exact hP a
      | inr a => exact hQ a
  | @scale c hc A _ ha =>
    obtain ⟨F,hF,hP⟩ := ha
    refine ⟨⟨F.L, F.fin, F.x, fun l => c * F.w l, fun l => mul_nonneg hc (F.hw l)⟩, ?_, hP⟩
    intro i j
    simp only [mul_assoc, ← mul_sum, hF i j, Pi.smul_apply, smul_eq_mul]

theorem Frame.cone (F : Frame I) (hF : F.gives A) (hP : ∀ l, P (F.x l)) : Cone P A := by
  have he : A = ∑ l, F.w l • ket (F.x l) := by
    funext i j
    rw [sum_at]
    exact (hF i j).symm
  rw [he]
  exact .sum _ _ fun l _ => .scale _ (F.hw l) (.gen _ (hP l))

variable [Fintype K]

def ten (x : K → V I) : V (K → I) := fun r => ∏ k, x k (r k)
def tenM (X : K → M I) : M (K → I) := fun r s => ∏ k, X k (r k) (s k)

theorem ten_basis [DecidableEq I] [DecidableEq K] (r : K → I) :
    ten (fun k => basis (r k)) = basis r := by
  funext s
  by_cases h : s = r
  · subst s
    simp [ten, basis]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    rw [basis, ite_eq_right h]
    exact prod_eq_zero (mem_univ k) (ite_eq_right hk)

theorem ten_diag [DecidableEq I] [DecidableEq K] :
    tenM (fun _ : K => (diag : M I)) = diag := by
  funext r s
  exact congrFun (ten_basis s) r

theorem Cone.tensor [DecidableEq K] {q : K → V I → Prop} {X : K → M I}
    (h : ∀ k, Cone (q k) (X k)) :
    Cone (fun z => ∃ x, z = ten x ∧ ∀ k, q k (x k)) (tenM X) := by
  choose F hF hq using fun k => (h k).frame
  let G : Frame (K → I) :=
    ⟨(k : K) → (F k).L, inferInstance, fun l => ten fun k => (F k).x (l k),
      fun l => ∏ k, (F k).w (l k), fun l => prod_nonneg fun k _ => (F k).hw (l k)⟩
  apply Frame.cone G
  · intro r s
    unfold tenM
    simp_rw [← hF _ (r _) (s _)]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro l _
    simp [G, ten, prod_mul_distrib]
  · exact fun l => ⟨_, rfl, fun k => hq k (l k)⟩

end Expansion

section Positive

variable {I : Type} [DecidableEq I] [Fintype I] {P : V I → Prop} {A : M I}

abbrev Positive (A : M I) := Cone (fun _ => True) A

theorem rank_bound (x : V I) :
    Positive ((∑ i, x i * x i) • diag - ket x) := by
  let z : I → I → V I := fun a b i => x a * basis b i - x b * basis a i
  have he : (∑ i, x i * x i) • diag - ket x =
      (1 / 2 : ℚ) • ∑ a, ∑ b, ket (z a b) := by
    funext i j
    simp [z, sum_at, ket, basis, diag, sub_mul, mul_sub, sum_sub_distrib,
      mul_ite, ite_mul]
    split <;> ring
  rw [he]
  exact .scale _ (by norm_num) (.sum _ _ fun a _ => .sum _ _ fun b _ => .gen _ trivial)

omit [DecidableEq I] [Fintype I] in
theorem zero_scale (M : M I) : (0 : ℚ) • M = 0 := by
  funext i j
  simp

theorem Cone.bound (h : Cone P A) : ∃ d : ℚ, 0 ≤ d ∧ Positive (d • diag - A) := by
  induction h with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simp only [zero_scale, sub_zero]
    exact .zero
  | gen x _ =>
    exact ⟨_, sum_nonneg (fun i _ => mul_self_nonneg (x i)), rank_bound x⟩
  | @add A B _ _ h g =>
    obtain ⟨c,hc,p⟩ := h
    obtain ⟨d,hd,q⟩ := g
    refine ⟨c+d,add_nonneg hc hd, ?_⟩
    have he : (c+d) • diag - (A+B) = (c • diag - A) + (d • diag - B) := by
      funext i j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [he]
    exact .add p q
  | @scale c hc A _ h =>
    obtain ⟨d,hd,p⟩ := h
    refine ⟨c*d, mul_nonneg hc hd, ?_⟩
    have he : (c*d) • diag - c • A = c • (d • diag - A) := by
      funext i j
      simp [mul_sub, mul_assoc]
    rw [he]
    exact .scale c hc p

/-- C and C+pD have expansions on the prescribed rays, C+D is the identity. -/
structure Split (P : V I → Prop) where
  C : M I
  D : M I
  p : ℚ
  hp : 0 ≤ p
  whole : C + D = diag
  left : Cone P C
  right : Positive D
  both : Cone P (C + p • D)

def Split.dummy (P : V I → Prop) : Split P :=
  ⟨0, diag, 0, le_rfl, zero_add _, .zero, .all,
    by simp only [zero_scale, add_zero]; exact .zero⟩

theorem Signed.split (h : Signed P diag) : ∃ s : Split P, 0 < s.p := by
  obtain ⟨X,Y,hX,hY,he⟩ := h
  obtain ⟨d,hd,hD⟩ := hY.bound
  have h₁ : 0 < d + 1 := by linarith
  have h₂ : 0 < d + 2 := by linarith
  let C := (d + 1)⁻¹ • Y
  let D := (diag : M I) - C
  refine ⟨⟨C,D,(d+2)⁻¹,(inv_pos.mpr h₂).le, ?_,
    .scale _ (inv_pos.mpr h₁).le hY, ?_, ?_⟩, inv_pos.mpr h₂⟩
  · exact add_sub_cancel _ _
  · have eq : D = (d+1)⁻¹ • ((d • diag - Y) + diag) := by
      funext i j
      simp only [C,D,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
      field_simp
      ring
    rw [eq]
    exact .scale _ (inv_pos.mpr h₁).le (.add hD .all)
  · have eq : C + (d+2)⁻¹ • D = (d+2)⁻¹ • X := by
      funext i j
      simp only [D,C,he,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
      field_simp
      ring
    rw [eq]
    exact .scale _ (inv_pos.mpr h₂).le hX

omit [Fintype I] in
theorem Split.gain (s : Split P) (t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Cone P (s.C + (t * s.p) • s.D) := by
  have he : s.C + (t * s.p) • s.D = (1-t) • s.C + t • (s.C + s.p • s.D) := by
    funext i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact .add (.scale _ (sub_nonneg.mpr ht') s.left) (.scale _ ht s.both)

end Positive

section Cover

variable {I K : Type} [Fintype K] [DecidableEq K] {q : K → V I → Prop}

/-- A product ray in which at least one block belongs to its prescribed set. -/
def hits (q : K → V I → Prop) (z : V (K → I)) : Prop :=
  ∃ x, z = ten x ∧ ∃ k, q k (x k)

theorem hitAt {X : K → M I} (i : K) (h : Cone (q i) (X i))
    (g : ∀ k, k ≠ i → Positive (X k)) : Cone (hits q) (tenM X) := by
  have h' : ∀ k, Cone (fun x => k = i → q k x) (X k) := by
    intro k
    by_cases hk : k = i
    · subst k
      exact h.mono fun _ p _ => p
    · exact (g k hk).mono fun _ _ he => (hk he).elim
  refine (Cone.tensor h').mono ?_
  rintro z ⟨x,rfl,hx⟩
  exact ⟨x,rfl,i,hx i rfl⟩

/-- Split a product into contributions indexed by subsets. -/
def term (C D : K → M I) (s : Finset K) : M (K → I) :=
  tenM (fun k => if k ∈ s then C k else D k)

theorem expand (C D : K → M I) :
    tenM (fun k => C k + D k) = ∑ s ∈ (univ : Finset K).powerset, term C D s := by
  funext i j
  rw [sum_at]
  simp only [tenM,Pi.add_apply,prod_add,term,ite_apply,prod_ite,filter_mem_eq_inter,
    filter_notMem_eq_sdiff, univ_inter]

/-- Split off the term on the indicated coordinate. -/
theorem fiber (X : K → M I) (i : K) (V : M I) (r s : K → I) :
    tenM (fun k => if k = i then V else X k) r s =
      V (r i) (s i) * ∏ k ∈ univ.erase i, X k (r k) (s k) := by
  unfold tenM
  rw [← mul_prod_erase univ _ (mem_univ i)]
  simp only [↓reduceIte]
  apply congrArg
  exact prod_congr rfl fun k hk => by rw [ite_eq_right (ne_of_mem_erase hk)]

theorem one_term (C D : K → M I) (i : K) (c : ℚ) :
    term C D {i} + c • term C D ∅ =
      tenM (fun k => if k = i then C i + c • D i else D k) := by
  have u : term C D {i} = tenM (fun k => if k = i then C i else D k) := by
    unfold term
    apply congrArg
    funext k
    simp only [mem_singleton]
    split
    · subst k; rfl
    · rfl
  have v : term C D ∅ = tenM (fun k => if k = i then D i else D k) := by
    unfold term
    apply congrArg
    funext k
    simp
    intro h
    rw [h]
  rw [u,v]
  funext r s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fiber]
  ring

/-- Allocation of the empty-set term among the singleton terms. -/
theorem allocate (F : Finset K → M I) (c : K → ℚ) (hc : ∑ i, c i = 1) :
    ∃ R : Finset (Finset K), (∀ s ∈ R, s.Nonempty) ∧
       (∑ s ∈ (univ : Finset K).powerset, F s) =
       (∑ s ∈ R, F s) + ∑ i, (F {i} + c i • F ∅) := by
  let U := (univ : Finset K).powerset
  let S := univ.image fun i : K => ({i} : Finset K)
  have h0 : ∅ ∈ U := mem_powerset.mpr (empty_subset _)
  have hs : S ⊆ U.erase ∅ := by
    intro s h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨singleton_ne_empty _, mem_powerset.mpr (subset_univ _)⟩
  refine ⟨U.erase ∅ \ S, ?_, ?_⟩
  · exact fun s h => nonempty_iff_ne_empty.mpr (ne_of_mem_erase (mem_sdiff.mp h).1)
  · have he : (∑ i, c i • F ∅) = F ∅ := by
      funext r s
      rw [sum_at]
      simp [← sum_mul, hc]
    have hi : ∑ s ∈ S, F s = ∑ i, F {i} := sum_image singleton_injective.injOn
    rw [sum_add_distrib, he, ← hi, ← add_assoc, sum_sdiff hs, sum_erase_add U F h0]

theorem cover [DecidableEq I] (a : ∀ k, Split (q k)) (h : 1 ≤ ∑ k, (a k).p) :
    Cone (hits q) diag := by
  let C := fun k => (a k).C
  let D := fun k => (a k).D
  let t := (∑ k, (a k).p)⁻¹
  have hp : 0 < ∑ k, (a k).p := lt_of_lt_of_le zero_lt_one h
  have ht : 0 ≤ t := (inv_pos.mpr hp).le
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ h
  have hc : ∑ i, t * (a i).p = 1 := by
    rw [← mul_sum]
    exact inv_mul_cancel₀ hp.ne'
  obtain ⟨R,hR,he⟩ := allocate (term C D) _ hc
  have eq : (diag : M (K → I)) = tenM (fun k => C k + D k) := by
    simp only [C,D,Split.whole,ten_diag]
  rw [eq,expand,he]
  apply Cone.add
  · refine Cone.sum _ _ ?_
    intro s hs
    obtain ⟨i,hi⟩ := hR s hs
    unfold term
    apply hitAt i
    · rw [ite_eq_left hi]
      exact (a i).left
    · intro k _
      split
      · exact (a k).left.mono (fun _ _ => trivial)
      · exact (a k).right
  · refine Cone.sum _ _ ?_
    intro i _
    rw [one_term]
    apply hitAt i
    · rw [ite_eq_left rfl]
      exact (a i).gain t ht ht'
    · intro k hk
      rw [ite_eq_right hk]
      exact (a k).right

end Cover

section States

variable {I T K : Type}

/-- The t-th unnormalized wavefunction on the two local spaces. -/
abbrev State (I T : Type) := T → M I

def Alive (S : State I T) := ∃ t i j, S t i j ≠ 0

/-- Partial-transpose invariance of the (unnormalized) Gram matrix. -/
def PT [Fintype T] (S : State I T) : Prop :=
  ∀ i j a b, (∑ t, S t i j * S t a b) = ∑ t, S t i b * S t a j

def amp [Fintype I] (S : State I T) (t : T) (x y : V I) : ℚ :=
  ∑ i, ∑ j, x i * y j * S t i j

def blocked [Fintype I] (S : State I T) (x y : V I) := ∀ t, amp S t x y = 0

theorem blocked.linear [Fintype I] {S : State I T} {x y r s : V I}
    (xr : blocked S x r) (xs : blocked S x s) (yr : blocked S y r) (ys : blocked S y s)
    (a b c d : ℚ) : blocked S (a • x + b • y) (c • r + d • s) := by
  intro t
  have he : amp S t (a • x + b • y) (c • r + d • s) =
      a*c*amp S t x r + a*d*amp S t x s + b*c*amp S t y r + b*d*amp S t y s := by
    simp only [amp, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp [he, xr t, xs t, yr t, ys t]

variable (K) [Fintype K]
def blocks (S : State I T) : State (K → I) (K → T) := fun t => tenM (fun k => S (t k))

theorem Alive.blocks {S : State I T} (h : Alive S) : Alive (BoundGame.blocks K S) := by
  obtain ⟨t,i,j,hij⟩ := h
  exact ⟨fun _ => t, fun _ => i, fun _ => j, prod_ne_zero_iff.mpr fun _ _ => hij⟩

variable [DecidableEq K]

theorem PT.blocks [Fintype T] {S : State I T} (h : PT S) : PT (BoundGame.blocks K S) := by
  intro i j a b
  simp only [BoundGame.blocks, tenM, ← prod_mul_distrib]
  have e : ∀ i j a b : K → I,
      (∑ t : K → T, ∏ k, S (t k) (i k) (j k) * S (t k) (a k) (b k)) =
        ∏ k, ∑ u, S u (i k) (j k) * S u (a k) (b k) := by
    intro i j a b
    rw [Fintype.prod_sum]
  rw [e,e]
  exact prod_congr rfl fun k _ => h _ _ _ _

variable {K}

theorem amp_blocks [Fintype I] (S : State I T) (t : K → T) (x y : K → V I) :
    amp (blocks K S) t (ten x) (ten y) = ∏ k, amp S (t k) (x k) (y k) := by
  simp only [amp, blocks, ten, tenM, ← prod_mul_distrib]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.prod_sum]

theorem blocked.blocks [Fintype I] {S : State I T} {x y : K → V I}
    (k : K) (h : blocked S (x k) (y k)) : blocked (BoundGame.blocks K S) (ten x) (ten y) := by
  intro t
  rw [amp_blocks]
  exact prod_eq_zero (mem_univ k) (h (t k))

end States

section Games

variable {I T J K : Type} [DecidableEq I]

/-- The players have finite menus of complete rank-one measurements.
Every joint deterministic table selects some event of zero amplitude.
The game accepts exactly the events not blocked in this sense. -/
def Paradox [Fintype I] (S : State I T) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (F G : Q → Frame I),
    (∀ q, (F q).gives diag) ∧ (∀ r, (G r).gives diag) ∧
    ∀ (a : ∀ q, (F q).L) (b : ∀ r, (G r).L),
      ∃ q r, blocked S ((F q).x (a q)) ((G r).x (b r))

def assigned (A : J → V I → Prop) (b : Bool) (c : J → Bool) (x : V I) : Prop :=
  ∃ j, c j = b ∧ A j x

theorem uniform [Fintype J] [DecidableEq J] {A B : J → V I → Prop}
    (h : ∀ c, Signed (assigned A true c) diag ∨ Signed (assigned B false c) diag)
    [Fintype I] :
    ∃ n : ℕ, ∀ c : Fin n → J → Bool,
      Cone (hits (fun k => assigned A true (c k))) diag ∨
      Cone (hits (fun k => assigned B false (c k))) diag := by
  have hf : ∀ c : J → Bool, ∃ a : Split (assigned A true c),
      ∃ b : Split (assigned B false c), 0 < a.p + b.p := by
    intro c
    rcases h c with h | h
    · obtain ⟨a,ha⟩ := h.split
      exact ⟨a,.dummy _,add_pos_of_pos_of_nonneg ha le_rfl⟩
    · obtain ⟨b,hb⟩ := h.split
      exact ⟨.dummy _,b,add_pos_of_nonneg_of_pos le_rfl hb⟩
  choose a b hf using hf
  let f := fun c => (a c).p + (b c).p
  obtain ⟨d,_,hd⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / f d)
  refine ⟨n, fun c => ?_⟩
  have hlo : 2 < ∑ k, f (c k) := by
    calc
      2 < (n : ℚ) * f d := (div_lt_iff₀ (hf d)).mp hn
      _ = ∑ _ : Fin n, f d := by simp
      _ ≤ ∑ k, f (c k) := sum_le_sum fun k _ => hd _ (mem_univ _)
  unfold f at hlo
  rw [sum_add_distrib] at hlo
  by_cases ha : 1 ≤ ∑ k, (a (c k)).p
  · exact .inl (cover (fun k => a (c k)) ha)
  · exact .inr (cover (fun k => b (c k)) (by linarith))

theorem menu [Fintype I] {P R : V I → Prop} (h : Cone P diag ∨ Cone R diag) :
    ∃ F G : Frame I, F.gives diag ∧ G.gives diag ∧
      ((∀ l, P (F.x l)) ∨ (∀ l, R (G.x l))) := by
  obtain ⟨E,hE,_⟩ := (Cone.all (I := I)).frame
  rcases h with h | h
  · obtain ⟨F,hF,hP⟩ := h.frame
    exact ⟨F,E,hF,hE,.inl hP⟩
  · obtain ⟨G,hG,hR⟩ := h.frame
    exact ⟨E,G,hE,hG,.inr hR⟩

/-- A single coloring question, determined by the putative deterministic
tables, forces a simultaneous zero on at least one block. -/
theorem activate [Fintype I] [Fintype J] [DecidableEq J]
    {A B : J → V I → Prop} {S : State I T}
    (zero : ∀ j x y, A j x → B j y → blocked S x y)
    (h : ∀ c, Signed (assigned A true c) diag ∨ Signed (assigned B false c) diag) :
    ∃ n : ℕ, Paradox (blocks (Fin n) S) := by
  classical
  obtain ⟨n,hn⟩ := uniform h
  choose F G hF hG hmenu using fun c => menu (hn c)
  refine ⟨n, Fin n → J → Bool, inferInstance, inferInstance, F, G, hF, hG, ?_⟩
  intro a b
  let plays : Fin n → J → Prop := fun k j =>
    ∃ q x, (F q).x (a q) = ten x ∧ A j (x k)
  let c : Fin n → J → Bool := fun k j => decide (¬ plays k j)
  rcases hmenu c with hu | hv
  · obtain ⟨x,hx,k,j,hj,hA⟩ := hu (a c)
    exact (of_decide_eq_true hj ⟨c,x,hx,hA⟩).elim
  · obtain ⟨y,hy,k,j,hj,hB⟩ := hv (b c)
    obtain ⟨q,x,hx,hA⟩ := not_not.mp (of_decide_eq_false hj)
    refine ⟨q,c,?_⟩
    rw [hx,hy]
    exact blocked.blocks k (zero j _ _ hA hB)

end Games

section Squares

variable {I J K T : Type}

/-- A basis selected among the indices satisfying p. -/
def Spans (f : J → V I) (p : J → Prop) : Prop :=
  ∃ i j k, p i ∧ p j ∧ p k ∧
    ∀ x : V I, ∃ a b c : ℚ, x = a • f i + b • f j + c • f k

def Switch (u v : J → V I) : Prop :=
  ∀ p : J → Prop, Spans u p ∨ Spans v (fun j => ¬ p j)

variable [Fintype K]

abbrev Pair (K I : Type) := Bool → K → V I

def cross (x : Pair K I) : M (K → I) := fun r s =>
  ten (x false) r * ten (x true) s + ten (x true) r * ten (x false) s

/-- One tensor point on each side of an off-diagonal entry, with the
specified factor fixed on one of the two sides at each coordinate. -/
def plane (b : K → Bool) (f : J → V I) (w : K → J) (z : V (K → I)) : Prop :=
  ∃ (x : Pair K I) (a d : ℚ), (∀ k, x (b k) k = f (w k)) ∧
    z = a • ten (x false) + d • ten (x true)

theorem polar {P : V (K → I) → Prop} (x : Pair K I)
    (h : ∀ a d : ℚ, P (a • ten (x false) + d • ten (x true))) :
    Signed P (cross x) := by
  let e : ℚ → V (K → I) := fun d => (1 : ℚ) • ten (x false) + d • ten (x true)
  have eq : cross x = (1 / 2 : ℚ) • (ket (e 1) + -ket (e (-1))) := by
    funext i j
    simp only [e,cross,ket,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq]
  exact Signed.smul _ (.add (.gen _ (h _ _)) (Signed.gen _ (h _ _)).neg)

variable [DecidableEq K]

def vary (x : Pair K I) (t : Bool) (i : K) (v : V I) : Pair K I :=
  Function.update x t (Function.update (x t) i v)

theorem ten_vary (x : K → V I) (i : K) (v : V I) (r : K → I) :
    ten (Function.update x i v) r = v (r i) * ∏ k ∈ univ.erase i, x k (r k) := by
  unfold ten
  rw [← mul_prod_erase univ _ (mem_univ i),Function.update_self]
  apply congrArg
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]

theorem cross_sum (x : Pair K I) (t : Bool) (i : K)
    (a b c : ℚ) (u v w : V I) :
    cross (vary x t i (a • u + b • v + c • w)) =
      a • cross (vary x t i u) + b • cross (vary x t i v) +
        c • cross (vary x t i w) := by
  funext r s
  cases t <;> simp [cross, vary,ten_vary] <;> ring

def Good (b : K → Bool) (f : J → V I) (P : V (K → I) → Prop)
    (s : Finset K) (w : K → J) : Prop :=
  ∀ x : Pair K I, (∀ k, k ∉ s → x (b k) k = f (w k)) → Signed P (cross x)

omit [DecidableEq K] in
theorem leaf {b : K → Bool} {f : J → V I} {P : V (K → I) → Prop}
    {w : K → J} (h : ∀ z, plane b f w z → P z) : Good b f P ∅ w := by
  intro x hx
  exact polar x fun a d => h _ ⟨x,a,d,fun k => hx k (notMem_empty k),rfl⟩

theorem grow {b : K → Bool} {f : J → V I} {P : V (K → I) → Prop}
    {s : Finset K} {w : K → J} {i : K} {p : J → Prop} (h : Spans f p)
    (g : ∀ j, p j → Good b f P s (Function.update w i j)) :
    Good b f P (insert i s) w := by
  intro x hx
  have hw : ∀ j, p j → Signed P (cross (vary x (b i) i (f j))) := by
    intro j hj
    apply g j hj
    intro k hk
    by_cases he : k = i
    · subst k
      simp [vary]
    · have ht := hx k (by simpa [he] using hk)
      by_cases he' : b k = b i
      · simpa [vary,he,he'] using ht
      · simpa [vary,he,he'] using ht
  obtain ⟨l,m,n,hl,hm,hn,sp⟩ := h
  obtain ⟨a,d,e,ha⟩ := sp (x (b i) i)
  have hv : x = vary x (b i) i (a • f l + d • f m + e • f n) := by
    rw [← ha]
    simp [vary]
  have he := congrArg cross hv
  rw [he, cross_sum]
  exact .add (.add (.smul _ (hw l hl)) (.smul _ (hw m hm))) (.smul _ (hw n hn))

theorem tree {u v : J → V I} {b d : K → Bool} (h : Switch u v)
    (c : (K → J) → Bool) (s : Finset K) (w : K → J) :
    Good b u (assigned (plane b u) true c) s w ∨
    Good d v (assigned (plane d v) false c) s w := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    cases hw : c w with
    | true => exact .inl (leaf fun z hz => ⟨w,hw,hz⟩)
    | false => exact .inr (leaf fun z hz => ⟨w,hw,hz⟩)
  | @insert i s _ ih =>
    let p := fun j => Good b u (assigned (plane b u) true c) s (Function.update w i j)
    rcases h p with ha | hb
    · exact .inl (grow ha fun _ hj => hj)
    · exact .inr (grow hb fun j hj => (ih _).resolve_left hj)

theorem root [Fintype I] [DecidableEq I] {b : K → Bool} {f : J → V I}
    {P : V (K → I) → Prop} {w : K → J} (h : Good b f P univ w) :
    Signed P diag := by
  rw [diag_sum]
  refine Signed.sum _ _ ?_
  intro r _
  let x : Pair K I := fun _ k => basis (r k)
  have he : ket (basis r) = (1 / 2 : ℚ) • cross x := by
    funext i j
    simp only [x,cross,ten_basis,ket,Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact Signed.smul _ (h x fun k hk => (hk (mem_univ _)).elim)

abbrev Cell := Bool × Bool

omit [Fintype K] [DecidableEq K] in
theorem corners [Fintype I] {S : State I T} {u v : J → V I}
    (hz : ∀ j, blocked S (u j) (v j)) (w : Cell → J) (x y : V (Cell → I))
    (hu : plane Prod.fst u w x) (hv : plane Prod.snd v w y) :
    blocked (blocks Cell S) x y := by
  obtain ⟨l,a,b,hl,rfl⟩ := hu
  obtain ⟨r,c,d,hr,rfl⟩ := hv
  have h : ∀ s t, blocked (blocks Cell S) (ten (l s)) (ten (r t)) := by
    intro s t
    apply blocked.blocks (s,t)
    have h₁ : l s (s,t) = u (w (s,t)) := hl (s,t)
    have h₂ : r t (s,t) = v (w (s,t)) := hr (s,t)
    rw [h₁,h₂]
    exact hz _
  exact blocked.linear (h _ _) (h _ _) (h _ _) (h _ _) a b c d

omit [Fintype K] [DecidableEq K] in
theorem square [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    {S : State I T} {u v : J → V I} (hz : ∀ j, blocked S (u j) (v j))
    (h : Switch u v) : ∃ n : ℕ, Paradox (blocks (Fin n) (blocks Cell S)) := by
  apply activate (corners hz)
  intro c
  obtain ⟨j⟩ := ‹Nonempty J›
  exact (tree h c univ (fun _ => j)).imp root root

end Squares

namespace Tiles

abbrev D := Fin 3
abbrev J := Fin 5
abbrev T := Fin 4

def u : J → V D := ![![1,0,0], ![1,-1,0], ![0,0,1], ![0,1,-1], ![1,1,1]]
def v : J → V D := ![![1,-1,0], ![0,0,1], ![0,1,-1], ![1,0,0], ![1,1,1]]

/-- Four orthogonal amplitude arrays. The entries on each of the four
dominoes agree, and each array sums to zero. Their squared norms are 72. -/
def S : State D T := ![
  ![![1,1,1],![1,-8,1],![1,1,1]],
  ![![3,3,3],![-3,0,3],![-3,-3,-3]],
  ![![3,3,-3],![-3,0,-3],![-3,3,3]],
  ![![3,3,-3],![3,0,-3],![3,-3,-3]]]

theorem alive : Alive S := ⟨0,0,0,by decide⟩

theorem pt : PT S := by
  intro i j a b
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  revert i j a b
  decide +kernel

theorem zeros : ∀ j, blocked S (u j) (v j) := by
  intro j t
  simp only [amp, Fin.sum_univ_three]
  revert j t
  decide +kernel

def det (x y z : V D) := x 0 * (y 1 * z 2 - y 2 * z 1) +
  x 1 * (y 2 * z 0 - y 0 * z 2) + x 2 * (y 0 * z 1 - y 1 * z 0)

theorem cramer (x y z : V D) (h : det x y z ≠ 0) (r : V D) :
    ∃ a b c : ℚ, r = a • x + b • y + c • z := by
  refine ⟨det r y z / det x y z, det x r z / det x y z, det x y r / det x y z, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  fin_cases i <;> simp [det] <;> ring

theorem general_position :
    ∀ i j k : J, i < j → j < k → det (u i) (u j) (u k) ≠ 0 ∧ det (v i) (v j) (v k) ≠ 0 := by
  decide +kernel

theorem five :
    ∀ a b c d e : Bool, ∃ i j k : J, i < j ∧ j < k ∧
      ![a,b,c,d,e] i = ![a,b,c,d,e] j ∧ ![a,b,c,d,e] j = ![a,b,c,d,e] k := by
  decide +kernel

theorem switch : Switch u v := by
  classical
  intro p
  let b := fun j => decide (p j)
  have he : ![b 0,b 1,b 2,b 3,b 4] = b := by funext i; fin_cases i <;> rfl
  obtain ⟨i,j,k,hij,hjk,h1,h2⟩ := five (b 0) (b 1) (b 2) (b 3) (b 4)
  rw [he] at h1 h2
  obtain ⟨hu,hv⟩ := general_position i j k hij hjk
  cases h : b k with
  | true =>
    exact .inl ⟨i,j,k,of_decide_eq_true (h1.trans (h2.trans h)),
      of_decide_eq_true (h2.trans h),of_decide_eq_true h,cramer _ _ _ hu⟩
  | false =>
    exact .inr ⟨i,j,k,of_decide_eq_false (h1.trans (h2.trans h)),
      of_decide_eq_false (h2.trans h),of_decide_eq_false h,cramer _ _ _ hv⟩

end Tiles

/-- A tensor power of four-copy Tiles blocks with indices grouped by player. -/
def tilesPower (n : ℕ) := blocks (Fin n) (blocks Cell Tiles.S)

theorem tiles_bound_game :
    ∃ n : ℕ, Alive (tilesPower n) ∧ PT (tilesPower n) ∧ Paradox (tilesPower n) := by
  obtain ⟨n,hn⟩ := square Tiles.zeros Tiles.switch
  exact ⟨n,(Tiles.alive.blocks Cell).blocks (Fin n),
    (Tiles.pt.blocks Cell).blocks (Fin n),hn⟩

/-- There is a finite, nonzero, partial-transpose invariant bipartite
ensemble with finite measurements ruling out every deterministic table. -/
theorem exists_ppt_paradox :
    ∃ (I T : Type) (_ : Fintype I) (_ : Fintype T) (_ : DecidableEq I)
      (S : State I T), Alive S ∧ PT S ∧ Paradox S := by
  obtain ⟨n,h⟩ := tiles_bound_game
  exact ⟨Fin n → Cell → Tiles.D, Fin n → Cell → Tiles.T,
    inferInstance, inferInstance, inferInstance, tilesPower n, h⟩

section Born

variable {I T : Type} [Fintype I] [Fintype T]

def State.mass (S : State I T) : ℚ := ∑ t, ∑ i, ∑ j, S t i j ^ 2

theorem Alive.pos {S : State I T} (h : Alive S) : 0 < S.mass := by
  obtain ⟨t,i,j,hs⟩ := h
  apply sum_pos' (fun t _ => sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)
  refine ⟨t,mem_univ _,?_⟩
  apply sum_pos' (fun i _ => sum_nonneg fun j _ => sq_nonneg _)
  refine ⟨i,mem_univ _,?_⟩
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hs⟩

theorem parseval [DecidableEq I] (F : Frame I) (hF : F.gives diag) (v : V I) :
    (∑ l, F.w l * (∑ i, F.x l i * v i) ^ 2) = ∑ i, v i ^ 2 := by
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  have step : ∀ j,
      (∑ l, F.w l * (F.x l j * v j * (F.x l i * v i))) = diag i j * (v i * v j) := by
    intro j
    rw [← hF i j, sum_mul]
    apply sum_congr rfl
    intro l _
    ring
  simp [step,diag,ite_mul]

def prob (S : State I T) (F G : Frame I) (a : F.L) (b : G.L) : ℚ :=
  (∑ t, F.w a * (G.w b * (amp S t (F.x a) (G.x b)) ^ 2)) / S.mass

omit [Fintype T] in
theorem condBorn [DecidableEq I] (S : State I T) (t : T)
    (F G : Frame I) (hF : F.gives diag) (hG : G.gives diag) :
    (∑ a, ∑ b, F.w a * (G.w b * (amp S t (F.x a) (G.x b)) ^ 2)) =
    ∑ i, ∑ j, S t i j ^ 2 := by
  let v := fun b i => ∑ j, G.x b j * S t i j
  have e : ∀ a b, F.w a * (G.w b * (amp S t (F.x a) (G.x b)) ^ 2) =
      G.w b * (F.w a * (∑ i, F.x a i * v b i) ^ 2) := by
    intro a b
    simp only [v, amp, mul_sum, mul_assoc]
    ring
  simp_rw [e]
  rw [sum_comm]
  simp_rw [← mul_sum, parseval F hF, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => parseval G hG (S t i)

theorem born_sum [DecidableEq I] {S : State I T} (h : Alive S)
    (F G : Frame I) (hF : F.gives diag) (hG : G.gives diag) :
    (∑ a, ∑ b, prob S F G a b) = 1 := by
  simp only [prob,div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,div_eq_iff h.pos.ne']
  simp only [one_mul,State.mass]
  simp_rw [show ∀ a, (∑ b, ∑ t, F.w a * (G.w b * (amp S t (F.x a) (G.x b)) ^ 2)) =
    ∑ t, ∑ b, F.w a * (G.w b * (amp S t (F.x a) (G.x b)) ^ 2) from fun a => sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => condBorn S t F G hF hG

theorem born_nn {S : State I T} (h : Alive S) (F G : Frame I) (a : F.L) (b : G.L) :
    0 ≤ prob S F G a b :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (F.hw _) (mul_nonneg (G.hw _) (sq_nonneg _)))
    h.pos.le

theorem no_chance {S : State I T} {F G : Frame I} {a : F.L} {b : G.L}
    (h : blocked S (F.x a) (G.x b)) : prob S F G a b = 0 := by
  simp [prob,h _]

def win (S : State I T) (F G : Frame I) (a : F.L) (b : G.L) : ℚ :=
  if prob S F G a b = 0 then 0 else 1

theorem perfect_score [DecidableEq I] {S : State I T} (h : Alive S)
    (F G : Frame I) (hF : F.gives diag) (hG : G.gives diag) :
    (∑ a, ∑ b, win S F G a b * prob S F G a b) = 1 := by
  have he : ∀ a b, win S F G a b * prob S F G a b = prob S F G a b := by
    intro a b
    unfold win
    split
    · simp [*]
    · simp
  simp_rw [he]
  exact born_sum h F G hF hG

omit [Fintype I] [Fintype T] in
theorem classical_bound {Q : Type} [Fintype Q] (s : Q → Q → ℚ)
    (h : ∀ q r, s q r ≤ 1) {i j} (hij : s i j = 0) :
    ∑ q, ∑ r, s q r ≤ (Fintype.card Q : ℚ) ^ 2 - 1 := by
  have hs : 1 ≤ ∑ q, ∑ r, (1 - s q r) := by
    calc
      1 = 1 - s i j := by rw [hij, sub_zero]
      _ ≤ ∑ r, (1 - s i r) := single_le_sum (fun r _ => sub_nonneg.mpr (h i r)) (mem_univ j)
      _ ≤ ∑ q, ∑ r, (1 - s q r) :=
        single_le_sum (fun q _ => sum_nonneg fun r _ => sub_nonneg.mpr (h q r)) (mem_univ i)
  simp only [sum_sub_distrib] at hs
  simp [sq] at hs ⊢
  linarith

/-- A finite game with the candidate quantum strategy. Win is the indicator
of nonzero Born probability. The classical bound is in units of question
pairs, before division by the square of their alphabet size. -/
def Perfect [DecidableEq I] (S : State I T) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (F G : Q → Frame I),
    (∀ q, (F q).gives diag) ∧ (∀ r, (G r).gives diag) ∧
    (∀ q r a b, 0 ≤ prob S (F q) (G r) a b) ∧
    (∀ q r, (∑ a, ∑ b, prob S (F q) (G r) a b) = 1) ∧
    (∀ q r, (∑ a, ∑ b, win S (F q) (G r) a b * prob S (F q) (G r) a b) = 1) ∧
    ∀ (a : ∀ q, (F q).L) (b : ∀ r, (G r).L),
      ∑ q, ∑ r, win S (F q) (G r) (a q) (b r) ≤ (Fintype.card Q : ℚ) ^ 2 - 1

theorem Paradox.perfect [DecidableEq I] {S : State I T} (p : Paradox S) (h : Alive S) :
    Perfect S := by
  obtain ⟨Q,fin,ne,F,G,hF,hG,hp⟩ := p
  refine ⟨Q,fin,ne,F,G,hF,hG,fun q r => born_nn h _ _,
    fun q r => born_sum h _ _ (hF q) (hG r),
    fun q r => perfect_score h _ _ (hF q) (hG r),?_⟩
  intro a b
  obtain ⟨i,j,hij⟩ := hp a b
  apply classical_bound _ _ (i := i) (j := j)
  · exact ite_eq_left (no_chance hij)
  · intro q r
    unfold win
    split <;> norm_num

end Born

theorem tiles_perfect :
    ∃ n : ℕ, Alive (tilesPower n) ∧ PT (tilesPower n) ∧ Perfect (tilesPower n) := by
  obtain ⟨n,h,hpt,p⟩ := tiles_bound_game
  exact ⟨n,h,hpt,p.perfect h⟩

theorem exists_ppt_perfect :
    ∃ (I T : Type) (_ : Fintype I) (_ : Fintype T) (_ : DecidableEq I)
      (S : State I T), Alive S ∧ PT S ∧ Perfect S := by
  obtain ⟨I,T,fi,ft,di,S,h,hpt,p⟩ := exists_ppt_paradox
  exact ⟨I,T,fi,ft,di,S,h,hpt,p.perfect h⟩

#print axioms tiles_perfect
#print axioms exists_ppt_perfect

end
end BoundGame
