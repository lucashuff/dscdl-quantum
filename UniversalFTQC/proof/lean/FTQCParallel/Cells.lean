module

public import FTQCParallel.Stars

/-! # The scalar compiler cochains on the recovery matrix

All charts, including the zero chart used by the compiler, have
the same top addresses. A face value is retained exactly on the
tops containing the face. The local bases used for recovery may be
arbitrary within that face.
-/

@[expose] public section
noncomputable section
namespace FTQC.Recovery

open Chambers Cube Scalar.Density
open scoped Classical BigOperators

variable {D K Z : Type} [DecidableEq D] {P : Letters D} {T : Family P}
    [Fintype D] [Field K]

abbrev Tops (T : Family P) := Tile.Top T.Group P.Letter

/-- The top first expressed in the zero chart. -/
def peak (T : Family P) (p : Tops T) : Faces T :=
  T.tile.face Finset.univ (fun _ => false) p

theorem face_at (I : Finset D) (z : Flag T) :
    T.tile.face I z.1 (T.tile.site z.1 z.2) = addr I z := by
  simp only [Tile.face,Tile.point,Equiv.symm_apply_apply]
  rfl

theorem top_at (z : Flag T) :
    peak T (T.tile.site z.1 z.2) = addr Finset.univ z := by
  rw [peak,T.tile.ignore Finset.univ (u:=z.1) (by simp),face_at]

theorem at_peak (p : Tops T) (I : Finset D) (t : D → Bool) :
    Under (T.tile.face I t p) (peak T p) := by
  let z : Flag T := (t,(T.tile.site t).symm p)
  have ht : T.tile.site z.1 z.2 = p := (T.tile.site t).apply_symm_apply p
  have u := along (Finset.subset_univ I) z
  rwa [← top_at,← face_at,ht] at u

theorem peak_all {y : Faces T} (e : y.1 = Finset.univ) : ∃ p, peak T p = y := by
  obtain ⟨z,g⟩ := at_address y
  rw [e] at g
  exact ⟨_,(top_at z).trans g⟩

theorem peak_inj : Function.Injective (peak T) := by
  intro p q e
  let t : D → Bool := fun _ => false
  let w (v : Tops T) : Flag T := (t,(T.tile.site t).symm v)
  have a (v) : addr Finset.univ (w v) = peak T v := by
    rw [← top_at,show T.tile.site (w v).1 (w v).2 = v from (T.tile.site t).apply_symm_apply v]
  obtain ⟨_,h,l⟩ := agree.mp (specified ((a p).trans (e.trans (a q).symm)) (fun _ _ => rfl))
  exact (T.tile.site t).symm.injective (Prod.ext h (funext fun i => l i (Finset.mem_univ i)))

theorem incidence (p : Tops T) (f : Faces T) :
    Under f (peak T p) ↔ T.tile.face f.1 (Cube.bits f) p = f := by
  let t := Cube.bits f
  let z : Flag T := (t,(T.tile.site t).symm p)
  have ht : T.tile.site z.1 z.2 = p := (T.tile.site t).apply_symm_apply p
  have v : T.tile.face f.1 t p = addr f.1 z := by
    simpa only [ht] using face_at (T:=T) f.1 z
  constructor
  · intro h
    have a : addr (peak T p).1 z = peak T p := (top_at z).symm.trans (congrArg (peak T) ht)
    exact v.trans ((sub_addr h.1 a (t:=t) (fun _ _ _ => rfl)).symm.trans h.sub_eq)
  intro e
  simpa only [e] using at_peak (T:=T) p f.1 (Cube.bits f)

theorem off_face (p : Tops T) (I : Finset D) (t : D → Bool) {i : D} (hi : i ∉ I) :
    Cube.bits (T.tile.face I t p) i = t i := by
  let z : Flag T := (t,(T.tile.site t).symm p)
  have v := off z hi
  rw [← face_at,show T.tile.site z.1 z.2 = p from (T.tile.site t).apply_symm_apply p] at v
  exact v

theorem side_face (p : Tops T) {I : Finset D} (t : D → Bool) {i : D} (hi : i ∈ I) (q : Bool) :
    side (T.tile.face I t p) i q = T.tile.face (I.erase i) (Function.update t i q) p := by
  let u := Function.update t i q
  let z : Flag T := (u,(T.tile.site u).symm p)
  have a (J) : addr J z = T.tile.face J u p := by
    rw [← face_at,show T.tile.site z.1 z.2 = p from (T.tile.site u).apply_symm_apply p]
  have b := side_at z hi
  rw [a,a,show z.1 i = q from Function.update_self ..] at b
  rw [T.tile.ignore I (u:=u) (fun j n => (Function.update_of_ne
    (show j ≠ i by rintro rfl; contradiction) _ _).symm)]
  exact b

namespace Format
open Cube.Code

variable (e : Tops T ≃ Z)

def unpeak (T : Family P) (y : Faces T) : Tops T :=
  if h : y.1 = Finset.univ then (peak_all h).choose else (T.init,P.seed)

theorem peak_of {y : Faces T} (h : y.1 = Finset.univ) : peak T (unpeak T y) = y := by
  rw [unpeak,dite_eq_left h]
  exact (peak_all h).choose_spec

@[simp] theorem back (p : Tops T) : unpeak T (peak T p) = p :=
  peak_inj (peak_of rfl)

def top : Samples T Unit K →ₗ[K] Z → K where
  toFun x w := x (peak T (e.symm w)) ()
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def assemble : Values T Unit K →ₗ[K] Scalar.Cube.Data D Z K where
  toFun x I t w := x (T.tile.face I t (e.symm w)) (peak T (e.symm w)) ()
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def split : Scalar.Cube.Data D Z K →ₗ[K] Values T Unit K where
  toFun x f y _ := if aboveTop f y then x f.1 (Cube.bits f) (e (unpeak T y)) else 0
  map_add' := by
    intro x y
    funext f u j
    by_cases b : aboveTop f u <;> simp [b]
  map_smul' := by
    intro b x
    funext f u j
    by_cases p : aboveTop f u <;> simp [p]

theorem split_at (x : Scalar.Cube.Data D Z K) (f y : Faces T) (j : Unit) :
    split e x f y j = if aboveTop f y then x f.1 (Cube.bits f) (e (unpeak T y)) else 0 := rfl

theorem held (x : Scalar.Cube.Data D Z K) (f : Faces T) :
    retain f (split e x f) = split e x f := by
  funext y j
  rw [retain_val]
  split
  · rfl
  rw [split_at,ite_eq_right ‹_›]
  rfl

theorem recover (x : Values T Unit K) (h : ∀ f, retain f (x f) = x f) :
    split e (assemble e x) = x := by
  funext f y j
  cases j
  rw [split_at]
  split
  · rename_i t
    change x (T.tile.face _ _ (e.symm _)) (peak T (e.symm _)) () = _
    have u := (incidence (unpeak T y) f).mp (by rw [peak_of t.1]; exact t.2)
    rw [Equiv.symm_apply_apply,u,peak_of t.1]
  rename_i t
  have r := congrFun (h f) y
  rw [retain_val,ite_eq_right t] at r
  exact congrFun r ()


theorem retains_data (x : Scalar.Cube.Data D Z K) (f : Faces T) (w : Z) :
    top e (split e x f) w =
      if T.tile.face f.1 (Cube.bits f) (e.symm w) = f then x f.1 (Cube.bits f) w else 0 := by
  change split e x f (peak T (e.symm w)) () = _
  rw [split_at,back,Equiv.apply_symm_apply]
  have m : (peak T (e.symm w)).1 = Finset.univ := rfl
  simp only [aboveTop,m,true_and,incidence]

theorem compare (x : Values T Unit K) :
    assemble e (boundary x) = Scalar.Cube.δ (assemble e x) := by
  funext I t w
  let p := e.symm w
  let f := T.tile.face I t p
  have h : aboveTop f (peak T p) := ⟨rfl,at_peak p I t⟩
  rw [Scalar.Cube.enters]
  change boundary x f (peak T p) () = _
  rw [enter,Finset.sum_apply,Finset.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr (show f.1 = I from rfl) fun i hi => ?_
  rw [retain_val,ite_eq_left h]
  dsimp only [f,Pi.add_apply]
  rw [side_face p _ hi,side_face p _ hi]
  rfl

variable [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [∀ i, Nonempty (P.Letter i)]
  {b : Scalar.Book K Z T.Group P.Letter} {m : D → ℕ} {k : ℕ}

omit [∀ i, Nonempty (P.Letter i)] in
theorem restored {x : Scalar.Cube.Data D Z K} (a : Scalar.Cube.Admits b m x) :
    assemble e (split e x) = x := by
  funext I t w
  let p := e.symm w
  let f := T.tile.face I t p
  have h : aboveTop f (peak T p) := ⟨rfl,at_peak p I t⟩
  change split e x f (peak T p) () = _
  rw [split_at,ite_eq_left h,back]
  change x I (Cube.bits f) (e (e.symm w)) = _
  rw [Equiv.apply_symm_apply,a.lock I (Cube.bits f) t (fun i hi => off_face p I t hi)]



/-- Compare the line tests on one retained face with the band tests
in the fixed top coordinates used for the physical code. -/
def Describes (B : Code T Unit K) (b : Scalar.Book K Z T.Group P.Letter) (m : D → ℕ) :=
  ∀ f x, x ∈ B.space f ↔ retain f x = x ∧
    ∀ i ∉ f.1, ∀ t : D → Bool, t i = Cube.bits f i →
      top e x ∈ (b.band (t,i) m).code (m i)

variable {e} {B : Code T Unit K}

theorem Describes.separate {r : Marks K P.Letter} (h : Describes e B (r.book T.tile e) m)
    {x : Scalar.Cube.Data D Z K} (hx : x ∈ Scalar.Cube.space (r.book T.tile e) m k)
    (f : Faces T) : split e x f ∈ B.space f := by
  apply (h _ _).mpr
  refine ⟨held _ _ _,?_⟩
  intro i hi t ht
  have p := Marks.localize (fun g => g = f) hx
  have v : top e (split e x f) = Marks.piece T.tile e (fun g => g = f) x f.1 (Cube.bits f) :=
    by
      funext w
      rw [retains_data,Marks.piece]
      by_cases eq : T.tile.face f.1 (Cube.bits f) (e.symm w) = f <;> simp [eq]
  rw [v]
  exact p.1.line f.1 _ t i hi ht

variable [Fintype (Faces T)]

omit [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [∀ i, Nonempty (P.Letter i)] in
theorem decompose (e : Tops T ≃ Z) (x : Values T Unit K) (h : ∀ f, retain f (x f) = x f)
    (I : Finset D) (t : D → Bool) :
    assemble e x I t = ∑ f : Faces T,
      if f.1 = I ∧ ∀ i ∉ I, Cube.bits f i = t i then top e (x f) else 0 := by
  funext w
  rw [Finset.sum_apply]
  let p := e.symm w
  let f := T.tile.face I t p
  rw [Finset.sum_eq_single_of_mem f (Finset.mem_univ f)]
  · rw [ite_eq_left (show f.1 = I ∧ ∀ i ∉ I, Cube.bits f i = t i from
      ⟨rfl,fun _ d => off_face p I t d⟩)]
    rfl
  intro g _ ne
  split
  · rename_i a
    have n : ¬aboveTop g (peak T p) := by
      intro v
      have q := (incidence p g).mp v.2
      rw [a.1,T.tile.ignore I (u:=t) a.2] at q
      exact ne q.symm
    have l := congrFun (h g) (peak T p)
    rw [retain_val,ite_eq_right n] at l
    exact (congrFun l ()).symm
  rfl

omit [∀ i, Nonempty (P.Letter i)] in
theorem Describes.joins (h : Describes e B b m) (x : Values T Unit K)
    (a : ∀ f, x f ∈ B.space f) : Scalar.Cube.Admits b m (assemble e x) where
  lock I t u g := by
    funext w
    change x (T.tile.face _ _ _) _ _ = x (T.tile.face _ _ _) _ _
    rw [T.tile.ignore I g]
  line I t p i hi hp := by
    rw [decompose _ _ (fun f => B.measured f _ (a f))]
    apply Submodule.sum_mem
    intro f _
    split
    · rename_i g
      exact ((h _ _).mp (a f)).2 i (by rwa [g.1]) p (hp.trans (g.2 i hi).symm)
    exact Submodule.zero_mem _

variable (e) (B) [DecidableEq (Faces T)] [CharP K 2]

def showData : (B.Label → K) →ₗ[K] Scalar.Cube.Data D Z K := (assemble e).comp B.load

omit [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [∀ i, Nonempty (P.Letter i)]
    [DecidableEq (Faces T)] [CharP K 2] in
theorem faithful : Function.Injective (showData e B) := by
  intro x y a
  have b (x) : split e (showData e B x) = B.load x :=
    recover _ _ (fun f => B.measured _ _ (B.in_space _ f))
  exact B.faithful ((b x).symm.trans ((congrArg (split e) a).trans (b y)))

omit [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [∀ i, Nonempty (P.Letter i)] in
theorem chain (x : B.Label → K) :
    showData e B (B.system.diff x) = Scalar.Cube.δ (showData e B x) := by
  rw [B.apply_system]
  change assemble e (B.load (B.diff x)) = _
  rw [B.realizes,compare]
  rfl

omit [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [∀ i, Nonempty (P.Letter i)] in
theorem pure (x : B.Label → K) :
    Scalar.Cube.Pure (showData e B x) k ↔ x ∈ B.system.grade k := by
  constructor
  · intro h
    rintro ⟨f,i⟩ d
    apply (B.load_zero _ f).mp
    have a : split e (showData e B x) = B.load x :=
      recover _ _ (fun f => B.measured _ _ (B.in_space _ f))
    rw [← a]
    funext y j
    rw [split_at,h f.1 d]
    split <;> rfl
  intro h I n t
  funext w
  let f := T.tile.face I t (e.symm w)
  have r := (B.load_zero x f).mpr (fun i => h ⟨f,i⟩ n)
  change B.load x f _ () = _
  rw [r]
  rfl

variable {e B}

theorem Describes.realizes {r : Marks K P.Letter} (h : Describes e B (r.book T.tile e) m) (j : ℕ)
    (y : Scalar.Cube.Data D Z K) :
    y ∈ Scalar.Cube.space (r.book T.tile e) m j ↔
      ∃ x ∈ B.system.grade j, showData e B x = y := by
  constructor
  · intro a
    choose u hu using fun f => B.fill f _ (h.separate a f)
    let x := fun p : B.Label => u p.1 p
    have g : B.load x = split e y := by
      funext f
      exact ((B.load_eq f).mpr (show ∀ i, x ⟨f,i⟩ = u f ⟨f,i⟩ from fun _ => rfl)).trans (hu f)
    have l : showData e B x = y := by
      change assemble e (B.load x) = y
      rw [g,restored _ a.1]
    exact ⟨x,(pure _ _ _).mp (by rw [l]; exact a.2),l⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨h.joins _ (B.in_space x),(pure _ _ _).mpr hx⟩

end Format

/-! ## The walking polynomial system at every parity -/

namespace Walking
open Lines Geometry.Grid.Tensor
open scoped Classical
variable {J R : Type} [CommRing R] [IsDomain R] [DecidableEq J]
    {P₀ : Geometry.Alphabet J R} [∀ j, CharP (P₀.k j) 2] [∀ j, Fintype (P₀.k j)]
    {ρ : D ↪ J} [CharP K 2]

abbrev dirs (P₀ : Geometry.Alphabet J R) (ρ : D ↪ J) : Letters D :=
  ⟨Lines.Decor.Letters P₀ ρ,fun i => P₀.letter (ρ i) none⟩

variable (r : Panel.Rows P₀ ρ K) (m : D → ℕ) (T₀ : Family (dirs P₀ ρ))

def scale : ScalarPair.Scale (dirs P₀ ρ) (Panel.grid r) where
  index := Panel.index r
  factor t := Panel.factor r t m
  nz t := Panel.scale_ne r t m

omit [DecidableEq D] [Fintype D] [IsDomain R] [DecidableEq J] [∀ j, CharP (P₀.k j) 2] in
theorem roots : ScalarPair.Roots (Panel.grid r) := ⟨Panel.unity r⟩

abbrev tests := rows ((roots r).codes m) Unit

theorem sample (e : Tops T₀ ≃ Z) (x : Samples T₀ Unit K) (t : D → Bool) (g : T₀.Group) :
    (scale r m).normalized t g x = Panel.normalize r T₀.tile e t m g (Format.top e x) := by
  funext y
  change _ = Panel.factor r t m y *
    x (peak T₀ (e.symm (e (T₀.tile.site t (g,y))))) ()
  rw [Equiv.symm_apply_apply]
  have p := top_at (T:=T₀) (t,g,y)
  change peak T₀ (T₀.tile.site t (g,y)) = _ at p
  rw [p]
  rfl

theorem criterion (e : Tops T₀ ≃ Z) (x : Samples T₀ Unit K) (t : D → Bool) (i : D) :
    x ∈ (scale r m).atlas.band (tests r m) T₀ t i ↔
      Panel.Test r T₀.tile e m (Format.top e x) t i := by
  rw [(scale r m).at_parity (roots r) m t x i,Panel.test]
  simp_rw [sample r m T₀ e]
  rfl

theorem consistent (matchT : Panel.Matches (P:=P₀) (f:=ρ) T₀.tile)
    (grade : ∀ j, (r j).grade ∣ m j) :
    (scale r m).atlas.Consistent (tests r m) T₀ := by
  apply Atlas.by_steps
  intro t i j ne x hx
  apply (criterion r m T₀ (Equiv.refl _) x t j).mpr
  exact Panel.propagate matchT grade t ne ((criterion r m T₀ (Equiv.refl _) x _ j).mp hx)

def code (matchT : Panel.Matches (P:=P₀) (f:=ρ) T₀.tile)
    (grade : ∀ j, (r j).grade ∣ m j) : Code T₀ Unit K :=
  (scale r m).atlas.code ((roots r).codes m) (consistent r m T₀ matchT grade)

variable [Fintype T₀.Group] [∀ i, Fintype (Lines.Decor.Letters P₀ ρ i)]
    [∀ i, Nonempty (Lines.Decor.Letters P₀ ρ i)]

theorem band (e : Tops T₀ ≃ Z) (x : Samples T₀ Unit K) (t : D → Bool) (i : D) :
    x ∈ (scale r m).atlas.band (tests r m) T₀ t i ↔
    Format.top e x ∈ (((Panel.marks r).book T₀.tile e).band (t,i) m).code (m i) := by
  rw [criterion r m T₀ e,Marks.line]
  simp only [Panel.line,Panel.Test]

theorem describes (e : Tops T₀ ≃ Z) (matchT : Panel.Matches (P:=P₀) (f:=ρ) T₀.tile)
    (grade : ∀ j, (r j).grade ∣ m j) :
    Format.Describes e (code r m T₀ matchT grade) ((Panel.marks r).book T₀.tile e) m := by
  intro f x
  change (retain f x = x ∧ ∀ i ∈ f.1ᶜ,
    x ∈ (scale r m).atlas.band (tests r m) T₀ (Cube.bits f) i) ↔ _
  constructor
  · intro a
    refine ⟨a.1,fun i hi t ht => (band r m T₀ e x t i).mp ?_⟩
    exact consistent r m T₀ matchT grade _ t i ht.symm (a.2 _ (Finset.mem_compl.mpr hi))
  intro a
  exact ⟨a.1,fun i hi => (band r m T₀ e x _ i).mpr (a.2 i (Finset.mem_compl.mp hi) _ rfl)⟩

end Walking

/-! ## The suspended atlas

A left move changes only the group coordinate. We keep the same
enumeration of the top cells at both endpoints and transport just
one of the endpoint tests.
-/

namespace Extra
open Chambers.Point ScalarPair Geometry.Grid.Tensor
variable {U : Type} (l : Left T U)

def pad (u : U) (x : ∀ i, P.Letter i) : ∀ i, Alphabet P U i
  | none => u
  | some i => x i

def join (u : U) (p : Tops T) : Tops (family l) := (p.1,pad u p.2)

def columns : Tops (family l) ≃ U × Tops T where
  toFun p := (p.2 none,p.1,fun i => p.2 (some i))
  invFun p := join l p.1 p.2
  left_inv p := by
    refine Prod.ext rfl ?_
    funext i
    cases i <;> rfl
  right_inv _ := rfl

def forward (b : Bool) (u : U) : T.Group ≃ T.Group :=
  if b then
    ⟨l.walk true u,l.walk false u,l.undo true u,l.undo false u⟩
  else Equiv.refl _

def shift (b : Bool) (u : U) : Tops T ≃ Tops T :=
  Equiv.prodCongr (forward l b u) (Equiv.refl _)

theorem translate (b : Bool) (u : U) (t : D → Bool) (g : T.Group)
    (x : ∀ i, P.Letter i) :
    shift l b u (T.tile.site t (g,x)) = T.tile.site t (forward l b u g,x) := by
  have h : T.tile.Over T.tile (forward l b u) := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro i s a y
    cases b
    · rfl
    exact (l.comm s a true u y).symm
  exact h.site t g x

theorem position (t : Option D → Bool) (g : T.Group) (u : U) (x : ∀ i, P.Letter i) :
    (family l).tile.site t (g,pad u x) =
      join l u (shift l (t none) u (T.tile.site (restrict t) (g,x))) := by
  suffices ∀ I : Finset (Option D), ∀ s : Option D → Bool, (∀ i ∉ I, s i = false) →
      ∀ y : T.Group, ∀ z : ∀ i, P.Letter i, (family l).tile.site s (y,pad u z) =
        join l u (shift l (s none) u (T.tile.site (restrict s) (y,z))) from
    this Finset.univ t (by simp) g x
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro s a y z
    rw [show s = fun _ => false from funext fun i => a i (Finset.notMem_empty _),
      Tile.zero,show restrict (D:=D) (fun _ => false) = fun _ => false from rfl,Tile.zero]
    rfl
  | @insert i I _ ih =>
    intro s a y z
    cases h : s i with
    | false =>
      apply ih
      intro j n
      by_cases e : j = i
      · exact e ▸ h
      exact a j (by simp [e,n])
    | true =>
      have p : ∀ j ∉ I, toggle i s j = false := by
        intro j n
        by_cases e : j = i
        · simp [toggle,e,h]
        simpa [toggle,e] using a j (by simp [e,n])
      rw [← (family l).tile.cross i s y (pad u z)]
      cases i with
      | none =>
        change (family l).tile.site (toggle none s) (l.walk (s none) u y,pad u z) = _
        rw [ih _ p,toggle_left,show toggle none s none = false by simp [toggle,h],h,translate l true]
        rfl
      | some i =>
        have q : (fun j => (family l).tile.move (i:=some i) (j:=j) (pad u z (some i)) (pad u z j)) =
            pad u (fun j => T.tile.move (z i) (z j)) := by
          funext j
          cases j <;> rfl
        rw [q]
        change (family l).tile.site _ (T.tile.step (restrict s) (z i) y,_) = _
        rw [ih _ p,toggle_right,show toggle (some i) s none = s none by simp [toggle],
          T.tile.cross]


def grid (s : Finset K) (E : D → Finset K) : Option D → Finset K
  | none => s
  | some i => E i

def profile (k : ℕ) (m : D → ℕ) : Option D → ℕ
  | none => k
  | some i => m i

variable {E : D → Finset K} {s : Finset K} (σ : U ≃ ↥s) (w : Bool → U → Kˣ)
    (a : Scale P E) (h : Roots E) (hs : ∀ x ∈ s, x ^ s.card = 1)

omit [DecidableEq D] [Fintype D] in
theorem roots (h : Roots E) (hs : ∀ x ∈ s, x ^ s.card = 1) : Roots (grid s E) where
  law
    | none => hs
    | some i => h.law i

def scale : Scale (letters l) (grid s E) where
  index t
    | none => σ
    | some i => a.index (restrict t) i
  factor t x := (w (t none) (x none) : K) * a.factor (restrict t) (fun i => x (some i))
  nz _ _ := mul_ne_zero (Units.ne_zero _) (a.nz _ _)

def slice (u : U) (X : Samples (family l) Unit K) : Samples T Unit K :=
  fun f => X (peak (family l) (join l u (Format.unpeak T f)))

theorem read (t : Option D → Bool) (g : T.Group) (X : Samples (family l) Unit K) (u : U)
    (x : ∀ i, P.Letter i) :
    (scale l σ w a).normalized t g X (pad u x) =
    (w (t none) u : K) * a.normalized (restrict t) (forward l (t none) u g) (slice l u X) x := by
  simp only [Scale.normalized,← top_at]
  change (w (t none) u : K) * a.factor (restrict t) x *
    X (peak (family l) ((family l).tile.site t (g,pad u x))) () = _ * (_ *
    slice l u X (peak T (T.tile.site (restrict t) (forward l (t none) u g,x))) ())
  rw [position,translate,mul_assoc]
  simp only [slice,Format.back]

omit [Fintype D] in
theorem pad_at (u : U) (x : ∀ i, P.Letter i) (i : D) (r : P.Letter i) :
    Function.update (pad u x) (some i) r = pad u (Function.update x i r) := by
  funext j
  cases j with
  | none => erw [Function.update_of_ne (by simp)]; rfl
  | some j =>
    by_cases e : j = i
    · subst j; erw [Function.update_self]; exact (Function.update_self ..).symm
    erw [Function.update_of_ne (by simp [e])]
    exact (Function.update_of_ne e _ _).symm

omit [Fintype D] in
theorem pad_first (u v : U) (x : ∀ i, P.Letter i) :
    Function.update (pad u x) none v = pad v x := by
  funext i
  cases i
  · erw [Function.update_self]; rfl
  erw [Function.update_of_ne (by simp)]
  rfl

def Test (σ : U ≃ ↥s) (k : ℕ) (v : U → K) : Prop :=
  ∃ p : Polynomial K, p.natDegree ≤ k ∧ ∀ r, v r = (σ r).val * p.eval (σ r).val

omit [DecidableEq D] [Fintype D] in
theorem Test.mul {k : ℕ} {v : U → K} (p : Test σ k v) (c : K) :
    Test σ k (fun r => c * v r) := by
  obtain ⟨q,d,r⟩ := p
  refine ⟨Polynomial.C c * q,(Polynomial.natDegree_C_mul_le ..).trans d,fun u => ?_⟩
  dsimp only
  rw [r u,Polynomial.eval_mul,Polynomial.eval_C,mul_left_comm]

omit [DecidableEq D] [Fintype D] in
theorem rescale {k : ℕ} (v : U → K) {c : K} (n : c ≠ 0) :
    Test σ k (fun r => c * v r) ↔ Test σ k v := by
  refine ⟨fun b => ?_, fun b => b.mul σ c⟩
  simpa only [inv_mul_cancel_left₀ n] using b.mul σ c⁻¹


variable (m : D → ℕ) (k : ℕ)

abbrev rowsAt := rows ((roots h hs).codes (profile k m)) Unit

theorem right (t : Option D → Bool) (i : D) (X : Samples (family l) Unit K) :
    X ∈ (scale l σ w a).atlas.band (rowsAt h hs m k) (family l) t (some i) ↔
      ∀ u, slice l u X ∈ a.atlas.band (rows (h.codes m) Unit) T (restrict t) i := by
  rw [rowsAt,(scale l σ w a).at_parity]
  simp_rw [a.at_parity]
  have line (g : T.Group) (u : U) (x : ∀ i, P.Letter i) :
      Test (a.index (restrict t) i) (m i) (fun r =>
        (scale l σ w a).normalized t g X (Function.update (pad u x) (some i) r)) ↔
      Test (a.index (restrict t) i) (m i) (fun r =>
        a.normalized (restrict t) (forward l (t none) u g) (slice l u X)
          (Function.update x i r)) := by
    refine Iff.trans ?_ (rescale _ _ (Units.ne_zero (w (t none) u)))
    apply iff_of_eq
    apply congrArg (Test _ _)
    funext r
    erw [pad_at u x i r,read]
  constructor
  · intro b u y x
    obtain ⟨g,rfl⟩ := (forward l (t none) u).surjective y
    exact (line g u x).mp (b g (pad u x))
  intro b g y
  have e : y = pad (y none) (fun i => y (some i)) := by
    funext j
    cases j <;> rfl
  rw [e]
  exact (line _ _ _).mpr (b _ _ _)

def Across (b : Bool) (X : Samples (family l) Unit K) :=
  ∀ p : Tops T, Test σ k (fun u =>
    (w b u : K) * X (peak (family l) (join l u (shift l b u p))) ())

theorem left (t : Option D → Bool) (X : Samples (family l) Unit K) :
    X ∈ (scale l σ w a).atlas.band (rowsAt h hs m k) (family l) t none ↔
      Across l σ w k (t none) X := by
  rw [rowsAt,(scale l σ w a).at_parity]
  have line (g : T.Group) (v : U) (x : ∀ i, P.Letter i) :
      Test σ k (fun u =>
        (scale l σ w a).normalized t g X (Function.update (pad v x) none u)) ↔
      Test σ k (fun u =>
        (w (t none) u : K) * X (peak (family l)
          (join l u (shift l (t none) u (T.tile.site (restrict t) (g,x))))) ()) := by
    refine Iff.trans ?_ (rescale σ _ (a.nz (restrict t) x))
    apply iff_of_eq
    apply congrArg (Test σ k)
    funext u
    erw [pad_first v u x,read,Scale.normalized,← top_at]
    dsimp only [slice]
    rw [Format.back,translate,mul_left_comm]
  constructor
  · intro b p
    obtain ⟨⟨g,x⟩,rfl⟩ := (T.tile.site (restrict t)).surjective p
    exact (line g l.seed x).mp (b g (pad _ _))
  intro b g y
  have e : y = pad (y none) (fun i => y (some i)) := by
    funext j
    cases j <;> rfl
  rw [e]
  exact (line _ _ _).mpr (b _)


theorem consistent (g : a.atlas.Consistent (rows (h.codes m) Unit) T) :
    (scale l σ w a).atlas.Consistent (rowsAt h hs m k) (family l) := by
  intro t v j e X b
  cases j with
  | none =>
    rw [left l σ w a h hs m k t X,e] at b
    exact (left l σ w a h hs m k v X).mpr b
  | some i =>
    rw [right l σ w a h hs m k t i X] at b
    exact (right l σ w a h hs m k v i X).mpr (fun u =>
      g (restrict t) (restrict v) i e (b u))

variable [CharP K 2]

def code (g : a.atlas.Consistent (rows (h.codes m) Unit) T) : Code (family l) Unit K :=
  (scale l σ w a).atlas.code ((roots h hs).codes (profile k m)) (consistent l σ w a h hs m k g)


end Extra

namespace Format
open ScalarPair Geometry.Grid.Tensor

variable {E : D → Finset K} (e : Tops T ≃ Z)
    (a : Scale P E) (h : Roots E) (m : D → ℕ)

/-- Tests in the physical top basis. This formulation also works for
the additional direction, where the multiplier is fixed by the pivot
and does not have to be a power of a homogeneous scale. -/
def row (t : D → Bool) (i : D) :=
  (a.atlas.band (rows (h.codes m) Unit) T t i).map (top (K:=K) e)

structure Inside (x : Scalar.Cube.Data D Z K) : Prop where
  lock : ∀ I t u, (∀ j ∉ I, t j = u j) → x I t = x I u
  line : ∀ I t i, i ∉ I → x I t ∈ row e a h m t i

variable {e a h m} {x : Scalar.Cube.Data D Z K}

theorem Inside.unpack (d : Inside e a h m x) (f : Faces T)
    (g : a.atlas.Consistent (rows (h.codes m) Unit) T) :
    split e x f ∈ (a.atlas.code (h.codes m) g).space f := by
  refine ⟨held _ _ _,?_⟩
  intro i hi
  let t := Cube.bits f
  obtain ⟨y,b,v⟩ := d.line f.1 t i (Finset.mem_compl.mp hi)
  change y ∈ a.atlas.band (rows (h.codes m) Unit) T t i at b
  rw [a.at_parity] at b ⊢
  intro u z
  have eq (r : P.Letter i) :
      T.tile.face f.1 t (T.tile.site t (u,Function.update z i r)) =
      T.tile.face f.1 t (T.tile.site t (u,z)) := by
    simpa only [Function.update_eq_self] using T.tile.along (Finset.mem_compl.mp hi)
      (show t i = t i from rfl) u z r (z i)
  have read (r : P.Letter i) :
      a.normalized t u (split e x f) (Function.update z i r) =
      if T.tile.face f.1 t (T.tile.site t (u,z)) = f then
        a.normalized t u y (Function.update z i r) else 0 := by
    let p := T.tile.site t (u,Function.update z i r)
    have a₀ := retains_data e x f (e p)
    rw [Equiv.symm_apply_apply,← v,eq] at a₀
    simp only [top,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply] at a₀
    simp only [Scale.normalized,← top_at]
    change _ * split e x f (peak T p) () = _
    rw [a₀,mul_ite,mul_zero]
  obtain ⟨p,d₀,e₀⟩ := b u z
  by_cases z₀ : T.tile.face f.1 t (T.tile.site t (u,z)) = f
  · exact ⟨p,d₀,fun r => (read r).trans ((ite_eq_left z₀).trans (e₀ r))⟩
  refine ⟨0,by simp,fun r => ?_⟩
  rw [read,ite_eq_right z₀,Polynomial.eval_zero,mul_zero]

theorem Inside.restore (d : Inside e a h m x) : assemble e (split e x) = x := by
  funext I t w
  let p := e.symm w
  let f := T.tile.face I t p
  have r : aboveTop f (peak T p) := ⟨rfl,at_peak p I t⟩
  change split e x f (peak T p) () = _
  rw [split_at,ite_eq_left r,back]
  change x I (Cube.bits f) (e (e.symm w)) = _
  rw [Equiv.apply_symm_apply,d.lock I (Cube.bits f) t (fun i hi => off_face p I t hi)]

variable (e a h m) [Fintype (Faces T)]
    (g : a.atlas.Consistent (rows (h.codes m) Unit) T)

theorem combine (y : Code.Values T Unit K)
    (d : ∀ f, y f ∈ (a.atlas.code (h.codes m) g).space f) :
    Inside e a h m (assemble e y) where
  lock I t u p := by
    funext w
    change y (T.tile.face _ _ _) _ _ = y (T.tile.face _ _ _) _ _
    rw [T.tile.ignore I p]
  line I t i hi := by
    rw [decompose _ _ (fun f => (d f).1)]
    apply Submodule.sum_mem
    intro f _
    split
    · rename_i p
      exact ⟨_,g (Cube.bits f) t i (p.2 i hi)
        ((d f).2 i (Finset.mem_compl.mpr (by rwa [p.1]))),rfl⟩
    exact Submodule.zero_mem _

variable [DecidableEq (Faces T)] [CharP K 2]

theorem represents (j : ℕ) (y : Scalar.Cube.Data D Z K) :
    (Inside e a h m y ∧ Scalar.Cube.Pure y j) ↔
      ∃ x ∈ (a.atlas.code (h.codes m) g).system.grade j,
        showData e (a.atlas.code (h.codes m) g) x = y := by
  let B := a.atlas.code (h.codes m) g
  constructor
  · rintro ⟨d,p⟩
    choose u hu using fun f => B.fill f _ (d.unpack f g)
    let x := fun q : B.Label => u q.1 q
    have b : B.load x = split e y := by
      funext f
      exact ((B.load_eq f).mpr (show ∀ i, x ⟨f,i⟩ = u f ⟨f,i⟩ from fun _ => rfl)).trans (hu f)
    have l : showData e B x = y := by
      change assemble e (B.load x) = y
      rw [b,d.restore]
    exact ⟨x,(pure _ _ _).mp (by rw [l]; exact p),l⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨combine _ _ _ _ g _ (B.in_space x),(pure _ _ _).mpr hx⟩

end Format

namespace Format
open ScalarPair Geometry.Grid.Tensor
variable (e : Tops T ≃ Z) {E : D → Finset K} (a : Scale P E) (h : Roots E) (m : D → ℕ)

def sample (v : Z → K) : Samples T Unit K := fun f _ => v (e (unpeak T f))

@[simp] theorem sample_top (v : Z → K) : top e (sample e v) = v := by
  funext z
  change v (e (unpeak T (peak T (e.symm z)))) = _
  rw [back,Equiv.apply_symm_apply]

theorem row_test (t : D → Bool) (i : D) (x : Samples T Unit K) :
    top e x ∈ row e a h m t i ↔ x ∈ a.atlas.band (rows (h.codes m) Unit) T t i := by
  refine ⟨?_,fun d => ⟨_,d,rfl⟩⟩
  rintro ⟨y,b,r⟩
  have s (p : Tops T) : x (peak T p) () = y (peak T p) () := by
    have q := congrFun r.symm (e p)
    change x (peak T (e.symm _)) () = y (peak T (e.symm _)) () at q
    rwa [Equiv.symm_apply_apply] at q
  change y ∈ a.atlas.band (rows (h.codes m) Unit) T t i at b
  rw [a.at_parity] at b ⊢
  have q (u : T.Group) : a.normalized t u x = a.normalized t u y := by
    funext z
    simp only [Scale.normalized,← top_at,s]
  simp_rw [q]
  exact b

end Format

namespace Extra
open ScalarPair Geometry.Grid.Tensor Format
variable {U : Type} (l : Left T U) (e : Tops T ≃ Z) {E : D → Finset K} {s : Finset K}
    (σ : U ≃ ↥s) (w : Bool → U → Kˣ) (a : Scale P E) (h : Roots E)
    (hs : ∀ x ∈ s, x ^ s.card = 1) (m : D → ℕ) (k : ℕ)

def arrange : Tops (family l) ≃ U × Z := (columns l).trans ((Equiv.refl U).prodCongr e)

def twist (b : Bool) (u : U) : Z ≃ Z := (e.symm.trans (shift l b u)).trans e

theorem row_right (t : Option D → Bool) (i : D) (y : U × Z → K) :
    y ∈ row (arrange l e) (scale l σ w a) (roots h hs) (profile k m) t (some i) ↔
      ∀ u, (fun z => y (u,z)) ∈ row e a h m (restrict t) i := by
  let Y := sample (arrange l e) y
  have p (u : U) : top e (slice l u Y) = fun z => y (u,z) := by
    funext z
    change y (arrange l e (unpeak _ (peak _ (join l u (unpeak T (peak T (e.symm z))))))) = _
    rw [Format.back,Format.back]
    exact congrArg (fun r => y (u,r)) (e.apply_symm_apply z)
  rw [← sample_top (arrange l e) y,row_test,right l σ w a h hs m k,sample_top]
  exact forall_congr' fun u => by rw [← p u,row_test]

theorem row_left (t : Option D → Bool) (y : U × Z → K) :
    y ∈ row (arrange l e) (scale l σ w a) (roots h hs) (profile k m) t none ↔
      ∀ z, Test σ k (fun u => (w (t none) u : K) * y (u,twist l e (t none) u z)) := by
  rw [← sample_top (arrange l e) y,row_test,left l σ w a h hs m k,sample_top]
  simp only [Across,sample,Format.back]
  constructor
  · intro b z; exact b (e.symm z)
  intro b p
  obtain ⟨z,rfl⟩ := e.symm.surjective p
  exact b z

end Extra

namespace Total
open Extra Format Scalar.Cube ScalarPair Geometry.Grid.Tensor

variable {U : Type}

/-- The horizontal slices live on the two endpoints and the vertical
slices on the left edges. Both are written in the zero chart. -/
def pack (x : Bool → U → Data D Z K) (y : U → Data D Z K) :
    Data (Option D) (U × Z) K := fun I t p =>
  if none ∈ I then y p.1 (keep I) (restrict t) p.2
  else x (t none) p.1 (keep I) (restrict t) p.2

def extend (b : Bool) (t : D → Bool) : Option D → Bool
  | none => b
  | some i => t i

def ends (X : Data (Option D) (U × Z) K) (b : Bool) (u : U) : Data D Z K :=
  fun I t z => X (I.map Function.Embedding.some) (extend b t) (u,z)

def edges (X : Data (Option D) (U × Z) K) (u : U) : Data D Z K :=
  fun I t z => X I.insertNone (extend false t) (u,z)

@[simp] theorem lower (I : Finset D) : keep (I.map Function.Embedding.some) = I := by
  ext
  simp

@[simp] theorem upper (I : Finset D) : keep I.insertNone = I := by
  ext
  simp

variable (x : Bool → U → Data D Z K) (y : U → Data D Z K)

omit [Field K] in
@[simp] theorem at_ends : ends (pack x y) = x := by
  funext b u I t z
  simp only [ends,pack,show none ∉ I.map Function.Embedding.some by simp,ite_false,lower]
  rfl

omit [Field K] in
@[simp] theorem at_edges : edges (pack x y) = y := by
  funext u I t z
  simp only [edges,pack,Finset.none_mem_insertNone,ite_true,upper]
  rfl

theorem triangular :
    δ (pack x y) = pack (fun b u => δ (x b u))
      (fun u => x false u + x true u + δ (y u)) := by
  funext I t p
  have e (i : D) : keep (I.erase (some i)) = (keep I).erase i := by
    ext j; simp
  have u (i : D) (b : Bool) :
      restrict (Function.update t (some i) b) = Function.update (restrict t) i b := by
    funext j; by_cases q : j = i <;> simp [restrict,q]
  have v (b : Bool) : restrict (Function.update t none b) = restrict t := by
    funext j; simp [restrict]
  have r : keep (I.erase none) = keep I := by ext j; simp
  rw [Scalar.Cube.δ,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_apply,Finset.sum_apply,
    Fintype.sum_option]
  by_cases h : none ∈ I
  · simp [part,pack,h,r,v,Scalar.Cube.δ,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases b : some i ∈ I <;> simp [pack,h,b,e,u]
  simp [part,pack,h,Scalar.Cube.δ,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases b : some i ∈ I <;> simp [pack,h,b,e,u]

variable {E : D → Finset K} {s : Finset K} (l : Left T U) (e : Tops T ≃ Z)
    (σ : U ≃ ↥s) (w : Bool → U → Kˣ) (a : Scale P E) (h : Roots E)
    (hs : ∀ x ∈ s, x ^ s.card = 1) (m : D → ℕ) (k : ℕ)

def PolynomialEnds (x : Bool → U → Data D Z K) :=
  ∀ b I t z, Test σ k (fun u => (w b u : K) * x b u I t (twist l e b u z))

abbrev Valid := Inside (arrange l e) (scale l σ w a) (roots h hs) (profile k m)

theorem unpack {X : Data (Option D) (U × Z) K} (d : Valid l e σ w a h hs m k X) :
    pack (ends X) (edges X) = X := by
  funext I t p
  unfold pack
  split
  · rename_i b
    have r : (keep I).insertNone = I := by
      ext j; cases j <;> simp [b]
    unfold edges
    rw [r,d.lock I _ t]
    intro j n
    cases j
    · contradiction
    rfl
  rename_i b
  have r : (keep I).map Function.Embedding.some = I := by
    ext j; cases j <;> simp [b]
  unfold ends
  rw [r,d.lock I _ t]
  intro j _
  cases j <;> rfl


theorem criterion :
    Valid l e σ w a h hs m k (pack x y) ↔
      (∀ b u, Inside e a h m (x b u)) ∧ (∀ u, Inside e a h m (y u)) ∧
      PolynomialEnds l e σ w k x := by
  constructor
  · intro d
    have dx (b : Bool) (u : U) : Inside e a h m (ends (pack x y) b u) := by
      constructor
      · intro I t s₀ v
        have r : ∀ j ∉ I.map Function.Embedding.some, extend b t j = extend b s₀ j := by
          intro j hj
          cases j
          · rfl
          exact v _ (by simpa using hj)
        funext z
        rw [ends,ends,d.lock _ _ _ r]
      intro I t i hi
      exact (row_right l e σ w a h hs m k _ i _).mp
        (d.line (I.map Function.Embedding.some) (extend b t) (some i) (by simp [hi])) u
    have dy (u : U) : Inside e a h m (edges (pack x y) u) := by
      constructor
      · intro I t s₀ v
        have r : ∀ j ∉ I.insertNone, extend false t j = extend false s₀ j := by
          intro j hj
          cases j
          · simp at hj
          exact v _ (by simpa using hj)
        funext z
        rw [edges,edges,d.lock _ _ _ r]
      intro I t i hi
      exact (row_right l e σ w a h hs m k _ i _).mp
        (d.line I.insertNone (extend false t) (some i) (by simp [hi])) u
    rw [at_ends] at dx
    rw [at_edges] at dy
    refine ⟨dx,dy,?_⟩
    rw [← at_ends x y]
    exact fun b I t => (row_left l e σ w a h hs m k _ _).mp
      (d.line (I.map Function.Embedding.some) (extend b t) none (by simp))
  rintro ⟨dx,dy,dz⟩
  constructor
  · intro I t v r
    have s₀ : ∀ i ∉ keep I, restrict t i = restrict v i :=
      fun i hi => r _ (by simpa using hi)
    funext p
    by_cases d : none ∈ I
    · simp only [pack,ite_eq_left d,(dy p.1).lock _ _ _ s₀]
    simp only [pack,ite_eq_right d,r _ d,(dx _ p.1).lock _ _ _ s₀]
  intro I t i hi
  cases i with
  | none =>
    apply (row_left l e σ w a h hs m k t _).mpr
    simp only [pack,ite_eq_right hi]
    exact dz _ _ _
  | some i =>
    apply (row_right l e σ w a h hs m k t i _).mpr
    intro u
    have n : i ∉ keep I := by simpa using hi
    by_cases b : none ∈ I
    · simp only [pack,ite_eq_left b]
      exact (dy u).line _ _ i n
    simp only [pack,ite_eq_right b]
    exact (dx _ u).line _ _ i n

theorem degree (j : ℕ) :
    Pure (pack x y) (j+1) ↔ (∀ b u, Pure (x b u) (j+1)) ∧ ∀ u, Pure (y u) j := by
  constructor
  · intro d
    constructor
    · rw [← at_ends x y]
      intro b u I n t
      exact funext fun z => congrFun (d (I.map Function.Embedding.some) (by simpa using n)
        (extend b t)) (u,z)
    rw [← at_edges x y]
    intro u I n t
    exact funext fun z => congrFun (d I.insertNone (by simpa using n) (extend false t)) (u,z)
  rintro ⟨dx,dy⟩ I n t
  have r : keep I = I.eraseNone := by ext; simp
  funext p
  by_cases b : none ∈ I
  · have c : (keep I).card ≠ j := by
      rw [r,Finset.card_eraseNone_of_mem b]
      have pos := Finset.card_pos.mpr ⟨_,b⟩
      omega
    simp [pack,b,dy _ _ c]
  have c : (keep I).card ≠ j+1 := by rwa [r,Finset.card_eraseNone_of_notMem b]
  simp [pack,b,dx _ _ _ c]


variable [CharP K 2] [Fintype (Faces (family l))] [DecidableEq (Faces (family l))]

/-- Exactly the suspended cochains in positive total degree,
including all open words. The same finite matrix is used for
both primal and dual recovery. -/
theorem realization (g : a.atlas.Consistent (rows (h.codes m) Unit) T) (j : ℕ)
    (X : Data (Option D) (U × Z) K) :
    (∃ q ∈ (Extra.code l σ w a h hs m k g).system.grade (j+1),
        showData (arrange l e) (Extra.code l σ w a h hs m k g) q = X) ↔
      ∃ (H : Bool → U → Data D Z K) (V : U → Data D Z K),
        X = pack H V ∧
        (∀ b u, Inside e a h m (H b u) ∧ Pure (H b u) (j+1)) ∧
        (∀ u, Inside e a h m (V u) ∧ Pure (V u) j) ∧ PolynomialEnds l e σ w k H := by
  rw [Extra.code,← represents]
  constructor
  · rintro ⟨d,r⟩
    have eq := unpack l e σ w a h hs m k d
    have t := (criterion (ends X) (edges X) l e σ w a h hs m k).mp (by rwa [eq])
    have q := (degree (ends X) (edges X) j).mp (by rwa [eq])
    exact ⟨_,_,eq.symm,fun b u => ⟨t.1 b u,q.1 b u⟩,fun u => ⟨t.2.1 u,q.2 u⟩,t.2.2⟩
  rintro ⟨H,V,rfl,r,d,p⟩
  exact ⟨(criterion H V l e σ w a h hs m k).mpr
    ⟨fun b u => (r b u).1,fun u => (d u).1,p⟩,
    (degree H V j).mpr ⟨fun b u => (r b u).2,fun u => (d u).2⟩⟩

end Total

namespace Walking
open Lines
variable {J R : Type} [CommRing R] [IsDomain R] [DecidableEq J]
    {P₀ : Geometry.Alphabet J R} [∀ j, CharP (P₀.k j) 2] [∀ j, Fintype (P₀.k j)]
    {ρ : D ↪ J} [CharP K 2]

variable (r : Panel.Rows P₀ ρ K) (m : D → ℕ) (T₀ : Family (dirs P₀ ρ))
    [Fintype T₀.Group] [∀ i, Fintype (Lines.Decor.Letters P₀ ρ i)]
    [∀ i, Nonempty (Lines.Decor.Letters P₀ ρ i)]

theorem admissible (e : Tops T₀ ≃ Z) (matchT : Panel.Matches (P:=P₀) (f:=ρ) T₀.tile)
    (grade : ∀ j, (r j).grade ∣ m j) (x : Scalar.Cube.Data D Z K) :
    Format.Inside e (scale r m) (roots r) m x ↔
      Scalar.Cube.Admits ((Panel.marks r).book T₀.tile e) m x := by
  have d (t : D → Bool) (i : D) (y : Z → K) :
      y ∈ Format.row e (scale r m) (roots r) m t i ↔
      y ∈ (((Panel.marks r).book T₀.tile e).band (t,i) m).code (m i) := by
    rw [← Format.sample_top e y,Format.row_test,band]
  constructor
  · intro u
    refine ⟨u.lock,?_⟩
    intro I t p i hi hp
    apply (d p i _).mp
    obtain ⟨v,a,b⟩ := u.line I t i hi
    exact ⟨v,consistent r m T₀ matchT grade t p i hp.symm a,b⟩
  intro u
  exact ⟨u.lock,fun I t i hi => (d t i _).mpr (u.line I t t i hi rfl)⟩

end Walking

namespace Window

def Fits (q n d : ℕ) := n / (8*q) ≤ d+1 ∧ n / (8*q) + d < n+1

theorem between {q n u b : ℕ} (big : 1522 ≤ q) (count : n = (q+1)*u+1)
    (low : 1 ≤ b) (high : b ≤ q) : Fits q n (b*u) := by
  have r : n / (8*q) ≤ u := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 8*q)).mpr
    rw [count]
    nlinarith only [Nat.mul_le_mul_right u (show q+1 ≤ 8*q by omega),big]
  exact ⟨r.trans ((Nat.le_mul_of_pos_left _ low).trans (Nat.le_succ _)),by
    have le := Nat.mul_le_mul_right u high
    rw [Nat.add_mul,one_mul] at count
    omega⟩

theorem scalar {q n u j : ℕ} (big : 1522 ≤ q) (count : n = (q+1)*u+1)
    (low : 1 ≤ j) (high : j ≤ 40) : Fits q n (2*j*u) :=
  between big count (by omega) (by omega)

theorem memory {q n u j : ℕ} (big : 1522 ≤ q) (count : n = (q+1)*u+1)
    (high : j ≤ 40) (flag : Prop) [Decidable flag] :
    Fits q n (((if flag then 1441 else q-1440) + 2*j)*u) := by
  apply between big count <;> split <;> omega

theorem quarter {q n : ℕ} (pos : 0 < q) (large : 3 ≤ n) :
    Fits q n ((n+1)/4-1) ∧ 0 < (n+1)/4 ∧ (n+1)/4+(n+1)/4 < n+1 := by
  have r : n / (8*q) ≤ n / 8 := Nat.div_le_div_left (by omega) (by decide)
  unfold Fits
  omega

end Window

end FTQC.Recovery
end
end
