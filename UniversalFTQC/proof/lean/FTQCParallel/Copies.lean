module

public import FTQCParallel.Insertion

/-! # Residue copies in the suspended coefficient space

The fixed index is a spectator in each tensor calculation. It is
permuted at the true left endpoint, with the permutation determined by
the left letter. The flag set and its expanding group stay unchanged.
-/

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Copies

open Geometry.Grid Geometry.Grid.Tensor Cube ScalarPair Extra
open scoped Classical BigOperators
variable {D K J U : Type} [Field K] [DecidableEq D] [Fintype D]
    {P : Letters D} {T : Family P} {E : D → Finset K} {s : Finset K}
    (l : Left T U) (σ : U ≃ ↥s) (w : Bool → U → Kˣ) (a : ScalarPair.Scale P E)
    (h : Roots E) (hs : ∀ x ∈ s, x ^ s.card = 1) (m : D → ℕ) (k : ℕ)
    (π : Bool → U → Equiv.Perm J)

abbrev Tag (D J : Type) := Tensor.Labels (ScalarPair.One D) J

/-- Pointwise change of basis. The same index is carried down the
entire local line after the permutation. -/
def frame (t : Option D → Bool) :
    Cube.Frame (grid s E) J (Tag (Option D) J) := fun z =>
  let A := Extra.scale l σ w a
  let x := A.atSite t z
  let c := A.factor t x
  let p := π (t none) (x none)
  have nz : c ≠ 0 := A.nz _ _
  { toFun := fun f j => c * f (p j.2)
    invFun := fun f j => c⁻¹ * f (fun _ => (),p.symm j)
    map_add' := by intros; funext j; simp [mul_add]
    map_smul' := by intros; funext j; simp [mul_left_comm]
    left_inv := by intro f; funext j; simp [inv_mul_cancel_left₀ nz]
    right_inv := by
      intro f
      funext j
      simp only [Equiv.symm_apply_apply,mul_inv_cancel_left₀ nz] }

def atlas : Atlas (Extra.letters l) (grid s E) J (Tag (Option D) J) :=
  ⟨(Extra.scale l σ w a).index,frame l σ w a π⟩

abbrev ArrayWord := Samples (family l) J K

def atIndex (b : Bool) (j : J) (X : ArrayWord (K:=K) (J:=J) l) : Samples (family l) Unit K :=
  fun v _ => X v (π b ((Format.unpeak (family l) v).2 none) j)

theorem point (z : Flag (family l)) (X : ArrayWord (K:=K) (J:=J) l)
    (y : Site (grid s E)) (v : ∀ i, ScalarPair.One (Option D) i) (j : J) :
    (atlas l σ w a π).read z X (y,v,j) =
      (Extra.scale l σ w a).atlas.read z (atIndex l π (z.1 none) j X) (y,v,()) := by
  let A := Extra.scale l σ w a
  let c := Coordinates.ofLetters ∅ z (A.index z.1)
  have b : y.val ∈ c.slice := grid_key _ _
  have d : c.label ∅ y.val = addr (T:=family l) Finset.univ (z.1,z.2.1,A.atSite z.1 y) := by
    simp only [c,Coordinates.label,Finset.compl_empty,Coordinates.ofLetters,dite_eq_left (site_in y)]
    rfl
  change view c (frame l σ w a π z.1) X (y,v,j) = _
  rw [show view _ _ _ (y,v,j) = _ from congrFun (view_val (frame l σ w a π z.1) X y b) (v,j),d,
    Scale.value]
  let x := A.atSite z.1 y
  change A.factor z.1 x * X (addr (T:=family l) Finset.univ (z.1,z.2.1,x)) (π (z.1 none) (x none) j) =
    A.factor z.1 x * atIndex l π (z.1 none) j X (addr (T:=family l) Finset.univ (z.1,z.2.1,x)) ()
  have u : x = pad (x none) (fun i => x (some i)) := by funext i; cases i <;> rfl
  simp only [atIndex,← top_at,Format.back]
  exact congrArg (fun r => A.factor z.1 x *
    X (peak (family l) ((family l).tile.site z.1 (z.2.1,x))) (π (z.1 none) r j))
    (show x none = ((family l).tile.site z.1 (z.2.1,x)).2 none by
      erw [u,Extra.position l z.1 z.2.1 (x none) (fun i => x (some i))]; rfl)

def tests := Tensor.rows ((roots h hs).codes (profile k m)) J

theorem chart (z : Flag (family l)) (i : Option D) (X : ArrayWord (K:=K) (J:=J) l) :
    (atlas l σ w a π).read z X ∈ tests (J:=J) h hs m k i ↔
    ∀ j, (Extra.scale l σ w a).atlas.read z (atIndex l π (z.1 none) j X) ∈ rowsAt h hs m k i := by
  have q (y : Site (grid s E)) (v : ∀ i, ScalarPair.One (Option D) i) (j : J) :
      Tensor.line (V:=ScalarPair.One (Option D)) (y,v,j) i ((atlas l σ w a π).read z X) =
      Tensor.line (V:=ScalarPair.One (Option D)) (y,v,()) i
        ((Extra.scale l σ w a).atlas.read z (atIndex l π (z.1 none) j X)) := by
    funext r
    exact point l σ w a π z X _ _ j
  constructor
  · rintro f j ⟨y,v,_⟩
    have d := f (y,v,j)
    rw [q] at d
    exact d
  rintro f ⟨y,v,j⟩
  have d := f j (y,v,())
  rw [← q y v j] at d
  exact d

theorem band (t : Option D → Bool) (i : Option D) (X : ArrayWord (K:=K) (J:=J) l) :
    X ∈ (atlas l σ w a π).band (tests h hs m k) (family l) t i ↔
    ∀ j, atIndex l π (t none) j X ∈
      (Extra.scale l σ w a).atlas.band (rowsAt h hs m k) (family l) t i := by
  simp only [Atlas.check,chart]
  constructor
  · exact fun f j z hz => by rw [← hz]; exact f z hz j
  exact fun f z hz j => by rw [hz]; exact f j z hz

def part (j : J) (X : ArrayWord (K:=K) (J:=J) l) :
    Samples (family l) Unit K := fun y _ => X y j

omit [Field K] in
theorem sample (b : Bool) (u : U) (j : J) (X : ArrayWord (K:=K) (J:=J) l) :
    slice l u (atIndex l π b j X) = slice l u (part l (π b u j) X) := by
  funext y v
  simp only [slice,atIndex,Format.back]
  rfl

theorem right_band (t : Option D → Bool) (i : D) (X : ArrayWord (K:=K) (J:=J) l) :
    X ∈ (atlas l σ w a π).band (tests h hs m k) (family l) t (some i) ↔
    ∀ j, part l j X ∈ (Extra.scale l σ w a).atlas.band (rowsAt h hs m k) (family l) t (some i) := by
  rw [band]
  simp only [Extra.right,sample]
  exact ⟨fun r j u => by simpa only [Equiv.apply_symm_apply] using r ((π (t none) u).symm j) u,
    fun r j u => r _ _⟩

theorem consistent (c : a.atlas.Consistent (Tensor.rows (h.codes m) Unit) T) :
    (atlas l σ w a π).Consistent (tests h hs m k) (family l) := by
  intro t v i e X d
  have g := Extra.consistent l σ w a h hs m k c
  cases i with
  | none =>
    rw [band l σ w a h hs m k π t none X,e] at d
    exact (band l σ w a h hs m k π v none X).mpr fun j => g t v none e (d j)
  | some i =>
    rw [right_band l σ w a h hs m k π t i X] at d
    exact (right_band l σ w a h hs m k π v i X).mpr fun j => g t v (some i) e (d j)

variable (c : a.atlas.Consistent (Tensor.rows (h.codes m) Unit) T)
    [Fintype (Faces (family l))] [DecidableEq (Faces (family l))] [CharP K 2]

def code (c : a.atlas.Consistent (Tensor.rows (h.codes m) Unit) T) : Code (family l) J K :=
  (atlas l σ w a π).code ((roots h hs).codes (profile k m))
    (consistent l σ w a h hs m k π c)

end FTQC.Recovery.Copies
end
end

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Copies
open Chambers Cube Cube.Code Format Scalar.Cube
open scoped Classical BigOperators
variable {D K J Z : Type} [Field K] [DecidableEq D] [Fintype D]
    {P : Letters D} {T : Family P} (e : Tops T ≃ Z)

def column (j : J) : Values T J K →ₗ[K] Values T Unit K where
  toFun X f y _ := X f y j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype (Faces T)] [Fintype J]

def showAll (B : Code T J K) : (B.Label → K) →ₗ[K] J → Data D Z K where
  toFun x j := assemble e (column j (B.load x))
  map_add' := by intros; funext j; simp
  map_smul' := by intros; funext j; simp

variable (B : Code T J K)

theorem back_all (x : B.Label → K) (j : J) :
    split e (showAll e B x j) = column j (B.load x) := by
  refine recover e (column j (B.load x)) ?_
  intro f
  funext y u
  have d := congrFun (B.measured _ _ (B.in_space x f)) y
  rw [retain_val] at d ⊢
  split
  · rfl
  rename_i n
  rw [ite_eq_right n] at d
  exact congrFun d j

theorem faithful : Function.Injective (showAll e B) := by
  intro x y eq
  apply B.faithful
  funext f t j
  have h := (back_all e B x j).symm.trans ((congrArg (fun v => split e (v j)) eq).trans
    (back_all e B y j))
  exact congrFun (congrFun (congrFun h f) t) ()

omit [Fintype (Faces T)] [Fintype J] in
theorem along (j : J) (x : Values T J K) :
    column j (boundary x) = boundary (column j x) := by
  funext f y u
  change boundary x f y j = _
  simp only [boundary,Finset.sum_apply,column,LinearMap.coe_mk,AddHom.coe_mk,
    retain_val,Pi.add_apply]
  split <;> rfl

variable [DecidableEq (Faces T)] [CharP K 2]

theorem chain (x : B.Label → K) (j : J) :
    showAll e B (B.system.diff x) j = δ (showAll e B x j) := by
  rw [B.apply_system]
  change assemble e (column j (B.load (B.diff x))) = _
  rw [B.realizes,along,Format.compare]
  rfl

theorem grade (d : ℕ) (x : B.Label → K) :
    (∀ j, Pure (showAll e B x j) d) ↔ x ∈ B.system.grade d := by
  constructor
  · intro h
    rintro ⟨f,i⟩ v
    apply (B.load_zero _ f).mp
    funext y j
    change column j (B.load x) f y () = 0
    rw [← back_all e B x j,split_at,h j f.1 v]
    split <;> rfl
  intro h j I n t
  funext w
  let f := T.tile.face I t (e.symm w)
  have r := (B.load_zero x f).mpr (fun i => h ⟨f,i⟩ n)
  change B.load x f _ j = _
  rw [r]
  rfl


end FTQC.Recovery.Copies
end
end

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Copies

open Chambers Cube Cube.Code Format Extra Geometry.Grid.Tensor
open scoped Classical BigOperators

variable {D K J U Z : Type} [Field K] [DecidableEq D] [Fintype D]
    {P : Letters D} {T : Family P} {E : D → Finset K} {s : Finset K}
    (l : Left T U) (σ : U ≃ ↥s) (w : Bool → U → Kˣ) (a : ScalarPair.Scale P E)
    (h : ScalarPair.Roots E) (hs : ∀ x ∈ s, x ^ s.card = 1) (m : D → ℕ) (k : ℕ)
    (π : Bool → U → Equiv.Perm J) (c : a.atlas.Consistent (rows (h.codes m) Unit) T)
    [CharP K 2]

def perm (f : Faces (family l)) (y : Faces (family l)) :=
  if none ∈ f.1 then Equiv.refl J
  else π (Cube.bits f none) ((Format.unpeak (family l) y).2 none)

def out (f : Faces (family l)) (j : J) (X : ArrayWord (K:=K) (J:=J) l) :
    Samples (family l) Unit K := fun y _ => X y (perm l π f y j)

def collect (f : Faces (family l)) (X : J → Samples (family l) Unit K) :
    ArrayWord (K:=K) (J:=J) l := fun y j => X ((perm l π f y).symm j) y ()

omit [Field K] [CharP K 2] in
theorem inverse (f : Faces (family l)) (j : J) (X : J → Samples (family l) Unit K) :
    out l π f j (collect l π f X) = X j := by
  funext y u
  simp [out,collect]

omit [CharP K 2] in
theorem support (f : Faces (family l)) (X : ArrayWord (K:=K) (J:=J) l) :
    retain f X = X ↔ ∀ j, retain f (out l π f j X) = out l π f j X := by
  constructor
  · intro r j
    funext y u
    have q := congrFun r y
    rw [retain_val] at q ⊢
    split
    · rfl
    rw [ite_eq_right ‹_›] at q
    exact congrFun q _
  intro r
  funext y j
  have q := congrFun (r ((perm l π f y).symm j)) y
  rw [retain_val] at q ⊢
  split
  · rfl
  rw [ite_eq_right ‹_›] at q
  simpa only [out,Equiv.apply_symm_apply,Pi.zero_apply] using congrFun q ()

omit [CharP K 2] in
theorem reads (f : Faces (family l)) (i : Option D) (hi : i ∈ f.1ᶜ)
    (X : ArrayWord (K:=K) (J:=J) l) :
    X ∈ (atlas l σ w a π).band (tests h hs m k) (family l) (Cube.bits f) i ↔
    ∀ j, out l π f j X ∈ (Extra.scale l σ w a).atlas.band (rowsAt h hs m k)
      (family l) (Cube.bits f) i := by
  by_cases v : none ∈ f.1
  · cases i with
    | none => exact False.elim ((Finset.mem_compl.mp hi) v)
    | some i =>
      rw [right_band]
      have q (j : J) : out l π f j X = part l j X := by
        funext y u
        simp [out,part,perm,v]
      simp only [q]
  rw [band]
  have q (j : J) : out l π f j X = atIndex l π (Cube.bits f none) j X := by
    funext y u
    simp [out,atIndex,perm,v]
  simp only [q]

omit [CharP K 2] in
theorem cell (f : Faces (family l)) (X : ArrayWord (K:=K) (J:=J) l) :
    X ∈ (code l σ w a h hs m k π c).space f ↔
      ∀ j, out l π f j X ∈ (Extra.code l σ w a h hs m k c).space f := by
  constructor
  · intro d j
    exact ⟨(support l π f X).mp d.1 j,fun i hi =>
      (reads l σ w a h hs m k π f i hi X).mp (d.2 i hi) j⟩
  intro d
  exact ⟨(support l π f X).mpr (fun j => (d j).1),fun i hi =>
    (reads l σ w a h hs m k π f i hi X).mpr (fun j => (d j).2 i hi)⟩


variable (e : Tops T ≃ Z)
open Scalar.Cube

abbrev DataJ (D J U Z K : Type) := J → Data (Option D) (U × Z) K

/-- Untwist only endpoint values. In the active direction edge
values are already in their common order. -/
def turn (x : DataJ D J U Z K) (j : J) : Data (Option D) (U × Z) K :=
  fun I t v => x (if none ∈ I then j else π (t none) v.1 j) I t v

def front (X : Values (family l) J K) (j : J) : Values (family l) Unit K :=
  fun f => out l π f j (X f)

def packAll (X : Values (family l) J K) : DataJ D J U Z K :=
  fun j => assemble (arrange l e) (column j X)

omit [CharP K 2] in
theorem showTurn (X : Values (family l) J K) (j : J) :
    turn π (packAll l e X) j = assemble (arrange l e) (front l π X j) := by
  funext I t v
  let p := (arrange l e).symm v
  let f := (family l).tile.face I t p
  have q : (if none ∈ I then j else π (t none) v.1 j) =
      perm l π f (peak (family l) p) j := by
    unfold perm
    rw [Format.back]
    change (if none ∈ I then j else π (t none) v.1 j) =
      (if none ∈ I then Equiv.refl J else π (Cube.bits f none) (p.2 none)) j
    split
    · rfl
    rename_i n
    have g : Cube.bits f none = t none := off_face p I t n
    rw [g]
    rfl
  exact congrArg (fun r => X f (peak (family l) p) r) q


omit [Field K] [CharP K 2] [Fintype D] in
theorem everywhere (I : Finset (Option D)) (t : Option D → Bool) (v : U × Z) (j : J) :
    ∃ i, (if none ∈ I then i else π (t none) v.1 i) = j := by
  by_cases q : none ∈ I
  · exact ⟨j,ite_eq_left q⟩
  exact ⟨(π (t none) v.1).symm j, by simp [q]⟩

omit [Field K] [CharP K 2] [Fintype D] in
theorem turn_inj : Function.Injective (turn (D:=D) (Z:=Z) (K:=K) π) := by
  intro X Y e
  funext j I t v
  obtain ⟨i,rfl⟩ := everywhere π I t v j
  exact congrFun (congrFun (congrFun (congrFun e i) I) t) v

omit [CharP K 2] [Fintype D] in
theorem turn_pure (X : DataJ D J U Z K) (d : ℕ) :
    (∀ j, Pure (X j) d) ↔ ∀ j, Pure (turn π X j) d := by
  constructor
  · intro b j I n t
    funext v
    exact congrFun (b (if none ∈ I then j else π (t none) v.1 j) I n t) v
  intro b j I n t
  funext v
  obtain ⟨i,rfl⟩ := everywhere π I t v j
  exact congrFun (b i I n t) v

variable [Fintype (Faces (family l))] [DecidableEq (Faces (family l))] [Fintype J]

theorem represents (X : DataJ D J U Z K) (d : ℕ) :
    (∃ x ∈ (code l σ w a h hs m k π c).system.grade d,
      showAll (arrange l e) (code l σ w a h hs m k π c) x = X) ↔
    ∀ j, Total.Valid l e σ w a h hs m k (turn π X j) ∧ Pure (turn π X j) d := by
  let B := code l σ w a h hs m k π c
  have g := Extra.consistent l σ w a h hs m k c
  constructor
  · rintro ⟨x,r,rfl⟩ j
    refine ⟨?_, (turn_pure π _ _).mp ((grade (arrange l e) B d x).mpr r) j⟩
    change Total.Valid l e σ w a h hs m k (turn π (packAll l e (B.load x)) j)
    rw [showTurn]
    exact Format.combine _ _ _ _ g _ fun f =>
      (cell l σ w a h hs m k π c f _).mp (B.in_space x f) j
  intro b
  let V := fun f => collect l π f (fun j => split (arrange l e) (turn π X j) f)
  have q (j : J) : front l π V j = split (arrange l e) (turn π X j) :=
    funext fun f => inverse l π f j _
  have valid (f) : V f ∈ B.space f := by
    apply (cell l σ w a h hs m k π c f _).mpr
    intro j
    change front l π V j f ∈ _
    rw [q]
    exact (b j).1.unpack f g
  choose u hu using fun f => B.fill f _ (valid f)
  let x := fun z : B.Label => u z.1 z
  have r : B.load x = V := by
    funext f
    exact ((B.load_eq f).mpr (show ∀ i, x ⟨f,i⟩ = u f ⟨f,i⟩ from fun _ => rfl)).trans (hu f)
  have same : showAll (arrange l e) B x = X := by
    apply turn_inj π
    funext j
    change turn π (packAll l e (B.load x)) j = _
    rw [r,showTurn,q,(b j).1.restore]
  refine ⟨x,(grade (arrange l e) B d x).mp ?_,same⟩
  rw [same,turn_pure π X]
  exact fun j => (b j).2


variable (H : Bool → U → J → Data D Z K) (V : U → J → Data D Z K)

def both : DataJ D J U Z K :=
  fun j => Total.pack (fun b u => H b u j) (fun u => V u j)

omit [Fintype (Faces (family l))] [DecidableEq (Faces (family l))] [Fintype J] [CharP K 2] [Field K] in
theorem turn_both (j : J) :
    turn π (both H V) j =
      Total.pack (fun b u => H b u (π b u j)) (fun u => V u j) := by
  funext I t v
  by_cases q : none ∈ I <;> simp [turn,both,Total.pack,q]

/-- A strip is determined by ordinary horizontal and vertical
cochains. Only its two horizontal families have an extra test. -/
theorem packed (d : ℕ) :
    (∃ x ∈ (code l σ w a h hs m k π c).system.grade (d+1),
      showAll (arrange l e) (code l σ w a h hs m k π c) x = both H V) ↔
      (∀ b u j, Inside e a h m (H b u j) ∧ Pure (H b u j) (d+1)) ∧
      (∀ u j, Inside e a h m (V u j) ∧ Pure (V u j) d) ∧
      ∀ j, Total.PolynomialEnds l e σ w k (fun b u => H b u (π b u j)) := by
  rw [represents]
  simp only [turn_both,Total.criterion,Total.degree]
  constructor
  · intro r
    refine ⟨?_,fun u j => ⟨(r j).1.2.1 u,(r j).2.2 u⟩,fun j => (r j).1.2.2⟩
    intro b u j
    obtain ⟨i,rfl⟩ := (π b u).surjective j
    exact ⟨(r i).1.1 b u,(r i).2.1 b u⟩
  rintro ⟨p,q,r⟩ j
  exact ⟨⟨fun b u => (p b u _).1,fun u => (q u j).1,r j⟩,
    fun b u => (p b u _).2,fun u => (q u j).2⟩

theorem realization (d : ℕ) (X : DataJ D J U Z K) :
    (∃ x ∈ (code l σ w a h hs m k π c).system.grade (d+1),
      showAll (arrange l e) (code l σ w a h hs m k π c) x = X) ↔
    ∃ (H : Bool → U → J → Data D Z K) (V : U → J → Data D Z K),
      X = both H V ∧
      (∀ b u j, Inside e a h m (H b u j) ∧ Pure (H b u j) (d+1)) ∧
      (∀ u j, Inside e a h m (V u j) ∧ Pure (V u j) d) ∧
      ∀ j, Total.PolynomialEnds l e σ w k (fun b u => H b u (π b u j)) := by
  constructor
  · intro r
    have g := (represents l σ w a h hs m k π c e X (d+1)).mp r
    let H := fun b u j => Total.ends (X j) b u
    let V := fun u j => Total.edges (X j) u
    have t : X = both H V := by
      apply turn_inj π
      funext j
      rw [turn_both]
      have u : Total.ends (turn π X j) = fun b u => H b u (π b u j) := by
        funext b u I t z
        simp [Total.ends,H,turn,Total.extend]
      have v : Total.edges (turn π X j) = fun u => V u j := by
        funext u I t z
        simp [Total.edges,V,turn]
      rw [← u,← v,Total.unpack l e σ w a h hs m k (g j).1]
    exact ⟨H,V,t,(packed l σ w a h hs m k π c e H V d).mp (t ▸ r)⟩
  rintro ⟨H,V,rfl,b⟩
  exact (packed l σ w a h hs m k π c e H V d).mpr b

end FTQC.Recovery.Copies
end
end

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Cube
open Geometry Geometry.Grid
open scoped Classical BigOperators
variable {D K : Type} [Fintype D] [DecidableEq D] [Field K] [CharP K 2]
    {P : Letters D} {T : Recovery.Family P} [∀ i, Fintype (P.Letter i)]
    [Fintype T.Group] [Fintype (Faces T)] [DecidableEq (Faces T)] {E : D → Finset K}
    {n M ν : ℕ} {J : Type} [Fintype J]


open Geometry.Grid.Tensor ScalarPair
theorem indexed (A : Atlas P E J (Copies.Tag D J)) (h : Roots E) (m : D → ℕ)
    (g : A.Consistent (rows (h.codes m) J) T) {v : D → ℕ}
    (low : ∀ i, v i ≤ m i + 1) (high : ∀ i, v i + m i < (E i).card)
    {c l k : ℕ} (t : Twists (space E) c) (hl : 0 < l) (hv : ∀ i, threshold D c l ≤ v i)
    (size : ∀ i, (E i).card ≤ k*(l+1)) (hk : 1 ≤ k)
    {r : ℚ} (hr : 0 ≤ r) (mix : Mixing T r)
    (gap : 2 * (Geometry.Grid.factor D k : ℚ) * Fintype.card D * r ≤ 1) :
    (A.code (h.codes m) g).system.Solved (Geometry.Grid.factor D k) := by
  apply System.paired _ (V:=ScalarPair.One D) (U:=J) t hl h.law hv
    (fun i => (Nat.le_add_right _ _).trans (high i).le) size hk hr mix gap
  exact fun I z => ⟨A.letters z.1,h.codes m,h.adjust,⟨A.table _ g I z⟩,h.primal m high,h.dual m low⟩

theorem indexed_grid (B : Walk.Base n 2 M ν) (ρ : D ↪ Fin n) (odd : Odd M)
    (big : 8 * Grid.Scale.mixing n ≤ M)
    (len : ∀ i, (E i).card = (B.w (ρ i)).size+1)
    (A : Atlas P E J (Copies.Tag D J)) (h : ScalarPair.Roots E) (m : D → ℕ)
    (g : A.Consistent (Tensor.rows (h.codes m) J) T)
    (low : ∀ i, Grid.Scale.rate B (ρ i) ≤ m i + 1)
    (high : ∀ i, Grid.Scale.rate B (ρ i) + m i < (E i).card)
    (mix : Mixing T (((2:ℚ) ^ (ν * Grid.Scale.mixing n))⁻¹)) :
    (A.code (h.codes m) g).system.Solved (Grid.factor D (Grid.Scale.bins n ν)) := by
  have t := subgrid B odd ρ (space E) (fun w hw i => by rw [← len]; exact h.law i _ (hw i))
  have dim : Fintype.card D ≤ n :=
    (Fintype.card_le_of_injective ρ ρ.injective).trans_eq (Fintype.card_fin n)
  have pos : 1 ≤ Grid.Scale.bins n ν := Nat.succ_le_of_lt (by unfold Grid.Scale.bins; positivity)
  obtain ⟨s,p⟩ := subset_bounds (c:=(2^ν)^Grid.Scale.a n) (l:=(2^ν)^Grid.Scale.depth n M) pos dim
  refine indexed A h m g (v:=fun i => Grid.Scale.rate B (ρ i)) low high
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
end
end

@[expose] public section
noncomputable section
namespace FTQC.Walking.Setting
open Geometry Geometry.Walk Lines Recovery Chambers
open scoped Classical BigOperators
attribute [local instance] finite binary dirFin labelFin faceFin

variable {M ν : ℕ} {B : Base 5 2 M ν} {p : B.Stationary}
    {K : Type} [Field K] [CharP K 2] (s : Setting p K)
    (e g : ℕ)

variable (P : s.Plan) (f : Fin 4 → ℕ)

def reorder (p : B.Stationary) (e g : ℕ) [NeZero e] [NeZero g] (b : Bool) (u : LeftLetter (B:=B)) :
    Equiv.Perm (Fixed p) :=
  Equiv.mulLeft (reduce p e g (Suspension.Axis.step (forward p e g) b u))

variable [NeZero e] [NeZero g]

def multiple :=
  Copies.code (suspension p e g) s.axis (s.weights P)
    (Recovery.Walking.scale s.r (levels B f)) (Recovery.Walking.roots s.r)
    (unity s.odd s.aux) (levels B f) (height B - 1)
    (reorder p e g)
    (Recovery.Walking.consistent s.r (levels B f) (actual p e g)
      (matchRight p e g) (s.grade f))

section Estimates
variable [Fintype (Fixed p)]
variable [∀ i, Fintype (B.model.Letter i)] [Fintype (p.Labels e g)]


theorem corrected (large : 18 ≤ ν) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (fits : Narrow ν f) :
    (s.multiple e g P f).system.Solved
      (Grid.factor (Option (Fin 4)) (Grid.Scale.bins 5 ν)) := by
  let E := Extra.grid (leftGrid s.odd s.aux) (Panel.grid s.r)
  let m := Extra.profile (height B-1) (levels B f)
  have len (i) : (E i).card = (B.w (five i)).size + 1 := by
    cases i with
    | none => exact sizeLeft s.odd s.aux
    | some i => exact s.size i
  have d (i) : Window.Fits (2^ν) (B.w (five i)).size (m i) := by
    cases i with
    | none => exact (Window.quarter (q:=2^ν) (by positivity) (enough B)).1
    | some i => exact window B f large fits i s.odd
  let a := Recovery.Walking.scale s.r (levels B f)
  have h := Recovery.Walking.roots s.r
  have c := Recovery.Walking.consistent s.r (levels B f) (actual p e g)
    (matchRight p e g) (s.grade f)
  refine Recovery.Cube.indexed_grid B five s.odd big len
    (Copies.atlas (suspension p e g) s.axis (s.weights P) a (reorder p e g))
    (Extra.roots h (unity s.odd s.aux)) m
    (Copies.consistent (suspension p e g) s.axis (s.weights P) a h (unity s.odd s.aux)
      (levels B f) (height B-1) (reorder p e g) c) (fun i => (d i).1) ?_ (installed p e g big).2
  intro i
  rw [len]
  exact (d i).2

end Estimates

variable [∀ i, Fintype (Letters B i)]
  [∀ i, Nonempty (Letters B i)] [Fintype (p.Labels e g)]

open Scalar.Cube.Motion

theorem copies_ends {m : Fin 4 → ℕ} {k : ℕ}
    (x : Bool → LeftLetter (B:=B) → Fixed p → Scalar.Cube.space (s.upper e g) m k) :
    Suspension.Axis.Law s.axis P (forward p e g) s.nz
        (copies (reduce p e g) ((s.motion e g).act m k))
        (panels (Scalar.Cube.display _ _ _)) x ↔
      ∀ j, Total.PolynomialEnds (suspension p e g) (labelsAt (p:=p) e g) s.axis (s.weights P)
        (height B-1) (fun b u => (x b u (reorder p e g b u j)).val) := by
  refine Iff.trans ((s.motion e g).on_copies s.axis P (forward p e g) s.nz (reduce p e g) (x:=x)) ?_
  simp only [Total.PolynomialEnds,s.argument e g]
  exact ⟨fun h j b => h b j,fun h b j => h j b⟩

end FTQC.Walking.Setting
end
end
