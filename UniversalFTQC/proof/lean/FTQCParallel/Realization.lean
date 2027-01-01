module

public import FTQCParallel.Strip

/-! # Physical realizations of the ordinary and indexed strips

We identify all grades on the open input space. In particular the
lowest square is tested before imposing a cocycle condition.
-/

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Branch
open Cube Scalar.Cube ScalarPair Extra Format Total
open Suspension.Axis
open scoped Classical BigOperators
variable {D K R Z J : Type} [Field K] [DecidableEq D] [Fintype D]

theorem all_degrees (x : Bool → R → Data D Z K) (y : R → Data D Z K) (k : ℕ) :
    Pure (Total.pack x y) k ↔ (∀ b u, Pure (x b u) k) ∧
      (∀ u, Pure (y u) (k-1)) ∧ (k = 0 → y = 0) := by
  cases k with
  | succ k => simp [Total.degree]
  | zero =>
    constructor
    · intro p
      have e : y = 0 := by
        rw [← at_edges x y]
        funext u I t z
        exact congrFun (p I.insertNone (by simp) (Total.extend false t)) (u,z)
      refine ⟨?_,by rw [e]; exact fun _ _ _ _ => rfl,fun _ => e⟩
      rw [← at_ends x y]
      intro b u I n t
      exact funext fun z => congrFun (p (I.map Function.Embedding.some)
        (by simpa using n) (Total.extend b t)) (u,z)
    rintro ⟨p,_,q⟩ I n t
    funext z
    by_cases u : none ∈ I
    · rw [Total.pack,ite_eq_left u,q rfl]
      rfl
    have g : keep I = I.eraseNone := by ext; simp
    have c : (keep I).card ≠ 0 := by rwa [g,Finset.card_eraseNone_of_notMem u]
    simp [Total.pack,u,p _ _ _ c]

variable {P : Letters D} {T : Family P} {E : D → Finset K} {s : Finset K}
    (l : Left T R) (e : Tops T ≃ Z) (σ : R ≃ ↥s) (w : Bool → R → Kˣ)
    (a : ScalarPair.Scale P E) (h : Roots E) (hs : ∀ x ∈ s, x ^ s.card = 1) (m : D → ℕ)
    {G : Type} [Group G] [Fintype G] {A : D → Type} [∀ i, Fintype (A i)]
    {b : Scalar.Book K Z G A}
    (ok : ∀ x, Inside e a h m x ↔ Admits b m x)

include ok in
omit [Group G] in
theorem full (d k : ℕ) (x : Bool → R → Data D Z K) (y : R → Data D Z K) :
    (Valid l e σ w a h hs m d (Total.pack x y) ∧ Pure (Total.pack x y) k) ↔
      (∀ c u, x c u ∈ space b m k) ∧ (∀ u, y u ∈ space b m (k-1)) ∧
      (k = 0 → y = 0) ∧ PolynomialEnds l e σ w d x := by
  rw [Total.criterion,all_degrees]
  simp only [ok]
  constructor
  · rintro ⟨⟨u,v,t⟩,p,q,r⟩
    exact ⟨fun c i => ⟨u c i,p c i⟩,fun i => ⟨v i,q i⟩,r,t⟩
  rintro ⟨p,q,r,t⟩
  exact ⟨⟨fun c i => (p c i).1,fun i => (q i).1,t⟩,
    fun c i => (p c i).2,fun i => (q i).2,r⟩

variable {J₀ : Type} [Group J₀] {r : R → J₀} {d : ℕ}
    (H : Plan (nodes σ) r d d) (g : R → G) (nz : ∀ u, (σ u).val ≠ 0) (μ : Motion b)
    (shift : ∀ c u z, twist l e c u z = μ.send (Suspension.Axis.step g c u) z)
    [CharP K 2] [Fintype (Faces (family l))] [DecidableEq (Faces (family l))]
    (c : a.atlas.Consistent (Geometry.Grid.Tensor.rows (h.codes m) Unit) T)

include ok shift in
theorem source : Source μ σ H g nz (arrange l e)
    (Extra.code l σ (Suspension.Axis.weight σ H nz) a h hs m (d-1) c) m := by
  intro k X
  let U := Extra.code l σ (Suspension.Axis.weight σ H nz) a h hs m (d-1) c
  have r : Holds (arrange l e) U k X ↔
      Valid l e σ (Suspension.Axis.weight σ H nz) a h hs m (d-1) (X ()) ∧ Pure (X ()) k := by
    rw [Format.represents _ _ _ _ (Extra.consistent l σ (Suspension.Axis.weight σ H nz) a h hs m (d-1) c)]
    constructor
    · rintro ⟨x,p,rfl⟩
      exact ⟨x,p,rfl⟩
    rintro ⟨x,p,f⟩
    exact ⟨x,p,funext fun j => by cases j; exact f⟩
  have law (x : Bool → R → space b m k) :
      Law σ H g nz (μ.act m k) (display b m k) x ↔
        PolynomialEnds l e σ (Suspension.Axis.weight σ H nz) (d-1) (fun c u => (x c u).val) := by
    rw [μ.on_space σ H g nz]
    simp only [PolynomialEnds,shift]
  rw [r]
  constructor
  · intro t
    have f := Total.unpack l e σ (Suspension.Axis.weight σ H nz) a h hs m (d-1) t.1
    obtain ⟨p,q,y,E⟩ := (full l e σ (Suspension.Axis.weight σ H nz) a h hs m ok (d-1) k
      (ends (X ())) (edges (X ()))).mp (by rwa [f])
    refine ⟨fun c u => ⟨_,p c u⟩,fun u => ⟨_,q u⟩,(law _).mpr E,?_,f.symm⟩
    intro v
    funext u
    exact Subtype.ext (congrFun (y v) u)
  rintro ⟨x,y,hx,y0,E⟩
  rw [E,full l e σ (Suspension.Axis.weight σ H nz) a h hs m ok]
  exact ⟨fun c u => (x c u).property,fun u => (y u).property,
    fun v => by rw [y0 v]; rfl,(law _).mp hx⟩


variable [Group J] [Fintype J] (π : G →* J)

def order (c : Bool) (u : R) : Equiv.Perm J :=
  Equiv.mulLeft (π (Suspension.Axis.step g c u))

include ok shift in
theorem target :
    Target μ σ H g nz π (arrange l e)
      (Copies.code l σ (Suspension.Axis.weight σ H nz) a h hs m (d-1) (order g π) c) m := by
  intro k X
  let v := Suspension.Axis.weight σ H nz
  let ρ := order g π
  let Hx (b : Bool) (u : R) (j : J) := ends (X j) b u
  let V (u : R) (j : J) := edges (X j) u
  have read (j : J) :
      ends (Copies.turn ρ X j) = fun b u => Hx b u (ρ b u j) := by
    funext b u I t z
    simp [ends,Hx,Copies.turn,Total.extend]
  have place (j : J) : edges (Copies.turn ρ X j) = fun u => V u j := by
    funext u I t z
    simp [edges,V,Copies.turn]
  have law (x : Bool → R → J → space b m k) :
      Law σ H g nz (Motion.copies π (μ.act m k)) (Motion.panels (display b m k)) x ↔
      ∀ j, PolynomialEnds l e σ v (d-1) (fun c u => (x c u (ρ c u j)).val) := by
    rw [many_law μ σ H g nz π]
    simp only [PolynomialEnds,shift]
    exact ⟨fun p j c => p c j,fun p c j => p j c⟩

  unfold Holds
  rw [Copies.represents l σ v a h hs m (d-1) ρ c e X k]
  constructor
  · intro p
    have eq (j : J) :
        Total.pack (fun b u => Hx b u (ρ b u j)) (fun u => V u j) = Copies.turn ρ X j := by
      rw [← read,← place]
      exact Total.unpack l e σ v a h hs m (d-1) (p j).1
    have t (j : J) := (full l e σ v a h hs m ok (d-1) k
      (fun b u => Hx b u (ρ b u j)) (fun u => V u j)).mp (by rw [eq]; exact p j)
    have b₀ (c u j) : Hx c u j ∈ space b m k := by
      obtain ⟨i,rfl⟩ := (ρ c u).surjective j
      exact (t i).1 c u
    have b₁ (u j) : V u j ∈ space b m (k-1) := (t j).2.1 u
    refine ⟨fun c u j => ⟨_,b₀ c u j⟩,fun u j => ⟨_,b₁ u j⟩,
      (law _).mpr (fun j => (t j).2.2.2),?_,?_⟩
    · intro q
      funext u j
      exact Subtype.ext (congrFun ((t j).2.2.1 q) u)
    have Ex : X = Copies.both Hx V := by
      apply Copies.turn_inj ρ
      funext j
      rw [Copies.turn_both]
      exact (eq j).symm
    exact fun j => congrFun Ex j
  rintro ⟨x,y,p,q,t⟩
  have E : X = Copies.both (fun c u j => (x c u j).val) (fun u j => (y u j).val) := funext t
  intro j
  rw [E,Copies.turn_both,full l e σ v a h hs m ok]
  exact ⟨fun c u => (x c u _).property,fun u => (y u j).property,
    fun e => by rw [q e]; rfl,(law _).mp p j⟩

end FTQC.Recovery.Branch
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

variable [NeZero e] [NeZero g] {J : Type} [Group J] (π : p.Labels e g →* J)

def expanded :=
  Copies.code (suspension p e g) s.axis (s.weights P)
    (Recovery.Walking.scale s.r (levels B f)) (Recovery.Walking.roots s.r)
    (unity s.odd s.aux) (levels B f) (height B - 1)
    (Branch.order (forward p e g) π)
    (Recovery.Walking.consistent s.r (levels B f) (actual p e g)
      (matchRight p e g) (s.grade f))

variable [Fintype J] [∀ i, Fintype (B.model.Letter i)] [Fintype (p.Labels e g)]

omit [NeZero e] [NeZero g] in
theorem expanded_recovery (large : 18 ≤ ν) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (fits : Narrow ν f) :
    (s.expanded e g P f π).system.Solved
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
    (Copies.atlas (suspension p e g) s.axis (s.weights P) a (Branch.order (forward p e g) π))
    (Extra.roots h (unity s.odd s.aux)) m
    (Copies.consistent (suspension p e g) s.axis (s.weights P) a h (unity s.odd s.aux)
      (levels B f) (height B-1) (Branch.order (forward p e g) π) c) (fun i => (d i).1) ?_ (installed p e g big).2
  intro i
  rw [len]
  exact (d i).2

variable [∀ i, Nonempty (Letters B i)]

abbrev onTops := Extra.arrange (suspension p e g) (labelsAt (p:=p) e g)

theorem solo_source :
    Branch.Source (s.motion e g) s.axis P (forward p e g) s.nz (onTops (p:=p) e g)
      (s.raised e g P f) (levels B f) := by
  exact Branch.source (b:=s.upper e g) (G:=p.Labels e g) (suspension p e g) (labelsAt (p:=p) e g) s.axis
    (Recovery.Walking.scale s.r (levels B f)) (Recovery.Walking.roots s.r)
    (unity s.odd s.aux) (levels B f)
    (Recovery.Walking.admissible s.r (levels B f) (actual p e g) (labelsAt (p:=p) e g)
      (matchRight p e g) (s.grade f))
    P (forward p e g) s.nz (s.motion e g) (s.argument e g)
    (Recovery.Walking.consistent s.r (levels B f) (actual p e g)
      (matchRight p e g) (s.grade f))

theorem many_target :
    Branch.Target (s.motion e g) s.axis P (forward p e g) s.nz π (onTops (p:=p) e g)
      (s.expanded e g P f π) (levels B f) := by
  exact Branch.target (b:=s.upper e g) (G:=p.Labels e g) (suspension p e g) (labelsAt (p:=p) e g) s.axis
    (Recovery.Walking.scale s.r (levels B f)) (Recovery.Walking.roots s.r)
    (unity s.odd s.aux) (levels B f)
    (Recovery.Walking.admissible s.r (levels B f) (actual p e g) (labelsAt (p:=p) e g)
      (matchRight p e g) (s.grade f))
    P (forward p e g) s.nz (s.motion e g) (s.argument e g)
    (Recovery.Walking.consistent s.r (levels B f) (actual p e g)
      (matchRight p e g) (s.grade f)) π

theorem visible (k : ℕ) (x : Unit → Scalar.Cube.Data (Fin 4) (Tops p × H p e g) K) :
    Branch.Holds (labelsAt (p:=p) e g) (s.memory e g f) k x ↔
      x () ∈ Scalar.Cube.space (s.upper e g) (levels B f) k := by
  refine Iff.trans ?_ ((Recovery.Walking.describes s.r (levels B f) (actual p e g) (labelsAt (p:=p) e g)
    (matchRight p e g) (s.grade f)).realizes k (x ())).symm
  constructor
  · rintro ⟨y,p,rfl⟩
    exact ⟨y,p,rfl⟩
  rintro ⟨y,p,t⟩
  exact ⟨y,p,funext fun j => by cases j; exact t⟩

theorem shifted (B : Base 5 2 M ν) (f f₁ : Fin 4 → ℕ) :
    levels B (f + f₁) = levels B f + levels B f₁ := by
  funext i
  simp only [levels,Pi.add_apply,add_mul]

theorem many_shifted (f₁ : Fin 4 → ℕ) :
    Branch.Target (s.motion e g) s.axis P (forward p e g) s.nz π (onTops (p:=p) e g)
      (s.expanded e g P (f+f₁) π) (levels B f + levels B f₁) := by
  rw [← shifted]
  exact s.many_target e g P _ π

end FTQC.Walking.Setting
end
end
