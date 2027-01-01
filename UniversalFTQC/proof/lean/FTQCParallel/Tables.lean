module

public import FTQCParallel.Interactions

/-! # Fixed Clifford+T circuits for the two physical interactions

The support is obtained before a logical mask is chosen. Every read
of an exposed position is charged against the same set of tops.
-/

@[expose] public section
noncomputable section
namespace FTQC.Access

open Physical Compiler Matrix
open scoped Classical BigOperators

variable {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype Z] {a b c d : ℕ} (S : Access I Z) (T : Access J Z)

/-- Common adjacency for all masks and controls. -/
def together : Access (I ⊕ J) Z := ⟨Sum.elim S.line T.line⟩

theorem joint (p : S.Cost a b) (q : T.Cost c d) : (S.together T).Cost (a+c) (b+d) := by
  constructor
  · rintro (i|j)
    · exact (p.up i).trans (Nat.le_add_right _ _)
    exact (q.up j).trans (Nat.le_add_left _ _)
  intro z
  have sub : (S.together T).below z ⊆
      ((S.below z).image Sum.inl ∪ (T.below z).image Sum.inr : Finset (I ⊕ J)) := by
    rintro (i|j) h
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (show i ∈ S.below z from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩))
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (show j ∈ T.below z from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans (p.down _)) (Finset.card_image_le.trans (q.down _))))

def triples (z : Z) := S.below z ×ˢ (S.below z ×ˢ S.below z)

def table (p : S.Cost a b) : Table I (I × I × I) (a * (b * (b*b))) where
  terms := Finset.univ.biUnion S.triples
  i := Prod.fst
  j := fun x => x.2.1
  k := fun x => x.2.2
  degree := by
    intro v
    have size (z : Z) : (S.triples z).card ≤ b * (b*b) := by
      simp only [triples,Finset.card_product]
      exact Nat.mul_le_mul (p.down z) (Nat.mul_le_mul (p.down z) (p.down z))
    apply le_trans (b:=((S.above v).biUnion S.triples).card)
    · apply Finset.card_le_card
      rintro ⟨i,j,k⟩ h
      obtain ⟨mem,hit⟩ := Finset.mem_filter.mp h
      obtain ⟨z,_,t⟩ := Finset.mem_biUnion.mp mem
      refine Finset.mem_biUnion.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,t⟩
      have r : i ∈ S.below z ∧ j ∈ S.below z ∧ k ∈ S.below z := by
        simpa only [triples,Finset.mem_product] using t
      simp only [Finset.mem_insert,Finset.mem_singleton] at hit
      rcases hit with rfl|rfl|rfl
      · exact (Finset.mem_filter.mp r.1).2
      · exact (Finset.mem_filter.mp r.2.1).2
      exact (Finset.mem_filter.mp r.2.2).2
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum fun z _ => size z).trans
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (p.up v)

structure Three (F : Word I → Word I → Word I → Bit) : Prop where
  left : ∀ x y z v, F (x+y) z v = F x z v + F y z v
  mid : ∀ x y z v, F x (y+z) v = F x y v + F x z v
  right : ∀ x y z v, F x y (z+v) = F x y z + F x y v

def coefficients (F : Word I → Word I → Word I → Bit) (t : I × I × I) :=
  F (Pi.single t.1 1) (Pi.single t.2.1 1) (Pi.single t.2.2 1)

def Local (F : Word I → Word I → Word I → Bit) :=
  ∀ i j k, coefficients F (i,j,k) ≠ 0 → ∃ z, S.line i z ∧ S.line j z ∧ S.line k z

theorem expand (f : Word I → Bit) (a : ∀ x y, f (x+y) = f x + f y) (w : Word I) :
    ∑ i, f (Pi.single i 1) * w i = f w := by
  have zero : f 0 = 0 := by
    simpa using a 0 0
  let u : Module.Dual Bit (Word I) := {
    toFun := f
    map_add' := a
    map_smul' := by
      intro b x
      rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) b with rfl|rfl <;> simp [zero] }
  exact pair_dual u w

theorem Three.diagonal {F : Word I → Word I → Word I → Bit} (lin : Three F) (x : Word I) :
    ∑ i : I × I × I, coefficients F i * (x i.1 * x i.2.1 * x i.2.2) = F x x x := by
  rw [Fintype.sum_prod_type,← expand (fun i => F i x x) (fun _ _ => lin.left _ _ _ _) x]
  refine Finset.sum_congr rfl ?_
  intro i _
  let u : Word I := Pi.single i 1
  change ∑ jk : I × I, coefficients F (i,jk) * _ = F u x x * x i
  rw [Fintype.sum_prod_type,← expand (fun j => F u j x) (fun _ _ => lin.mid _ _ _ _) x,
    Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  let v : Word I := Pi.single j 1
  change ∑ k, coefficients F (i,j,k) * _ = F u v x * x j * x i
  rw [← expand (fun k => F u v k) (fun _ _ => lin.right _ _ _ _) x,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [coefficients,u,v]
  ring

theorem phase (p : S.Cost a b) {F : Word I → Word I → Word I → Bit} (lin : Three F)
    (small : S.Local F) (x : Word I) :
    (S.table p).phase (coefficients F) x = F x x x := by
  rw [← lin.diagonal]
  apply Finset.sum_subset (Finset.subset_univ _)
  rintro ⟨i,j,k⟩ _ miss
  suffices h : coefficients F (i,j,k) = 0 by rw [h,zero_mul]
  by_contra nonzero
  obtain ⟨z,r,s,t⟩ := small i j k nonzero
  exact miss (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,by
    simp only [triples,Finset.mem_product,below,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨r,s,t⟩⟩)

def depth (a b : ℕ) := (3 * (a * (b * (b*b))) + 1) * 71

/-- The hardware and the depth are common to the full parameter
family. Its cardinality need not be bounded. -/
theorem pattern (p : S.Cost a b) {T : Type} (F : T → Word I → Word I → Word I → Bit)
    (lin : ∀ t, Three (F t)) (small : ∀ t, S.Local (F t)) :
    Pattern (depth a b) (fun t => diagonal fun x => sgn (F t x x x)) := by
  have bound : a * (b * (b*b)) * 3 ≤ depth a b := by unfold depth; omega
  refine ⟨(S.table p).graph,?_,?_⟩
  · exact fun v => ((S.table p).fixed v).trans bound
  intro H h t
  have q := (S.table p).compile h (coefficients (F t))
  simp only [phase S p (lin t) (small t)] at q
  exact q

/-- Bilinear signs use the same circuit family with the second
argument repeated at a bit. This avoids an ancilla for a constant
input to each term. -/
theorem masked (p : S.Cost a b) {T : Type} (F : T → Word I → Word I → Bit)
    (left : ∀ t x y z, F t (x+y) z = F t x z + F t y z)
    (right : ∀ t x y z, F t x (y+z) = F t x y + F t x z)
    (small : ∀ t i j, F t (Pi.single i 1) (Pi.single j 1) ≠ 0 → S.Adjacent S i j) :
    Pattern (depth a b) (fun t => diagonal fun x => sgn (F t x x)) := by
  let G (t : T) (x y z : Word I) := F t x (y*z)
  have lin (t : T) : Three (G t) :=
    ⟨fun _ _ _ _ => left _ _ _ _,by intros; dsimp [G]; rw [add_mul,right],
      by intros; dsimp [G]; rw [mul_add,right]⟩
  have sparse (t : T) : S.Local (G t) := by
    intro i j k h
    change F t (Pi.single i 1) (Pi.single j 1 * Pi.single k 1) ≠ 0 at h
    by_cases e : j = k
    · subst k
      have eq : (Pi.single j (1 : Bit) : Word I) * Pi.single j 1 = Pi.single j 1 := by
        ext v
        simp [Pi.single_apply]
      rw [eq] at h
      obtain ⟨z,r,s⟩ := small _ _ _ h
      exact ⟨z,r,s,s⟩
    have off : (Pi.single j (1 : Bit) : Word I) * Pi.single k 1 = 0 := by
      ext v
      by_cases f : v = j
      · subst v
        simp [e]
      simp [f]
    have zero : F t (Pi.single i 1) 0 = 0 := by
      simpa using right t (Pi.single i 1) 0 0
    exact (h (by rw [off,zero])).elim
  have sq (x : Word I) : x*x=x := funext fun i =>
    (show ∀ v : Bit, v*v=v by decide) (x i)
  simpa only [G,sq] using S.pattern p G lin sparse

variable {K L D : Type} [Field K] [Algebra Bit K] {X : Word I → L → Scalar.Cube.Data D Z K}
    {Y : Word J → L → Scalar.Cube.Data D Z K}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype Z] [Field K] [Algebra Bit K] in
theorem on_left (h : S.Controls X) :
    (S.together T).Controls (fun w => X (w ∘ Sum.inl)) := by
  intro x y z e
  exact h _ _ _ (fun i hi => e (.inl i) hi)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype Z] [Field K] [Algebra Bit K] in
theorem on_right (h : T.Controls Y) :
    (S.together T).Controls (fun w => Y (w ∘ Sum.inr)) := by
  intro x y z e
  exact h _ _ _ (fun i hi => e (.inr i) hi)

def fst (I J : Type) : Check (I ⊕ J) I where
  toFun x := x ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def snd (I J : Type) : Check (I ⊕ J) J where
  toFun x := x ∘ Sum.inr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FTQC.Access
end
end

@[expose] public section
noncomputable section
namespace FTQC.Scalar.Cube

open Physical Compiler Matrix
open scoped Classical BigOperators
variable {D K G L V Z H X : Type} [Field K] [Algebra Bit K] [DecidableEq D] [Fintype D]
    [Fintype Z] [Fintype H] [Fintype G]
    {A : D → Type} [∀ i, Fintype (A i)] {u : Book K (Z × H) G A}
    {d a : ℕ} {B : K ≃ₗ[Bit] Word (Fin d)}
    (cut : Module.Dual Bit K) (R : Layout u (u.scalar a) 0 B) [Fintype L]

theorem form_left (x y z : L → Data D (Z × H) K) (v : Word (L × R.positions)) :
    form cut R (x+y) z v = form cut R x z v + form cut R y z v := by
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,map_add,
    Finset.sum_add_distrib]

variable [Fintype X] [DecidableEq X] (T : Access X (Z × H))
    (x y : Word X →ₗ[Bit] L → Data D (Z × H) K)
    (first : T.Controls x) (second : T.Controls y)

include first second in
omit [Fintype X] in
theorem share (v : Word (L × R.positions)) (i j : X)
    (h : form cut R (x (Pi.single i 1)) (y (Pi.single j 1)) v ≠ 0) :
    ∃ z, T.line i z ∧ T.line j z ∧ ∃ l, ¬ Agrees z (sample R l v) 0 := by
  rw [sum_form] at h
  obtain ⟨l,_,p⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨z,_,q⟩ := Finset.exists_ne_zero_of_sum_ne_zero p
  refine ⟨z,?_,?_,l,?_⟩
  · by_contra off
    have e : Agrees z (x (Pi.single i 1) l) 0 := T.silent (v:=x) first i off l
    rw [at_eq (fun _ _ => rfl) e (fun _ _ => rfl)] at q
    simp [localTerm] at q
  · by_contra off
    have e : Agrees z (y (Pi.single j 1) l) 0 := T.silent (v:=y) second j off l
    rw [at_eq (fun _ _ => rfl) (fun _ _ => rfl) e] at q
    simp [localTerm] at q
  intro m
  rw [at_zero m,map_zero] at q
  exact q rfl

variable {c r : ℕ}

include first second in
theorem fixed (p : T.Cost c r) :
    Pattern (Access.depth c r) (fun v : Word (L × R.positions) =>
      Matrix.diagonal fun w => sgn (form cut R (x w) (y w) v)) := by
  refine T.masked p (fun v i j => form cut R (x i) (y j) v) ?_ ?_ ?_
  · intros; rw [map_add,form_left]
  · intros; rw [map_add,form_add]
  intro v i j h
  obtain ⟨z,m,n,_⟩ := share cut R T x y first second v i j h
  exact ⟨z,m,n⟩

include first second in
theorem controlled (Q : Check X (L × R.positions))
    (ctrl : T.Controls (fun w l => sample R l (Q w))) (p : T.Cost c r) :
    Pattern (Access.depth c r) (fun _ : Unit =>
      Matrix.diagonal fun w => sgn (form cut R (x w) (y w) (Q w))) := by
  let F (_ : Unit) (i j k : Word X) := form cut R (x i) (y j) (Q k)
  refine T.pattern p F (fun _ => ⟨?_,?_,?_⟩) ?_
  · intros; dsimp only [F]; rw [map_add,form_left]
  · intros; dsimp only [F]; rw [map_add,form_add]
  · intros; dsimp only [F]; rw [map_add,map_add]
  intro t i j k nz
  obtain ⟨z,m,n,l,h⟩ := share cut R T x y first second (Q (Pi.single k 1)) i j nz
  refine ⟨z,m,n,?_⟩
  by_contra off
  apply h
  intro f t
  have e := ctrl (Pi.single k 1) 0 z
    (fun i hi => Pi.single_eq_of_ne (fun d : i=k => off (d ▸ hi)) _) l f t
  dsimp only at e
  rw [map_zero,map_zero] at e
  exact e

end FTQC.Scalar.Cube
end
end

@[expose] public section
noncomputable section
namespace FTQC.Physical.WordBlock

open Compiler Matrix
open scoped Classical BigOperators
variable {I J L S T Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] {D C R d : ℕ}
    (s : WordBlock I L D C R) (t : WordBlock J S D C R)

theorem signs {f : T → Word I → Bit}
    (p : Pattern d (fun z => diagonal fun x => sgn (f z x)))
    (F : Z → Word L → Bit) (u : Z → T)
    (agrees : ∀ z x v, x + s.code.rep v ∈ s.code.shifts → f (u z) x = F z v) :
    s.bay.Signs (4*D+d+1) s.area F := by
  obtain ⟨G,c,h⟩ := p
  apply Bay.Family.local_run (V:=fun z => diagonal fun x => sgn (f (u z) x))
    ⟨G,c,fun H inc z => h H inc (u z)⟩
  intro z
  rw [s.flat]
  exact s.code.descends _ _ (fun x v e => congrArg sgn (agrees z x v e))

theorem couples {f : T → Word (I ⊕ J) → Bit}
    (p : Pattern d (fun z => diagonal fun x => sgn (f z x)))
    (F : Z → Word L × Word S → Bit) (u : Z → T)
    (agrees : ∀ z x v w, (x ∘ Sum.inl) + s.code.rep v ∈ s.code.shifts →
      (x ∘ Sum.inr) + t.code.rep w ∈ t.code.shifts → f (u z) x = F z (v,w)) :
    (s.bay.pair t.bay).Signs (4*D+d+1) (s.bay.pair t.bay).area F := by
  obtain ⟨G,c,h⟩ := p
  apply Bay.Family.local_run (V:=fun z => diagonal fun x => sgn (f (u z) x))
    ⟨G,c,fun H inc z => h H inc (u z)⟩
  intro z
  ext x ⟨v,w⟩
  rw [diagonal_mul,mul_diagonal,Bay.flat_pair,s.flat,t.flat]
  by_cases i : (x ∘ Sum.inl) + s.code.rep v ∈ s.code.shifts
  · by_cases j : (x ∘ Sum.inr) + t.code.rep w ∈ t.code.shifts
    · rw [agrees z x v w i j,mul_comm]
    simp [CSS.encode,j]
  simp [CSS.encode,i]

end FTQC.Physical.WordBlock
end
end

@[expose] public section
noncomputable section
namespace FTQC.Walking.Setting
open Geometry Geometry.Walk Lines Recovery Chambers Physical Scalar Scalar.Cube
open scoped Classical BigOperators
attribute [local instance] finite binary dirFin labelFin faceFin

variable {M ν : ℕ} {B : Base 5 2 M ν} {p : B.Stationary}
    {K : Type} [Field K] [CharP K 2] (s : Setting p K) (e g : ℕ)
    [Algebra Bit K] [NeZero e] [NeZero g]
    [∀ i, Fintype (B.model.Letter i)] [Fintype (p.Labels e g)]
    [∀ i, Nonempty (Letters B i)] {d : ℕ} (F : K ≃ₗ[Bit] Word (Fin d))

namespace Assembly
open Compiler Matrix
variable {s e g F} [Fintype (Fixed p)] [Fintype (H p e g)] {large : 18 ≤ ν}
    {I : Finset (Fin 4)} [Fintype (s.Tests large I)]
    {cut : Module.Dual Bit K} {D C R u : ℕ} (b : s.Assembly e g large I F cut D C R u)

abbrev inspect (s : Setting p K) (e g : ℕ) [NeZero e] [NeZero g] [Fintype (p.Labels e g)]
    (large : 18 ≤ ν) (I : Finset (Fin 4)) (d : ℕ) :=
  (s.watch e g (Book.base (2^ν) I) 8 (s.Index large I) d).together
    (s.watch e g (Book.start (2^ν) I) 8 (s.Index large I) d)

abbrev c₀ (B : Base 5 2 M ν) [∀ i, Fintype (B.model.Letter i)] := Recovery.cap (directions B)
abbrev r₀ (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4)) [Fintype (s.Tests large I)]
    (d : ℕ) := below B (Fintype.card (s.Index large I)) d

def pos := ((b.a.first F 8).view).comp (Access.fst _ (s.Last e g large I 8 d))
def neg := ((b.a.last F 8).view).comp (Access.snd (s.First e g large I 8 d) _)

theorem front_at : (inspect s e g large I d).Controls b.pos :=
  Access.on_left _ _ (s.watches e g F (Book.base (2^ν) I) 8 (original p))

theorem back_at : (inspect s e g large I d).Controls b.neg :=
  Access.on_right _ _ (s.watches e g F (Book.start (2^ν) I) 8 (original p))

omit [Algebra Bit K] [∀ i, Nonempty (Letters B i)] in
theorem cost :
    (inspect s e g large I d).Cost (c₀ B+c₀ B) (r₀ s large I d+r₀ s large I d) :=
  Access.joint _ _
    (s.watch_cost e g (J:=s.Index large I) (d:=d) (Book.base (2^ν) I) 8)
    (s.watch_cost e g (J:=s.Index large I) (d:=d) (Book.start (2^ν) I) 8)

abbrev l₁ (c r : ℕ) := Access.depth (c+c) (r+r)
abbrev l₂ (c r : ℕ) := Access.depth ((c+c)+(c+c)) ((r+r)+(r+r))
abbrev l₃ (c r : ℕ) := Access.depth ((c+c)+c) ((r+r)+r)

abbrev decode := b.input.names.toWord.symm
abbrev result := b.target.names.toWord.symm

def product (x : Word (Fin b.input.n) × Word (Fin b.input.n)) : s.Sections e g 16 :=
  times (S:=(s.upper e g).sheet) (m:=8) (n:=8) (b.decode x.1) (b.decode x.2)

def pairWith (x : Word (Fin b.input.n) × Word (Fin b.target.n)) : s.Sections e g 24 :=
  times (S:=(s.upper e g).sheet) (m:=8) (n:=16) (b.decode x.1) (b.result x.2)

theorem square :
    b.input.block.bay.Signs (4*D+l₁ (c₀ B) (r₀ s large I d)+1) b.input.block.area
      (fun f : Module.Dual Bit (s.Sections e g 16) => fun x => f (b.product (x,x))) := by
  have p := Scalar.Cube.fixed cut b.U (inspect s e g large I d) b.pos b.neg
    b.front_at b.back_at (cost (s:=s) (e:=e) (g:=g) (I:=I) (large:=large) (d:=d))
  refine @WordBlock.signs (Sites s e g large I d) (Fin b.input.n)
    (Word (s.Tests large I × b.U.positions)) (Module.Dual Bit (s.Sections e g 16))
    _ _ _ _ D C R (l₁ (c₀ B) (r₀ s large I d)) b.input.block
    (fun v x => form cut b.U (b.front x) (b.back x) v) p
    (fun f : Module.Dual Bit (s.Sections e g 16) => fun x => f (b.product (x,x)))
    (fun f => tuple b.U (s.Tests large I) (Function.surjInv b.erases f)) ?_
  intro f x v hx
  rw [b.erase x x v v hx hx,Function.surjInv_eq b.erases]
  rfl

abbrev watch₂ (s : Setting p K) (e g : ℕ) [NeZero e] [NeZero g] [Fintype (p.Labels e g)]
    (large : 18 ≤ ν) (I : Finset (Fin 4)) (d : ℕ) :=
  (inspect s e g large I d).together (inspect s e g large I d)

def pos₂ := b.pos.comp (Access.fst _ (Sites s e g large I d))
def neg₂ := b.neg.comp (Access.snd (Sites s e g large I d) _)

omit [Algebra Bit K] [∀ i, Nonempty (Letters B i)] in
theorem cost₂ : (watch₂ s e g large I d).Cost
    ((c₀ B+c₀ B)+(c₀ B+c₀ B)) ((r₀ s large I d+r₀ s large I d)+(r₀ s large I d+r₀ s large I d)) :=
  let p := cost (s:=s) (e:=e) (g:=g) (I:=I) (large:=large) (d:=d)
  Access.joint _ _ p p

theorem coupling :
    (b.input.block.bay.pair b.input.block.bay).Signs
      (4*D+l₂ (c₀ B) (r₀ s large I d)+1) (b.input.block.bay.pair b.input.block.bay).area
      (fun f : Module.Dual Bit (s.Sections e g 16) => fun x => f (b.product x)) := by
  let T := inspect s e g large I d
  have p := Scalar.Cube.fixed cut b.U (T.together T) b.pos₂ b.neg₂
    (T.on_left T (X:=b.pos) b.front_at) (T.on_right T (Y:=b.neg) b.back_at)
    (cost₂ (s:=s) (e:=e) (g:=g) (I:=I) (large:=large) (d:=d))
  refine @WordBlock.couples (Sites s e g large I d) (Sites s e g large I d) (Fin b.input.n) (Fin b.input.n)
    (Word (s.Tests large I × b.U.positions)) (Module.Dual Bit (s.Sections e g 16))
    _ _ _ _ _ _ _ _ D C R (l₂ (c₀ B) (r₀ s large I d)) b.input.block b.input.block
    (fun v x => form cut b.U (b.front (x ∘ Sum.inl)) (b.back (x ∘ Sum.inr)) v) p
    (fun f : Module.Dual Bit (s.Sections e g 16) => fun x => f (b.product x))
    (fun f => tuple b.U (s.Tests large I) (Function.surjInv b.erases f)) ?_
  intro f x v w hx hy
  rw [b.erase _ _ v w hx hy,Function.surjInv_eq b.erases]
  rfl

theorem finishing :
    (b.input.block.bay.pair b.target.block.bay).Signs
      (4*D+l₃ (c₀ B) (r₀ s large I d)+1) (b.input.block.bay.pair b.target.block.bay).area
      (fun f : Module.Dual Bit (s.Sections e g 24) => fun x => f (b.pairWith x)) := by
  let T := inspect s e g large I d
  let N := s.watch e g (Book.start (2^ν) I) 16 (s.Index large I) d
  let x := b.pos.comp (Access.fst _ (s.Last e g large I 16 d))
  let y := (b.a.last F 16).view.comp (Access.snd (Sites s e g large I d) _)
  have p := Scalar.Cube.fixed cut b.V (T.together N) x y
    (T.on_left N (X:=b.pos) b.front_at)
    (T.on_right N (Y:=(b.a.last F 16).view)
      (s.watches e g F (Book.start (2^ν) I) 16 (original p)))
    (T.joint N (cost (s:=s) (e:=e) (g:=g) (I:=I) (large:=large) (d:=d))
      (s.watch_cost e g (J:=s.Index large I) (d:=d) (Book.start (2^ν) I) 16))
  refine @WordBlock.couples (Sites s e g large I d) (s.Last e g large I 16 d) (Fin b.input.n) (Fin b.target.n)
    (Word (s.Tests large I × b.V.positions)) (Module.Dual Bit (s.Sections e g 24))
    _ _ _ _ _ _ _ _ D C R (l₃ (c₀ B) (r₀ s large I d)) b.input.block b.target.block
    (fun v z => form cut b.V (b.front (z ∘ Sum.inl)) ((b.a.last F 16).view (z ∘ Sum.inr)) v)
    p (fun f : Module.Dual Bit (s.Sections e g 24) => fun x => f (b.pairWith x))
    (fun f => tuple b.V (s.Tests large I) (Function.surjInv b.caps f)) ?_
  intro f z v w hx hy
  rw [b.cap _ _ v w hx hy,Function.surjInv_eq b.caps]
  rfl


abbrev DualSites (s : Setting p K) (e g : ℕ) [NeZero e] [NeZero g] [Fintype (p.Labels e g)]
    (large : 18 ≤ ν) (I : Finset (Fin 4)) (d : ℕ) :=
  Sites s e g large I d ⊕ Sites s e g large I d

abbrev Raw := s.Tests large I × b.U.positions

def bit (x : Word (DualSites s e g large I d)) :=
  form cut b.U (b.pos₂ x) (b.neg₂ x)

abbrev control := (Marks.access (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g) b.U).copies
  (s.Tests large I)

abbrev tracks (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d : ℕ) := Fintype.card (s.Tests large I) * Marks.cost (Letters B) d

abbrev visits (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d : ℕ) :=
  let r := r₀ s large I d
  Marks.reach (Letters B) * ((r+r)+(r+r))

abbrev levels₃ (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d : ℕ) :=
  let r := r₀ s large I d
  let c := c₀ B
  Access.depth (Marks.reach (Letters B) + ((c+c)+(c+c)))
    (tracks s large I d + ((r+r)+(r+r)))

theorem raw_cost : b.control.Cost (Marks.reach (Letters B)) (tracks s large I d) :=
  Access.copies_cost _ _ (Marks.access_cost (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g) b.U)

theorem raw_read : b.control.Controls (fun v i => sample b.U i v) :=
  Marks.control_sample (r:=s.marks) (T:=right p e g) (h:=labelsAt (p:=p) e g) (s.Tests large I) b.U

variable [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions]

def affected : Scalar.Fourier.Touch b.bit (visits s large I d) :=
  let T := inspect s e g large I d
  touch cut b.U b.control (T.together T) b.raw_cost
    (cost₂ (s:=s) (e:=e) (g:=g) (I:=I) (large:=large) (d:=d))
    b.pos₂ b.neg₂ b.raw_read
    (T.on_left T (X:=b.pos) b.front_at) (T.on_right T (Y:=b.neg) b.back_at)

theorem circuit :
    Pattern (levels₃ s large I d) (fun _ : Unit =>
      Matrix.diagonal fun x : Word (b.Raw ⊕ DualSites s e g large I d) =>
        sgn (b.bit (x ∘ Sum.inr) (x ∘ Sum.inl))) := by
  let T := inspect s e g large I d
  let N := T.together T
  let π := Access.snd b.Raw (DualSites s e g large I d)
  have adj : (fun x y : Word (b.Raw ⊕ DualSites s e g large I d) => Classical.propDecidable (x=y)) =
      (fun x y => Fintype.decidablePiFintype x y) := Subsingleton.elim _ _
  rw [adj]
  exact controlled cut b.U (b.control.together N) (b.pos₂.comp π) (b.neg₂.comp π)
    (b.control.on_right N (Y:=b.pos₂) (T.on_left T (X:=b.pos) b.front_at))
    (b.control.on_right N (Y:=b.neg₂) (T.on_right T (Y:=b.neg) b.back_at))
    (Access.fst _ _) (b.control.on_left N (X:=fun v l => sample b.U l v) b.raw_read)
    (b.control.joint N b.raw_cost (cost₂ (s:=s) (e:=e) (g:=g) (I:=I) (large:=large) (d:=d)))


omit [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions] in
theorem frozen :
    Pattern (l₂ (c₀ B) (r₀ s large I d)) (fun z : Word b.Raw =>
      Matrix.diagonal fun x => sgn (b.bit x z)) := by
  let T := inspect s e g large I d
  have adj : (fun x y : Word (DualSites s e g large I d) => Classical.propDecidable (x=y)) =
      (fun x y => Fintype.decidablePiFintype x y) := Subsingleton.elim _ _
  rw [adj]
  exact Scalar.Cube.fixed cut b.U (T.together T) b.pos₂ b.neg₂
    (T.on_left T (X:=b.pos) b.front_at) (T.on_right T (Y:=b.neg) b.back_at)
    (cost₂ (s:=s) (e:=e) (g:=g) (I:=I) (large:=large) (d:=d))

abbrev inputsBay := b.input.block.bay.pair b.input.block.bay

omit [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions] in
theorem matching (x : Word (DualSites s e g large I d))
    (v : Word (Fin b.input.n) × Word (Fin b.input.n)) (hx : b.inputsBay.flat x v ≠ 0)
    (W : s.Tests large I → s.Sections e g 24) :
    b.bit x ((charts b.U b.U' (s.Tests large I)).send W) = b.P.erase W (b.product v) := by
  rw [inputsBay,Bay.flat_pair,b.input.block.flat] at hx
  have a := left_ne_zero_of_mul hx
  have d₁ := right_ne_zero_of_mul hx
  refine b.erase (x ∘ Sum.inl) (x ∘ Sum.inr) v.1 v.2 ?_ ?_ W
  · by_contra i
    simp [CSS.encode,i] at a
  by_contra i
  simp [CSS.encode,i] at d₁

omit [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions] in
theorem images : b.target.block.code.words = b.register.code.words := by
  ext z
  constructor
  · intro h
    obtain ⟨v,r⟩ := b.target.block.code.onto z h
    have a := (b.outputs v z).mp r
    have w := b.register.code.words.add_mem (b.register.code.sub a)
      (b.register.code.word (b.result v))
    change z + b.register.place (b.result v) + b.register.place (b.result v) ∈ _ at w
    rwa [add_twice] at w
  intro h
  obtain ⟨v,r⟩ := b.register.code.onto z h
  let t := b.target.names.toWord v
  have l : z + b.target.block.code.rep t ∈ b.target.block.code.shifts := by
    rw [b.outputs]
    dsimp only [t]
    rw [LinearEquiv.symm_apply_apply]
    exact r
  have w := b.target.block.code.words.add_mem (b.target.block.code.sub l) (b.target.block.code.word t)
  rwa [add_twice] at w

omit [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions] in
theorem encoded (z : Word (s.Last e g large I 16 d)) (x : s.Sections e g 16) :
    b.target.block.bay.flat z (b.target.names.toWord x) = b.register.code.encode z x := by
  rw [b.target.block.flat]
  have h := b.target.names.agrees z x
  rw [b.period] at h
  have eq : b.target.block.code.norm = b.register.code.norm := by
    unfold CSS.norm
    rw [b.period]
    rfl
  simp only [CSS.encode,of_apply,eq,b.period,h]
  rfl

omit [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions] in
theorem initial :
    ∃ α : ℂ, ∀ z, (b.target.block.bay.flat * CSS.basis (Fin b.target.n) true) z 0 =
      α * b.register.image z () := by
  obtain ⟨γ,_,law⟩ := b.target.block.add.prepare true
  refine ⟨γ / amp (Fintype.card b.register.code.words),?_⟩
  intro z
  have h := law z
  rw [ite_eq_left rfl,b.images] at h
  rw [b.target.block.flat,h]
  simp only [CSS.ketOn,Scalar.Register.image,of_apply]
  split
  · rw [mul_one,div_mul_cancel₀ _ (amp_ne Fintype.card_pos)]
  simp


/-- Common cap for the column, row and control footprints of one
product. None of the summands depends on a report or a mask. -/
abbrev effort (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4)) [Fintype (s.Tests large I)]
    (d : ℕ) :=
  Catalogue.paying B (Fintype.card (s.Index large I)) d +
  Catalogue.returning B (Fintype.card (s.Tests large I)) d + visits s large I d

theorem spreads :
    Check.Spread b.register.addRaw (effort s large I d) ∧
      Check.Spread (Check.trans b.register.addRaw) (effort s large I d) := by
  have both {X Y : Type} [Fintype X] [Fintype Y] {j k : ℕ}
      (a : ℕ) {f : Check X Y} {p q : DecidableEq X}
      (h : Check.Spread f j ∧ Check.Spread (@Check.trans X Y _ p f) k) :
      Check.Spread f (j+k+a) ∧ Check.Spread (@Check.trans X Y _ q f) (j+k+a) := by
    cases Subsingleton.elim p q
    exact ⟨fun x => (h.1 x).trans (Nat.mul_le_mul_right _ (by omega)),
      fun x => (h.2 x).trans (Nat.mul_le_mul_right _ (by omega))⟩
  have t := b.a.costs F cut b.U
  exact both (j:=Catalogue.paying B (Fintype.card (s.Index large I)) d)
    (k:=Catalogue.returning B (Fintype.card (s.Tests large I)) d)
    (f:=rawAdd (s.scale large) cut b.U (b.a.last F 16)) (visits s large I d) t

def touches : Scalar.Fourier.Touch b.bit (effort s large I d) := by
  have widen {k : ℕ} (n : ℕ) (h : Scalar.Fourier.Touch b.bit k) :
      Scalar.Fourier.Touch b.bit (n+k) :=
    ⟨h.support,fun i => (h.bound i).trans (Nat.le_add_left _ n),h.same⟩
  exact widen (Catalogue.paying B (Fintype.card (s.Index large I)) d +
    Catalogue.returning B (Fintype.card (s.Tests large I)) d) b.affected

end Assembly

end FTQC.Walking.Setting
end
end
