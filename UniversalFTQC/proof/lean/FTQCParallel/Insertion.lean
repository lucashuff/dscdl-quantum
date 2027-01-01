module

public import FTQCParallel.Supply
public import FTQCParallel.Complement

/-! # The suspension image on the actual endpoint tests

The left rows are tested in the same array coordinates used by
the recovery matrix. We use a linear retraction of the display only
to prove existence of polynomial coefficients. The hardware needs
neither the retraction nor the pivot inverse.
-/

@[expose] public section
noncomputable section
namespace FTQC.Suspension.Axis

open Polynomial
open scoped Classical BigOperators

variable {K R G J M Z : Type} [Field K] [Group G] [Group J] [AddCommGroup M] [Module K M]
  {s : Finset K} {a : ℕ} (σ : R ≃ ↥s)

def nodes : R ↪ K := ⟨fun r => (σ r).val,fun _ _ e => σ.injective (Subtype.ext e)⟩

/-- Recover a polynomial list in a subspace from the tests on
its individual displayed entries. The coordinates may be redundant. -/
theorem coefficients (nz : ∀ r, (σ r).val ≠ 0)
    (pos : 0 < a) (d : M →ₗ[K] Z → K) (faithful : Function.Injective d)
    (x : R → M) (h : ∀ z, Recovery.Extra.Test σ (a-1)
      (fun r => (σ r).val * d (x r) z)) :
    ∃ c : Fin a → M, ∀ r, x r = ∑ i, eval a (nodes σ) r i • c i := by
  choose p hp eq using h
  let C (i : Fin a) := fun z => (p z).coeff i
  refine ⟨fun i => d.leftInverse (C i),fun r => ?_⟩
  have f : d (x r) = ∑ i, eval a (nodes σ) r i • C i := by
    funext z
    have g := mul_left_cancel₀ (nz r) (eq z r)
    rw [g,eval_eq_sum_range' (show (p z).natDegree < a by have := hp z; omega),
      Finset.sum_apply,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simpa only [d.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr faithful),map_sum,map_smul]
    using congrArg d.leftInverse f

variable {r : R → J} (P : Plan (nodes σ) r a a) (g : R → G)

def factor (b : Bool) (u : R) : Kˣ := if b then mult P.pick P.u u else 1

def weight (nz : ∀ u, (σ u).val ≠ 0) (b : Bool) (u : R) : Kˣ :=
  Units.mk0 (σ u).val (nz u) / factor σ P b u

def step (b : Bool) (u : R) := if b then g u else 1

def Law (nz : ∀ u, (σ u).val ≠ 0) (ρ : Action K G M)
    (d : M →ₗ[K] Z → K) (x : Bool → R → M) : Prop :=
  ∀ b z, Recovery.Extra.Test σ (a-1)
    (fun u => (weight σ P nz b u : K) * d (ρ (step g b u)⁻¹ (x b u)) z)

variable (nz : ∀ u, (σ u).val ≠ 0) (ρ : Action K G M) (d : M →ₗ[K] Z → K)

theorem zero : Law σ P g nz ρ d 0 := by
  intro b z
  exact ⟨0,by simp,by simp⟩

theorem side (pos : 0 < a) (fd : Function.Injective d) {x : Bool → R → M}
    (h : Law σ P g nz ρ d x) (b : Bool) :
    ∃ c : Fin a → M, ∀ u, x b u =
      ∑ i, ((factor σ P b u : K) * eval a (nodes σ) u i) • ρ (step g b u) (c i) := by
  let y (u) := (↑(factor σ P b u)⁻¹ : K) • ρ (step g b u)⁻¹ (x b u)
  obtain ⟨c,hc⟩ := coefficients σ nz pos d fd y (fun z => by
    simpa only [y,weight,div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val,
      Units.val_mk0,map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc] using h b z)
  refine ⟨c,fun u => ?_⟩
  have f := congrArg (fun v => (factor σ P b u : K) • ρ (step g b u) v) (hc u)
  simpa only [y,map_smul,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,
    Module.End.one_apply,smul_smul,Units.mul_inv,one_smul,map_sum,Finset.smul_sum] using f

def allRows (ρ : Action K G M) :=
  rows (matrix (nodes σ) P.pick P.u) (labels g) ρ

theorem two (pos : 0 < a) (fd : Function.Injective d) {x : Bool → R → M}
    (h : Law σ P g nz ρ d x) :
    ∃ c, x false + x true = allRows σ P g ρ c := by
  obtain ⟨f,hf⟩ := side σ P g nz ρ d pos fd h false
  obtain ⟨v,hv⟩ := side σ P g nz ρ d pos fd h true
  refine ⟨Sum.elim f v,?_⟩
  funext u
  rw [Pi.add_apply,hf,hv,allRows,apply_rows,Fintype.sum_sum_type]
  simp only [matrix,labels,step,factor,Bool.false_eq_true,ite_false,Units.val_one,
    one_mul,ite_true,Sum.elim_inl,Sum.elim_inr]


section Joint

variable {X Y W N D E U V : Type}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup W] [Module K W] [AddCommGroup N] [Module K N]
    [AddCommGroup D] [Module K D] [AddCommGroup E] [Module K E]
    (A : X →ₗ[K] Y) (B : Y →ₗ[K] D) (f : X →ₗ[K] N) (L : W →ₗ[K] N)
    (next : Y →ₗ[K] E) (out : N →ₗ[K] E)
    (τ : Action K G Y) (η : Action K G N) (readY : Y →ₗ[K] U → K) (readN : N →ₗ[K] V → K)

/-- The four components of the actual triangle, tested on
endpoint values. The same edge list y must account for every
component of the target. -/
def Hit (z : N) :=
  ∃ (x : Bool → R → Y) (y : R → X) (v : Bool → R → N) (w : R → W),
    Law σ P g nz τ readY x ∧ Law σ P g nz η readN v ∧
    (∀ b u, B (x b u) = 0) ∧
    (fun u => A (y u)) = x false + x true ∧
    (∀ b u, next (x b u) = out (v b u)) ∧
    single (K:=K) P.t z = (fun u => f (y u)) + (v false + v true) + (fun u => L (w u))

variable [Finite X] [Finite Y] [Finite W] [Finite N]
    (α : Action K G X) (β : Action K G W)

theorem joint (pos : 0 < a) (hd : Function.Injective readY) (he : Function.Injective readN)
    (u : Universal (matrix (nodes σ) P.pick P.u) (labels g) P.pick)
    (hA : ∀ a x, A (α a x) = τ a (A x))
    (hf : ∀ a x, f (α a x) = η a (f x))
    (hL : ∀ a x, L (β a x) = η a (L x)) (z : N) :
    Hit σ P g nz A B f L next out τ η readY readN z ↔ Image.Classes A f L z := by
  constructor
  · rintro ⟨x,y,v,w,hx,hv,_,cl,_,read⟩
    obtain ⟨c,hc⟩ := two σ P g nz τ readY pos hd hx
    obtain ⟨d,hd'⟩ := two σ P g nz η readN pos he hv
    apply Image.extract A (0 : Y →ₗ[K] Y) f L _ _ P.t τ η (0 : Y →ₗ[K] Y) 0
      α β u P.free hA hf hL z
    exact ⟨c,y,d,w,by simp,cl.trans hc,by simp,by rw [hd'] at read; exact read⟩
  rintro ⟨x,hx,w,rfl⟩
  refine ⟨0,single (K:=K) P.t x,0,single (K:=K) P.t w,zero σ P g nz τ readY,zero σ P g nz η readN,?_,?_,?_,?_⟩
  · simp
  · rw [← single_comp,hx,map_zero]; simp
  · simp
  rw [map_add,single_comp _ _ f,single_comp _ _ L]
  simp

end Joint

end FTQC.Suspension.Axis
end
end

/-! ## The left action on unreduced cochains -/

@[expose] public section
noncomputable section
namespace FTQC.Scalar.Cube
open Chambers Density Suspension
open scoped Classical BigOperators

variable {K G D Z : Type} [Field K] [Group G] [Fintype D] [DecidableEq D]
    {A : D → Type} [∀ i, Fintype (A i)] [Fintype G] {b : Book K Z G A}
    {m n : D → ℕ} {k l : ℕ}

/-- All degree profiles use the very same left translation of tops. -/
structure Motion (b : Book K Z G A) where
  send : G → Z → Z
  one : ∀ z, send 1 z = z
  mul : ∀ g h z, send (g*h) z = send g (send h z)
  stable : ∀ (g : G) (p : Book.Cell D) (m : D → ℕ) (f : Z → K),
    f ∈ (b.band p m).code (m p.2) → (fun z => f (send g z)) ∈ (b.band p m).code (m p.2)

namespace Motion
variable (a : Motion b)

def raw (g : G) (x : Data D Z K) : Data D Z K := fun I t z => x I t (a.send g⁻¹ z)

theorem legal (g : G) {x : Data D Z K} (h : x ∈ space b m k) :
    a.raw g x ∈ space b m k := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro I t u e
    exact funext fun z => congrFun (h.1.lock I t u e) _
  · intro I t p i hi e
    exact a.stable _ (p,i) _ _ (h.1.line I t p i hi e)
  intro I e t
  exact funext fun z => congrFun (h.2 I e t) _

def act (m : D → ℕ) (k : ℕ) : Action K G (space b m k) where
  toFun g := {
    toFun := fun x => ⟨_,a.legal g x.property⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext I t z
    change x.val I t (a.send (1:G)⁻¹ z) = x.val I t z
    rw [inv_one,a.one]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext I t z
    change x.val I t (a.send (g*h)⁻¹ z) = x.val I t (a.send h⁻¹ (a.send g⁻¹ z))
    rw [mul_inv_rev,a.mul]

theorem delta (g : G) (x : Data D Z K) : δ (a.raw g x) = a.raw g (δ x) := by
  funext I t z
  simp only [raw,enters,Finset.sum_apply,Pi.add_apply]

theorem product (g : G) (x y : Data D Z K) : cup (a.raw g x) (a.raw g y) = a.raw g (cup x y) := by
  funext I t z
  simp only [raw,formula,Finset.sum_apply,Pi.mul_apply]

variable {T : Tile G A} (r : Marks K A) (e : Tile.Top G A ≃ Z)

def move (g : G) (z : Z) := e (g * (e.symm z).1,(e.symm z).2)

omit [Fintype D] [DecidableEq D] [(i : D) → Fintype (A i)] [Fintype G] in
theorem transported (g : G) (z : Tile.Top G A) : move e g (e z) = e (g*z.1,z.2) := by
  rw [move,Equiv.symm_apply_apply]

def left [∀ i, Nonempty (A i)] (h : T.Right) : Motion (r.book T e) where
  send := move e
  one z := by rw [move,one_mul,Prod.mk.eta,Equiv.apply_symm_apply]
  mul g u z := by simp only [move,Equiv.symm_apply_apply,mul_assoc]
  stable g p m f hf := by
    apply (r.line T e m p.1 p.2 _).mpr
    intro v x
    have go (y : Box A) : move e g (e (T.site p.1 (v,y))) = e (T.site p.1 (g*v,y)) :=
      (transported _ _ _).trans (congrArg e ((h.shift g).site _ _ _))
    simp only [go]
    exact (r.line T e m p.1 p.2 _).mp hf (g*v) x

end Motion

abbrev Sight (D Z : Type) := Finset D × (D → Bool) × Z

def display (b : Book K Z G A) (m : D → ℕ) (k : ℕ) :
    (space b m k) →ₗ[K] Sight D Z → K where
  toFun x v := x.val v.1 v.2.1 v.2.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [Group G] in
theorem sees : Function.Injective (display b m k) := by
  intro x y e
  exact Subtype.ext (funext fun I => funext fun t => funext fun z => congrFun e (I,t,z))


namespace Motion

open Suspension.Axis
variable (a : Motion b) {R J : Type} [Group J] {s : Finset K} {h : ℕ}
    (σ : R ≃ ↥s) {r : R → J} (P : Plan (nodes σ) r h h)
    (g : R → G) (nz : ∀ u, (σ u).val ≠ 0)

theorem on_space {x : Bool → R → space b m k} :
    Law σ P g nz (a.act m k) (display b m k) x ↔
      ∀ c I t z, Recovery.Extra.Test σ (h-1) (fun u =>
        (Suspension.Axis.weight σ P nz c u : K) * (x c u).val I t (a.send (Axis.step g c u) z)) := by
  have key (u : R) (c : Bool) (I) (t) (z) :
      display b m k ((a.act m k) (Axis.step g c u)⁻¹ (x c u)) (I,t,z) =
        (x c u).val I t (a.send (Axis.step g c u) z) := by
    change (x c u).val I t (a.send ((Axis.step g c u)⁻¹)⁻¹ z) = _
    rw [inv_inv]
  simp only [Law,Sight,Prod.forall,key]

variable {M : Type} [AddCommGroup M] [Module K M] (π : G →* J)

def copies (ρ : Action K G M) : Action K G (J → M) where
  toFun w := {
    toFun x j := ρ w (x (π w⁻¹ * j))
    map_add' := by intro x y; funext j; simp [map_add]
    map_smul' := by intro c x; funext j; simp [map_smul] }
  map_one' := by
    apply LinearMap.ext
    intro x
    funext j
    change ρ 1 (x (π (1:G)⁻¹ * j)) = x j
    simp
  map_mul' := by
    intro v w
    apply LinearMap.ext
    intro x
    funext j
    change ρ (v*w) (x (π (v*w)⁻¹ * j)) = ρ v (ρ w (x (π w⁻¹ * (π v⁻¹ * j))))
    rw [mul_inv_rev,map_mul,map_mul,mul_assoc]
    rfl

def panels {W : Type} (d : M →ₗ[K] W → K) : (J → M) →ₗ[K] J × W → K where
  toFun x v := d (x v.1) v.2
  map_add' := by intros; funext y; simp
  map_smul' := by intros; funext y; simp

omit [Group J] in
theorem separates {W : Type} {d : M →ₗ[K] W → K} (hd : Function.Injective d) :
    Function.Injective (panels (J:=J) d) := by
  intro x y h
  exact funext fun j => hd (funext fun w => congrFun h (j,w))

theorem on_copies {x : Bool → R → J → space b m k} :
    Law σ P g nz (copies π (a.act m k)) (panels (display b m k)) x ↔
      ∀ c j I t z, Recovery.Extra.Test σ (h-1) (fun u =>
        (Suspension.Axis.weight σ P nz c u : K) *
        (x c u (π (Axis.step g c u) * j)).val I t (a.send (Axis.step g c u) z)) := by
  have key (u : R) (c : Bool) (j) (I) (t) (z) :
      panels (display b m k) (copies π (a.act m k) (Axis.step g c u)⁻¹ (x c u)) (j,I,t,z) =
        (x c u (π (Axis.step g c u) * j)).val I t (a.send (Axis.step g c u) z) := by
    change (x c u (π ((Axis.step g c u)⁻¹)⁻¹ * j)).val I t (a.send ((Axis.step g c u)⁻¹)⁻¹ z) = _
    rw [inv_inv]
  simp only [Law,Sight,Prod.forall,key]

omit [Fintype G] in
/-- An orbit indexed only by the residue group, as soon as the
initial value is fixed under the deck kernel. -/
theorem orbit (ρ : Action K G M) (sur : Function.Surjective π) (v : M)
    (fixed : ∀ w, π w = 1 → ρ w v = v) :
    ∃ y : J → M, y 1 = v ∧ (∀ w j, ρ w (y j) = y (π w * j)) ∧
      ∀ j, ∃ w, y j = ρ w v := by
  choose u hu using sur
  refine ⟨fun j => ρ (u j) v,fixed _ (hu 1),?_,fun j => ⟨_,rfl⟩⟩
  intro w j
  let t := u (π w * j)
  have f := fixed (t⁻¹*(w*u j)) (by rw [map_mul,map_inv,map_mul,hu,hu j,inv_mul_cancel])
  rw [← Module.End.mul_apply,← map_mul]
  calc
    _ = ρ (t * (t⁻¹*(w*u j))) v := by rw [mul_inv_cancel_left]
    _ = _ := by rw [map_mul,Module.End.mul_apply,f]

def place (y : J → space b n l) (m : D → ℕ) (k : ℕ) :
    space b m k →ₗ[K] J → space b (m+n) (k+l) where
  toFun x j := ⟨cup x.val (y j).val,enters_cup x.property (y j).property⟩
  map_add' x z := by
    funext j
    exact Subtype.ext (by simp)
  map_smul' c x := by
    funext j
    exact Subtype.ext (by simp)

theorem commutes (y : J → space b n l)
    (hy : ∀ w j, a.act n l w (y j) = y (π w * j)) (w : G) (x : space b m k) :
    place y m k (a.act m k w x) = copies π (a.act (m+n) (k+l)) w (place y m k x) := by
  funext j
  apply Subtype.ext
  change cup (a.raw w x.val) (y j).val = a.raw w (cup x.val (y (π w⁻¹ * j)).val)
  rw [← a.product]
  have f := hy w (π w⁻¹ * j)
  rw [map_inv,mul_inv_cancel_left] at f
  rw [map_inv]
  exact congrArg (cup (a.raw w x.val)) (congrArg Subtype.val f.symm)

omit [Group G] [Group J] in
theorem chain [CharP K 2] (y : J → space b n l)
    (hy : ∀ j, δ (y j).val = 0) (x : space b m k) (j : J) :
    δ (place y m k x j).val = cup (δ x.val) (y j).val :=
  (right_map x.property (y j).property (hy j)).2

end Motion


namespace Motion

variable {J B : Type} [Group J] (π : G →* J) (a : Motion b)
    (β : Z → B)

theorem translate_literal (sur : Function.Surjective π)
    (fixed : ∀ g, π g = 1 → ∀ z, β (a.send g z) = β z)
    (I : Finset D) (v : B → K) (h : diagonal I (fun z => v (β z)) ∈ space b n l) [CharP K 2] :
    ∃ y : J → space b n l, (y 1).val = diagonal I (fun z => v (β z)) ∧
      (∀ w j, a.act n l w (y j) = y (π w * j)) ∧ ∀ j, δ (y j).val = 0 := by
  have ok (w) (hw : π w = 1) :
      a.act n l w ⟨_,h⟩ = ⟨_,h⟩ := by
    apply Subtype.ext
    funext A t z
    change diagonal I _ A t (a.send w⁻¹ z) = diagonal I _ A t z
    simp only [value]
    split
    · exact congrArg v (fixed _ (by rw [map_inv,hw,inv_one]) _)
    rfl
  obtain ⟨y,at1,compatible,all⟩ := orbit π (a.act n l) sur _ ok
  refine ⟨y,congrArg Subtype.val at1,compatible,fun j => ?_⟩
  obtain ⟨w,hw⟩ := all j
  rw [hw]
  change δ (a.raw w (diagonal I _)) = 0
  rw [a.delta,closed]
  rfl

end Motion

end FTQC.Scalar.Cube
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

abbrev LeftLetter := B.model.Letter last

abbrev axis := orderLeft s.odd s.aux

theorem nz (u : LeftLetter (B:=B)) : (s.axis u).val ≠ 0 :=
  Panel.pos_ne (panel B s.odd s.aux) (fun _ => false) last u

def bar (p : B.Stationary) (u : LeftLetter (B:=B)) := (p.reduced (i:=last) u)⁻¹

def forward (p : B.Stationary) (e g : ℕ) (u : LeftLetter (B:=B)) :=
  p.letter e g (i:=last) (fun _ => false) u

abbrev Plan := Suspension.Axis.Plan (Suspension.Axis.nodes s.axis) (bar p) (height B) (height B)

theorem common (p : B.Stationary) (o : Odd M) [Fintype (Fixed p)]
    [Fintype (B.model.Letter last)] :
    ∃ (a : ℕ) (_ : NeZero a) (s : Setting p (GaloisField 2 a)), Nonempty s.Plan := by
  obtain ⟨a,h,n,⟨u⟩⟩ := possible p o ((height B+height B)*Fintype.card (Fixed p)+1)
  let : Fintype (GaloisField 2 a) := Fintype.ofFinite _
  let : Fintype (Decor.Letters B.model (Function.Embedding.refl (Fin 5)) last) :=
    inferInstanceAs (Fintype (B.model.Letter last))
  refine ⟨a,h,u,Suspension.Axis.plan _ _ ?_ ?_⟩
  · rw [Fintype.card_congr u.axis,Fintype.card_coe,sizeLeft]
    exact (room B).2
  simp only [← Nat.card_eq_fintype_card] at n ⊢
  exact n

variable (P : s.Plan)
abbrev weights := Suspension.Axis.weight s.axis P s.nz

include s P in
theorem pivot [NeZero e] [NeZero g] :
    Suspension.Universal (Suspension.Axis.matrix (Suspension.Axis.nodes s.axis) P.pick P.u)
      (Suspension.Axis.labels (forward p e g)) P.pick := by
  refine P.works _ (reduce p e g) (JetWalk.Cover.sur e p.x p.y g)
    (JetWalk.Cover.power e p.x p.y g) (forward p e g) ?_
  intro u
  have H := p.reduces e g (i:=last) u
  change (reduce p e g) ((forward p e g u)⁻¹) = _ at H
  rw [map_inv] at H
  exact (inv_inv _).symm.trans (congrArg Inv.inv H)

theorem degree_cap (i : Fin 4) :
    (2^ν+1)*(s.r i).grade = Fintype.card (B.model.k (keep i))-1 := by
  rw [s.grades]
  change _ = Fintype.card (B.w (keep i)).k - 1
  rw [(B.w (keep i)).card,pow_add]
  exact (Nat.add_sub_cancel _ 1).symm.trans (congrArg (· - 1) (Grid.Jets.index B s.odd (keep i)))

variable (f : Fin 4 → ℕ)

theorem grade (i : Fin 4) : (s.r i).grade ∣ levels B f i := by
  rw [s.grades]
  exact dvd_mul_left _ _

theorem size (i : Fin 4) :
    (Panel.grid s.r i).card = (B.w (keep i)).size+1 :=
  (Panel.size _ _).trans (congrArg (· + 1) (B.w (keep i)).card)

def memory := Recovery.Walking.code s.r (levels B f) (actual p e g)
  (matchRight p e g) (s.grade f)

def raised :=
  Extra.code (suspension p e g) s.axis (s.weights P)
    (Recovery.Walking.scale s.r (levels B f)) (Recovery.Walking.roots s.r)
    (unity s.odd s.aux) (levels B f) (height B - 1)
    (Recovery.Walking.consistent s.r (levels B f) (actual p e g)
      (matchRight p e g) (s.grade f))

section Estimates
variable [∀ i, Fintype (B.model.Letter i)] [Fintype (p.Labels e g)]

theorem recovered (large : 18 ≤ ν) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (fits : Narrow ν f) :
    (s.memory e g f).system.Solved (Grid.factor (Fin 4) (Grid.Scale.bins 5 ν)) := by
  refine Recovery.Cube.on_grid B keep s.odd big s.size
    (Recovery.Walking.scale s.r (levels B f)) (Recovery.Walking.roots s.r)
    (levels B f) (Recovery.Walking.consistent s.r (levels B f) (actual p e g)
      (matchRight p e g) (s.grade f))
    (fun i => (window B f large fits i s.odd).1) ?_ (installed p e g big).1
  intro i
  rw [s.size]
  exact (window B f large fits i s.odd).2

theorem suspended (large : 18 ≤ ν) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (fits : Narrow ν f) :
    (s.raised e g P f).system.Solved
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
  refine Recovery.Cube.on_grid B five s.odd big len
    (Extra.scale (suspension p e g) s.axis (s.weights P) a)
    (Extra.roots h (unity s.odd s.aux)) m
    (Extra.consistent (suspension p e g) s.axis (s.weights P) a h (unity s.odd s.aux)
      (levels B f) (height B-1) c) (fun i => (d i).1) ?_ (installed p e g big).2
  intro i
  rw [len]
  exact (d i).2

end Estimates

theorem mirrors (large : 18 ≤ ν) {j : ℕ} (hi : j ≤ 40) (I : Finset (Fin 4)) :
    Narrow ν (fun i => Scalar.Book.start (2^ν) I i + 2*j) := by
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) large
  intro i
  dsimp only [Scalar.Book.start]
  split <;> omega

variable [NeZero e] [NeZero g] [∀ i, Fintype (Letters B i)]
  [∀ i, Nonempty (Letters B i)] [Fintype (p.Labels e g)]

abbrev labelsAt := Marks.split (A:=Letters B) (split p e g)
abbrev upper := top p e g s.marks
def motion : Scalar.Cube.Motion (s.upper e g) :=
  Scalar.Cube.Motion.left s.marks (labelsAt (p:=p) e g) (commutes p e g)

theorem base_fixed (u : p.Labels e g) (h : reduce p e g u = 1)
    (z : Tops p × H p e g) : ((s.motion e g).send u z).1 = z.1 := by
  obtain ⟨⟨v,x⟩,rfl⟩ := (labelsAt (p:=p) e g).surjective z
  change (Scalar.Cube.Motion.move (labelsAt (p:=p) e g) u (labelsAt (p:=p) e g (v,x))).1 = _
  rw [Scalar.Cube.Motion.transported]
  change (reduce p e g (u*v),x) = (reduce p e g v,x)
  rw [map_mul,h,one_mul]

theorem then_orbit (I : Finset (Fin 4)) (v : Tops p → K) {m : Fin 4 → ℕ} {k : ℕ}
    (h : Scalar.Cube.diagonal I (fun z => v z.1) ∈ Scalar.Cube.space (s.upper e g) m k) :
    ∃ y : Fixed p → Scalar.Cube.space (s.upper e g) m k,
      (y 1).val = Scalar.Cube.diagonal I (fun z => v z.1) ∧
      (∀ w j, (s.motion e g).act m k w (y j) = y (reduce p e g w * j)) ∧
      ∀ j, Scalar.Cube.δ (y j).val = 0 :=
  Scalar.Cube.Motion.translate_literal (reduce p e g) (s.motion e g) Prod.fst
    (JetWalk.Cover.sur e p.x p.y g) (s.base_fixed e g) I v h

theorem argument (b : Bool) (u : LeftLetter (B:=B)) (z : Tops p × H p e g) :
    Extra.twist (suspension p e g) (labelsAt (p:=p) e g) b u z =
      (s.motion e g).send (Suspension.Axis.step (forward p e g) b u) z := by
  cases b
  · rw [Suspension.Axis.step,ite_eq_right (by decide),Scalar.Cube.Motion.one]
    change labelsAt (p:=p) e g ((labelsAt (p:=p) e g).symm z) = z
    exact Equiv.apply_symm_apply _ _
  rfl

theorem ends {m : Fin 4 → ℕ} {k : ℕ}
    (x : Bool → LeftLetter (B:=B) → Scalar.Cube.space (s.upper e g) m k) :
    Suspension.Axis.Law s.axis P (forward p e g) s.nz ((s.motion e g).act m k)
        (Scalar.Cube.display _ _ _) x ↔
      Total.PolynomialEnds (suspension p e g) (labelsAt (p:=p) e g) s.axis (s.weights P)
        (height B-1) (fun b u => (x b u).val) := by
  refine Iff.trans ((s.motion e g).on_space s.axis P (forward p e g) s.nz (x:=x)) ?_
  simp only [Total.PolynomialEnds,s.argument e g] <;> rfl

omit [∀ i, Nonempty (Letters B i)] in
theorem balance [Fintype (Tops p × H p e g)] :
    Scalar.Balanced (s.upper e g) ((s.upper e g).full (2^ν)) := by
  let : ∀ i, Fintype (Decor.Letters B.model keep i) := fun i =>
    inferInstanceAs (Fintype (Letters B i))
  refine Panel.balanced s.r _ ?_ _ _
  exact s.degree_cap

omit [NeZero e] [NeZero g] [∀ i, Nonempty (Letters B i)] [Fintype (p.Labels e g)] in
theorem checked_base [Fintype (Fixed p)] :
    Scalar.Balanced s.ground (s.ground.full (2^ν)) := by
  let : ∀ i, Fintype (Decor.Letters B.model keep i) := fun i =>
    inferInstanceAs (Fintype (Letters B i))
  refine Panel.balanced s.r _ ?_ _ _
  exact s.degree_cap

end FTQC.Walking.Setting
end
end
