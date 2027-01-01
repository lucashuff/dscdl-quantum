module

public import FTQCParallel.Cubic

/-! # Displaced pairings on protected binary words

Moving one argument of the cup test changes its top incidence by a permutation.
The incoming cohomology class, all periods and the physical register are the same.
-/

@[expose] public section
noncomputable section
namespace FTQC.Scalar.Cube.Motion

open Chambers JetFlags
open scoped Classical BigOperators

variable {D Z G K L V : Type} [Field K] [Algebra Bit K]
    [Fintype D] [DecidableEq D] [Group G] [Fintype G] {A : D → Type} [∀ i, Fintype (A i)]
    {u : Book K Z G A} {m : D → ℕ} {r : ℕ} {Y : L → Data D Z K}
    (a : Motion u) (g : G)

def address : Equiv.Perm Z where
  toFun := a.send g⁻¹
  invFun := a.send g
  left_inv z := by rw [← a.mul,mul_inv_cancel,a.one]
  right_inv z := by rw [← a.mul,inv_mul_cancel,a.one]

def turn (r : ℕ) : Space u.sheet r →ₗ[Bit] Space u.sheet r where
  toFun x := ⟨fun z => x.val (a.send g⁻¹ z),by
    change _ ∈ u.laws (u.scalar r)
    have h : x.val ∈ u.laws (u.scalar r) := x.property
    rw [Book.laws,Submodule.mem_iInf] at h ⊢
    exact fun i => a.stable _ _ _ _ (h i)⟩
  map_add' x y := rfl
  map_smul' c x := rfl

theorem cancel (x : Space u.sheet r) : a.turn g⁻¹ r (a.turn g r x) = x := by
  apply Subtype.ext
  funext z
  change x.val (a.send g⁻¹ (a.send (g⁻¹)⁻¹ z)) = _
  rw [← a.mul,mul_inv_cancel,a.one]

def pull (f : Word V →ₗ[Bit] L → Data D Z K) :
    Word V →ₗ[Bit] L → Data D Z K where
  toFun v i := a.raw g (f v i)
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

def through (c : Carrier u m r Y V) (fixed : ∀ i, a.raw g (Y i) = Y i) : Carrier u m r Y V where
  view := a.pull g c.view
  legal v i := a.legal g (c.legal v i)
  shifts := c.shifts
  boundary v hv i := by
    obtain ⟨x,h,e⟩ := c.boundary _ hv i
    refine ⟨a.raw g x,a.legal g h,?_⟩
    change a.raw g (c.view v i) = _
    rw [e,a.delta]
  send := c.send.comp (a.turn g⁻¹ r)
  literal x i := by
    change a.raw g (c.view (c.send (a.turn g⁻¹ r x)) i) = _
    rw [c.literal]
    funext S t z
    change Y i S t (a.send g⁻¹ z) * x.val (a.send (g⁻¹)⁻¹ (a.send g⁻¹ z)) = Y i S t z * x.val z
    have h := congrArg (fun f : Data D Z K => f S t z) (fixed i)
    rw [← a.mul,inv_mul_cancel,a.one]
    exact congrArg (· * x.val z) h
  closed := c.closed

def watch (T : Access V Z) : Access V Z := ⟨fun i z => T.line i (a.send g⁻¹ z)⟩

theorem watches {T : Access V Z} {f : Word V →ₗ[Bit] L → Data D Z K} (h : T.Controls f) :
    (a.watch g T).Controls (a.pull g f) :=
  fun x y z e => h x y (a.send g⁻¹ z) e

omit [Algebra Bit K] in
theorem watch_cost [Fintype Z] [Fintype V] {T : Access V Z} {p q : ℕ} (h : T.Cost p q) :
    (a.watch g T).Cost p q := by
  refine ⟨fun i => ?_,fun z => h.down (a.send g⁻¹ z)⟩
  apply le_trans _ (h.up i)
  apply Finset.card_le_card_of_injOn (a.address g)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
  exact (a.address g).injective.injOn

end FTQC.Scalar.Cube.Motion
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



abbrev deck (p : B.Stationary) (e g : ℕ) [NeZero e] [NeZero g] :
    H p e g →* p.Labels e g := JetWalk.Cover.translate e p.x p.y g

omit [Algebra Bit K] in
theorem deck_rule (a : H p e g) (w : Tops p × H p e g) :
    (s.motion e g).send (deck p e g a) w = (w.1,a*w.2) := by
  obtain ⟨⟨v,x⟩,rfl⟩ := (labelsAt (p:=p) e g).surjective w
  change Motion.move (labelsAt (p:=p) e g) (deck p e g a) (labelsAt (p:=p) e g (v,x)) = _
  rw [Motion.transported]
  change (((split p e g (deck p e g a * v)).1,x),(split p e g (deck p e g a * v)).2) =
    (((split p e g v).1,x),a * (split p e g v).2)
  rw [show split p e g (deck p e g a * v) = ((split p e g v).1,a * (split p e g v).2) from
    JetWalk.Cover.uniform e p.x p.y g a v]

namespace Assembly
open Compiler Matrix
variable {s e g F} [Fintype (Fixed p)] [Fintype (H p e g)] {large : 18 ≤ ν}
    {I : Finset (Fin 4)} [Fintype (s.Tests large I)]
    {cut : Module.Dual Bit K} {D C R u : ℕ} (b : s.Assembly e g large I F cut D C R u)


variable (a : H p e g)

omit [Algebra Bit K] [Fintype (H p e g)] [Fintype (s.Tests large I)] in
theorem stationary (i : s.Tests large I) :
    (s.motion e g).raw (deck p e g a) (Scalar.Cube.second (H:=H p e g) (s.scale large) (I:=I) i) =
      Scalar.Cube.second (s.scale large) i := by
  funext S t z
  rw [Motion.raw,← map_inv,s.deck_rule]
  simp only [Scalar.Cube.second,Scalar.Cube.value]
  split <;> rfl

def displaced : NList (s.scale large) (s.upper e g) I 8 (s.Last e g large I 8 d) :=
  (s.motion e g).through (deck p e g a) (b.a.last F 8) (stationary (s:=s) (large:=large) a)

def label (x : b.argument × b.argument) : s.Sections e g 16 :=
  times (S:=(s.upper e g).sheet) (m:=8) (n:=8) (b.decode x.1)
    ((s.motion e g).turn (deck p e g a) 8 (b.decode x.2))

theorem translated (x y : Word (Sites s e g large I d)) (v w : b.argument)
    (hx : x + b.input.block.code.rep v ∈ b.input.block.code.shifts)
    (hy : y + b.input.block.code.rep w ∈ b.input.block.code.shifts)
    (W : s.Tests large I → s.Sections e g 24) :
    form cut b.U (b.front x) ((s.motion e g).pull (deck p e g a) b.neg y) (tuple b.U _ W) =
      b.P.erase W (b.label a (v,w)) := by
  obtain ⟨x,x',rfl⟩ := Clock.Triangle.obtain_pair x
  obtain ⟨y,y',rfl⟩ := Clock.Triangle.obtain_pair y
  refine evaluate_form (s.scale large) cut (b.a.first F 8) (b.displaced a) (s.balance e g)
    ((s.covers e g).scale (s.scale large)) b.P b.read b.U rfl x y' (b.decode v)
    ((s.motion e g).turn (deck p e g a) 8 (b.decode w)) ((b.inputs v x x').mp hx).1 ?_ W
  change y' + (b.a.last F 8).send ((s.motion e g).turn (deck p e g a)⁻¹ 8
    ((s.motion e g).turn (deck p e g a) 8 (b.decode w))) ∈ (b.a.last F 8).shifts
  rw [Motion.cancel]
  exact ((b.inputs w y y').mp hy).2


theorem adjacent :
    b.inputsBay.Signs (pairFee s large I d D) b.inputsBay.area
      (fun f : Module.Dual Bit (s.Sections e g 16) => fun x => f (b.label a x)) := by
  let T := inspect s e g large I d
  let h := deck p e g a
  let N := (s.motion e g).watch h T
  let neg := (s.motion e g).pull h b.neg
  let y := neg.comp (Access.snd (Sites s e g large I d) _)
  have q := cost (s:=s) (e:=e) (g:=g) (I:=I) (large:=large) (d:=d)
  have hy : N.Controls neg := (s.motion e g).watches (f:=b.neg) h b.back_at
  have act := Scalar.Cube.fixed cut b.U (T.together N) b.pos₂ y
    (T.on_left N (X:=b.pos) b.front_at) (T.on_right N (Y:=neg) hy)
    (T.joint N q ((s.motion e g).watch_cost h q))
  refine @WordBlock.couples (Sites s e g large I d) (Sites s e g large I d) (Fin b.input.n) (Fin b.input.n)
    (Word (s.Tests large I × b.U.positions)) (Module.Dual Bit (s.Sections e g 16))
    _ _ _ _ _ _ _ _ D C R (l₂ (c₀ B) (r₀ s large I d)) b.input.block b.input.block
    (fun v x => form cut b.U (b.front (x ∘ Sum.inl)) (neg (x ∘ Sum.inr)) v) act
    (fun f : Module.Dual Bit (s.Sections e g 16) => fun x => f (b.label a x))
    (fun f => tuple b.U (s.Tests large I) (Function.surjInv b.erases f)) ?_
  intro f z v w hx hy
  unfold neg h
  rw [b.translated a _ _ v w hx hy,Function.surjInv_eq b.erases]


variable [DecidableEq (H p e g)] (z : Tops p) {t : BinaryBlock s e g large I d D C R}
    (showing : FieldPlane.Shows b.input.block (b.atInput z) t) (one : cut 1 = 1)

include showing one in
theorem deckMasks :
    (t.bay.pair t.bay).Signs (pairFee s large I d D) b.inputsBay.area
      (fun S : Finset (H p e g) => fun x => ∑ i ∈ S, x.1 i * x.2 (a⁻¹*i)) := by
  have h := showing.inside
  have byPair := h.pair h
  have original : b.inputsBay.Signs (pairFee s large I d D) b.inputsBay.area
      (fun S : Finset (H p e g) => fun x => mask cut z id S (s.upper e g).sheet 16 (b.label a x)) :=
    Bay.Signs.select (b.adjacent a) (fun S => mask cut z id S (s.upper e g).sheet 16)
  refine @Bay.Within.transfer (DualSites s e g large I d) (b.argument × b.argument)
    (Word (H p e g) × Word (H p e g)) (Finset (H p e g)) _ _ _ _ _ _
    (pairFee s large I d D) b.inputsBay.area D C R b.inputsBay (t.bay.pair t.bay) _ byPair
    (fun S x => mask cut z id S (s.upper e g).sheet 16 (b.label a x))
    (fun S x => ∑ i ∈ S, x.1 i * x.2 (a⁻¹*i)) (@original) ?_
  rintro S x y ⟨hx,hy⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  change cut (b.atInput z x.1 i *
    (b.decode x.2).val ((s.motion e g).send (deck p e g a)⁻¹ (z,i))) = _
  rw [← map_inv,s.deck_rule]
  change cut (b.atInput z x.1 i * b.atInput z x.2 (a⁻¹*i)) = _
  rw [hx,hy,← map_mul,FieldPlane.back cut one]

end Assembly

end FTQC.Walking.Setting
end
end

@[expose] public section
noncomputable section
namespace FTQC.Physical
open Compiler Matrix Ports
open scoped Classical Kronecker BigOperators
variable {I J L S A B Z Z' P E : Type}
    [Fintype I] [Fintype J] [Fintype L] [Fintype S] [Fintype P]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq S] [DecidableEq P]
    [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {m n k w l v D C R : ℕ} {g : Bank m n}

namespace Bay.Family
variable {s : Bay I A D C R} {t : Bay J B D C R} {U V : Z → Mat A}

theorem pick (a : s.Family k w U) (f : Z' → Z) :
    s.Family k w (fun z => U (f z)) := by
  intro m n P E _ _ _ _ u b r
  exact (a u b r).map fun _ _ p z => p (f z)

theorem seq (a : s.Family k w U) (b : s.Family l v V) :
    s.Family (k+l) (max w v) (fun z => V z * U z) := by
  intro m n P E _ _ _ _ u f r
  refine ((a u f (by omega)).both (b u f (by omega))).map ?_
  intro g q j z
  have h := (j.1 z).seq (j.2 z) q.margin
  rw [← mul_kronecker_mul,Matrix.one_mul] at h
  exact h

theorem permute (h : s.Family k w U) (t : Bay J B D C R) (e : I ≃ J) (a : B ≃ A)
    (eq : ∀ x y, t.flat x y = s.flat (x ∘ e) (a y)) (W : Z → Mat B)
    (op : ∀ z x y, U z (a x) (a y) = W z x y) :
    t.Family k w W := by
  intro m n P E _ _ _ _ u f r
  let π := Equiv.sumCongr e (Equiv.refl P)
  let σ := Equiv.prodCongr a (Equiv.refl E)
  refine (h (m:=m) u (relabel f π) r).map ?_
  intro g q j z
  obtain ⟨d,d'⟩ := (t.pair u).reshape (s.pair u) f π σ (by
    intro x y
    rw [flat_pair,flat_pair,eq]
    rfl) q.room
  refine d.adapt d' (j z) q.margin (fun _ => ⟨1,?_⟩)
  rw [one_smul]
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [wire_left,wire_mul_entry]
  exact congrArg (fun c => c * (1 : Mat E) i j) (op z x y)

theorem left (h : s.Family k w U) (t : Bay J B D C R) :
    (s.pair t).Family k (w+t.area) (fun z => U z ⊗ₖ (1 : Mat B)) := by
  intro m n P E _ _ _ _ u f r
  let e := (Equiv.sumAssoc I J P).symm
  let a := Equiv.prodAssoc A B E
  refine (h (m:=m) (t.pair u) (relabel f e) (by rw [area_pair]; omega)).map ?_
  intro g q j z
  obtain ⟨d,d'⟩ := ((s.pair t).pair u).reshape (s.pair (t.pair u)) f e a (by
    intro x y
    rw [flat_pair,flat_pair,flat_pair,flat_pair,mul_assoc]
    rfl) q.room
  refine d.adapt d' (j z) q.margin (fun _ => ⟨1,?_⟩)
  rw [one_smul]
  ext ⟨⟨x,i⟩,p⟩ ⟨⟨y,j⟩,q⟩
  rw [wire_left,wire_mul_entry,← (show (1 : Mat B) ⊗ₖ (1 : Mat E) = 1 from one_kronecker_one)]
  exact (mul_assoc _ _ _).symm

theorem right (h : s.Family k w U) (t : Bay J B D C R) :
    (t.pair s).Family k (w+t.area) (fun z => (1 : Mat B) ⊗ₖ U z) := by
  refine permute (left h t) _ (Equiv.sumComm _ _) (Equiv.prodComm _ _)
    (by intro x y; rw [flat_pair,flat_pair,mul_comm]; rfl) _ ?_
  rintro z ⟨i,x⟩ ⟨j,y⟩
  exact mul_comm _ _

end Bay.Family



namespace WordBlock
variable (s : WordBlock I L D C R)

theorem copy :
    (s.bay.pair s.bay).Family (4*D+3+1) (s.bay.pair s.bay).area
      (fun _ : Unit => reverseShear (id : Word L → Word L)) := by
  let M : Check I I := LinearMap.id
  let a : Bay.Addition s.code s.code M := ⟨s.add,s.add,fun _ e => e,fun _ e => e⟩
  have h : Check.Spread M 1 := fun _ => by rw [one_mul]; exact le_rfl
  have b : Check.Spread (Check.trans M) 1 := by
    intro x
    rw [one_mul,show Check.trans M x = x from pair_ext (fun z => Check.paired _ x z)]
  have e : ⇑a.map = id := funext (fun x => CSS.Additive.class_rep (c:=s.code) x)
  intro m n P E _ _ _ _ u f r
  refine Bay.Family.local_run (s:=s.bay.pair s.bay) (U:=fun _ => reverseShear (id : Word L → Word L))
    (Pattern.shear_all (Bay.Addition.swap I I) h b) ?_ u f r
  intro _
  rw [← e]
  exact a.exact_sum s.bay s.bay s.flat s.flat

theorem exchange :
    (s.bay.pair s.bay).Family (3*(4*D+3+1)) (s.bay.pair s.bay).area
      (fun _ : Unit => wire (Equiv.prodComm (Word L) (Word L))) := by
  have f : (s.bay.pair s.bay).Family (4*D+3+1) (s.bay.pair s.bay).area
      (fun _ : Unit => shear (id : Word L → Word L)) := by
    refine Bay.Family.permute s.copy _ (Equiv.sumComm _ _) (Equiv.prodComm _ _)
      (by intro x y; rw [Bay.flat_pair,Bay.flat_pair,mul_comm]; rfl) _ ?_
    rintro _ ⟨x,y⟩ ⟨u,v⟩
    simp [shear,reverseShear,wire,addPair,reversePair,and_comm]
  have e : reverseShear (id : Word L → Word L) * (shear id * reverseShear id) =
      wire (Equiv.prodComm (Word L) (Word L)) := by
    rw [reverseShear,shear,wire_mul,wire_mul]
    congr 1
    funext ⟨x,y⟩
    change (x+y+(y+(x+y)), y+(x+y)) = (y,x)
    rw [add_comm y (x+y),add_twice,add_comm x y,add_twice]
  rw [← e]
  intro m n P E _ _ _ _ u b r
  refine Bay.Family.more (k':=3*(4*D+3+1)) (w':=(s.bay.pair s.bay).area)
    (Bay.Family.seq (Bay.Family.seq s.copy f) s.copy) (by omega) (by simp) u b r

end WordBlock


namespace Test

def crossing (L E : Type) : Equiv.Perm (Word L × Word L × E) where
  toFun v := (v.2.1,v.1,v.2.2)
  invFun v := (v.2.1,v.1,v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def incident (L E : Type) [Fintype L] [DecidableEq L] [DecidableEq E] :=
  diagonal fun v : Word L × Word L × E => sgn (FTQC.pair v.1 v.2.1)


omit [Fintype A] [DecidableEq A] in
theorem readColumn (V : Op (Word L × B) A) (h : Word L) (b : B) (a : A) :
    (CSS.measure true (Equiv.refl (Word L × B)) h * V) b a =
      ∑ z, fourier L h z * V (z,b) a := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single b]
  · rw [Bay.measure_entry,Equiv.refl_apply]
    change (fourier L h x * (1 : Mat B) b b) * _ = _
    rw [Matrix.one_apply_eq,mul_one]
  · intro y _ ne
    simp [Bay.measure_entry,Matrix.one_apply,Ne.symm ne]
  simp

theorem sent (h : Word L) :
    wire (shift E h) * (CSS.measure true (Equiv.refl (Word L × Word L × E)) h *
        (wire (crossing L E) * (incident L E * CSS.seed true (Equiv.refl (Word L × Word L × E))))) =
      amp (Fintype.card (Word L)) • (fourier L ⊗ₖ (1 : Mat E)) := by
  ext ⟨y,r⟩ ⟨x,t⟩
  rw [wire_left,readColumn,show (shift E h).symm (y,r) = (y+h,r) by
    change (y + -h,r) = _
    rw [neg_eq_of_add_eq_zero_right (twiceWord h)]]
  simp only [wire_left,incident,diagonal_mul,CSS.seed_entry,Equiv.refl_apply,crossing,
    Equiv.coe_fn_symm_mk,Matrix.one_apply,Prod.mk.injEq]
  by_cases e : r = t
  · subst r
    simp [CSS.basis,fourier,mul_ite]
    rw [show FTQC.pair (y+h) x = FTQC.pair y x + FTQC.pair h x from add_pair _ _ _,sgn_add]
    have p : sgn (FTQC.pair h x) * sgn (FTQC.pair h x) = 1 := by
      rw [← sgn_add,show FTQC.pair h x + FTQC.pair h x = 0 from (bit_add_zero _ _).mpr rfl,sgn_zero]
    linear_combination (amp (2 ^ Fintype.card L))^2 * sgn (FTQC.pair y x) * p
  simp [e]


theorem turn {j : ℕ} {s : Frame n (Word L × E)} {t : Frame n (Word L × Word L × E)}
    (margin : g.Margin)
    (prep : g.Lift s t k (CSS.seed true (Equiv.refl (Word L × Word L × E))))
    (gate : g.Lift t t l (incident L E))
    (swap : g.Lift t t j (wire (crossing L E)))
    (erase : g.Paths t s 1 (CSS.measure true (Equiv.refl _)))
    (corr : ∀ h, g.Lift s s 1 (wire (shift E h))) :
    g.Lift s s (k+l+j+1+1) (fourier L ⊗ₖ (1 : Mat E)) := by
  have stage : g.Paths s s (k+l+j+1) (fun z : Word L =>
      CSS.measure true (Equiv.refl (Word L × Word L × E)) z *
        (wire (crossing L E) * (incident L E * CSS.seed true (Equiv.refl (Word L × Word L × E))))) :=
    Bank.Paths.bind ((prep.seq gate margin).seq swap margin) (W:=fun _ => CSS.measure true (Equiv.refl _))
      (fun _ => erase) margin (fun _ _ => ⟨1,(one_smul _ _).symm⟩)
  exact Bank.Paths.bind stage (W:=fun z (_ : Unit) => wire (shift E z))
    corr margin (fun z _ => ⟨_,sent z⟩)

end Test


namespace WordBlock
variable {s : WordBlock I L D C R}

abbrev fourierFee (D k l : ℕ) := k+l+3*(4*D+3+1)+4*D+(4*D+10)

theorem transform (h : s.Available k w)
    (z : (s.bay.pair s.bay).Signs l v (fun _ : Unit => fun x => FTQC.pair x.1 x.2)) :
    s.bay.Family (fourierFee D k l) (w+w+v) (fun _ : Unit => fourier L) := by
  intro m n P E _ _ _ _ u f r
  have hw : s.bay.area ≤ w := h.room
  obtain ⟨e,he⟩ := extendSites (S:=I) f (by rw [Fintype.card_sum]; unfold Bay.area at hw r; omega)
  have a := h.plus (m:=m) (s.bay.pair u) e (by rw [Bay.area_pair]; omega)
  have b := Bay.Signs.head (m:=m) z u e (by omega)
  have c := Bay.Family.head (m:=m) s.exchange u e (by rw [Bay.area_pair]; omega)
    (fun _ => wire (Test.crossing L E)) (by
      intro _
      rw [wire_tensor,wire_mul,wire_mul]
      rfl)
  have d := s.read (m:=m) (s.bay.pair u) e (by rw [Bay.area_pair]; omega)
  have j := s.bay.offset (m:=m) s.flat s.add u f (by omega)
  refine ((((a.both b).both c).both d).both j).map ?_
  intro bank q p _
  have prep := p.1.1.1.1
  have read := p.1.2 true
  rw [he] at prep read
  exact (Test.turn (g:=bank) q.margin prep (p.1.1.1.2 ()) (p.1.1.2 ()) read p.2).weaken (by
    unfold fourierFee
    omega)

end WordBlock



namespace Bay
variable {s : Bay I (Word L) D C R} {t : Bay J (Word S) D C R}

theorem rotate (f : Word L → Word S) :
    ((1 : Mat (Word L)) ⊗ₖ fourier S) * ((diagonal fun v : Word L × Word S =>
      sgn (FTQC.pair (f v.1) v.2)) * ((1 : Mat (Word L)) ⊗ₖ fourier S)) =
    shear f := by
  have h : ((1 : Mat (Word L)) ⊗ₖ fourier S) * (diagonal fun v : Word L × Word S =>
      sgn (FTQC.pair (f v.1) v.2)) = shear f * ((1 : Mat (Word L)) ⊗ₖ fourier S) := by
    ext ⟨x,y⟩ ⟨u,v⟩
    rw [mul_diagonal,shear,wire_left]
    by_cases e : x = u <;> simp [addPair,e,fourier,add_pair,sgn_add,mul_assoc]
  rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,fourier_sq,
    one_kronecker_one,Matrix.mul_one]

theorem sumGate (a : t.Family k w (fun _ : Unit => fourier S)) (f : Z → Word L → Word S)
    (b : (s.pair t).Signs l v (fun z x => FTQC.pair (f z x.1) x.2)) :
    (s.pair t).Family (k+l+k) (max (w+s.area) v) (fun z => shear (f z)) := by
  have h : (s.pair t).Family k (w+s.area)
      (fun _ : Z => (1 : Mat (Word L)) ⊗ₖ fourier S) :=
    Family.right (Family.pick a (fun _ : Z => ())) s
  intro m n P E _ _ _ _ u g r
  simp_rw [← rotate]
  exact Family.more (k':=k+l+k) (w':=max (w+s.area) v)
    (Family.seq (Family.seq h b) h) le_rfl (by omega) u g r

end Bay



namespace Bay
open Flagship.Passage
variable {s : Bay I (Word L) D C R} {t : Bay J (Word L) D C R}

theorem allDots (h : (s.pair t).Signs k w
    (fun S : Finset L => fun x => ∑ i ∈ S, x.1 i * x.2 i)) :
    (s.pair t).Signs k w (fun _ : Unit => fun x => FTQC.pair x.1 x.2) :=
  Signs.select h (fun _ : Unit => Finset.univ)

theorem translatedSums (a : t.Family k w (fun _ : Unit => fourier L)) (τ : L → L)
    (b : (t.pair s).Signs l v (fun S : Finset L => fun x => ∑ i ∈ S, x.1 i * x.2 (τ i))) :
    (s.pair t).Family (k+l+k) (max (w+s.area) v)
      (fun z : Word L => shear (Flagship.Passage.term τ z)) := by
  have h : (s.pair t).Signs l v (fun z : Word L => fun x => FTQC.pair (Flagship.Passage.term τ z x.1) x.2) := by
    let F (z : Word L) := Finset.univ.filter (fun i => z i = 1)
    have eq : (fun z : Word L => fun x : Word L × Word L => FTQC.pair (Flagship.Passage.term τ z x.1) x.2) =
        (fun z => fun x => ∑ i ∈ F z, x.2 i * x.1 (τ i)) := by
      funext z x
      unfold FTQC.pair F
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) (z i) with e|e <;> simp [Flagship.Passage.term,e,mul_comm]
    rw [eq]
    have inv : (s.pair t).Signs l v
        (fun S : Finset L => fun x => ∑ i ∈ S, x.2 i * x.1 (τ i)) := Signs.flip b
    intro m n P E _ _ _ _ u g r
    exact Signs.select inv F u g r
  intro m n P E _ _ _ _ u g r
  exact sumGate a (fun z : Word L => Flagship.Passage.term τ z) h u g r

end Bay



/-- One live data block. The movement menu is built separately for each
fixed displacement. Its index is independent of the variable mask. -/
structure Actions [Group L] (s : WordBlock I L D C R) (k w : ℕ) : Prop where
  ready : s.Available k w
  transform : s.bay.Family k w (fun _ : Unit => fourier L)
  pair : (s.bay.pair s.bay).Signs k w (fun S : Finset L => fun x => ∑ i ∈ S, x.1 i * x.2 i)
  triple : (s.bay.pair (s.bay.pair s.bay)).Signs k w
    (fun S : Finset L => fun x => ∑ i ∈ S, x.1 i * (x.2.1 i * x.2.2 i))
  move : ∀ a : L, (s.bay.pair s.bay).Family k w
    (fun z : Word L => shear (Flagship.Passage.term (fun i => a⁻¹*i) z))

/-- The extra block used by the noisy phase entrance only needs
readout, preparation, and one direction of the controlled addition. -/
structure Link (s : WordBlock I L D C R) (t : WordBlock J L D C R) (k w : ℕ) : Prop where
  ready : t.Available k w
  add : (t.bay.pair s.bay).Family k w (fun _ : Unit => shear (id : Word L → Word L))

abbrev gateFee (D k l j r t : ℕ) := k+l+j+r+t+2*WordBlock.fourierFee D k l

theorem acquire [Group L] {j r p u y a : ℕ} {s : WordBlock I L D C R} {t : WordBlock J L D C R}
    (q : s.Available k w) (h : t.Available r u)
    (z : (s.bay.pair s.bay).Signs l v (fun S : Finset L => fun x => ∑ i ∈ S, x.1 i * x.2 i))
    (trip : (s.bay.pair (s.bay.pair s.bay)).Signs j y
      (fun S : Finset L => fun x => ∑ i ∈ S, x.1 i * (x.2.1 i * x.2.2 i)))
    (moves : ∀ b : L, (s.bay.pair s.bay).Signs l v
      (fun S : Finset L => fun x => ∑ i ∈ S, x.1 i * x.2 (b⁻¹*i)))
    (phase : (s.bay.pair t.bay).Signs p a (fun S : Finset L => fun x => ∑ i ∈ S, x.1 i * x.2 i))
    {W : ℕ} (fit : 3*(w+u+v+y+a) ≤ W) :
    Actions s (gateFee D k l j r p) W ∧ Link s t (gateFee D k l j r p) W := by
  have f : s.bay.Family (WordBlock.fourierFee D k l) (w+w+v) (fun _ : Unit => fourier L) :=
    WordBlock.transform q (Bay.allDots z)
  have hw : s.bay.area ≤ w := q.room
  have hu : t.bay.area ≤ u := h.room
  unfold gateFee
  refine ⟨⟨q.more (by omega) (by omega),?_,?_,?_,?_⟩,⟨h.more (by omega) (by omega),?_⟩⟩
  · apply Bay.Family.more f <;> omega
  · apply Bay.Family.more z <;> omega
  · apply Bay.Family.more trip <;> omega
  · intro b
    apply Bay.Family.more (Bay.translatedSums f (fun i => b⁻¹*i) (moves b)) <;> omega
  have c : (t.bay.pair s.bay).Signs p a (fun _ : Unit => fun x => FTQC.pair x.1 x.2) := by
    have e : (t.bay.pair s.bay).Signs p a (fun _ : Unit => fun x => FTQC.pair x.2 x.1) :=
      Bay.Signs.flip (Bay.allDots phase)
    simp_rw [pair_comm _ _] at e
    exact @e
  apply Bay.Family.more (Bay.sumGate f (fun _ : Unit => id) c) <;> omega

end FTQC.Physical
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


variable [Fintype K] [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions]
    [DecidableEq (H p e g)] (z : Tops p) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (small : R < Fintype.card (H p e g)) (one : cut 1 = 1)

abbrev dataTime (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D : ℕ) :=
  gateFee D (planeTime s large I d D) (pairFee s large I d D) (tridepth s large I d D)
    (importTime s large I d D) (capFee s large I d D)

include big small one in
theorem operating (w : b.Registers z) :
    Actions w.data (dataTime s large I d D) (3*b.storage) ∧
      Link w.data w.carry (dataTime s large I d D) (3*b.storage) := by
  exact acquire w.available w.prepared (b.pairMasks z w.shows one)
    (b.tripleMasks z big small w.shows one) (fun a => b.deckMasks a z w.shows one)
    (b.bridge z w.shows w.represents) (by unfold storage; omega)

end Assembly


end FTQC.Walking.Setting
end
end
