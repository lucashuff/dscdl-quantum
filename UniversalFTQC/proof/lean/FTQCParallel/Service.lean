module

public import FTQCParallel

/-! # Protected operations on a fixed set of sites

The order of the remaining work qubits is private to each operation.
Equality on the encoded logical space, with the same live sites, suffices
to change check work areas or parenthesize the blocks again. The change
uses no gate and pays no extra residual radius.
-/

@[expose] public section
noncomputable section
namespace FTQC.Physical

open Compiler Matrix
open scoped Kronecker BigOperators Classical

variable {m n D C R d r q : ℕ} {g : Bank m n}
  {A B X Y Z : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]

def Change (r : ℕ) (s : Frame n A) (t : Frame n B) (V : Op B A) : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (u : ℕ), u ≤ r →
    Termwise ((s.atMem E).chart u) ((t.atMem E).chart u) V (1 : Mat (Bits n × E))

namespace Change
variable {s : Frame n A} {t : Frame n B} {u : Frame n X} {v : Frame n Y}

theorem refl (s : Frame n A) : Change r s s (1 : Mat A) := by
  intro E _ _ w _ i
  apply Submodule.subset_span
  exact ⟨i,by simp⟩

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq X] in
theorem trans {V : Op B A} {W : Op X B} (a : Change r s t V) (b : Change r t u W) :
    Change r s u (W * V) := by
  intro E _ _ w h
  simpa only [Matrix.one_mul] using (a E w h).then_path (b E w h)

omit [Fintype X] in
theorem sub {V : Op B A} {M : Op A X} {N : Op B Y} {W : Op Y X}
    (a : Change r s t V) (h : Mᴴ * M = 1) (k : Nᴴ * N = 1) (e : V * M = N * W) :
    Change r (s.sub M h) (t.sub N k) W := by
  intro E _ _ w hw
  exact Boundary.sub_path h k (a E w hw) e

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y] in
theorem adapt {V : Op B A} {W : Op Y X} {L : Z → Op X B} {F : Z → Op Y A}
    (a : Change g.cap s t V) (b : Change g.cap u v W)
    (p : g.Paths t u q L) (w : g.Margin)
    (eq : ∀ z, ∃ α : ℂ, W * (L z * V) = α • F z) :
    g.Paths s v q F := by
  obtain ⟨π,l,h,k⟩ := p
  refine ⟨π,l,h,?_⟩
  intro E _ _ _ j hj noise hist r hr z i
  obtain ⟨α,e⟩ := eq z
  have f := (a E r ((Nat.le_add_right _ _).trans hr)).then_path
    (k E j hj noise hist r hr z i)
  have t := f.then_path (b E _ ((Nat.le_add_right _ _).trans (w.admission j hj)))
  rw [Matrix.one_mul,Matrix.mul_one] at t
  exact t.absorb e

end Change

namespace Ports

variable {I J K P : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype P] [DecidableEq P]
  {s : Ports (Fin n) I J} {t : Ports (Fin n) K P} {c : CSS I A} {a : CSS K B}

/-- Even different code presentations may delimit the same operation.
Every spectator value has to pass through. -/
theorem reinterpret {V : Op Y X} {M : Op A X} {N : Op B Y}
    (h : Mᴴ * M = 1) (k : Nᴴ * N = 1) (ok : a.Corrects r)
    (e : ∀ y, ∃ z, s.port y * (c.encode * M) = t.port z * (a.encode * N * V)) :
    Change r ((Ready.frame s c).sub M h) ((Ready.frame t a).sub N k) V := by
  intro E _ _ u hu
  change Termwise (((s.boundary c E).sub M h).chart u) (((t.boundary a E).sub N k).chart u)
      V (1 : Mat (Bits n × E))
  rw [Boundary.sub_chart,Boundary.sub_chart]
  refine s.transfer t c a M N V (ok.mono hu) ?_
  intro y p hp
  obtain ⟨z,eq⟩ := e y
  obtain ⟨w,wtw,move⟩ := s.entrance p
  rw [Matrix.one_mul]
  apply cloud_in _ (1 : Mat E)
  refine ⟨z+(t.right w).1,t.left w,sgn (pair (t.right w).2 z),
    (wt_restrict t.data w).trans (wtw.trans hp),?_⟩
  rw [← Matrix.mul_assoc,← move,Matrix.mul_assoc,eq,← Matrix.mul_assoc,t.translate,
    Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

end Ports

namespace Ports
variable {I J K P : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype P] [DecidableEq P]
  {s : Ports (Fin n) I J} {t : Ports (Fin n) K P}

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype P] [DecidableEq P] in
/-- Only the data injection matters to the logical map. -/
theorem work_order (f : I ≃ K) (eq : ∀ i, s.data i = t.data (f i)) (y : Word J) :
    ∃ z : Word P, ∀ x : Bits n, (s.split x).2 = y ↔ (t.split x).2 = z := by
  let a := s.split.symm (0,y)
  have h : (s.split a).2 = y := congrArg Prod.snd (s.split.apply_symm_apply _)
  refine ⟨(t.split a).2,fun x => ?_⟩
  rw [← h]
  constructor
  · intro e
    funext p
    change x (t.work p) = a (t.work p)
    obtain ⟨i,g⟩ := s.site.symm.surjective (t.work p)
    cases i with
    | inl i => exact (t.apart (f i) p ((eq i).symm.trans g)).elim
    | inr j => rw [← g]; exact congrFun e j
  intro e
  funext j
  change x (s.work j) = a (s.work j)
  obtain ⟨i,g⟩ := t.site.symm.surjective (s.work j)
  cases i with
  | inl k =>
    obtain ⟨i,rfl⟩ := f.surjective k
    exact (s.apart i j ((eq i).trans g)).elim
  | inr p => rw [← g]; exact congrFun e p

theorem reorder {c : CSS I A} {a : CSS K B} {V : Op Y X} {M : Op A X} {N : Op B Y}
    (h : Mᴴ * M = 1) (k : Nᴴ * N = 1) (ok : a.Corrects r)
    (f : I ≃ K) (eq : ∀ i, s.data i = t.data (f i))
    (flat : ∀ (x : Word K) i, (c.encode * M) (x ∘ f) i = (a.encode * N * V) x i) :
    Change r ((Ready.frame s c).sub M h) ((Ready.frame t a).sub N k) V := by
  apply reinterpret h k ok
  intro y
  obtain ⟨z,hw⟩ := work_order f eq y
  refine ⟨z,?_⟩
  ext x i
  have hx : (s.split x).1 = (t.split x).1 ∘ f := funext fun j => congrArg x (eq j)
  simp only [s.at_port,t.at_port,hw,hx,flat]

abbrev plain (I J : Type) : Ports (I ⊕ J) I J := ⟨Equiv.refl _⟩

abbrev Rest (f : I ↪ Fin n) := ↥(Set.range f)ᶜ

def choose (f : I ↪ Fin n) : Ports (Fin n) I (Rest f) :=
  ⟨(@Equiv.sumCompl _ (Set.range f) (fun _ => Classical.propDecidable _)).symm.trans
    (Equiv.sumCongr (Equiv.ofInjective f f.injective).symm (Equiv.refl _))⟩

omit [Fintype I] [DecidableEq I] in
@[simp] theorem chosen (f : I ↪ Fin n) (i : I) : (choose f).data i = f i := rfl

end Ports

/-- A full refreshable CSS block together with a fixed input promise.
A partial logical array may have a much larger full space. -/
structure Bay (I A : Type) [Fintype I] [DecidableEq I] [DecidableEq A] (D C R : ℕ) where
  Label : Type
  CheckBits : Type
  [fin : Fintype Label]
  [dec : DecidableEq Label]
  [fc : Fintype CheckBits]
  [dc : DecidableEq CheckBits]
  css : CSS I Label
  checks : Checks css CheckBits CheckBits
  block : Block checks D C R
  input : Op Label A
  iso : inputᴴ * input = 1

attribute [instance] Bay.fin Bay.dec Bay.fc Bay.dc

namespace Bay

variable {I J P : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype P] [DecidableEq P]

def full {c : CSS I A} {M : Checks c J J} (b : Block M D C R) : Bay I A D C R where
  Label := A
  CheckBits := J
  css := c
  checks := M
  block := b
  input := 1
  iso := by simp

variable (s : Bay I A D C R) (t : Bay J B D C R)

def flat := s.css.encode * s.input

abbrev live (b : Ports (Fin n) I P) : Frame n A :=
  (Ready.frame b s.css).sub s.input s.iso

abbrev frame (f : I ↪ Fin n) : Frame n A := s.live (Ports.choose f)

omit [Fintype A] in
theorem protectedAt (f : I ↪ Fin n) (le : g.cap ≤ R) :
    Address.Protected g (s.frame f) := fun _ _ _ _ => s.block.dist.mono le

theorem replug {Q : Type} [Fintype Q] [DecidableEq Q] (p : Ports (Fin n) I P)
    (o : Ports (Fin n) J Q) (f : I ≃ J) (eq : ∀ i, p.data i = o.data (f i))
    {U : Op B A} (act : ∀ x i, s.flat (x ∘ f) i = (t.flat * U) x i)
    (le : r ≤ R) :
    Change r (s.live p) (t.live o) U :=
  Ports.reorder s.iso t.iso (t.block.dist.mono le) f eq act

theorem work {Q : Type} [Fintype Q] [DecidableEq Q] (p : Ports (Fin n) I P)
    (o : Ports (Fin n) I Q) (eq : ∀ i, p.data i = o.data i) (le : r ≤ R) :
    Change r (s.live p) (s.live o) (1 : Mat A) :=
  s.replug s p o (Equiv.refl _) eq (by intro x i; rw [Matrix.mul_one]; rfl) le

def sub (V : Op A X) (h : Vᴴ * V = 1) : Bay I X D C R where
  Label := s.Label
  CheckBits := s.CheckBits
  css := s.css
  checks := s.checks
  block := s.block
  input := s.input * V
  iso := iso_mul s.iso h

def pair : Bay (I ⊕ J) (A × B) D C R where
  Label := s.Label × t.Label
  CheckBits := s.CheckBits ⊕ t.CheckBits
  css := (Ports.plain I J).together s.css t.css (Equiv.refl _)
  checks := (Ports.plain I J).checks (Ports.plain _ _) (Equiv.refl _) s.checks t.checks
  block := s.block.product t.block _ _ _
  input := s.input ⊗ₖ t.input
  iso := by rw [conjTranspose_kronecker,← mul_kronecker_mul,s.iso,t.iso,one_kronecker_one]

omit [Fintype A] [Fintype B] in
theorem flat_pair (x : Word (I ⊕ J)) (a : A × B) :
    (s.pair t).flat x a = s.flat (x ∘ Sum.inl) a.1 * t.flat (x ∘ Sum.inr) a.2 := by
  let p := Ports.plain I J
  have e : wire p.split * (s.pair t).css.encode = s.css.encode ⊗ₖ t.css.encode := by
    ext ⟨x,y⟩ a
    rw [wire_left]
    exact p.together_encode s.css t.css (Equiv.refl _) x y a
  have j : wire p.split * (s.pair t).flat = s.flat ⊗ₖ t.flat := by
    unfold flat
    rw [← Matrix.mul_assoc,e]
    exact (mul_kronecker_mul _ _ _ _).symm
  have w := congrArg (fun M => M (p.split x) a) j
  rw [wire_left,Equiv.symm_apply_apply] at w
  exact w

end Bay


open Ports Ready

/-- Minimum per-operation reserve. Both the raw report budget and the
additional charge of a gadget scale with the cap on the *whole* bank. -/
def Allows (g : Bank m n) (D C R k : ℕ) : Prop :=
  ∃ d : ℕ, 2*D + 13 + k ≤ d ∧
    Terms g D C R d ((1+2*C+k)*budget d g.cap g.cap)

namespace Allows
variable {k l : ℕ}

theorem reduce (a : Allows g D C R k) (h : l ≤ k) : Allows g D C R l := by
  obtain ⟨d,t,u⟩ := a
  exact ⟨d,by omega,Rack.less u (Nat.mul_le_mul_right _ (by omega))⟩

theorem margin (a : Allows g D C R k) : g.Margin := by
  obtain ⟨_,_,w⟩ := a
  exact w.margin

theorem room (a : Allows g D C R k) : g.cap ≤ R := by
  obtain ⟨_,_,w⟩ := a
  exact w.room

theorem service (a : Allows g D C R k) :
    ∃ d : ℕ, 2*D+13+k ≤ d ∧
      Terms g D C R d (budget d g.cap g.cap + 2*C*budget d g.cap g.cap) := by
  obtain ⟨d,t,u⟩ := a
  refine ⟨d,t,Rack.less u ?_⟩
  rw [add_mul,add_mul,one_mul]
  exact Nat.le_add_right _ _

theorem unit (a : Allows g D C R k) :
    ∃ d : ℕ, 2*D+13+k ≤ d ∧ Terms g D C R d (budget d g.cap g.cap) := by
  obtain ⟨d,t,u⟩ := a.service
  exact ⟨d,t,Rack.less u (Nat.le_add_right _ _)⟩

def period (D k : ℕ) := 2*D+13+k

def lossRate (D C k : ℕ) :=
  Ready.reserve D C ((1+2*C+k)*budget (period D k) 1 1)

/-- No smallness assumption on an individual subblock's share of
the faults. Select the denominator once after taking the graph union. -/
theorem budgeted (a : Installation m n) {loss : ℕ} (pos : 0 < loss)
    (size : lossRate D C k * n ≤ R * loss) :
    let g := Costs.bank a D C (period D k) loss
    n < (g.cap+1)*loss ∧ 1 ≤ g.b ∧ 1 ≤ g.slots ∧ (g.b+1)*g.slots*loss ≤ g.denom ∧
    Allows g D C R k := by
  intro g
  have hi : n < (g.cap+1)*loss :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have eq : (g.b+1)*g.slots*loss ≤ g.denom := by simp [g,Costs.bank,Costs.threshold]
  have u : g.Margin := ⟨fun _ hp => Compiler.margin hi eq hp⟩
  have dist : lossRate D C k * g.cap ≤ R := by
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self n loss)).trans size
  refine ⟨hi,Nat.le_add_right _ _,le_rfl,eq,period D k,le_rfl,?_⟩
  rw [Ready.rate _ g.cap,← mul_assoc]
  exact Terms.of_rate u le_rfl le_rfl (by simp [g,Costs.bank,Costs.gain]) dist

end Allows

/-- A graph chosen before any free parameters of P, including all
variable masks. Every larger installation that contains it works. -/
def Menu (D C R k : ℕ) (P : Bank m n → Prop) : Prop :=
  ∃ G : Hardware (Fin n), G.bounded k ∧
    ∀ g, includes g.layout.graph G → Allows g D C R k → P g

namespace Menu
variable {k l : ℕ} {P Q : Bank m n → Prop}

theorem map (a : Menu D C R k P)
    (b : ∀ g, Allows g D C R k → P g → Q g) : Menu D C R k Q := by
  obtain ⟨G,deg,h⟩ := a
  exact ⟨G,deg,fun g e w => b g w (h g e w)⟩

theorem more (a : Menu D C R k P) (le : k ≤ l) : Menu D C R l P := by
  obtain ⟨G,deg,h⟩ := a
  exact ⟨G,fun i => (deg i).trans le,fun g e w => h g e (w.reduce le)⟩

theorem both (a : Menu D C R k P) (b : Menu D C R l Q) :
    Menu D C R (k+l) (fun g => P g ∧ Q g) := by
  obtain ⟨G,deg,h⟩ := a
  obtain ⟨H,c,j⟩ := b
  refine ⟨overlay G H,overlay_degree deg c,fun g e w => ?_⟩
  exact ⟨h g (fun i t f => e i t (by simp [overlay,f])) (w.reduce (Nat.le_add_right _ _)),
    j g (fun i t f => e i t (by simp [overlay,f])) (w.reduce (Nat.le_add_left _ _))⟩

theorem empty (a : ∀ g, Allows g D C R 0 → P g) : Menu D C R 0 P :=
  ⟨⟨fun _ _ => false,fun _ _ => rfl,fun _ => rfl⟩,by intro i; simp,fun g _ => a g⟩

theorem all {T : Type} [Fintype T] (F : T → Bank m n → Prop)
    (work : ∀ t, Menu D C R k (F t)) :
    Menu D C R (Fintype.card T*k) (fun g => ∀ t, F t g) := by
  suffices h : ∀ s : Finset T, Menu D C R (s.card*k) (fun g => ∀ t ∈ s, F t g) from
    (h Finset.univ).map fun _ _ b t => b t (Finset.mem_univ _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_mul]
    exact empty (by simp)
  | @insert t s ht ih =>
    rw [Finset.card_insert_of_notMem ht,Nat.succ_mul]
    exact (ih.both (work t)).map fun _ _ b u hu =>
      (Finset.mem_insert.mp hu).elim (fun e => e.symm ▸ b.2) (b.1 u)

end Menu

namespace Ports

variable {I S : Type} [Fintype I] [Fintype S]

theorem enough (f : I ↪ Fin n) (h : Fintype.card I + Fintype.card S ≤ n) :
    ∃ k : ℕ, ∃ p : Ports (Fin n) I (S ⊕ Fin k), ∀ i, p.data i = f i := by
  let b := choose f
  have t := Fintype.card_congr b.site
  rw [Fintype.card_sum,Fintype.card_fin] at t
  let k := n - (Fintype.card I + Fintype.card S)
  let v := Fintype.equivOfCardEq (α:=Rest f) (β:=S ⊕ Fin k)
    (by rw [Fintype.card_sum,Fintype.card_fin]; unfold k; omega)
  exact ⟨k,⟨b.site.trans (Equiv.sumCongr (Equiv.refl _) v)⟩,fun _ => rfl⟩

abbrev tailSites {K : Type} (u : (I ⊕ K) ↪ Fin n) : K ↪ Fin n :=
  ⟨fun i => u (.inr i),fun _ _ h => Sum.inr.inj (u.injective h)⟩

theorem extendSites (f : I ↪ Fin n) (h : Fintype.card S + Fintype.card I ≤ n) :
    ∃ u : (S ⊕ I) ↪ Fin n, tailSites u = f := by
  obtain ⟨k,p,hp⟩ := enough f (Nat.add_comm _ _ ▸ h : Fintype.card I + Fintype.card S ≤ n)
  let v : Ports (Fin n) (I ⊕ S) (Fin k) :=
    ⟨p.site.trans (Equiv.sumAssoc _ _ _).symm⟩
  exact ⟨(Equiv.sumComm _ _).toEmbedding.trans v.data,Function.Embedding.ext hp⟩

end Ports


namespace Bay
variable {L I J S : Type} [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

omit [Fintype A] [DecidableEq A] in
theorem measure_entry (x : Bool) (e : A ≃ Word L × B) (z : Word L) (b : B) (a : A) :
    CSS.measure x e z b a = CSS.basis L x z (e a).1 * (1 : Mat B) b (e a).2 := by
  rw [CSS.measure,← Matrix.mul_assoc,wire_mul_entry]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,read,Matrix.one_apply,ite_mul,mul_ite]

theorem seed_keep (x : Bool) (M : Op B A) :
    CSS.seed x (Equiv.refl (Word L × B)) * M =
      ((1 : Mat (Word L)) ⊗ₖ M) * CSS.seed x (Equiv.refl _) := by
  ext ⟨i,b⟩ a
  simp [Matrix.mul_apply,CSS.seed_entry,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]
  rw [Finset.sum_eq_single b, Finset.sum_eq_single a] <;> simp_all [eq_comm,mul_comm]

theorem read_keep (x : Bool) (M : Op B A) (z : Word L) :
    CSS.measure x (Equiv.refl (Word L × B)) z * ((1 : Mat (Word L)) ⊗ₖ M) =
      M * CSS.measure x (Equiv.refl _) z := by
  ext b ⟨i,a⟩
  simp [Matrix.mul_apply,measure_entry,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,
    mul_comm]
  rw [Finset.sum_eq_single b, Finset.sum_eq_single a] <;> simp_all [eq_comm]

def area (s : Bay I A D C R) := Fintype.card I + Fintype.card s.CheckBits

omit [Fintype A] [Fintype B] in
theorem area_pair (s : Bay I A D C R) (t : Bay J B D C R) :
    (s.pair t).area = s.area + t.area := by
  change Fintype.card (I ⊕ J) + Fintype.card (s.CheckBits ⊕ t.CheckBits) = _
  simp only [area,Fintype.card_sum]
  omega

def Service (g : Bank m n) (s : Frame n A) (t : Frame n (Word L × A)) :=
  ∀ x, g.Lift s t 1 (CSS.seed x (Equiv.refl _)) ∧
    g.Paths t s 1 (CSS.measure x (Equiv.refl _))

/-- One patch, shared by zero, plus and both reads. All four calls
refresh the retained state, with its full input promise. -/
theorem service {c : CSS I (Word L)} {M : Checks c S S} (b : Block M D C R)
    (add : c.Additive) (t : Bay J B D C R) (f : (I ⊕ J) ↪ Fin n)
    (room : (full b).area + t.area ≤ n) :
    Menu D C R (4*D) (fun g : Bank m n =>
      Service g (t.frame (tailSites f)) (((full b).pair t).frame f)) := by
  let p := plain I J
  let s := (full b).pair t
  obtain ⟨k,o,ho⟩ := enough (S:=S ⊕ t.CheckBits) f (show s.area ≤ n from
    (area_pair _ _).le.trans room)
  let u : Ports ((S ⊕ t.CheckBits) ⊕ Fin k) S (t.CheckBits ⊕ Fin k) :=
    ⟨Equiv.sumAssoc _ _ _⟩
  let old := t.block.padded (plain t.CheckBits (Fin k))
  let joined := b.product old p u (Equiv.refl _)
  refine ⟨_,joined.degree o,?_⟩
  intro g w ok x
  obtain ⟨d,dep,terms⟩ := ok.service
  have j := (Rack.service p u o b old add (Equiv.refl _) w terms (by omega)).2 x
  let v := Rack.retire o p
  have hv (i) : v.data i = (choose (tailSites f)).data i := ho (.inr i)
  have hw (i) : o.data i = (choose f).data i := ho i
  have a : g.Lift (t.live v) (s.live o) 1 (CSS.seed x (Equiv.refl _)) :=
    j.1.sub t.iso s.iso (seed_keep x t.input)
  have h : g.Paths (s.live o) (t.live v) 1 (CSS.measure x (Equiv.refl _)) :=
    j.2.sub s.iso t.iso (fun y => ⟨1,by rw [one_smul]; exact read_keep x t.input y⟩)
  exact ⟨(t.work _ v (fun i => (hv i).symm) ok.room).adapt
      (s.work o _ hw ok.room) a ok.margin (fun _ => ⟨1,by simp⟩),
    (s.work _ o (fun i => (hw i).symm) ok.room).adapt
      (t.work v _ hv ok.room) h ok.margin (fun _ => ⟨1,by simp⟩)⟩

end Bay


namespace Ports
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] (p : Ports K I J)

def spreadGraph (G : Hardware I) : Hardware K where
  adj i j := match p.site i, p.site j with
    | .inl x,.inl y => G.adj x y
    | _,_ => false
  symm i j := by cases p.site i <;> cases p.site j <;> first | rfl | exact G.symm _ _
  simple i := by cases p.site i <;> first | rfl | exact G.simple _

omit [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq K] in
theorem spread_degree {G : Hardware I} (a : G.bounded d) : (p.spreadGraph G).bounded d := by
  intro i
  obtain ⟨v,rfl⟩ := p.site.symm.surjective i
  cases v with
  | inl x =>
    let u := Finset.univ.filter fun j => G.adj x j
    apply le_trans _ (a x)
    rw [← (show (u.map p.data).card = u.card from Finset.card_map p.data)]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨b,rfl⟩ := p.site.symm.surjective j
    cases b with
    | inl y =>
      exact Finset.mem_map.mpr ⟨y,by simpa [spreadGraph,u] using hj,rfl⟩
    | inr y => simp [spreadGraph] at hj
  | inr y => simp [spreadGraph]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem induced {G : Hardware I} {H : Hardware K} (h : includes H (p.spreadGraph G)) :
    includes (p.within H) G := by
  intro i j e
  apply h
  change (p.spreadGraph G).adj (p.site.symm (.inl i)) (p.site.symm (.inl j)) = true
  simp [spreadGraph,e]

abbrev insert (z : Word J) (x : Word I) := p.split.symm (x,z)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem inserted (z : Word J) (x : Word I) (i : I) :
    p.insert z x (p.data i) = x i :=
  congrFun (congrArg Prod.fst (p.split.apply_symm_apply (x,z))) i

omit [Fintype I] [Fintype J] [DecidableEq J] [Fintype K] in
theorem at_shift (z : Word J) (x : Word I) (i : I) (b : Bit) :
    p.insert z (x + Pi.single i b) = p.insert z x + Pi.single (p.data i) b := by
  apply p.split.injective
  rw [insert,Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    change _ = p.insert z x (p.data j) + (Pi.single (p.data i) b : Word K) (p.data j)
    simp [inserted,Pi.single_apply]
  funext j
  have h : p.insert z x (p.work j) = z j :=
    congrFun (congrArg Prod.snd (p.split.apply_symm_apply (x,z))) j
  change _ = p.insert z x (p.work j) + (Pi.single (p.data i) b : Word K) (p.work j)
  simp [h,Ne.symm (p.apart i j)]

omit [Fintype J] [DecidableEq J] in
theorem with_work (z : Word J) (U : Mat (Word K)) (g : Gate I) (a : Word K) (x : Word I) :
    (U * (Padding.move p.data g).op) a (p.insert z x) =
      ((U * p.port z) * g.op) a x := by
  change _ = ((U * wire (p.insert z)) * g.op) a x
  cases g with
  | had i =>
    rw [Padding.move,Gate.op,Gate.op,Grouped.had_right,Grouped.had_right,wire_mul_entry,
      wire_mul_entry,inserted,at_shift]
  | rot k i =>
    rw [Padding.move,Gate.op,Gate.op,rotK,rotK,mul_diagonal,mul_diagonal,wire_mul_entry,inserted]
  | cx i j h | ccx i t j h _ _ =>
    simp only [Padding.move,Gate.op,wire_mul_entry,controller,inserted,at_shift]

omit [Fintype J] [DecidableEq J] in
theorem beside (z : Word J) (U : Mat (Word K)) (l : List (Gate I)) :
    U * gatesOp (l.map (Padding.move p.data)) * p.port z =
      U * p.port z * gatesOp l := by
  induction l with
  | nil => simp [gatesOp]
  | cons g l ih =>
    rw [List.map_cons,gatesOp,gatesOp,← Matrix.mul_assoc,← Matrix.mul_assoc (U * p.port z),← ih]
    ext a x
    rw [port,wire_mul_entry]
    exact p.with_work z _ g a x

omit [Fintype J] [DecidableEq J] in
/-- Lifting an arbitrary physical Clifford+T circuit leaves every
basis value on the other ports unchanged. -/
theorem all_work {G : Hardware K} {U : Mat (Word I)}
    (h : realizes (p.within G) d U) :
    ∃ V, realizes G d V ∧ ∀ z, V * p.port z = p.port z * U := by
  obtain ⟨l,hl,t,rfl⟩ := h
  refine ⟨eval (l.map p.liftSlice),⟨_,?_,by simpa using t,rfl⟩,fun z => ?_⟩
  · intro v hv g hg
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    have hw := hl u hu f hf
    refine ⟨by have a := hw.1; cases f <;> exact a,?_⟩
    intro i hi j hj ne
    rw [Padding.sites] at hi hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hj
    exact hw.2 _ hx _ hy (fun e => ne (congrArg p.data e))
  clear hl t
  induction l with
  | nil => simp [eval]
  | cons u l ih =>
    rw [List.map_cons,eval,eval]
    change eval (l.map p.liftSlice) * gatesOp (u.ops.map (Padding.move p.data)) * p.port z = _
    rw [beside,ih,Matrix.mul_assoc]

theorem by_columns {V : Mat (Word K)} {U : Mat (Word I)}
    (h : ∀ z, V * p.port z = p.port z * U) :
    wire p.split * V = (U ⊗ₖ (1 : Mat (Word J))) * wire p.split := by
  ext ⟨x,y⟩ w
  obtain ⟨⟨a,b⟩,rfl⟩ := p.split.symm.surjective w
  rw [wire_left,wire_mul_entry,Equiv.apply_symm_apply,kronecker_apply]
  have e := congrArg (fun M => M (p.insert y x) a) (h b)
  rw [p.at_port,insert,Equiv.apply_symm_apply,port,wire_mul_entry] at e
  simpa [Matrix.one_apply,mul_ite] using e

theorem alongside {G : Hardware K} {U : Mat (Word I)}
    (h : realizes (p.within G) d U) :
    realizes G d (p.embed (U ⊗ₖ (1 : Mat (Word J)))) := by
  obtain ⟨V,v,k⟩ := p.all_work h
  rwa [embed,Matrix.mul_assoc,← p.by_columns k,← Matrix.mul_assoc,
    show wire p.split.symm * wire p.split = 1 from wire_inv p.split.symm,Matrix.one_mul]

end Ports


/-- One sparse unitary family. Its graph and circuit length are
bounded uniformly, including for parameters chosen after installation. -/
def Pattern {I : Type} [Fintype I] [DecidableEq I] {T : Type}
    (k : ℕ) (U : T → Mat (Word I)) : Prop :=
  ∃ G : Hardware I, G.bounded k ∧ ∀ H, includes H G → ∀ t, realizes H k (U t)

namespace Pattern
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {k : ℕ} {T : Type} {U : T → Mat (Word I)}

theorem beside (p : Ports J I X) (h : Pattern k U) :
    Pattern k (fun t => p.embed (U t ⊗ₖ (1 : Mat (Word X)))) := by
  obtain ⟨G,d,a⟩ := h
  exact ⟨p.spreadGraph G,p.spread_degree d,fun _ inc t =>
    p.alongside (a _ (p.induced inc) t)⟩

theorem assign (f : I ↪ Fin n) (h : Pattern k U) :
    Menu D C R k (fun g : Bank m n => ∀ t, realizes ((choose f).within g.layout.graph) k (U t)) := by
  obtain ⟨G,d,a⟩ := h
  exact ⟨_,(choose f).spread_degree d,fun g e _ => a _ ((choose f).induced e)⟩

end Pattern

namespace Bay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {T : Type} {k : ℕ} (s : Bay I A D C R)

omit [Fintype A] in
theorem mount (f : I ↪ Fin n) (h : s.area ≤ n) :
    Menu D C R (4*D) (fun g : Bank m n =>
      Nonempty (Ready (choose f) s.css g.layout.graph D C R)) := by
  let b := choose f
  let k := n - s.area
  have t := Fintype.card_congr b.site
  rw [Fintype.card_sum,Fintype.card_fin] at t
  let e : Ports (Rest f) s.CheckBits (Fin k) :=
    ⟨Fintype.equivOfCardEq (by
      rw [Fintype.card_sum,Fintype.card_fin]
      unfold k area
      unfold area at h
      omega)⟩
  let w := s.block.padded e
  exact ⟨_,w.degree b,fun _ g _ => ⟨w.install b g⟩⟩

theorem act (s' : Bay I B D C R) (f : I ↪ Fin n) (h : s'.area ≤ n)
    {U : T → Mat (Word I)} (p : Pattern k U) (V : T → Op B A)
    (action : ∀ t, U t * s.flat = s'.flat * V t) :
    Menu D C R (4*D+k) (fun g : Bank m n =>
      ∀ t, g.Lift (s.frame f) (s'.frame f) 1 (V t)) := by
  refine ((s'.mount f h).both (p.assign f)).map ?_
  rintro g a ⟨⟨z⟩,net⟩ t
  obtain ⟨d,dep,w⟩ := a.unit
  obtain ⟨W,hw,e⟩ := (choose f).embed_run ((net t).relax (show k ≤ d by omega))
  refine z.move w _ s.iso _ s'.iso hw (V t) 0 ?_
  rw [← Matrix.mul_assoc,e,Matrix.mul_assoc]
  exact congrArg ((choose f).port 0 * ·) (action t)

theorem paired_run (s' : Bay I B D C R) (t : Bay J X D C R) (f : (I ⊕ J) ↪ Fin n)
    (room : s'.area + t.area ≤ n) {U : T → Mat (Word I)} (p : Pattern k U)
    (V : T → Op B A) (action : ∀ z, U z * s.flat = s'.flat * V z) :
    Menu D C R (4*D+k) (fun g : Bank m n =>
      ∀ z, g.Lift ((s.pair t).frame f) ((s'.pair t).frame f) 1 (V z ⊗ₖ (1 : Mat X))) := by
  let b := plain I J
  refine (s.pair t).act (s'.pair t) f ((area_pair _ _).le.trans room) (p.beside b) _ ?_
  intro z
  have join (U : Type) [DecidableEq U] (p : Bay I U D C R) :
      wire b.split * (p.pair t).flat = p.flat ⊗ₖ t.flat := by
    ext ⟨x,y⟩ u
    rw [wire_left,flat_pair]
    have e := b.split.apply_symm_apply (x,y)
    change p.flat (b.split (b.split.symm (x,y))).1 u.1 *
      t.flat (b.split (b.split.symm (x,y))).2 u.2 = _
    rw [e]
    rfl
  have cancel : wire b.split.symm * wire b.split = 1 := wire_inv b.split.symm
  rw [embed,Matrix.mul_assoc,Matrix.mul_assoc,join,← mul_kronecker_mul,action,
    Matrix.one_mul,← Matrix.mul_one t.flat,mul_kronecker_mul,← join,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,cancel,Matrix.one_mul]

end Bay


namespace Pattern
variable {I J L T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L]

theorem free {U : T → Mat (Word I)} (h : ∀ G t, realizes G d (U t)) :
    Pattern d U :=
  ⟨⟨fun _ _ => false,fun _ _ => rfl,fun _ => rfl⟩,by intro i; simp,fun G _ => h G⟩

theorem pauli_all (e : T → Error I) : Pattern 10 (fun t => pauli (e t)) :=
  free (fun G t => realizes.paulis G (e t))

theorem shear_all (b : Ports L I J) {M : Check I J}
    (col : Check.Spread M D) (row : Check.Spread (Check.trans M) D) :
    Pattern (2*D+1) (fun _ : Unit => b.embed (shear M)) := by
  refine ⟨b.fabric M,fun i => (b.fabric_degree M col row i).trans (by omega),?_⟩
  intro G inc _
  exact b.network ((b.wires _).mp inc) col row

end Pattern

namespace Bay
variable {I J L S P F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P]
  [Fintype F] [DecidableEq F]

theorem offset (s : Bay I (Word L) D C R) {c : CSS I (Word L)}
    (flat : s.flat = c.encode) (h : c.Additive) (t : Bay J A D C R) (f : (I ⊕ J) ↪ Fin n)
    (room : s.area + t.area ≤ n) :
    Menu D C R (4*D+10) (fun g : Bank m n => ∀ y : Word L,
      g.Lift ((s.pair t).frame f) ((s.pair t).frame f) 1
        (wire fun z : Word L × A => (z.1+y,z.2))) := by
  refine (s.paired_run s t f room (Pattern.pauli_all (fun y => (c.rep y,0)))
    (fun y => wire (fun x => x+y)) ?_).map ?_
  · intro y
    rw [flat,← h.translate]
    have e : pauli (c.rep y,0) = wire (fun x => x+c.rep y) := by
      ext v x
      have a : x = v + c.rep y ↔ v = x + c.rep y :=
        ⟨fun w => by rw [w,add_twice],fun w => by rw [w,add_twice]⟩
      simp [pauli,wire,a]
    rw [e]
  intro g _ j y
  have e := j y
  rw [wire_tensor] at e
  exact e

theorem character (s : Bay I (Word L) D C R) {c : CSS I (Word L)}
    (flat : s.flat = c.encode) (h : c.Additive) (t : Bay J A D C R) (f : (I ⊕ J) ↪ Fin n)
    (room : s.area + t.area ≤ n) :
    Menu D C R (4*D+10) (fun g : Bank m n => ∀ φ : Module.Dual Bit (Word L),
      g.Signs ((s.pair t).frame f) 1 (fun z => φ z.1)) := by
  choose e he using Ready.character_witness h
  refine (s.paired_run s t f room (Pattern.pauli_all (fun φ => (0,e φ)))
    (fun φ => diagonal (fun x => sgn (φ x))) (fun φ => by rw [flat,he])).map ?_
  intro g _ j φ
  have a : diagonal (fun x => sgn (φ x)) ⊗ₖ (1 : Mat A) =
      diagonal (fun z : Word L × A => sgn (φ z.1)) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases h : x = y <;> simp [diagonal,Matrix.one_apply,h]
  have r := j φ
  rw [a] at r
  exact r

theorem flat_full {s : CSS I A} {M : Checks s J J} (h : Block M D C R) :
    (full h).flat = s.encode := Matrix.mul_one _

/-- Induced map of an actual binary matrix on full logical labels. -/
structure Addition (s : CSS I (Word L)) (t : CSS J (Word S)) (M : Check I J) : Prop where
  source : s.Additive
  target : t.Additive
  words : ∀ x ∈ s.words, M x ∈ t.words
  shifts : ∀ x ∈ s.shifts, M x ∈ t.shifts

namespace Addition
variable {s : CSS I (Word L)} {t : CSS J (Word S)} {M : Check I J}
  (a : Addition s t M)

def map (a : Addition s t M) : Check L S where
  toFun x := t.classOf (M (s.rep x))
  map_add' x y := by
    have h := a.shifts _ (a.source x y)
    rw [map_add,map_add] at h
    have z := a.target.class_shift h
    rw [a.target.class_add (a.words _ (s.word _))
      (t.words.add_mem (a.words _ (s.word _)) (a.words _ (s.word _))),
      a.target.class_add (a.words _ (s.word _)) (a.words _ (s.word _))] at z
    exact funext fun i => (bit_add_zero _ _).mp (congrFun z i)
  map_smul' b x := by
    rcases (by decide : ∀ i : Bit, i = 0 ∨ i = 1) b with rfl|rfl
    · rw [zero_smul,RingHom.id_apply,zero_smul]
      exact a.target.class_shift (a.shifts _ a.source.zero)
    simp

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] in
theorem zero (x : Word L) : a.map x = 0 ↔ M (s.rep x) ∈ t.shifts := by
  have j := t.rep_class (a.words _ (s.word x))
  change t.classOf _ = 0 ↔ _
  constructor
  · intro e
    rw [e] at j
    exact (t.shifts.add_mem_iff_left a.target.zero).mp j
  exact a.target.class_shift

abbrev swap (I J : Type) : Ports (J ⊕ I) I J := ⟨Equiv.sumComm _ _⟩

theorem exact_sum (s₀ : Bay I (Word L) D C R) (t₀ : Bay J (Word S) D C R)
    (h : s₀.flat = s.encode) (k : t₀.flat = t.encode) :
    (swap I J).embed (shear M) * (t₀.pair s₀).flat =
      (t₀.pair s₀).flat * reverseShear a.map := by
  let b := swap I J
  let e := Equiv.prodComm (Word S) (Word L)
  have j : wire b.split * (t₀.pair s₀).flat = (s.encode ⊗ₖ t.encode) * wire e := by
    ext ⟨x,y⟩ ⟨u,v⟩
    rw [wire_left,flat_pair,k,h,wire_mul_entry,mul_comm]
    have m := b.split.apply_symm_apply (x,y)
    change s.encode (b.split (b.split.symm (x,y))).1 v *
      t.encode (b.split (b.split.symm (x,y))).2 u = _
    rw [m]
    rfl
  have w : wire (fun v : Word L × Word S => (v.1,t.addLabel (M (s.rep v.1)) v.2)) *
      wire e = wire e * reverseShear a.map := by
    rw [reverseShear,wire_mul,wire_mul]
    congr 1
    funext x
    change (_,t.classOf (_ + t.rep x.1)) = (x.2,x.1+a.map x.2)
    rw [a.target.class_add (a.words _ (s.word _)) (t.word _),CSS.Additive.class_rep,add_comm]
    rfl
  have c : wire b.split.symm * wire b.split = 1 := wire_inv b.split.symm
  change b.embed (shear M) * (t₀.pair s₀).flat = _
  rw [embed,Matrix.mul_assoc,Matrix.mul_assoc,j,← Matrix.mul_assoc (shear M),
    s.full_shear t M a.words a.shifts, Matrix.mul_assoc (s.encode ⊗ₖ t.encode),w,
    ← Matrix.mul_assoc (s.encode ⊗ₖ t.encode),← j,← Matrix.mul_assoc,← Matrix.mul_assoc,c,
    Matrix.one_mul]

theorem install (s₀ : Bay I (Word L) D C R) (t₀ : Bay J (Word S) D C R)
    (h : s₀.flat = s.encode) (k : t₀.flat = t.encode) (u : Bay P A D C R)
    (f : ((J ⊕ I) ⊕ P) ↪ Fin n) (room : (t₀.pair s₀).area + u.area ≤ n)
    (col : Check.Spread M d) (row : Check.Spread (Check.trans M) d) :
    Menu D C R (4*D+(2*d+1)) (fun g : Bank m n =>
      g.Lift (((t₀.pair s₀).pair u).frame f) (((t₀.pair s₀).pair u).frame f) 1
        (reverseShear a.map ⊗ₖ (1 : Mat A))) :=
  ((t₀.pair s₀).paired_run _ u f room (Pattern.shear_all (swap I J) col row)
    (fun _ => reverseShear a.map) (fun _ => a.exact_sum s₀ t₀ h k)).map fun _ _ j => j ()

end Addition
end Bay


namespace Bay
variable {I J P : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype P] [DecidableEq P]

abbrev relabel (f : I ↪ Fin n) (e : J ≃ I) := e.toEmbedding.trans f

theorem reshape (s : Bay I A D C R) (t : Bay J B D C R) (f : I ↪ Fin n) (e : J ≃ I)
    (a : A ≃ B) (eq : ∀ x y, s.flat x y = t.flat (x ∘ e) (a y)) (le : r ≤ R) :
    Change r (s.frame f) (t.frame (relabel f e)) (wire a) ∧
    Change r (t.frame (relabel f e)) (s.frame f) (wire a.symm) := by
  constructor
  · refine s.replug t _ _ e.symm (fun i => ?_) ?_ le
    · exact congrArg f (e.apply_symm_apply i).symm
    intro x y
    rw [wire_mul_entry,eq,show ((x ∘ e.symm) ∘ e) = x by ext i; simp]
  refine t.replug s _ _ e (fun _ => rfl) ?_ le
  intro x y
  rw [wire_mul_entry,eq x (a.symm y),Equiv.apply_symm_apply]

theorem swap (s : Bay I A D C R) (t : Bay J B D C R) (f : (I ⊕ J) ↪ Fin n) (le : r ≤ R) :
    let p := (s.pair t).frame f
    let q := (t.pair s).frame (relabel f (Equiv.sumComm _ _))
    Change r p q (wire (Equiv.prodComm _ _)) ∧
      Change r q p (wire (Equiv.prodComm _ _)) := by
  exact (s.pair t).reshape (t.pair s) f (Equiv.sumComm _ _) (Equiv.prodComm _ _)
    (by intro x y; rw [flat_pair,flat_pair,mul_comm]; rfl) le

theorem group (s : Bay I A D C R) (t : Bay J B D C R) (u : Bay P X D C R)
    (f : (I ⊕ J ⊕ P) ↪ Fin n) (le : r ≤ R) :
    let p := (s.pair (t.pair u)).frame f
    let q := ((s.pair t).pair u).frame (relabel f (Equiv.sumAssoc _ _ _))
    Change r p q (wire (Equiv.prodAssoc _ _ _).symm) ∧
      Change r q p (wire (Equiv.prodAssoc _ _ _)) := by
  exact (s.pair (t.pair u)).reshape ((s.pair t).pair u) f
    (Equiv.sumAssoc _ _ _) (Equiv.prodAssoc _ _ _).symm
    (by intro x y; rw [flat_pair,flat_pair,flat_pair,flat_pair,mul_assoc]; rfl) le

omit [Fintype X] in
theorem frame_sub (s : Bay I A D C R) (V : Op A X) (h : Vᴴ * V = 1)
    (f : I ↪ Fin n) :
    (s.sub V h).frame f = (s.frame f).sub V h := by
  have e : ∀ (b : Type) [Fintype b] [DecidableEq b] (a : Boundary b s.Label),
      a.sub (s.input * V) (iso_mul s.iso h) = (a.sub s.input s.iso).sub V h := by
    intro b _ _ a
    simp only [Boundary.sub,Matrix.mul_assoc]
  change (⟨fun E _ _ => ((choose f).boundary s.css E).sub (s.input * V)
    (iso_mul s.iso h)⟩ : Frame n X) = _
  simp only [e]

theorem frame_full {c : CSS I A} {M : Checks c J J} (h : Block M D C R)
    (f : I ↪ Fin n) :
    (full h).frame f = Ready.frame (choose f) c := Ready.identity _

end Bay


namespace Test
variable {L S : Type} [Fintype L] [Fintype S] [DecidableEq L] [DecidableEq S]

abbrev add (M : Check L S) (A : Type) (x : Word S × Word L × A) :=
    (x.1 + M x.2.1,x.2)

abbrev shift (A : Type) (x : Word L) : Equiv.Perm (Word L × A) :=
    Equiv.prodCongr (Equiv.addRight x) (Equiv.refl A)

theorem measured (M : Check L S) (b : Word S) :
    CSS.measure false (Equiv.refl (Word S × Word L × A)) b *
      (wire (add M A) * CSS.seed false (Equiv.refl (Word S × Word L × A))) =
        diagonal (fun x : Word L × A => if M x.1 = b then (1 : ℂ) else 0) := by
  rw [CSS.seed_zero,wire_mul]
  ext y x
  rw [wire_mul_entry,Bay.measure_entry]
  by_cases e : y = x <;> simp [CSS.basis,add,Matrix.one_apply,e,eq_comm]

omit [DecidableEq S] in
theorem centered (M : Check L S) (b : Word S) :
    ∃ a : ℂ,
      wire (shift A (Check.lift M b)) * (diagonal
        (fun x : Word L × A => if M x.1 = b then (1 : ℂ) else 0) *
          CSS.seed true (Equiv.refl (Word L × A))) =
        a • CSS.uniform (LinearMap.ker M) (Equiv.refl _) := by
  by_cases h : b ∈ LinearMap.range M
  · refine ⟨amp (Fintype.card (Word L)),?_⟩
    ext ⟨x,y⟩ z
    rw [wire_left,diagonal_mul,CSS.seed_entry,Matrix.smul_apply,CSS.uniform,wire_left]
    have e : (shift A (Check.lift M b)).symm (x,y) = (x+Check.lift M b,y) := by
      apply (shift A (Check.lift M b)).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext (add_twice _ _).symm rfl
    rw [e]
    by_cases ok : M x = 0 <;> simp [Check.lift_eq _ h,ok,CSS.ketOn,LinearMap.mem_ker,CSS.basis,fourier]
    exact Or.inl rfl
  refine ⟨0,?_⟩
  have f (x : Word L × A) : M x.1 ≠ b := fun e => h ⟨x.1,e⟩
  simp [f]

end Test

namespace Test
variable {L S : Type} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]

/-- Preparing the kernel as a complete instrument. A report outside
the image produces the zero operator. -/
theorem prepare (M : Check L S) (s : Frame n A) (t : Frame n (Word L × A))
    (v : Frame n (Word S × Word L × A)) (w : g.Margin)
    (hs : Bay.Service g s t) (ht : Bay.Service g t v)
    (move : g.Lift v v 1 (wire (add M A)))
    (offset : ∀ y : Word L, g.Lift t t 1 (wire fun z => (z.1+y,z.2))) :
    g.Lift s t 5 (CSS.uniform (LinearMap.ker M) (Equiv.refl _)) := by
  have stage := (hs true).1.seq ((ht false).1.seq move w) w
  have read : g.Paths s t 4 (fun b : Word S =>
      (diagonal (fun x : Word L × A => if M x.1 = b then (1 : ℂ) else 0)) *
        CSS.seed true (Equiv.refl (Word L × A))) := by
    refine Compiler.Bank.Paths.bind stage (W:=fun _ => CSS.measure false (Equiv.refl _))
      (fun _ => (ht false).2) w ?_
    intro _ b
    refine ⟨1,?_⟩
    rw [one_smul,← Matrix.mul_assoc,measured]
  exact Compiler.Bank.Paths.bind read (W:=fun b (_ : Unit) => wire (shift A (Check.lift M b)))
    (fun b => offset _) w (fun b _ => centered M b)

end Test


namespace Bay.Addition
variable {I J L S P H K : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype P] [DecidableEq P] [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
  {s : CSS I (Word L)} {t : CSS J (Word S)} {M : Check I J} (a : Addition s t M)

theorem on_front (s₀ : Bay I (Word L) D C R) (t₀ : Bay J (Word S) D C R)
    (h : s₀.flat = s.encode) (k : t₀.flat = t.encode) (u : Bay P A D C R)
    (f : (J ⊕ I ⊕ P) ↪ Fin n) (room : t₀.area + (s₀.area + u.area) ≤ n)
    (col : Check.Spread M d) (row : Check.Spread (Check.trans M) d) :
    Menu D C R (4*D+(2*d+1)) (fun g : Bank m n =>
      let r := (t₀.pair (s₀.pair u)).frame f
      g.Lift r r 1 (wire (Test.add a.map A))) := by
  refine (a.install s₀ t₀ h k u (relabel f (Equiv.sumAssoc _ _ _))
    (by rwa [area_pair,add_assoc]) col row).map ?_
  intro g w j
  obtain ⟨l,r⟩ := t₀.group s₀ u f w.room
  refine Change.adapt l r j w.margin ?_
  intro _
  refine ⟨1,?_⟩
  rw [one_smul,reverseShear,wire_tensor,wire_mul,wire_mul]
  rfl

def price (D d : ℕ) := (4*D + 4*D) + ((4*D+(2*d+1)) + (4*D+10))

/-- Test one joint kernel by adding to a protected zero, reading the
result and translating by a chosen preimage. Only the work for this
test is added beyond the retained block and the new input. -/
theorem kernel {U : Checks s H H} {V : Checks t K K} (bs : Block U D C R)
    (bt : Block V D C R) (u : Bay P A D C R)
    (f : (I ⊕ P) ↪ Fin n) (room : (full bt).area + ((full bs).area + u.area) ≤ n)
    (col : Check.Spread M d) (row : Check.Spread (Check.trans M) d) :
    Menu D C R (price D d) (fun g : Bank m n =>
      g.Lift (u.frame (tailSites f)) (((full bs).pair u).frame f) 5
        (CSS.uniform (LinearMap.ker a.map) (Equiv.refl _))) := by
  have r : (full bs).area + u.area ≤ n := (Nat.le_add_left _ _).trans room
  have h : (full bt).area + ((full bs).pair u).area ≤ n := by rwa [area_pair]
  have j : Fintype.card J + Fintype.card (I ⊕ P) ≤ n :=
    (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans h
  obtain ⟨v,hv⟩ := extendSites f j
  have p := service (m:=m) bs a.source u f r
  have q := service (m:=m) bt a.target ((full bs).pair u) v h
  rw [hv] at q
  have l := a.on_front (m:=m) _ _ (flat_full bs) (flat_full bt) u v room col row
  have w := offset (m:=m) _ (flat_full bs) a.source u f r
  exact ((p.both q).both (l.both w)).map fun _ ok b =>
    Test.prepare a.map _ _ _ ok.margin b.1.1 b.1.2 b.2.1 b.2.2

end Bay.Addition


namespace Bay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype X] in
theorem sub_left (s : Bay I A D C R) (u : Bay J B D C R) (M : Op A X)
    (h : Mᴴ * M = 1) (f : (I ⊕ J) ↪ Fin n) :
    ((s.sub M h).pair u).frame f =
      ((s.pair u).frame f).sub (M ⊗ₖ (1 : Mat B)) (by
        rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,h,
          Matrix.one_mul,one_kronecker_one]) := by
  rw [← frame_sub]
  have e : (s.input*M) ⊗ₖ u.input = (s.input ⊗ₖ u.input) * (M ⊗ₖ (1 : Mat B)) := by
    rw [← mul_kronecker_mul,Matrix.mul_one]
  unfold frame live pair sub
  dsimp only
  simp only [e]

omit [Fintype X] in
theorem sub_right (s : Bay I A D C R) (u : Bay J B D C R) (M : Op B X)
    (h : Mᴴ * M = 1) (f : (I ⊕ J) ↪ Fin n) :
    (s.pair (u.sub M h)).frame f =
      ((s.pair u).frame f).sub ((1 : Mat A) ⊗ₖ M) (by
        rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,h,
          Matrix.one_mul,one_kronecker_one]) := by
  rw [← frame_sub]
  have e : s.input ⊗ₖ (u.input*M) = (s.input ⊗ₖ u.input) * ((1 : Mat A) ⊗ₖ M) := by
    rw [← mul_kronecker_mul,Matrix.mul_one]
  unfold frame live pair sub
  dsimp only
  simp only [e]

theorem restrict_left (s : Bay I A D C R) (t : Bay I X D C R) (u : Bay J B D C R)
    {M : Op A Y} (h : Mᴴ * M = 1) [DecidableEq Z] {N : Op X Z} (k : Nᴴ * N = 1)
    (f : (I ⊕ J) ↪ Fin n) {V : Op X A} {W : Op Z Y}
    (p : g.Lift ((s.pair u).frame f) ((t.pair u).frame f) q (V ⊗ₖ (1 : Mat B)))
    (law : V*M = N*W) :
    g.Lift (((s.sub M h).pair u).frame f) (((t.sub N k).pair u).frame f) q
      (W ⊗ₖ (1 : Mat B)) := by
  rw [sub_left,sub_left]
  apply p.sub
  rw [← mul_kronecker_mul,← mul_kronecker_mul,law]

end Bay

end FTQC.Physical
end
end
