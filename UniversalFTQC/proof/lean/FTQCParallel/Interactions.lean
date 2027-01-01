module

public import FTQCParallel.Profiles

/-! # The complementary scalar interaction on physical coefficients

The second carrier is an ordinary memory throughout. The functional
on the first slot is applied only in the interaction.
-/

@[expose] public section
noncomputable section
namespace FTQC.Scalar.Cube

open JetFlags
open scoped Classical BigOperators

variable {D T G K L V : Type} [Field K] [Algebra Bit K] [CharP K 2]
    [DecidableEq D] [Fintype D] {A : D → Type} [∀ i, Fintype (A i)] [Fintype G]
    {b : Book K T G A} {m : D → ℕ} {r : ℕ} {Y : L → Data D T K}

/-- Coefficient readout on the original copies of a translated
list. Only one direction of the boundary implication is required. -/
structure Carrier (b : Book K T G A) (m : D → ℕ) (r : ℕ) (Y : L → Data D T K) (V : Type) where
  view : Word V →ₗ[Bit] L → Data D T K
  legal : ∀ z i, view z i ∈ space b m 2
  shifts : Submodule Bit (Word V)
  boundary : ∀ z ∈ shifts, ∀ i, ∃ a ∈ space b m 1, view z i = δ a
  send : Space b.sheet r →ₗ[Bit] Word V
  literal : ∀ x i, view (send x) i = mult x.val (Y i)
  closed : ∀ i, δ (Y i) = 0

namespace Carrier

variable (c : Carrier b m r Y V)

theorem cycle {x : Space b.sheet r} {z : Word V} (h : z + c.send x ∈ c.shifts) (i : L) :
    δ (c.view z i) = 0 := by
  obtain ⟨u,_,e⟩ := c.boundary _ h i
  rw [map_add,Pi.add_apply,c.literal] at e
  have hx := congrArg δ e
  rwa [map_add,chain,c.closed,map_zero,add_zero,square] at hx

variable [Fintype T] {n w : D → ℕ}

theorem peel {x : Space b.sheet r} {z : Word V} (h : z + c.send x ∈ c.shifts)
    (i : L) (a : Balanced b w) (grade : n+m=w)
    {u : Data D T K} (hu : Admits b n u) (cl : δ u = 0) :
    Balanced.cross (c.view z i) u = Balanced.cross (mult x.val (Y i)) u := by
  obtain ⟨v,hv,e⟩ := c.boundary _ h i
  have hz := a.adjoint grade hu hv.1
  rw [cl,map_zero,← e,map_add,Pi.add_apply,c.literal,map_add,LinearMap.add_apply] at hz
  exact CharTwo.add_eq_zero.mp hz.symm

theorem shifted (z : Word V) (h : z ∈ c.shifts) (i : L)
    (a : Balanced b w) (grade : n+m=w) {u : Data D T K} (hu : Admits b n u) (cl : δ u = 0) :
    Balanced.cross (c.view z i) u = 0 := by
  obtain ⟨v,hv,e⟩ := c.boundary _ h i
  rw [e,← a.adjoint grade hu hv.1,cl,map_zero]

/-- In the first slot a coefficient section may be multiplied into
the boundary before applying the transposed test. -/
theorem multiply {x : Space b.sheet r} {z : Word V} (h : z + c.send x ∈ c.shifts)
    (i : L) (a : Balanced b w) {s : ℕ} (grade : m + b.scalar s + n=w)
    {u : Data D T K} (hu : Admits b n u) (cl : δ u = 0) (f : Space b.sheet s) :
    Balanced.cross u (mult f.val (c.view z i)) =
      Balanced.cross u (mult (x.val*f.val) (Y i)) := by
  obtain ⟨v,hv,e⟩ := c.boundary _ h i
  have hh : f.val ∈ b.laws (b.scalar s) := f.property
  have hz := a.adjoint grade (move hh hv).1 hu
  rw [cl,map_zero,LinearMap.zero_apply,chain,← e,map_add,Pi.add_apply,c.literal,
    map_add,twice x.val,map_add] at hz
  exact CharTwo.add_eq_zero.mp hz

end Carrier


variable {Z H G₀ : Type} [Fintype Z] [Fintype H] [Fintype G₀]
    {b₀ : Book K Z G₀ A} {u : Book K (Z × H) G A}
    {Q : ℕ} (s : b₀.Scale Q) {I : Finset D} (cut : Module.Dual Bit K)
    {p q a : ℕ}

abbrev PList (u : Book K (Z × H) G A) (I : Finset D) (p : ℕ) (X : Type) :=
  Carrier u (u.degree Q I p) p (left s (I:=I) (H:=H)) X

abbrev NList (u : Book K (Z × H) G A) (I : Finset D) (p : ℕ) (X : Type) :=
  Carrier u (u.mirror Q I p) p (second s (I:=I) (H:=H)) X

omit [CharP K 2] in
theorem cross_value (i : (s.list I).Pairs) (f g : Z × H → K) :
    cut (Balanced.cross (mult g (second s i)) (mult f (left s i))) =
      (s.list I).read cut i (Sheet.total K Z H (f*g)) := by
  rw [gives,LinearMap.comp_apply,twice,pairing]

variable {X Y : Type} (l : PList s u I p X) (t : NList s u I q Y)
    (full : Balanced u (u.full Q)) (scale : u.Scale Q)
    (P : Probe u.sheet (s.list I).Pairs) (rd : P.read = (s.list I).read cut)

include full scale rd in
/-- Each local weight-a coefficient computes the corresponding
summand of the logical form. This holds for arbitrary representatives
of both physical inputs. -/
theorem coefficient (h : a+(p+q)=40) (i : (s.list I).Pairs)
    (x : Word X) (y : Word Y) (f : Space u.sheet p) (g : Space u.sheet q)
    (hx : x + l.send f ∈ l.shifts) (hy : y + t.send g ∈ t.shifts)
    (R : Space u.sheet a) :
    cut (Balanced.cross (t.view y i) (cup (diagonal ∅ R.val) (l.view x i))) =
      P.test i (combine (S:=u.sheet) h R (times (S:=u.sheet) f g)) := by
  have e : u.degree Q I p + u.scalar a + u.mirror Q I q = u.full Q := by
    rw [← Book.increment]
    exact Book.opposite scale I (by omega)
  have hr : R.val ∈ u.laws (u.scalar a) := R.property
  have h₁ := move hr (l.legal x i)
  have h₂ : δ (mult R.val (l.view x i)) = 0 := by rw [chain,l.cycle hx,map_zero]
  have c : δ (mult g.val (second s i (H:=H))) = 0 := by
    rw [chain,second,closed,map_zero]
  have k := (t.legal (t.send g) i).1
  rw [t.literal] at k
  rw [scalar_cup _ _ (l.legal x i).1,t.peel hy i full e h₁.1 h₂,
    l.multiply hx i full e k c R,
    cross_value]
  have p₀ : (combine (S:=u.sheet) h R (times f g)).val = f.val * R.val * g.val := by
    funext z
    rw [Scalar.value,at_site,Pi.mul_apply,Pi.mul_apply]
    ring
  change _ = P.read i (Sheet.total K Z H (combine (S:=u.sheet) h R (times f g)).val)
  rw [rd,p₀]


section Coefficients
variable {d : ℕ} {B : K ≃ₗ[Bit] Word (Fin d)} (R : Layout u (u.scalar a) 0 B)

def sample (i : L) : Word (L × R.positions) →ₗ[Bit] Data D (Z × H) K where
  toFun x := (R.words.symm (Fibre.row i x)).val
  map_add' x y := by
    rw [show Fibre.row i (x+y) = Fibre.row i x + Fibre.row i y from rfl,map_add]
    rfl
  map_smul' c x := by
    rw [show Fibre.row i (c • x) = c • Fibre.row i x from rfl,map_smul]
    rfl

omit [Fintype Z] [Fintype H] in
theorem sampling (i : L) (f : L → Space u.sheet a) :
    sample R i (tuple R L f) = diagonal ∅ (f i).val := by
  change (R.words.symm (R.words (liftSection u a (f i)))).val = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

variable [Fintype L]

/-- The raw phase is binary linear on *every* control word, even
outside the section code. No inversion of a measured syndrome is
part of this definition. -/
def form (x y : L → Data D (Z × H) K) :
    Word (L × R.positions) →ₗ[Bit] Bit where
  toFun v := ∑ i, cut (Balanced.cross (y i) (cup (sample R i v) (x i)))
  map_add' _ _ := by simp only [map_add,LinearMap.add_apply,Finset.sum_add_distrib]
  map_smul' c v := by
    rcases (by decide : ∀ t : Bit, t = 0 ∨ t = 1) c with rfl|rfl <;> simp

omit [CharP K 2] in
theorem form_add (x y z : L → Data D (Z × H) K) (v : Word (L × R.positions)) :
    form cut R x (y+z) v = form cut R x y v + form cut R x z v := by
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,map_add,
    LinearMap.add_apply,Finset.sum_add_distrib]

end Coefficients


variable [Fintype (s.list I).Pairs] {d : ℕ} {B : K ≃ₗ[Bit] Word (Fin d)}

include full scale rd in
/-- The coefficient identity, now on the actual raw binary tuple. -/
theorem evaluate_form (R : Layout u (u.scalar a) 0 B) (h : a+(p+q)=40)
    (x : Word X) (y : Word Y) (f : Space u.sheet p) (g : Space u.sheet q)
    (hx : x + l.send f ∈ l.shifts) (hy : y + t.send g ∈ t.shifts)
    (W : (s.list I).Pairs → Space u.sheet a) :
    form cut R (l.view x) (t.view y) (tuple R _ W) = P.family h W (times (S:=u.sheet) f g) := by
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,sampling,Probe.family,Probe.collect,
    LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.llcomp_apply]
  exact Finset.sum_congr rfl fun i _ => coefficient s cut l t full scale P rd h i x y f g hx hy _

section PhysicalRegister
open Physical.WordBlock
variable (R : Layout u (u.scalar 24) 0 B) (R' : Layout u (u.scalar 24) 1 B)
  (c : NList s u I 16 V) [Fintype V] [DecidableEq V]

/-- The control addition is specified by its binary transpose, using
the readout of the complementary register directly. -/
def probeMap : Word V →ₗ[Bit] Word ((s.list I).Pairs × R.positions) →ₗ[Bit] Bit where
  toFun y := form cut R (left s) (c.view y)
  map_add' y z := by
    apply LinearMap.ext
    intro v
    rw [map_add,form_add,LinearMap.add_apply]
  map_smul' t x := by
    rcases (by decide : ∀ t : Bit, t = 0 ∨ t = 1) t with rfl|rfl
    · apply LinearMap.ext
      intro v
      simp [form]
    simp

def rawAdd : Check ((s.list I).Pairs × R.positions) V :=
  evaluations (probeMap s cut R c).flip

omit [CharP K 2] in
theorem raw_dual (z : Word ((s.list I).Pairs × R.positions)) (y : Word V) :
    pair y (rawAdd s cut R c z) = form cut R (left s) (c.view y) z :=
  reads (probeMap s cut R c).flip z y

variable (over : b₀.Above u)

include full scale over in
theorem descends (z : Word ((s.list I).Pairs × R.positions))
    (hz : checks R R' _ z = 0) : kills c.shifts (rawAdd s cut R c z) := by
  rw [← LinearMap.mem_ker,← tuples] at hz
  obtain ⟨W,rfl⟩ := hz
  intro y hy
  rw [pair_comm,raw_dual]
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,sampling]
  refine Finset.sum_eq_zero fun i _ => ?_
  have a := left_mem over s i
  have h : (W i).val ∈ u.laws (u.scalar 24) := (W i).property
  have e : u.degree Q I 0 + u.scalar 24 + u.mirror Q I 16 = u.full Q := by
    rw [← Book.increment,zero_add]
    exact Book.opposite scale I rfl
  rw [scalar_cup _ _ a.1,c.shifted y hy i full e (move h a).1
    (by rw [chain,left,closed,map_zero]),map_zero]

include rd over in
theorem reads_section (W : (s.list I).Pairs → Space u.sheet 24) (f : Space u.sheet 16) :
    pair (c.send f) (rawAdd s cut R c (tuple R _ W)) = P.erase W f := by
  rw [raw_dual]
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,sampling,Probe.erase,Probe.family,
    Probe.collect,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearMap.llcomp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scalar_cup _ _ (left_mem over s i).1,c.literal,cross_value]
  change _ = P.read i (Sheet.total K Z H (combine (S:=u.sheet)
    (show 24+16=40 from rfl) (W i) f).val)
  rw [rd]
  rfl

/-- This is the register required by the noisy product. Its shifts
are the *ordinary* boundaries of the weight-sixteen second profile. -/
def ordinary_register (h : Balanced u (u.full Q)) (a : u.Scale Q)
    (read : P.read = (s.list I).read cut) (base : b₀.Above u) :
    Register (charts R R' (s.list I).Pairs) P V where
  shifts := c.shifts
  place := c.send
  addRaw := rawAdd s cut R c
  descends := descends s cut h a R R' c base
  pairing := reads_section s cut P read R c base

end PhysicalRegister


include full scale rd in
/-- A physical shift cannot disguise a nonzero weight-eight
section, even if just the first list is inspected. -/
theorem faithful (m : PList s u I 8 X) (n : NList s u I 8 Y)
    {x : Space u.sheet 8} (h : m.send x ∈ m.shifts) : x = 0 := by
  by_contra bad
  have v := P.domain (m:=8) (n:=8) (by decide) x P.anchor bad P.nonzero
  obtain ⟨i,w,ne⟩ := P.padding (m:=24) (n:=8+8) (u:=8+8) (x:=times x P.anchor)
    rfl rfl (times P.anchor P.anchor)
    (P.domain (m:=8) (n:=8) (by decide) P.anchor P.anchor P.nonzero P.nonzero) v
  have e := coefficient s cut m n full scale P rd (a:=24) rfl
    i 0 (n.send P.anchor) x P.anchor (by rwa [zero_add]) (by rw [twiceWord]; exact n.shifts.zero_mem) w
  apply ne
  refine (P.single _ i w _).trans (e.symm.trans ?_)
  rw [map_zero m.view,Pi.zero_apply,map_zero,map_zero,map_zero]

end FTQC.Scalar.Cube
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

variable {J L : Type} (y : Fin 4 → ℕ) (r : ℕ)
    (Y : J → space (s.upper e g) (levels B y) 2) (j : L → J)
    {m : Fin 4 → ℕ} {Z : L → Data (Fin 4) (Tops p × H p e g) K}

/-- Read only the chosen components. Translated copies are retained
in the physical space and the shift remains the full period. -/
def observe : Word (s.Slots e g (weight r) y J d) →ₗ[Bit]
    L → Data (Fin 4) (Tops p × H p e g) K where
  toFun z i := (s.fields e g (weight r) y J d F z (j i)).val
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

def carrier (degree : levels B (weight r) + levels B y = m)
    (at_id : ∀ i, (Y (j i)).val = Z i)
    (closed : ∀ a, δ (Y a).val = 0) :
    Carrier (s.upper e g) m r Z (s.Slots e g (weight r) y J d) where
  view := s.observe e g F y r j
  legal z i := by
    rw [← degree]
    exact (s.fields e g (weight r) y J d F z (j i)).property
  shifts := s.Period e g (weight r) y J d F
  boundary z hz i := by
    obtain ⟨v,hv⟩ := (Branch.decode_shifts F (labelsAt (p:=p) e g)
      (s.memory e g (weight r+y)) (s.plain e g (weight r) y) (r:=1) z).mp hz
    exact ⟨(v (j i)).val,by rw [← degree]; exact (v (j i)).property,
      congrArg Subtype.val (congrFun hv.symm (j i))⟩
  send := s.sent e g F y r Y
  literal x i := (s.at_word e g F y r Y x (j i)).trans (congrArg (mult x.val) (at_id i))
  closed i := by rw [← at_id,closed]

namespace Catalogue
variable [Fintype (Fixed p)] {large : 18 ≤ ν} {I : Finset (Fin 4)}
    {s e g} (a : s.Catalogue e g large I)

def first (r : ℕ) :
    PList (s.scale large) (s.upper e g) I r (s.First e g large I r d) :=
  s.carrier e g F (Book.base (2^ν) I) r a.Y (original p) (by
    rw [s.scalar_degrees e g,s.ordinary_degrees e g,add_comm,← Book.increment,zero_add])
    a.evalY a.closedY

def last (r : ℕ) :
    NList (s.scale large) (s.upper e g) I r (s.Last e g large I r d) :=
  s.carrier e g F (Book.start (2^ν) I) r a.V (original p) (by
    rw [s.scalar_degrees e g,s.opposite_degrees e g,add_comm,← Book.more,zero_add])
    a.evalV a.closedV

end Catalogue

end FTQC.Walking.Setting
end
end

@[expose] public section
noncomputable section
namespace FTQC.Access

open Scalar.Cube
open scoped Classical BigOperators

variable {I Z L D K : Type} [Fintype I] [Fintype Z] {a b : ℕ}
    (A : Access I Z)

def copies (L : Type) : Access (L × I) Z := ⟨fun i z => A.line i.2 z⟩

theorem copies_cost (L : Type) [Fintype L] (h : A.Cost a b) :
    (A.copies L).Cost a (Fintype.card L * b) := by
  refine ⟨fun i => h.up i.2,?_⟩
  intro z
  have sub : ((A.copies L).below z) ⊆ Finset.univ ×ˢ A.below z := by
    intro j hj
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩⟩
  apply (Finset.card_le_card sub).trans
  rw [Finset.card_product,Finset.card_univ]
  exact Nat.mul_le_mul_left _ (h.down z)

variable [Field K] [Algebra Bit K]

def Controls (v : Word I → L → Data D Z K) : Prop :=
  ∀ x y z, (∀ i, A.line i z → x i = y i) → ∀ l S t, v x l S t z = v y l S t z

variable [DecidableEq I]

omit [Fintype Z] in
theorem controls (v : Word I →ₗ[Bit] L → Data D Z K)
    (basis : ∀ i z l S t, v (Pi.single i 1) l S t z ≠ 0 → A.line i z) : A.Controls v := by
  have decomp (x : Word I) : ∑ i, x i • (Pi.single i (1 : Bit)) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  intro x y z eq l S t
  conv_lhs => rw [← decomp x,map_sum]
  conv_rhs => rw [← decomp y,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : A.line i z
  · rw [eq _ h]
  rw [not_ne_iff.mp (mt (basis i z l S t) h),smul_zero,smul_zero]

omit [Fintype I] [Fintype Z] in
theorem silent {v : Word I →ₗ[Bit] L → Data D Z K} (w : A.Controls v)
    (i : I) {z : Z} (h : ¬ A.line i z) (l S t) : v (Pi.single i 1) l S t z = 0 := by
  have eq := w (Pi.single i 1) 0 z
    (fun j hj => Pi.single_eq_of_ne (fun e : j = i => h (e ▸ hj)) _) l S t
  rw [map_zero] at eq
  exact eq

end FTQC.Access
end
end

@[expose] public section
noncomputable section
namespace FTQC.Chambers.Marks

open Tile Scalar.Cube Scalar.Density Geometry.Walk.Counting
open scoped Classical BigOperators
variable {D K G Z : Type} [DecidableEq D] [Fintype D] {A : D → Type}
    [Field K] [Fintype G] [∀ i, Fintype (A i)]
    {r : Marks K A} {T : Tile G A} {e : Top G A ≃ Z}
    {m : D → ℕ} {k d : ℕ} [Algebra Bit K] {B : K ≃ₗ[Bit] Word (Fin d)}
    (q : Layout (r.book T e) m k B)

/-- Untwisted chart at one fixed parity suffices to group the
accessible tops of a coefficient. -/
def anchor (T : Tile G A) (e : Top G A ≃ Z) (z : Z) :=
  (T.site (fun _ => false)).symm (e.symm z)

def access : Access q.positions Z :=
  ⟨fun i z => home q i ∈ T.near (anchor T e z).1⟩

def reach (A : D → Type) [∀ i, Fintype (A i)] :=
  Fintype.card (Path A) * Fintype.card (Box A)

theorem access_cost [Fintype Z] :
    (access q).Cost (reach A) (cost A d) := by
  refine ⟨?_,fun z => (Finset.card_le_card ?_).trans (cap q (anchor T e z).1)⟩
  intro i
  have inj : Function.Injective (anchor T e) := (T.site (fun _ => false)).symm.injective.comp e.symm.injective
  refine le_trans (Finset.card_le_card_of_injOn (anchor T e)
    (s:=(access q).above i) (t:=T.near (home q i) ×ˢ (Finset.univ : Finset (Box A))) ?_
    inj.injOn) ?_
  · intro z hz
    have h : home q i ∈ T.near (anchor T e z).1 := (Finset.mem_filter.mp hz).2
    exact Finset.mem_product.mpr ⟨T.symmetric h,Finset.mem_univ _⟩
  · rw [Finset.card_product,Finset.card_univ]
    exact Nat.mul_le_mul_right _ (T.size _)
  intro i hi
  exact (seen q i _).mpr (Finset.mem_filter.mp hi).2

variable [∀ i, Nonempty (A i)]
theorem access_at (x y : Word q.positions) (z : Z)
    (eq : ∀ i, (access q).line i z → x i = y i) (S a) :
    (q.words.symm x).val S a z = (q.words.symm y).val S a z := by
  apply expand
  intro i hi
  apply eq
  change home q i ∈ T.near (anchor T e z).1
  rw [home,hi,vertex]
  exact T.edge _ _ _

variable {Z₀ H : Type} {h : Top G A ≃ Z₀ × H} {n : ℕ} (L : Type)
    (R : Layout (r.book T h) ((r.book T h).scalar n) 0 B)

theorem control_sample :
    ((access R).copies L).Controls (fun x i => sample R i x) := by
  intro x y z eq i S t
  exact access_at R (Fibre.row i x) (Fibre.row i y) z (fun j hj => eq (i,j) hj) S t

end FTQC.Chambers.Marks
end
end

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Branch
open Cube
open scoped Classical
variable {D Z K J : Type} [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    [Fintype (Faces T)] [DecidableEq (Faces T)] [Field K] [CharP K 2] [Algebra Bit K]
    [Fintype J] {d : ℕ} (B : K ≃ₗ[Bit] Word (Fin d)) (e : Tops T ≃ Z) (U : Code T J K)

theorem control (r : ℕ) : (uses e U r d).Controls (view B e U r) := by
  apply Access.controls
  intro i z a I t nz
  exact Classical.byContradiction fun no => nz (read_off B e U (r:=r) i z no a I t)

end FTQC.Recovery.Branch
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

variable {J L : Type} [Fintype J] [Fintype (Tops p × H p e g)]
    (y : Fin 4 → ℕ) (r : ℕ) (j : L → J)

abbrev watch (J : Type) (d : ℕ) :=
  (Branch.uses (labelsAt (p:=p) e g) (s.memory e g (weight r+y)) 2 d).copies J

omit [Fintype J] [Fintype (Tops p × H p e g)] in
theorem watches : (s.watch e g y r J d).Controls (s.observe e g F y r j) := by
  let U := s.memory e g (weight r+y)
  let T := labelsAt (p:=p) e g
  have b := Branch.control F T U 2
  intro x v z eq l I t
  exact b (Fibre.row (j l) x) (Fibre.row (j l) v) z (fun i h => eq (j l,i) h) () I t

def below (B : Base 5 2 M ν) [∀ i, Fintype (B.model.Letter i)] (j d : ℕ) :=
  j * Branch.under (Fin 4) (Recovery.cap (directions B) * Fintype.card Unit * d)

omit [Algebra Bit K] [∀ (i : Fin 4), Nonempty (Letters B i)] in
theorem watch_cost :
    (s.watch e g y r J d).Cost (Recovery.cap (directions B)) (below B (Fintype.card J) d) :=
  Access.copies_cost _ J (Branch.bounds (labelsAt (p:=p) e g)
    (s.memory e g (weight r+y)) (s.memory e g (weight r+y)).thin 2 d)

end FTQC.Walking.Setting
end
end

@[expose] public section
noncomputable section
namespace FTQC.Scalar.Cube
open scoped Classical BigOperators

variable {D T G K L V : Type} [Field K] [Algebra Bit K] [DecidableEq D] [Fintype D]

def localTerm (z : T) (v x y : Data D T K) :=
  cup (cup v x) y Finset.univ (fun _ => false) z

def Agrees (z : T) (x y : Data D T K) : Prop := ∀ I t, x I t z = y I t z

omit [Fintype D] [Algebra Bit K] in
theorem Agrees.product {z : T} {v w x y : Data D T K} (h : Agrees z v w) (k : Agrees z x y) :
    Agrees z (cup v x) (cup w y) := by
  intro I t
  rw [formula,formula,Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun J _ => congrArg₂ (· * ·) (h _ _) (k _ _)

omit [Algebra Bit K] in
theorem at_eq {z : T} {v v' x x' y y' : Data D T K}
    (h : Agrees z v v') (i : Agrees z x x') (j : Agrees z y y') :
    localTerm z v x y = localTerm z v' x' y' :=
  ((h.product i).product j) _ _

omit [Algebra Bit K] in
theorem at_zero {z : T} {v x y : Data D T K} (h : Agrees z v 0) :
    localTerm z v x y = 0 := by
  rw [at_eq h (show Agrees z x x from fun _ _ => rfl) (show Agrees z y y from fun _ _ => rfl)]
  simp [localTerm]

variable {Z H : Type} [Fintype Z] [Fintype H] [Fintype G]
    {A : D → Type} [∀ i, Fintype (A i)] {u : Book K (Z × H) G A}
    {d a : ℕ} {B : K ≃ₗ[Bit] Word (Fin d)}
    (cut : Module.Dual Bit K) (R : Layout u (u.scalar a) 0 B) [Fintype L]

theorem sum_form (x y : L → Data D (Z × H) K) (z : Word (L × R.positions)) :
    form cut R x y z =
      ∑ j, ∑ i, cut (localTerm i (sample R j z) (x j) (y j)) := by
  refine Finset.sum_congr rfl ?_
  intro i _
  change cut (∑ v, (1:K) * localTerm v (sample R i z) (x i) (y i)) = _
  simp only [one_mul,map_sum]

variable [DecidableEq L] [DecidableEq R.positions]

omit [Fintype Z] [Fintype H] [Fintype L] in
theorem samples_blank (S : Access (L × R.positions) (Z × H))
    (w : S.Controls (fun x i => sample R i x))
    (i : L × R.positions) {z} (h : ¬ S.line i z) (l : L) :
    Agrees z (sample R l (Pi.single i 1)) 0 :=
  S.silent (v:=LinearMap.pi (fun a : L => sample R a)) w i h l

variable {X : Type} [Fintype X] {A₀ B₀ C₀ E₀ : ℕ}

/-- The support of a raw control phase is the union of inputs
incident to the very same tops. Both readouts may be projections of
a larger data register. -/
def touch (S : Access (L × R.positions) (Z × H)) (T : Access X (Z × H))
    (q : S.Cost A₀ B₀) (r : T.Cost C₀ E₀)
    (x y : Word X → L → Data D (Z × H) K)
    (ctrl : S.Controls (fun v i => sample R i v))
    (first : T.Controls x) (second : T.Controls y) :
    Fourier.Touch (fun u => form cut R (x u) (y u)) (A₀*E₀) where
  support := S.near T
  bound := S.envelope T q r
  same i v v' h := by
    rw [sum_form,sum_form]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases e : S.line i z
    · have a : ∀ j, T.line j z → v j = v' j := fun j k => h j (Finset.mem_biUnion.mpr
        ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩⟩)
      exact congrArg cut (at_eq (fun _ _ => rfl) (first _ _ _ a l) (second _ _ _ a l))
    have off := samples_blank R S ctrl i e l
    rw [at_zero off,at_zero off]


section Addition
variable {G₀ : Type} [Fintype G₀] {b₀ : Book K Z G₀ A} {Q : ℕ}
    (s : b₀.Scale Q) {I : Finset D} [Fintype (s.list I).Pairs] [DecidableEq (s.list I).Pairs]
    (U : Layout u (u.scalar 24) 0 B) [DecidableEq U.positions]
    [Fintype V] [DecidableEq V] (c : NList s u I 16 V)
    (S : Access ((s.list I).Pairs × U.positions) (Z × H)) (T : Access V (Z × H))
    (ctrl : S.Controls (fun v i => sample U i v)) (read : T.Controls c.view)

include ctrl read in
theorem add_carries : S.Carries T (rawAdd s cut U c) := by
  intro i j nz
  rw [← pair_single (rawAdd s cut U c (Pi.single i 1)) j,pair_comm,raw_dual,sum_form] at nz
  obtain ⟨l,_,p⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨z,_,q⟩ := Finset.exists_ne_zero_of_sum_ne_zero p
  refine ⟨z,?_,?_⟩
  · by_contra h
    rw [at_zero (samples_blank U S ctrl i h l),map_zero] at q
    exact q rfl
  by_contra h
  have off : Agrees z (c.view (Pi.single j 1) l) 0 := T.silent (v:=c.view) read j h l
  have e : ∀ a b, localTerm z a b (c.view (Pi.single j 1) l) = 0 := by
    intro a b
    rw [at_eq (show Agrees z a a from fun _ _ => rfl)
      (show Agrees z b b from fun _ _ => rfl) off]
    simp [localTerm]
  rw [e,map_zero] at q
  exact q rfl

include ctrl read in
theorem add_cost (q : S.Cost A₀ B₀) (r : T.Cost C₀ E₀) :
    Check.Spread (rawAdd s cut U c) (A₀*E₀) ∧
      Check.Spread (Check.trans (rawAdd s cut U c)) (C₀*B₀) := by
  have g := add_carries cut s U c S T ctrl read
  exact ⟨S.transport T g q r,T.transport S (S.dual T g) r q⟩

end Addition

end FTQC.Scalar.Cube
end
end

@[expose] public section
noncomputable section
namespace FTQC.CSS

open Clock.Triangle
open scoped Classical

variable {V I J L : Type} [AddCommGroup V] [Module Bit V]
    (c : CSS I (Word L)) (M : V →ₗ[Bit] Word I)

/-- Coordinates on a prepared scalar memory, compatible with all
representatives, including those of the zero label. -/
structure Names where
  toWord : V ≃ₗ[Bit] Word L
  agrees : ∀ z x, z + c.rep (toWord x) ∈ c.shifts ↔ z + M x ∈ c.shifts

theorem names (a : c.Additive) (covers : ∀ z, z ∈ c.words ↔ ∃ x, z + M x ∈ c.shifts)
    (sep : ∀ x, M x ∈ c.shifts → x = 0) : Nonempty (c.Names M) := by
  have h (x : V) : M x ∈ c.words :=
    (covers _).mpr ⟨x,by rw [twiceWord]; exact c.shifts.zero_mem⟩
  let u : V →ₗ[Bit] Word L := {
    toFun := fun x => c.classOf (M x)
    map_add' x y := by rw [map_add,a.class_add (h x) (h y)]
    map_smul' b x := by
      rcases (by decide : ∀ z : Bit, z = 0 ∨ z = 1) b with rfl|rfl
      · rw [zero_smul,map_zero,a.class_zero,RingHom.id_apply,zero_smul]
      rw [one_smul,RingHom.id_apply,one_smul] }
  have inj : Function.Injective u := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have e : c.classOf (M x) = 0 := hx
    have t := c.rep_class (h x)
    rw [e] at t
    rw [Submodule.mem_bot]
    exact sep x ((c.shifts.add_mem_iff_left a.zero).mp t)
  have sur : Function.Surjective u := by
    intro l
    obtain ⟨x,hx⟩ := (covers _).mp (c.word l)
    exact ⟨x,c.class_eq (by rw [add_comm]; exact hx)⟩
  refine ⟨⟨LinearEquiv.ofBijective u ⟨inj,sur⟩,?_⟩⟩
  intro z x
  apply c.same_shift
  rw [add_add_add_comm,twiceWord,zero_add,add_comm]
  exact c.rep_class (h x)

def doubled (N : V →ₗ[Bit] Word J) : V →ₗ[Bit] Word (I ⊕ J) where
  toFun x := both (M x) (N x)
  map_add' x y := by rw [both_add,map_add,map_add]
  map_smul' b x := by
    rw [map_smul,map_smul]
    funext i
    cases i <;> rfl


/-- No independent choice of coordinates is made for the two
halves. Separation by just the first half suffices. -/
theorem together_names {c : CSS (I ⊕ J) (Word L)}
    (N : V →ₗ[Bit] Word J) (a : c.Additive)
    {U : Submodule Bit (Word I)} {W : Submodule Bit (Word J)}
    (words : ∀ x y, both x y ∈ c.words ↔ ∃ f, x+M f ∈ U ∧ y+N f ∈ W)
    (shifts : ∀ x y, both x y ∈ c.shifts ↔ x ∈ U ∧ y ∈ W)
    (separates : ∀ f, M f ∈ U → f=0) :
    Nonempty (c.Names (doubled M N)) := by
  refine names _ _ a ?_ ?_
  · intro z
    obtain ⟨x,y,rfl⟩ := obtain_pair z
    change (_ ↔ ∃ f, both x y + both (M f) (N f) ∈ c.shifts)
    simp only [words,both_add,shifts]
  intro x h
  exact separates _ ((shifts _ _).mp h).1

namespace Names
variable {c M} (h : c.Names M)

theorem letter (x : Word L) :
    c.rep x + M (h.toWord.symm x) ∈ c.shifts := by
  rw [← h.agrees,LinearEquiv.apply_symm_apply,twiceWord]
  exact c.shifts.zero_mem

theorem entry (z : Word I) (x : Word L) :
    z + c.rep x ∈ c.shifts ↔ z + M (h.toWord.symm x) ∈ c.shifts := by
  rw [← h.agrees,LinearEquiv.apply_symm_apply]

end Names

end FTQC.CSS
end
end

@[expose] public section
noncomputable section
namespace FTQC.Physical
open Clock.Triangle
open scoped Classical BigOperators

variable {X Y L : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup L] [Module Bit L] {D C R k w : ℕ}

/-- A prepared physical memory with an exact linear dictionary for
its exposed labels. -/
structure Memory (M : L →ₗ[Bit] Word X) (D C R k w : ℕ) where
  n : ℕ
  block : WordBlock X (Fin n) D C R
  available : block.Available k w
  names : block.code.Names M

namespace Memory
variable {M : L →ₗ[Bit] Word X} {N : L →ₗ[Bit] Word Y}

theorem one {U : Submodule Bit (Word X)}
    (existsBlock : ∃ (n : ℕ) (c : WordBlock X (Fin n) D C R),
      c.Available k w ∧ (∀ z, z ∈ c.code.words ↔ ∃ x, z + M x ∈ U) ∧ c.code.shifts = U)
    (sep : ∀ x, M x ∈ U → x=0) :
    ∃ b : Memory M D C R k w, b.block.code.shifts = U := by
  obtain ⟨n,c,e,h,a⟩ := existsBlock
  obtain ⟨m⟩ := c.code.names M c.add (by rw [a]; exact h) (by rw [a]; exact sep)
  exact ⟨⟨n,c,e,m⟩,a⟩

theorem two {U : Submodule Bit (Word X)} {V : Submodule Bit (Word Y)}
    (existsBlock : ∃ (n : ℕ) (c : WordBlock (X ⊕ Y) (Fin n) D C R),
      c.Available k w ∧
      (∀ x y, both x y ∈ c.code.words ↔ ∃ f, x+M f ∈ U ∧ y+N f ∈ V) ∧
      (∀ x y, both x y ∈ c.code.shifts ↔ x ∈ U ∧ y ∈ V))
    (sep : ∀ x, M x ∈ U → x=0) :
    ∃ b : Memory (CSS.doubled M N) D C R k w,
      ∀ x y, both x y ∈ b.block.code.shifts ↔ x ∈ U ∧ y ∈ V := by
  obtain ⟨n,c,e,h,a⟩ := existsBlock
  obtain ⟨m⟩ := CSS.together_names M N c.add h a sep
  exact ⟨⟨n,c,e,m⟩,a⟩

end Memory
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

namespace Catalogue
open Clock.Triangle

variable {s e g} [Fintype (Fixed p)] [Fintype (H p e g)]
    {large : 18 ≤ ν} {I : Finset (Fin 4)} (a : s.Catalogue e g large I)
    [Fintype (s.Tests large I)] [DecidableEq (s.Tests large I)]
    (cut : Module.Dual Bit K) (P : Probe (s.upper e g).sheet (s.Tests large I))
    (rd : P.read = ((s.scale large).list I).read cut)
    (U : Layout (s.upper e g) ((s.upper e g).scalar 24) 0 F)
    (U' : Layout (s.upper e g) ((s.upper e g).scalar 24) 1 F)

def product (h : P.read = ((s.scale large).list I).read cut) :
    Register (charts U U' (s.Tests large I)) P (s.Last e g large I 16 d) :=
  ordinary_register (s.scale large) cut P U U' (a.last F 16) (s.balance e g)
    ((s.covers e g).scale (s.scale large)) h (s.covers e g)

include rd in
omit [DecidableEq (s.Tests large I)] in
theorem separates {x : s.Sections e g 8}
    (hx : a.primal F 8 x ∈ s.firstPeriod e g F large I 8) : x = 0 :=
  faithful (s.scale large) cut (s.balance e g) ((s.covers e g).scale (s.scale large)) P rd
    (a.first F 8) (a.last F 8) hx


variable [Finite K] {D C R u : ℕ} (plan : s.Plan)

include a rd plan U U' in
omit [DecidableEq (s.Tests large I)] in
/-- Both installed dictionaries use the literal placements of exactly
the carriers tested by the coefficient interactions. -/
theorem memories (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (w : Enough (p:=p) e g (Fintype.card (s.Index large I)) d D C R u) (unit : cut 1 = 1) :
    ∃ (b : Memory (CSS.doubled (a.primal F 8) (a.dual F 8)) D C R (WordBlock.charge D D)
            (work e g p (Fintype.card (s.Index large I)) d u R))
      (c : Memory (a.dual F 16) D C R (WordBlock.charge D D)
            (work e g p (Fintype.card (s.Index large I)) d u R)),
      (∀ x y, both x y ∈ b.block.code.shifts ↔
        x ∈ s.firstPeriod e g F large I 8 ∧ y ∈ s.lastPeriod e g F large I 8) ∧
      c.block.code.shifts = s.lastPeriod e g F large I 16 := by
  obtain ⟨b,h⟩ := Memory.two (M:=a.primal F 8) (N:=a.dual F 8)
    (a.eight F cut plan big w unit) (fun _ eq => a.separates F cut P rd eq)
  obtain ⟨c,l⟩ := Memory.one (M:=a.dual F 16)
    (a.sixteen F cut plan big w unit) (fun x eq => (a.product F cut P U U' rd).zero_of_mem x eq)
  exact ⟨b,c,h,l⟩


abbrev paying (B : Base 5 2 M ν) [∀ i, Fintype (B.model.Letter i)] (j d : ℕ) :=
  Marks.reach (Letters B) * below B j d

abbrev returning (B : Base 5 2 M ν) [∀ i, Fintype (B.model.Letter i)] (l d : ℕ) :=
  Recovery.cap (directions B) * (l * Marks.cost (Letters B) d)

omit [Finite K] in
theorem costs :
    Check.Spread (rawAdd (s.scale large) cut U (a.last F 16))
      (paying B (Fintype.card (s.Index large I)) d) ∧
    Check.Spread (Check.trans (rawAdd (s.scale large) cut U (a.last F 16)))
      (returning B (Fintype.card (s.Tests large I)) d) := by
  let S := Marks.access (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g) U
  let T := s.watch e g (Book.start (2^ν) I) 16 (s.Index large I) d
  exact add_cost cut (s.scale large) U (a.last F 16) (S.copies (s.Tests large I)) T
    (Marks.control_sample (r:=s.marks) (T:=right p e g) (h:=labelsAt (p:=p) e g)
      (s.Tests large I) U)
    (s.watches e g F (Book.start (2^ν) I) 16 (original p))
    (S.copies_cost _ (Marks.access_cost (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g) U))
    (s.watch_cost e g (J:=s.Index large I) (d:=d) (Book.start (2^ν) I) 16)

end Catalogue

variable {s e g} [Fintype (Fixed p)] [Fintype (H p e g)]
    {large : 18 ≤ ν} {I : Finset (Fin 4)} [Fintype (s.Tests large I)]
    (cut : Module.Dual Bit K) {D C R u : ℕ}

/-- Physical scalar memories, the raw charts and the probe of a
single list. Both raw chart pairs observe the very same top labels. -/
structure Assembly (s : Setting p K) (e g : ℕ) [NeZero e] [NeZero g]
    [Fintype (p.Labels e g)] [Fintype (H p e g)] (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (F : K ≃ₗ[Bit] Word (Fin d))
    (cut : Module.Dual Bit K) (D C R u : ℕ) where
  a : s.Catalogue e g large I
  P : Probe (s.upper e g).sheet (s.Tests large I)
  read : P.read = ((s.scale large).list I).read cut
  erases : Function.Surjective P.erase
  caps : Function.Surjective P.cap
  U : Layout (s.upper e g) ((s.upper e g).scalar 24) 0 F
  U' : Layout (s.upper e g) ((s.upper e g).scalar 24) 1 F
  V : Layout (s.upper e g) ((s.upper e g).scalar 16) 0 F
  V' : Layout (s.upper e g) ((s.upper e g).scalar 16) 1 F
  input : Memory (CSS.doubled (a.primal F 8) (a.dual F 8)) D C R (WordBlock.charge D D)
    (work e g p (Fintype.card (s.Index large I)) d u R)
  target : Memory (a.dual F 16) D C R (WordBlock.charge D D)
    (work e g p (Fintype.card (s.Index large I)) d u R)
  periods : ∀ x y, Clock.Triangle.both x y ∈ input.block.code.shifts ↔
    x ∈ s.firstPeriod e g F large I 8 ∧ y ∈ s.lastPeriod e g F large I 8
  period : target.block.code.shifts = s.lastPeriod e g F large I 16

section Construction
variable (s e g large I) [Fintype K]
    [Fintype (Jets.Deck p.x.k e)] [Fintype (Jets.Deck p.y.k g)]
    [Fintype (p.Labels (e+1) (g+1))]

omit [NeZero e] [NeZero g] [Fintype (p.Labels e g)] [Fintype (H p e g)] in
theorem assemble (plan : s.Plan) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (w : Enough (p:=p) (e+1) (g+1) (Fintype.card (s.Index large I)) d D C R u)
    (unit : cut 1 = 1) (two : I.card = 2) :
    Nonempty (s.Assembly (e+1) (g+1) large I F cut D C R u) := by
  obtain ⟨a⟩ := s.catalogue (e+1) (g+1) large I two
  obtain ⟨P,rd,_,_⟩ := s.array e g large I cut unit
  obtain ⟨U⟩ := layout (s.book e g) ((s.book e g).scalar 24) 0 F
  obtain ⟨U'⟩ := layout (s.book e g) ((s.book e g).scalar 24) 1 F
  obtain ⟨V⟩ := layout (s.book e g) ((s.book e g).scalar 16) 0 F
  obtain ⟨V'⟩ := layout (s.book e g) ((s.book e g).scalar 16) 1 F
  obtain ⟨b,c,h,l⟩ := a.memories F cut P rd U U' plan big w unit
  exact ⟨⟨a,P,rd,P.onto_erase,P.onto_cap,U,U',V,V',b,c,h,l⟩⟩

end Construction


namespace Assembly
open Clock.Triangle

variable {F cut} (b : s.Assembly e g large I F cut D C R u)

abbrev register := b.a.product F cut b.P b.U b.U' b.read

theorem inputs (v : Word (Fin b.input.n)) (x : Word (s.First e g large I 8 d))
    (y : Word (s.Last e g large I 8 d)) :
    both x y + b.input.block.code.rep v ∈ b.input.block.code.shifts ↔
      (x + (b.a.first F 8).send (b.input.names.toWord.symm v) ∈ (b.a.first F 8).shifts ∧
       y + (b.a.last F 8).send (b.input.names.toWord.symm v) ∈ (b.a.last F 8).shifts) := by
  rw [b.input.names.entry]
  change both x y + both _ _ ∈ _ ↔ _
  rw [both_add]
  exact b.periods _ _

theorem outputs (v : Word (Fin b.target.n)) (x : Word (s.Last e g large I 16 d)) :
    x + b.target.block.code.rep v ∈ b.target.block.code.shifts ↔
      x + b.register.place (b.target.names.toWord.symm v) ∈ b.register.shifts := by
  rw [b.target.names.entry,b.period]
  rfl


abbrev Sites (s : Setting p K) (e g : ℕ) [NeZero e] [NeZero g] [Fintype (p.Labels e g)]
    (large : 18 ≤ ν) (I : Finset (Fin 4)) (d : ℕ) :=
  s.First e g large I 8 d ⊕ s.Last e g large I 8 d

def front (x : Word (Sites s e g large I d)) := (b.a.first F 8).view (x ∘ Sum.inl)
def back (x : Word (Sites s e g large I d)) := (b.a.last F 8).view (x ∘ Sum.inr)

theorem erase (x y : Word (Sites s e g large I d)) (v w : Word (Fin b.input.n))
    (hx : x + b.input.block.code.rep v ∈ b.input.block.code.shifts)
    (hy : y + b.input.block.code.rep w ∈ b.input.block.code.shifts)
    (W : s.Tests large I → s.Sections e g 24) :
    form cut b.U (b.front x) (b.back y) (tuple b.U _ W) =
      b.P.erase W (times (S:=(s.upper e g).sheet) (m:=8) (n:=8) (b.input.names.toWord.symm v) (b.input.names.toWord.symm w)) := by
  obtain ⟨x,x',rfl⟩ := obtain_pair x
  obtain ⟨y,y',rfl⟩ := obtain_pair y
  exact evaluate_form (s.scale large) cut (b.a.first F 8) (b.a.last F 8) (s.balance e g)
    ((s.covers e g).scale (s.scale large)) b.P b.read b.U rfl x y' (b.input.names.toWord.symm v) (b.input.names.toWord.symm w)
    ((b.inputs v x x').mp hx).1 ((b.inputs w y y').mp hy).2 W

theorem cap (x : Word (Sites s e g large I d)) (y : Word (s.Last e g large I 16 d))
    (v : Word (Fin b.input.n)) (w : Word (Fin b.target.n))
    (hx : x + b.input.block.code.rep v ∈ b.input.block.code.shifts)
    (hy : y + b.target.block.code.rep w ∈ b.target.block.code.shifts)
    (W : s.Tests large I → s.Sections e g 16) :
    form cut b.V (b.front x) ((b.a.last F 16).view y) (tuple b.V _ W) =
      b.P.cap W (times (S:=(s.upper e g).sheet) (m:=8) (n:=16) (b.input.names.toWord.symm v) (b.target.names.toWord.symm w)) := by
  obtain ⟨x,x',rfl⟩ := obtain_pair x
  exact evaluate_form (s.scale large) cut (b.a.first F 8) (b.a.last F 16) (s.balance e g)
    ((s.covers e g).scale (s.scale large)) b.P b.read b.V rfl x y (b.input.names.toWord.symm v) (b.target.names.toWord.symm w)
    ((b.inputs v x x').mp hx).1 ((b.outputs w y).mp hy) W

end Assembly

end FTQC.Walking.Setting
end
end
