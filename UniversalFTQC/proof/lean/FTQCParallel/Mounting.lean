module

public import FTQCParallel.FibreRoom

/-! # Connecting the exposed register to a bank of numbered qubits

The input promise determines an actual CSS code. The data-only
isometry of the compiler uses exactly that code, in port order.
-/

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

namespace WordBlock

variable (s : WordBlock I L D C R)

theorem confined : s.code.words ≤ s.bay.css.words ∧ s.bay.css.shifts ≤ s.code.shifts := by
  have h (x : Word I) (y : Word L) :
      s.code.encode x y ≠ 0 ↔ x + s.code.rep y ∈ s.code.shifts := by
    simp [CSS.encode,s.code.norm_ne]
  have m (x : Word I) (y : Word L) :
      s.code.encode x y = ∑ z, s.bay.css.encode x z * s.bay.input z y := by
    rw [← s.flat,Bay.flat,Matrix.mul_apply]
  constructor
  · intro x hx
    obtain ⟨y,hy⟩ := s.code.onto x hx
    by_contra he
    refine (h x y).mpr hy ?_
    rw [m]
    exact Finset.sum_eq_zero fun z _ => by
      rw [show s.bay.css.encode x z = 0 from Classical.byContradiction fun u => he (s.bay.css.supported x z u),zero_mul]
  intro b hb
  have e : s.code.encode (s.code.rep 0 + b) 0 = s.code.encode (s.code.rep 0) 0 := by
    rw [m,m]
    exact Finset.sum_congr rfl fun z _ => by rw [s.bay.css.encode_shift b hb]
  have t := (h (s.code.rep 0 + b) 0).mp (by
    rw [e]
    exact (h _ _).mpr (by rw [twiceWord]; exact s.code.shifts.zero_mem))
  rwa [add_comm (s.code.rep 0) b,add_twice] at t

theorem distance : s.code.Corrects R := by
  obtain ⟨x,z⟩ := s.confined
  exact ⟨fun v h e => z (s.bay.block.dist.1 _ (x h) e),
    fun v h e w hw => s.bay.block.dist.2 v (fun y hy => h y (z hy)) e w (x hw)⟩

end WordBlock

namespace Number
variable (c : CSS I A) (e : J ≃ I)

def pull (e : J ≃ I) : Check J I where
  toFun y := y ∘ e.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
@[simp] theorem undo (x : Word I) : pull e (x ∘ e) = x :=
  funext fun i => congrArg x (e.apply_symm_apply i)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
@[simp] theorem restore (y : Word J) : (pull e y) ∘ e = y :=
  funext fun i => congrArg y (e.symm_apply_apply i)

def reindex : CSS J A where
  words := c.words.comap (pull e)
  shifts := c.shifts.comap (pull e)
  sub := fun _ h => c.sub h
  rep a := c.rep a ∘ e
  word a := by rw [Submodule.mem_comap,undo]; exact c.word a
  distinct a b h := by
    rw [Submodule.mem_comap,map_add,undo,undo] at h
    exact c.distinct _ _ h
  onto y h := by
    obtain ⟨a,ha⟩ := c.onto _ h
    exact ⟨a,by rw [Submodule.mem_comap,map_add,undo]; exact ha⟩

omit [Fintype L] [DecidableEq L] in
omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem linear {c : CSS I (Word L)} (h : c.Additive) : (reindex c e).Additive := by
  intro x y
  change pull e (c.rep (x+y) ∘ e + (c.rep x ∘ e + c.rep y ∘ e)) ∈ c.shifts
  rw [map_add,map_add,undo,undo,undo]
  exact h _ _

omit [Fintype A] [DecidableEq A] in
omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem encode (y : Word J) (a : A) :
    (reindex c e).encode y a = c.encode (pull e y) a := by
  have eq : Nat.card (reindex c e).shifts = Nat.card c.shifts := Nat.card_congr {
    toFun := fun x => ⟨pull e x.val,x.property⟩
    invFun := fun x => ⟨x.val ∘ e, show pull e (x.val ∘ e) ∈ c.shifts by rw [undo]; exact x.property⟩
    left_inv := fun x => Subtype.ext (restore e x.val)
    right_inv := fun x => Subtype.ext (undo e x.val) }
  have h : y + (reindex c e).rep a ∈ (reindex c e).shifts ↔ pull e y + c.rep a ∈ c.shifts := by
    change pull e (y + c.rep a ∘ e) ∈ c.shifts ↔ _
    rw [map_add,undo]
  simp only [CSS.encode,CSS.norm,eq,of_apply,h]

omit [DecidableEq I] [DecidableEq J] in
theorem limited (y : Word J) : weight (pull e y) ≤ weight y := by
  rw [weight,← Finset.card_map e.symm.toEmbedding,weight]
  refine Finset.card_le_card ?_
  intro i h
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩

omit [DecidableEq I] [DecidableEq J] in
theorem paired (y z : Word J) : pair (pull e y) (pull e z) = pair y z :=
  Equiv.sum_comp e.symm (fun i => y i * z i)

omit [Fintype A] [DecidableEq A] in
omit [DecidableEq I] [DecidableEq J] in
theorem correct {r : ℕ} (h : c.Corrects r) : (reindex c e).Corrects r := by
  constructor
  · exact fun x hx w => h.1 (pull e x) hx ((limited e x).trans w)
  intro z hz w x hx
  rw [← paired e]
  refine h.2 _ ?_ ((limited e z).trans w) _ hx
  intro u hu
  have v := hz (u ∘ e) (show pull e (u ∘ e) ∈ c.shifts by rw [undo]; exact hu)
  rwa [← paired e,undo] at v

end Number

namespace Void

def css : CSS Empty Unit where
  words := ⊤
  shifts := ⊤
  sub := le_rfl
  rep _ := 0
  word _ := Submodule.mem_top
  distinct _ _ _ := Subsingleton.elim _ _
  onto _ _ := ⟨(),Submodule.mem_top⟩

def checks : Checks css Empty Empty where
  bit := 0
  phase := 0
  bit_ker _ := iff_of_true rfl Submodule.mem_top
  phase_ker _ := iff_of_true rfl (fun _ _ => by simp [pair])

theorem works : Block checks D C R := by
  have sp : ∀ M : Check Empty Empty, Check.Spread M D := fun _ _ => by simp [weight]
  have fi : ∀ M : Check Empty Empty, Check.Fills M C :=
    fun M x => ⟨x,rfl,by simp [weight]⟩
  exact ⟨sp _,sp _,sp _,sp _,fi _,fi _,fun _ _ _ => Submodule.mem_top,
    fun _ _ _ _ _ => by simp [pair]⟩

abbrev bay (D C R : ℕ) := Bay.full (works (D:=D) (C:=C) (R:=R))

theorem empty : (bay D C R).area = 0 := by
  change Fintype.card Empty + Fintype.card Empty = 0
  simp

theorem flat (y : Word Empty) (u : Unit) : (bay D C R).flat y u = 1 := by
  rw [Bay.flat_full]
  have h : Nat.card css.shifts = 1 := by
    exact Nat.card_unique
  simp only [CSS.encode,CSS.norm,h,of_apply,ite_eq_left (show y+css.rep u ∈ css.shifts from Submodule.mem_top)]
  simp

end Void

namespace Void
def blank (I : Type) : I ⊕ Empty ≃ I := Equiv.sumEmpty _ _
def single (A : Type) : A ≃ A × Unit where
  toFun a := (a,())
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

theorem change (s : Bay I A D C R) (f : I ↪ Fin n) {r : ℕ} (le : r ≤ R) :
    Change r (s.frame f) ((s.pair (bay D C R)).frame (Bay.relabel f (blank I))) (wire (single A)) ∧
    Change r ((s.pair (bay D C R)).frame (Bay.relabel f (blank I))) (s.frame f) (wire (single A).symm) :=
  s.reshape (s.pair (bay D C R)) _ (blank I) (single A) (by
    intro x y
    rw [Bay.flat_pair,flat,mul_one]
    rfl) le

end Void

theorem Bay.Family.run {s : Bay I A D C R} {U : Z → Mat A}
    (h : s.Family k w U) (f : I ↪ Fin n) (room : w ≤ n) :
    Menu D C R k (fun g : Bank m n => ∀ z,
      g.Lift (s.frame f) (s.frame f) k (U z)) := by
  refine (h (Void.bay D C R) (Bay.relabel f (Void.blank I)) (by rw [Void.empty,add_zero]; exact room)).map ?_
  intro g a j z
  obtain ⟨u,v⟩ := Void.change s f a.room
  refine u.adapt v (j z) a.margin (fun _ => ⟨1,?_⟩)
  rw [one_smul]
  ext x y
  rw [wire_left,wire_mul_entry,kronecker_apply,Matrix.one_apply_eq,mul_one]
  rfl



/-- Both directions of the zero-depth reinterpretation at the real input.
No approximate projection onto a promised subspace is involved. -/
structure Pin (g : Bank m n) (s : Frame n (Bits m)) : Prop where
  dist : g.layout.code.Corrects g.cap
  enter : Change g.cap g.port s (1 : Mat (Bits m))
  leave : Change g.cap s g.port (1 : Mat (Bits m))

namespace Number
variable (s : WordBlock I (Fin m) D C R) (f : I ↪ Fin n)

abbrev plugs (a : Installation m n) : Ports (Fin n) (Fin a.k) (Fin a.work) := ⟨a.ports⟩

theorem pin (g : Bank m n) (e : Fin g.layout.k ≃ I) (ok : g.cap ≤ R)
    (sites : ∀ i, (plugs g.layout).data i = f (e i))
    (code : g.layout.code = reindex s.code e) : Pin g (s.bay.frame f) := by
  have dist : g.layout.code.Corrects g.cap := by
    rw [code]
    exact correct _ _ (s.distance.mono ok)
  have eq : ∀ x i, g.layout.code.encode x i = s.bay.flat (pull e x) i := by
    intro x i
    rw [code,encode,s.flat]
  let id₀ := (1 : Mat (Bits m))
  have hh : id₀ᴴ * id₀ = 1 := by simp [id₀]
  have a : (Ready.frame (plugs g.layout) g.layout.code).sub id₀ hh = g.port := by
    unfold id₀
    rw [Ready.identity]
    rfl
  refine ⟨dist,?_,?_⟩
  · rw [← a]
    refine Ports.reorder (s:=plugs g.layout) (t:=choose f) hh s.bay.iso
      (s.bay.block.dist.mono ok) e sites ?_
    intro x i
    rw [Matrix.mul_one,Matrix.mul_one,eq]
    rw [undo]
    rfl
  rw [← a]
  refine Ports.reorder (s:=choose f) (t:=plugs g.layout) s.bay.iso hh dist e.symm
    (fun i => by rw [sites,e.apply_symm_apply]; rfl) ?_
  intro x i
  rw [Matrix.mul_one,show id₀ = 1 from rfl,Matrix.mul_one,eq]
  rfl

def installation (G : Hardware (Fin n)) : Installation m n where
  k := Fintype.card I
  work := Fintype.card (Rest f)
  ports := (choose f).site.trans (Equiv.sumCongr (Fintype.equivFin I) (Fintype.equivFin _))
  graph := G
  code := reindex s.code (Fintype.equivFin I).symm
  linear := linear _ s.add
  decoder := {
    index := (reindex s.code (Fintype.equivFin I).symm).Active R ⊕ Bits (Fintype.card I)
    K := decodeK ((reindex s.code (Fintype.equivFin I).symm).embedding R) 0
    tp := decode_complete ((reindex s.code (Fintype.equivFin I).symm).embedding_isometry R) 0 }
  strategy := Bank.drive (fun _ => .done 0)

theorem mounted (G : Hardware (Fin n)) (d loss : ℕ) (ok : n / loss ≤ R) :
    Pin (Costs.bank (installation s f G) D C d loss) (s.bay.frame f) :=
  pin s f _ (Fintype.equivFin I).symm ok (fun _ => rfl) rfl

end Number


namespace Bay
abbrev frontSites (f : (I ⊕ J) ↪ Fin n) : I ↪ Fin n :=
  ⟨fun i => f (.inl i), fun _ _ h => Sum.inl.inj (f.injective h)⟩

theorem start (s : Bay I A D C R) {t : WordBlock J L D C R} {x : Bool}
    (a : t.Seed k w x) (f : (I ⊕ J) ↪ Fin n) (room : w + s.area ≤ n) :
    Menu D C R k (fun g : Bank m n =>
      g.Lift (s.frame (frontSites f)) ((s.pair t.bay).frame f) k
        (CSS.seed x (Equiv.prodComm A (Word L)))) := by
  refine (a s (relabel f (Equiv.sumComm _ _)) room).map ?_
  intro g q j
  refine (Change.refl _).adapt (s.swap t.bay f q.room).2 j q.margin ?_
  intro _
  refine ⟨1,?_⟩
  rw [Matrix.mul_one,one_smul]
  ext ⟨i,y⟩ z
  rw [wire_left]
  simp only [CSS.seed_entry]
  rfl

theorem finish (s : Bay I A D C R) (t : WordBlock J L D C R)
    (f : (I ⊕ J) ↪ Fin n) (room : t.area + s.area ≤ n) :
    Menu D C R (4*D) (fun g : Bank m n => ∀ x,
      g.Paths ((s.pair t.bay).frame f) (s.frame (frontSites f)) 1
        (CSS.measure x (Equiv.prodComm A (Word L)))) := by
  refine (t.read s (relabel f (Equiv.sumComm _ _)) room).map ?_
  intro g q j x
  refine (s.swap t.bay f q.room).1.adapt (Change.refl _) (j x) q.margin ?_
  intro z
  refine ⟨1,?_⟩
  rw [Matrix.one_mul,one_smul]
  ext i ⟨j,y⟩
  rw [wire_mul_entry,measure_entry,measure_entry]
  rfl

end Bay


theorem Pin.protectedAt {s : Frame n (Bits m)} (a : Pin g s) :
    Address.Protected g g.port := fun _ _ _ _ => a.dist

theorem Pin.beginAt {s : Frame n (Bits m)} {t : Frame n A}
    (a : Pin g s) (h : g.Margin) {V : Op A (Bits m)} (p : g.Lift s t k V) :
    g.Lift g.port t k V :=
  a.enter.adapt (Change.refl _) p h (fun _ => ⟨1,by rw [Matrix.one_mul,Matrix.mul_one,one_smul]⟩)

theorem Pin.endAt {s : Frame n (Bits m)} {t : Frame n A}
    [Fintype Z] (a : Pin g s) (h : g.Margin) {V : Z → Op (Bits m) A} (p : g.Paths t s k V) :
    g.Paths t g.port k V :=
  (Change.refl _).adapt a.leave p h (fun _ => ⟨1,by rw [Matrix.one_mul,Matrix.mul_one,one_smul]⟩)


namespace Operations
open Flagship Flagship.Passage Grouped
variable {a s c d r q j : ℕ} {X : Moves m k} {Y : Moves s c} {root : Fin s}
    {b : Lanes a} {x : WordBlock I (Fin m) D C R} {t : WordBlock I (Fin a × Fin m) D C R}
    {u : WordBlock I (Cell a m d s) D C R} (op : Operations X Y root b x t u q w)

abbrev ioCost (q D : ℕ) := 4*q+4*D+1

include op in
theorem pair (f : (I ⊕ I) ↪ Fin n) (room : 2*w ≤ n) :
    Menu D C R (ioCost q D) (fun g : Bank m n => Pin g (x.bay.frame (Bay.frontSites f)) →
      Nonempty (g.Pair g.port (ioCost q D))) := by
  have a : x.bay.area ≤ w := op.io.room
  have z := x.bay.start (m:=m) (t:=x) op.io.zero f (by omega)
  have y := x.bay.finish (m:=m) x f (show x.bay.area + x.bay.area ≤ n by omega)
  have flip := Bay.Family.run (m:=m) (Bay.Family.right op.flip x.bay) f (by omega)
  have add := Bay.Family.run (m:=m) op.add f (by omega)
  have back := Bay.Family.run (m:=m) op.back f (by omega)
  refine ((((z.both y).both flip).both (add.both back)).more (by unfold ioCost; omega)).map ?_
  rintro g h ⟨⟨⟨blank,finish⟩,turn⟩,sum,sub⟩ pin
  have dist := (x.bay.pair x.bay).protectedAt (g:=g) f h.room
  have rd := (pin.endAt h.margin (finish false)).can h.margin pin.protectedAt
    (CSS.free _ _).1 (CSS.free _ _).2
  simp_rw [CSS.measure_right] at rd
  have le : q ≤ ioCost q D := by unfold ioCost; omega
  have one : 1 ≤ ioCost q D := by unfold ioCost; omega
  refine ⟨⟨(x.bay.pair x.bay).frame f,?_,?_,rd.weaken one,?_,?_,?_⟩⟩
  · have b := (pin.beginAt h.margin blank).map h.margin dist (CSS.seed_iso _ _)
    rw [CSS.seed_zero] at b
    exact b.weaken le
  · rw [discard_is_sum]
    exact rd.hide.weaken one
  · exact ((turn ()).map h.margin dist (by
      rw [conjTranspose_kronecker,conjTranspose_one,fourier_adjoint,← mul_kronecker_mul,
        fourier_sq,Matrix.one_mul,one_kronecker_one])).weaken le
  · exact fun S => ((sum S).map h.margin dist (shear_iso _)).weaken le
  exact fun S => ((sub S).map h.margin dist (wire_isometry (reversePair _).injective)).weaken le

end Operations


namespace Shuttle
open Flagship.Passage
variable (F : Word L → Word S) (G : Word S → Word L) (e : Function.LeftInverse G F)

def residue (F : Word L → Word S) (G : Word S → Word L) (x : Word S) :=
  x + F (G x)

theorem full : Complete (record G (residue F G)) ∧ Independent (record G (residue F G)) := by
  have a : Complete (record G (residue F G)) := record_complete (by
    intro x y h
    have i : G x = G y := congrArg Prod.fst h
    have j : x + F (G x) = y + F (G y) := congrArg Prod.snd h
    rw [i] at j
    exact add_right_cancel j)
  refine ⟨a,independent_of_projective a ?_⟩
  intro z y h
  ext x t
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases p : residue F G i = z
  · simp [conjTranspose_apply,record,p,h]
  simp [record,p]

include e in
theorem undo :
    (kraus (record G (residue F G))).comp (act (wire F)) = LinearMap.id := by
  have r (z : Word S) : record G (residue F G) z * wire F =
      if z = 0 then 1 else 0 := by
    ext x y
    rw [wire_mul_entry]
    by_cases h : z = 0 <;> simp [record,residue,e y,wire,twiceWord,h,Matrix.one_apply,eq_comm]
  apply LinearMap.ext
  intro ρ
  simp only [LinearMap.comp_apply,kraus_apply,act_mul,r]
  rw [Finset.sum_eq_single (0 : Word S)]
  · simp [act_apply]
  · intro y _ h
    simp [h,act_apply]
  simp


variable {α : Frame n (Word L)} {β : Frame n (Word S)} {γ : Frame n (Word L × Word S)}
  (p : g.Margin) (add : g.Lift γ γ k (shear F)) (sub : g.Lift γ γ k (reverseShear G))

include e p add sub in
theorem load (seed : g.Lift α γ k (CSS.seed false (Equiv.prodComm _ _)))
    (finish : g.Paths γ β 1 (CSS.measure false (Equiv.refl _))) :
    g.Lift α β (k+k+k+1) (wire F) := by
  have h := thenRead ((seed.seq add p).seq sub p) finish p
  refine h.decode (fun _ => ()) (fun z => ⟨if z = 0 then 1 else 0,?_⟩)
  ext y x
  rw [CSS.seed_zero,shear,reverseShear,wire_mul,wire_mul,wire_mul_entry,Bay.measure_entry]
  by_cases eq : z = 0 <;>
    simp [addPair,reversePair,e x,twiceWord,CSS.basis,Matrix.one_apply,wire,eq]

include p add sub in
theorem release (seed : g.Lift β γ k (CSS.seed false (Equiv.refl _)))
    (finish : g.Paths γ α 1 (CSS.measure false (Equiv.prodComm _ _))) :
    g.Paths β α (k+k+k+1) (record G (residue F G)) := by
  have h := thenRead ((seed.seq sub p).seq add p) finish p
  have eq (z : Word S) :
      CSS.measure false (Equiv.prodComm (Word L) (Word S)) z *
        (shear F * (reverseShear G * CSS.seed false (Equiv.refl (Word L × Word S)))) =
          record G (residue F G) z := by
    ext x y
    rw [CSS.seed_zero,shear,reverseShear,wire_mul,wire_mul,wire_mul_entry,Bay.measure_entry]
    by_cases e : z = y+F (G y) <;>
      simp [addPair,reversePair,CSS.basis,Matrix.one_apply,wire,record,residue,e,Ne.symm,eq_comm]
  simp_rw [eq] at h
  exact h

end Shuttle



namespace Operations
open Flagship Flagship.Passage Grouped
variable {a s c d r q j : ℕ} {X : Moves m k} {Y : Moves s c} {root : Fin s}
    {b : Lanes a} {x : WordBlock I (Fin m) D C R} {t : WordBlock I (Fin a × Fin m) D C R}
    {u : WordBlock I (Cell a m d s) D C R} (op : Operations X Y root b x t u q w)

abbrev transitCost (q D : ℕ) := 4*q+2*(4*D)+1

structure Journey (g : Bank m n) (t : Frame n (Tape a m)) (b : Lanes a) (q : ℕ) : Prop where
  load : g.Map g.port t q (wire b.fork)
  unload : g.Do t g.port q (kraus (record (b.read 0) (Shuttle.residue b.fork (b.read 0))))

include op in
theorem journey (f : (I ⊕ I) ↪ Fin n) (room : 2*w ≤ n) :
    Menu D C R (transitCost q D) (fun g : Bank m n => Pin g (x.bay.frame (Bay.frontSites f)) →
      Journey g (t.bay.frame (tailSites f)) b (transitCost q D)) := by
  have x₀ : x.bay.area ≤ w := op.io.room
  have t₀ : t.bay.area ≤ w := op.live.room
  have a := x.bay.start (m:=m) (t:=t) op.live.zero f (by omega)
  have c := op.io.zero (m:=m) t.bay f (by omega)
  have z := x.bay.finish (m:=m) t f (show t.bay.area + x.bay.area ≤ n by omega)
  have y := x.read (m:=m) t.bay f (by omega)
  have j := Bay.Family.run (m:=m) op.fork f (by omega)
  have r := Bay.Family.run (m:=m) (WordBlock.reverse (s:=t) (t:=x) op.first) f (by omega)
  refine ((((a.both c).both (z.both y)).both (j.both r)).more (by unfold transitCost; omega)).map ?_
  rintro g h ⟨⟨⟨v,i⟩,p,l⟩,copy,extract⟩ pin
  have e : Function.LeftInverse (b.read (m:=m) 0) b.fork := fun a => (b.read_pad a a a).1
  have go := Shuttle.load b.fork (b.read 0) e h.margin (copy ()) (extract ()) v (l false)
  have back := Shuttle.release b.fork (b.read 0) h.margin (copy ()) (extract ()) i (p false)
  have z := ((pin.endAt h.margin back).can h.margin pin.protectedAt
    (Shuttle.full _ _).1 (Shuttle.full _ _).2).hide
  have le : q+q+q+1 ≤ transitCost q D := by unfold transitCost; omega
  exact ⟨((pin.beginAt h.margin go).map h.margin (t.bay.protectedAt _ h.room)
    (wire_isometry e.injective)).weaken le,z.weaken le⟩

theorem signIso (f : A → Bit) :
    (diagonal fun x => sgn (f x))ᴴ * (diagonal fun x => sgn (f x)) = 1 := by
  rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext x
  change star (sgn (f x)) * sgn (f x) = 1
  rw [sgn_star,← sgn_add,CharTwo.add_self_eq_zero,sgn_zero]

theorem rotIso (f : A → ℕ) :
    (diagonal fun x => omegaPhase 3 ^ f x)ᴴ * (diagonal fun x => omegaPhase 3 ^ f x) = 1 := by
  rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext x
  change star (omegaPhase 3 ^ f x) * omegaPhase 3 ^ f x = 1
  rw [star_pow,← mul_pow,omegaPhase_unit,one_pow]

def widen {α : Frame n (Bits m)} (h : g.Pair α q) (le : q ≤ j) : g.Pair α j where
  space := h.space
  blank := h.blank.weaken le
  drop := h.drop.weaken le
  read := h.read.weaken le
  flip := h.flip.weaken le
  add S := (h.add S).weaken le
  reverse S := (h.reverse S).weaken le

abbrev alignCost (q D j : ℕ) := ioCost q D + transitCost q D + j + q + q

include op in
theorem alignment {p : ℕ} (f : (I ⊕ I) ↪ Fin n) (room : 2*w ≤ n)
    (phase : t.bay.Family j v (fun S => diagonal (b.rot S))) (fits : v ≤ n)
    (bound : alignCost q D j ≤ p) :
    Menu D C R (alignCost q D j) (fun g : Bank m n => Pin g (x.bay.frame (Bay.frontSites f)) →
      Nonempty (Aligned g (t.bay.frame (tailSites f)) b p)) := by
  let r := tailSites f
  have c := (op.pair f room).both (op.journey f room)
  have z := c.both (Bay.Family.run (m:=m) phase r fits)
  refine ((z.both (Bay.Family.run op.two r (by omega))).both
    (Bay.Family.run op.three r (by omega))).map ?_
  rintro g h ⟨⟨⟨⟨pair,ride⟩,rot⟩,two⟩,three⟩ pin
  unfold alignCost at bound
  have t₀ := t.bay.protectedAt (g:=g) r h.room
  have e : Function.LeftInverse (b.read (m:=m) 0) b.fork := fun a => (b.read_pad a a a).1
  exact ⟨⟨(ride pin).load.weaken (by omega),_,(ride pin).unload.weaken (by omega),
    Shuttle.undo _ _ e,widen (pair pin).some (by omega),
    fun S => ((rot S).map h.margin t₀ (rotIso (fun x => Mix.power S (b.read 0 x)))).weaken (by omega),
    fun S => ((two S).map h.margin t₀ (signIso _)).weaken (by omega),
    fun S => ((three S).map h.margin t₀ (signIso _)).weaken (by omega)⟩⟩

end Operations


namespace Chain
variable {V : Z → Op B A} {W : Z' → Op E B}
    [Fintype Z] [Fintype Z'] {α : Frame n A} {β : Frame n B} {γ : Frame n E}

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem bound (a : g.Paths α β k V) (le : k ≤ l) : g.Paths α β l V := by
  obtain ⟨π,h,d,b⟩ := a
  exact ⟨π,h,d.trans (Nat.mul_le_mul_right _ le),b⟩

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Record both reports, preserving the actual computation history. -/
theorem both (a : g.Paths α β k V) (b : g.Paths β γ l W) (h : g.Margin) :
    g.Paths α γ (k+l) (fun z : Z × Z' => W z.2 * V z.1) := by
  let U (z : Z) (r : Z × Z') := if r.1 = z then W r.2 else 0
  refine a.bind (W:=U) (fun z => b.decode (fun u => (z,u)) ?_) h ?_
  · exact fun y => ⟨1,by simp [U]⟩
  intro z r
  by_cases e : r.1 = z
  · exact ⟨1,by simp [U,e]⟩
  exact ⟨0,by simp [U,e]⟩

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem follow {U : Op E B} (a : g.Paths α β k V) (b : g.Lift β γ l U) (h : g.Margin) :
    g.Paths α γ (k+l) (fun z => U * V z) := by
  let K (z y : Z) := if z = y then U else 0
  refine a.bind (W:=K) (fun z => Bank.Paths.decode b (fun _ => z) ?_) h ?_
  · exact fun _ => ⟨1,by simp [K]⟩
  intro z r
  by_cases e : z = r
  · exact ⟨1,by simp [K,e]⟩
  exact ⟨0,by simp [K,e]⟩

end Chain

namespace Trial
open Flagship.Passage
variable (t : WordBlock I L D C R) (u : WordBlock J S D C R)

theorem remove (z : Word L × Word S) :
    CSS.measure true (Equiv.refl (Word S × Word L)) z.2 *
      (CSS.measure true (Equiv.refl (Word L × Word S × Word L)) z.1 *
        wire (Equiv.prodAssoc (Word L) (Word S) (Word L))) = free z := by
  ext y ⟨⟨x,v⟩,w⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have e (i : Word S) (j : Word L) :
      (CSS.measure true (Equiv.refl (Word L × Word S × Word L)) z.1 *
        wire (Equiv.prodAssoc (Word L) (Word S) (Word L))) (i,j) ((x,v),w) =
          fourier L z.1 x * (1 : Mat (Word S × Word L)) (i,j) (v,w) := by
    rw [wire_mul_entry,Bay.measure_entry]
    rfl
  simp_rw [e,Bay.measure_entry]
  simp only [Equiv.refl_apply,CSS.basis,ite_true]
  rw [Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single w]
    · rw [Matrix.one_apply_eq,mul_one]
      unfold free
      rw [Matrix.of_apply]
      ring!
    · intro j _ h
      rw [Matrix.one_apply_ne (show (v,j) ≠ (v,w) by simp [h]),mul_zero,mul_zero]
    simp
  · intro i _ h
    exact Finset.sum_eq_zero fun j _ => by
      rw [Matrix.one_apply_ne (show (i,j) ≠ (v,w) by simp [h]),mul_zero,mul_zero]
  simp

abbrev returnCost (q D : ℕ) := q + 3*(4*D+3+1) + 4*D + 1

theorem relocate (a : t.Available k w) (f : (I ⊕ I) ↪ Fin n) (room : 2*w ≤ n) :
    Menu D C R (returnCost k D) (fun g : Bank m n =>
      g.Lift (t.bay.frame (tailSites f)) (t.bay.frame (Bay.frontSites f))
        (returnCost k D) (1 : Mat (Word L))) := by
  have q : t.bay.area ≤ w := a.room
  have x := a.zero (m:=m) t.bay f (by omega)
  have y := Bay.Family.run (m:=m) t.exchange f (by rw [Bay.area_pair]; omega)
  have z := t.bay.finish (m:=m) t f (show t.bay.area+t.bay.area ≤ n by omega)
  refine (((x.both y).both z).more (Nat.le_add_right _ 1)).map ?_
  rintro g h ⟨⟨i,j⟩,l⟩
  have r := thenRead (i.seq (j ()) h.margin) (l false) h.margin
  apply Bank.Lift.weaken (q:=k+3*(4*D+3+1)+1) _ (by unfold returnCost; omega)
  refine r.decode (fun _ => ()) ?_
  intro z
  refine ⟨if z = 0 then 1 else 0,?_⟩
  dsimp only
  rw [CSS.seed_zero,wire_mul]
  ext y x
  rw [wire_mul_entry,Bay.measure_entry]
  by_cases e : z = 0 <;> by_cases p : y = x <;> simp [CSS.basis,Matrix.one_apply,e,p]

end Trial


namespace Trial
open Flagship.Passage
variable (t : WordBlock I L D C R) (u : WordBlock J S D C R)

abbrev grouped (f : ((I ⊕ J) ⊕ I) ↪ Fin n) := Bay.relabel f (Equiv.sumAssoc I J I).symm

def bothEnds (f : ((I ⊕ J) ⊕ I) ↪ Fin n) : (I ⊕ I) ↪ Fin n :=
  (Function.Embedding.sumMap (⟨Sum.inl,Sum.inl_injective⟩ : I ↪ I ⊕ J)
    (Function.Embedding.refl I)).trans f

abbrev eraseCost (k D : ℕ) := 4*D + 4*D + returnCost k D + 2

theorem evacuate (a : t.Available k w) (f : ((I ⊕ J) ⊕ I) ↪ Fin n)
    (room : 2*w + u.area ≤ n) :
    Menu D C R (eraseCost k D) (fun g : Bank m n =>
      g.Paths (((t.bay.pair u.bay).pair t.bay).frame f)
        (t.bay.frame (Bay.frontSites (Bay.frontSites f))) (eraseCost k D) free) := by
  let f₁ := grouped f
  let f₂ := tailSites f₁
  have r : t.bay.area ≤ w := a.room
  unfold WordBlock.area at room
  have h := t.read (m:=m) (u.bay.pair t.bay) f₁ (by rw [Bay.area_pair]; omega)
  have j := u.read (m:=m) t.bay f₂ (by omega)
  have send := relocate (m:=m) t a (bothEnds f) (by omega)
  refine (((h.both j).both send).more (Nat.le_add_right _ 2)).map ?_
  rintro g y ⟨⟨b,c⟩,p⟩
  let eq := Equiv.prodAssoc (Word L) (Word S) (Word L)
  have e := (((t.bay.pair u.bay).pair t.bay).reshape (t.bay.pair (u.bay.pair t.bay)) f
    (Equiv.sumAssoc I J I).symm eq (by
      intro x v
      rw [Bay.flat_pair,Bay.flat_pair,Bay.flat_pair,Bay.flat_pair,mul_assoc]
      rfl) y.room).1
  have first : g.Paths (((t.bay.pair u.bay).pair t.bay).frame f) ((u.bay.pair t.bay).frame f₂) 1
      (fun z => CSS.measure true (Equiv.refl _) z * wire eq) :=
    e.adapt (Change.refl _) (b true) y.margin (fun _ => ⟨1,by rw [Matrix.one_mul,one_smul]⟩)
  have both := Chain.both first (c true) y.margin
  have result : g.Paths (((t.bay.pair u.bay).pair t.bay).frame f)
      (t.bay.frame (tailSites (bothEnds f))) (1+1) free := by
    unfold eq at both
    simp_rw [remove] at both
    exact both
  have done := Chain.follow result p y.margin
  simp only [Matrix.one_mul] at done
  exact Chain.bound done (by unfold eraseCost; omega)

end Trial


namespace Trial
open Flagship.Passage
variable {T N : Type} [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N]
    (t : WordBlock I L D C R) (u : WordBlock J S D C R) (z : WordBlock N T D C R)


def last (F : Word S → Word T) (v : (Word L × Word S) × Word T) :=
  (v.1,v.2 + F v.1.2)

def first (F : Word L → Word T) (v : (Word L × Word S) × Word T) :=
  (v.1,v.2 + F v.1.1)

theorem fromRight (F : Z → Word S → Word T)
    (h : (u.bay.pair z.bay).Family k w (fun x => shear (F x))) :
    ((t.bay.pair u.bay).pair z.bay).Family k (w+t.area)
      (fun x => wire (last (L:=L) (F x))) := by
  refine Bay.Family.permute (Bay.Family.right h t.bay) _
    (Equiv.sumAssoc _ _ _).symm (Equiv.prodAssoc _ _ _)
    (by intro x y; rw [Bay.flat_pair,Bay.flat_pair,Bay.flat_pair,Bay.flat_pair,mul_assoc]; rfl) _ ?_
  rintro x ⟨⟨i,j⟩,r⟩ ⟨⟨i',j'⟩,r'⟩
  by_cases e : i = i' <;> simp [shear,addPair,wire,last,e]

theorem fromLeft (F : Z → Word L → Word T)
    (h : (t.bay.pair z.bay).Family k w (fun x => shear (F x))) :
    ((t.bay.pair u.bay).pair z.bay).Family k (w+u.area)
      (fun x => wire (first (S:=S) (F x))) := by
  refine Bay.Family.permute (fromRight u t z F h) _
    (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _))
    (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _))
    (by intro x y; rw [Bay.flat_pair,Bay.flat_pair,Bay.flat_pair,Bay.flat_pair,
      mul_comm (t.bay.flat _ _)]; rfl) _ ?_
  rintro x ⟨⟨i,j⟩,r⟩ ⟨⟨i',j'⟩,r'⟩
  simp [first,last,wire,and_comm]


theorem diagonal (u : WordBlock J S D C R) :
    (u.bay.pair u.bay).Family (4*D+3+1) (u.bay.pair u.bay).area
      (fun _ : Unit => shear (id : Word S → Word S)) := by
  refine Bay.Family.permute u.copy _ (Equiv.sumComm _ _) (Equiv.prodComm _ _)
    (by intro x y; rw [Bay.flat_pair,Bay.flat_pair,mul_comm]; rfl) _ ?_
  rintro _ ⟨x,y⟩ ⟨a,b⟩
  simp [shear,reverseShear,wire,addPair,reversePair,and_comm]

abbrev entryCost (k D : ℕ) := k + (4*D+3+1) + k

theorem entry (a : u.Available k w) (q : t.area ≤ w)
    (M : Check L S) (h : (t.bay.pair u.bay).Family k w (fun _ : Unit => shear M))
    (f : ((I ⊕ J) ⊕ J) ↪ Fin n) (room : 3*w ≤ n) :
    Menu D C R (entryCost k D) (fun g : Bank m n =>
      g.Lift ((t.bay.pair u.bay).frame (Bay.frontSites f))
        (((t.bay.pair u.bay).pair u.bay).frame f) (entryCost k D) (wire (test LinearMap.id M))) := by
  have y := a.room
  unfold WordBlock.area at y q
  have zero := (t.bay.pair u.bay).start (m:=m) (t:=u) a.zero f (by rw [Bay.area_pair]; omega)
  have copy := Bay.Family.run (m:=m) (fromRight t u u (fun _ : Unit => id) (diagonal u))
    f (by rw [Bay.area_pair]; unfold WordBlock.area; omega)
  have add := Bay.Family.run (m:=m) (fromLeft t u u (fun _ : Unit => M) h) f
    (by unfold WordBlock.area; omega)
  refine ((zero.both copy).both add).map ?_
  rintro g h ⟨⟨a,b⟩,c⟩
  have op := (a.seq (b ()) h.margin).seq (c ()) h.margin
  rw [CSS.seed_zero,wire_mul,wire_mul] at op
  have eq : first (S:=S) M ∘ last (L:=L) (id : Word S → Word S) ∘
      (fun v => (v,0)) = test LinearMap.id M := by
    funext v
    change (v,0 + v.2 + M v.1) = (v,v.2 + M v.1)
    rw [zero_add]
  rw [← eq]
  exact op

theorem exit (a : t.Available k w) (q : u.area ≤ w)
    (M : Check S L) (h : (u.bay.pair t.bay).Family k w (fun _ : Unit => shear M))
    (f : ((I ⊕ J) ⊕ I) ↪ Fin n) (room : 3*w ≤ n) :
    Menu D C R (k+k) (fun g : Bank m n =>
      g.Lift ((t.bay.pair u.bay).frame (Bay.frontSites f))
        (((t.bay.pair u.bay).pair t.bay).frame f) (k+k) (wire (output M))) := by
  have y := a.room
  unfold WordBlock.area at y q
  have zero := (t.bay.pair u.bay).start (m:=m) (t:=t) a.zero f (by rw [Bay.area_pair]; omega)
  have add := Bay.Family.run (m:=m) (fromRight t u t (fun _ : Unit => M) h) f
    (by unfold WordBlock.area; omega)
  refine (zero.both add).map ?_
  rintro g h ⟨a,b⟩
  have op := a.seq (b ()) h.margin
  rw [CSS.seed_zero,wire_mul] at op
  have eq : last (L:=L) M ∘ (fun v => (v,0)) = output M := by
    funext v
    change (v,0 + M v.2) = (v,M v.2)
    rw [zero_add]
  rw [← eq]
  exact op

end Trial


namespace Trial
open Flagship.Passage
variable (t : WordBlock I L D C R) (u : WordBlock J S D C R)

theorem adjust (f : (I ⊕ J) ↪ Fin n) (room : u.area + t.area ≤ n) :
    Menu D C R (4*D+10) (fun g : Bank m n => ∀ d : Word S,
      g.Lift ((t.bay.pair u.bay).frame f) ((t.bay.pair u.bay).frame f) 1 (wire (shift L d))) := by
  refine (u.bay.offset u.flat u.add t.bay (Bay.relabel f (Equiv.sumComm _ _)) room).map ?_
  intro g h q d
  obtain ⟨i,j⟩ := t.bay.swap u.bay f h.room
  refine i.adapt j (q d) h.margin ?_
  intro _
  refine ⟨1,?_⟩
  rw [one_smul,wire_mul,wire_mul]
  congr 1
  funext x
  exact Prod.ext (add_zero x.1).symm rfl

abbrev cost (q D : ℕ) := q+4*D+(4*D+10)+eraseCost q D+(4*D+10)

end Trial


namespace Operations
open Flagship Flagship.Passage Grouped
variable {a s c d r q j : ℕ} {X : Moves m k} {Y : Moves s c} {root : Fin s}
    {b : Lanes a} {x : WordBlock I (Fin m) D C R} {t : WordBlock I (Fin a × Fin m) D C R}
    {u : WordBlock I (Cell a m d s) D C R} (op : Operations X Y root b x t u q w)

variable (f : ((I ⊕ I) ⊕ I) ↪ Fin n)

abbrev frame₀ (t : WordBlock I (Fin a × Fin m) D C R) :=
  t.bay.frame (Bay.frontSites (Bay.frontSites f))

abbrev frame₁ (t : WordBlock I (Fin a × Fin m) D C R) (u : WordBlock I (Cell a m d s) D C R) :=
  (t.bay.pair u.bay).frame (Bay.frontSites f)

abbrev frame₂ (t : WordBlock I (Fin a × Fin m) D C R) (u : WordBlock I (Cell a m d s) D C R)
    {T : Type} [Fintype T] [DecidableEq T] (z : WordBlock I T D C R) :=
  ((t.bay.pair u.bay).pair z.bay).frame f


/-- Keep the sites fixed when later compiling every endpoint pair. -/
structure Setup (g : Bank m n) (t : WordBlock I (Fin a × Fin m) D C R)
    (u : WordBlock I (Cell a m d s) D C R) (p : ℕ) : Prop where
  plus : g.Lift (frame₀ f t) (frame₁ f t u) p (Register.plus (Tape a m) (Cell a m d s))
  read : g.Paths (frame₂ f t u u) (frame₁ f t u) p
    (fun z : Word (Cell a m d s) => (attach _ z)ᴴ)
  adjust : ∀ z, g.Lift (frame₁ f t u) (frame₁ f t u) p (wire (Passage.shift _ z))
  erase : g.Paths (frame₂ f t u t) (frame₀ f t) p free
  phase : ∀ x, g.Lift (frame₀ f t) (frame₀ f t) p (sign x)

include op in
theorem setup {p : ℕ} (room : 3*w ≤ n) (bound : Trial.cost q D ≤ p) :
    Menu D C R (Trial.cost q D) (fun g : Bank m n => Setup f g t u p) := by
  have ta : t.bay.area ≤ w := op.live.room
  have ua : u.bay.area ≤ w := op.extra.room
  let y := Bay.frontSites f
  have plus := t.bay.start (m:=m) (t:=u) op.extra.plus y (by omega)
  have read := (t.bay.pair u.bay).finish (m:=m) u f (by rw [Bay.area_pair]; unfold WordBlock.area; omega)
  have adjust := Trial.adjust (m:=m) t u y (by unfold WordBlock.area; omega)
  have erase := Trial.evacuate (m:=m) t u op.live f (by unfold WordBlock.area; omega)
  have phase := Bay.Family.run (m:=m) (t.dot LinearMap.id) (Bay.frontSites y) (by unfold WordBlock.area; omega)
  refine ((((plus.both read).both adjust).both erase).both phase).map ?_
  rintro g h ⟨⟨⟨⟨seed,b⟩,c⟩,e⟩,z⟩
  unfold Trial.cost at bound
  rw [CSS.seed_plus] at seed
  have r := b false
  rw [show CSS.measure false (Equiv.prodComm (Space (Fin a × Fin m) (Cell a m d s))
    (Word (Cell a m d s))) = (fun z => (attach _ z)ᴴ) from funext (fun z => CSS.measure_right z)] at r
  exact ⟨seed.weaken (by omega),Chain.bound r (by omega),fun i => (c i).weaken (by omega),
    Chain.bound e (by omega),fun i => (z i).weaken (by omega)⟩

end Operations

namespace Operations
open Flagship Flagship.Passage Grouped
variable {a s c d r q j : ℕ} {X : Moves m k} {Y : Moves s c} {root : Fin s}
    {b : Lanes a} {x : WordBlock I (Fin m) D C R} {t : WordBlock I (Fin a × Fin m) D C R}
    {u : WordBlock I (Cell a m d s) D C R} (op : Operations X Y root b x t u q w)
    (f : ((I ⊕ I) ⊕ I) ↪ Fin n)

def Entry (t : WordBlock I (Fin a × Fin m) D C R) (u : WordBlock I (Cell a m d s) D C R)
    (q : ℕ) (root : Fin s) (i : Fin d) (g : Bank m n) :=
  g.Lift (frame₁ f t u) (frame₂ f t u u) q
    (wire (test LinearMap.id (Passage.start a m (i,root))))

def Exit (t : WordBlock I (Fin a × Fin m) D C R) (u : WordBlock I (Cell a m d s) D C R)
    (q : ℕ) (root : Fin s) (i : Fin d) (g : Bank m n) :=
  g.Lift (frame₁ f t u) (frame₂ f t u t) q (wire (output (Passage.port a m (i,root))))

def Shift (t : WordBlock I (Fin a × Fin m) D C R) (u : WordBlock I (Cell a m d s) D C R)
    (X : Moves m k) (Y : Moves s c) (q : ℕ) (j : Key a k d c) (g : Bank m n) :=
  ∀ z, g.Lift (frame₂ f t u u) (frame₂ f t u u) q (wire (plusAt (Fin a × Fin m) (Passage.term (source X Y j) z)))

abbrev checkCost (a k d c q D : ℕ) :=
  Trial.cost q D + d*Trial.entryCost q D + d*(q+q) + (a*k)*(d*c)*q

include op in
/-- Only row indices and the fixed list of local displacements enter
the overlay. The length and the actual tour are chosen afterwards. -/
theorem rectangles {p : ℕ} (room : 3*w ≤ n) (bound : checkCost a k d c q D + q ≤ p) :
    Menu D C R (checkCost a k d c q D) (fun g : Bank m n => ∀ l (walk : Tour Y d l),
      (walk.pos 0).2 = root → Nonempty (Rectangle g (frame₀ f t) X Y walk p)) := by
  have limit : Trial.cost q D ≤ p := by unfold checkCost at bound; omega
  have le : Trial.entryCost q D ≤ p := by
    unfold Trial.cost Trial.eraseCost Trial.returnCost at limit
    unfold Trial.entryCost
    omega
  have e := Menu.all (Entry f t u p root) (k:=Trial.entryCost q D) (fun i =>
    (Trial.entry t u op.extra op.live.room _ (op.start i) f room).map fun _ _ h => h.weaken le)
  have l := Menu.all (Exit f t u p root) (k:=q+q) (fun i =>
    (Trial.exit t u op.live op.extra.room _ (op.port i) f room).map fun _ _ h =>
      h.weaken (by unfold Trial.entryCost at le; omega))
  have moves := Menu.all (Shift f t u X Y p) (k:=q) (fun i =>
    (Bay.Family.run (Trial.fromRight t u u _ (op.masks i)) f
      (by have := op.live.room; omega)).map fun _ _ h z => (h z).weaken (by omega))
  simp only [Fintype.card_fin] at e l
  simp only [Key,Fintype.card_prod,Fintype.card_fin] at moves
  refine ((((op.setup f room limit).both e).both l).both moves).map ?_
  rintro g ok ⟨⟨⟨v,load⟩,get⟩,add⟩ j walk first
  let y : Bench g (frame₀ f t) (Cell a m d s) p :=
    ⟨frame₁ f t u,frame₂ f t u u,frame₂ f t u t,v.plus,v.read,v.adjust,v.erase,v.phase⟩
  refine ⟨⟨op.base,ok.margin,t.bay.protectedAt _ ok.room,y,?_,add,?_⟩⟩
  · rw [show walk.pos 0 = ((walk.pos 0).1,root) from Prod.ext rfl first]
    exact load _
  rw [show walk.pos (Fin.last j) = ((walk.pos (Fin.last j)).1,root) from
    Prod.ext rfl (walk.closed.symm.trans first)]
  exact get _

end Operations


namespace Operations
open Flagship Flagship.Passage Grouped
variable {a s c r q j : ℕ} {X : Moves m k} {Y : Moves s c} {root : Fin s}
    {b : Lanes a} {x : WordBlock I (Fin m) D C R} {t : WordBlock I (Fin a × Fin m) D C R}
    {u : WordBlock I (Cell a m (c+1) s) D C R} (op : Operations X Y root b x t u q w)

def fee (a k c D q j : ℕ) :=
  alignCost q D j + checkCost a k (c+1) c q D + q

def total (a k c D C q j A loss : ℕ) :=
  let d := fee a k c D q j
  1 + a + A + d + Passage.price a k (c+1) c d * Costs.period D (Allows.period D d) +
    Costs.threshold D C loss

include op in
/-- Install once. The bank, decoder, error budget and labelled sites do
not depend on the tour, the compiler masks, or the adaptive request. -/
theorem plant {A loss : ℕ} (phase : t.bay.Family j v (fun S => diagonal (b.rot S)))
    (room : 3*w ≤ n) (fits : v ≤ n) (low : m*s ≤ n) (high : n ≤ A*(m*s))
    (pos : 0 < loss) (size : Allows.lossRate D C (fee a k c D q j) * n ≤ R * loss) :
    Nonempty (Plant (total a k c D C q j A loss) X Y root) := by
  have fr : Fintype.card I ≤ w := (Nat.le_add_right _ _).trans op.io.room
  obtain ⟨f⟩ : Nonempty (((I ⊕ I) ⊕ I) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  let start := Bay.relabel (Bay.frontSites f) (Equiv.sumComm _ _)
  let d := fee a k c D q j
  have y := op.alignment (p:=d) start (by omega) phase fits (by unfold d fee; omega)
  have z := op.rectangles (p:=d) f room (by unfold d fee; omega)
  obtain ⟨G,deg,work⟩ := (y.both z).more (show _ ≤ d by unfold d fee; omega)
  let inst := Number.installation x (Bay.frontSites start) G
  let g := Costs.bank inst D C (Allows.period D d) loss
  obtain ⟨cap,hb,slots,denom,ok⟩ := Allows.budgeted inst pos size
  have pin : Pin g (x.bay.frame (Bay.frontSites start)) :=
    Number.mounted x _ G _ _ ok.room
  obtain ⟨align,tests⟩ := work g (fun _ _ h => h) ok
  let K := total a k c D C q j A loss
  have le : d ≤ K := by unfold K total d; dsimp only; omega
  refine ⟨{
    n := n
    a := a
    p := d
    roles := by unfold total; dsimp only; omega
    lower := low.trans (Nat.le_mul_of_pos_left n (by unfold total; dsimp only; omega))
    upper := high.trans (Nat.mul_le_mul_right _ (by unfold total; dsimp only; omega))
    bank := g
    tape := frame₀ f t
    lanes := b
    align := (align pin).some
    checks := fun j walk first _ => tests j walk first
    degree := fun i => (deg i).trans le
    price := ?_
    correct := pin.dist
    retained := hb
    slots := slots
    loss := loss
    cap := cap
    denom := denom
    bound := ?_ }⟩
  · change Passage.price a k (c+1) c d * Costs.period D (Allows.period D d) ≤ _
    unfold total d
    dsimp only
    omega
  change Costs.threshold D C loss ≤ _
  exact Nat.le_add_left _ _

end Operations

end FTQC.Physical
end
end

@[expose] public section
noncomputable section
namespace FTQC.Flagship.Room
open JetGroup JetGroup.Trunc Physical
open scoped Classical

variable {I L : Type} [Fintype I] [DecidableEq I] [Group L] [Fintype L] [DecidableEq L]
    {m s k c q w j v R D C r : ℕ} {X : Moves m k} {Y : Moves s c} {t : WordBlock I L D C R}

def inputRows : Lanes 3 := ⟨Function.Embedding.refl _⟩

def budget (k c D C r q j W U B : ℕ) :=
  let d := Positions.charge r D q
  let a := 183*W*U + 1
  let loss := Allows.lossRate D C (Operations.fee 3 k c D d j) * a * B + 1
  Operations.total 3 k c D C d j a loss

theorem install (p : Positions L X Y 3 (c+1) r) (root : Fin s)
    (act : Actions t q w) (rot : Rotates t j v) {W U B : ℕ}
    (fit : w ≤ W * Fintype.card L) (extra : v ≤ W * Fintype.card L)
    (large : Fintype.card L ≤ U*(m*s)) (small : m*s ≤ B*R) :
    Nonempty (Plant (budget k c D C r q j W U B) X Y root) := by
  let a := 183*W*U+1
  let n := a*(m*s)
  let d := Positions.charge r D q
  let rate := Allows.lossRate D C (Operations.fee 3 k c D d j)
  let loss := rate * a * B + 1
  let start : Fin (c+1) × Fin s := (0,root)
  have space : 183*(W*Fintype.card L) ≤ n := by
    unfold n a
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_left _ large).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))
  have enough : rate * n ≤ R * loss := by
    unfold n loss
    rw [← mul_assoc, mul_comm R,add_mul,one_mul,mul_assoc (rate*a)]
    exact (Nat.mul_le_mul_left _ small).trans (Nat.le_add_right _ _)
  exact (p.table inputRows start act).plant (A:=a) (n:=n) (loss:=loss)
    (p.phases inputRows start rot) (by omega) (by omega)
    (Nat.le_mul_of_pos_left _ (by unfold a; omega)) le_rfl (by unfold loss; omega) enough

variable {K F : Type} [Field K] [CharP K 2] [Field F] [CharP F 2] {i z : ℕ}
   (x : Binary K i) (y : Binary F z) (e g : ℕ) [NeZero e] [NeZero g]
   [NeZero (g+4)]

abbrev Shaped (K F : Type) [Field K] [Field F] (e g : ℕ) :=
  Kernel (τ K e) × Kernel (τ F (g+4))

variable [Fintype (Shaped K F e g)] [DecidableEq (Shaped K F e g)]

omit [DecidableEq (Shaped K F e g)] in
include x y in
theorem count : Fintype.card (Shaped K F e g) = capacity z * (size e i * size g z) := by
  rw [Fintype.card_eq_nat_card,Shaped,Nat.card_prod,Trunc.card _ x,Trunc.card _ y,
    show size (g+4) z = capacity z * size g z from size_add g z 2,mul_left_comm]

abbrev constant (i z D C q j W B : ℕ) :=
  budget (12*i+7) (12*z+7) D C (capacity z) q j W (capacity z) B

theorem onDeck {t : WordBlock I (Shaped K F e g) D C R} (pos : 1 ≤ z)
    (act : Actions t q w) (rot : Rotates t j v) {W B : ℕ}
    (fit : w ≤ W * Fintype.card (Shaped K F e g)) (extra : v ≤ W * Fintype.card (Shaped K F e g))
    (small : Fintype.card (Shaped K F e g) ≤ B*R) :
    Nonempty (Plant (constant i z D C q j W B) (Deck.moves e x) (Deck.moves g y) (Deck.root g y)) := by
  have sz := count x y e g
  obtain ⟨p⟩ := rectangle x y e g pos
  refine install p _ act rot fit extra sz.le ?_
  rw [sz] at small
  exact (Nat.le_mul_of_pos_left _ (show 0 < capacity z from pow_pos (by decide) _)).trans small

end FTQC.Flagship.Room
end
end

@[expose] public section
noncomputable section
namespace FTQC.Walking.Setting
open Geometry Geometry.Walk Lines Recovery Chambers Physical Scalar Scalar.Cube
open scoped Classical BigOperators
attribute [local instance] finite binary dirFin labelFin faceFin

open JetGroup JetGroup.Trunc Flagship
variable {M ν : ℕ} {B : Base 5 2 M ν} {p : B.Stationary}
    {K : Type} [Field K] [CharP K 2] [Algebra Bit K] [Fintype K]
    [∀ i, Fintype (B.model.Letter i)] [∀ i, Nonempty (Letters B i)]
    [Fintype (Fixed p)] (s : Setting p K) {d : ℕ} (F : K ≃ₗ[Bit] Word (Fin d))
    (large : 18 ≤ ν) (I : Finset (Fin 4)) [Fintype (s.Tests large I)]
    [DecidableEq (s.Tests large I)] (cut : Module.Dual Bit K)

/-- The only extra family required on these same data. Its charge and
volume multiplier can depend on the fixed fields and recovery constants,
but are chosen before either truncation depth. -/
def Pulses (D C u j v : ℕ) : Prop :=
  ∀ (e g : ℕ) [NeZero e] [NeZero g] [Fintype (p.Labels e g)] [Fintype (H p e g)]
    [DecidableEq (H p e g)] (R : ℕ) (_ : 2*R < Fintype.card (H p e g))
    (b : s.Assembly e g large I F cut D C R u) [DecidableEq b.U.positions]
    (z : Tops p) (_ : Function.Surjective (Scalar.Cube.fibre (s.upper e g) 8 z))
    (w : b.Registers z), Rotates w.data j (v*b.storage)

abbrev primary (x : Place Coef) : Residue where
  F := x.k
  degree := x.width
  pos := x.pos.trans_le (Nat.le_add_right _ _)
  bits := JetWalk.Cover.basis x

theorem radius {n a : ℕ} (ha : 3 ≤ a) (hn : a ≤ n) :
    ∃ R, 2*R < n ∧ (a-3)*R ≤ n ∧ n ≤ a*(2*R+1) ∧ n ≤ (2*a)*R := by
  let R := n/a
  have pos : 0 < R := Nat.div_pos hn (by omega)
  have lo : a*R ≤ n := Nat.mul_div_le n a
  have hi : n < a*(R+1) := (Nat.div_lt_iff_lt_mul (by omega : 0 < a)).mp
    (show n/a < R+1 from Nat.lt_succ_self _) |>.trans_eq (mul_comm _ _)
  have := (Nat.mul_le_mul_right R ha).trans lo
  refine ⟨R,by omega,(Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans lo,?_,?_⟩
  · exact hi.le.trans (Nat.mul_le_mul_left _ (by omega))
  rw [mul_right_comm 2 a,mul_comm _ a]
  exact hi.le.trans (Nat.mul_le_mul_left _ (by omega))

section Factory
open Assembly
variable {s large I F cut} {D C u j v a : ℕ}

abbrev outlay (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D C u j v a : ℕ) :=
  Room.constant p.x.width p.y.width D C (dataTime s large I d D) j
    ((3+v) * areaFactor s large I d u * 3) (2*a)

theorem plant_at (plan : s.Plan) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (one : cut 1 = 1) (two : I.card = 2)
    (rot : s.Pulses F large I cut D C u j v)
    (e g : ℕ) [NeZero g] [Fintype (Jets.Deck p.x.k e)] [Fintype (Jets.Deck p.y.k (g+3))]
    [Fintype (p.Labels (e+1) (g+4))]
    {R : ℕ} (small : 2*R < Fintype.card (H p (e+1) (g+4)))
    (hi : Fintype.card (H p (e+1) (g+4)) ≤ (2*a)*R)
    (fit : Enough (p:=p) (e+1) (g+4) (Fintype.card (s.Index large I)) d D C R u) :
    Nonempty (Plant (outlay s large I d D C u j v a)
      (Deck.moves (e+1) (primary p.x).bits) (Deck.moves g (primary p.y).bits)
      (Deck.root g (primary p.y).bits)) := by
  have low : R < Fintype.card (H p (e+1) (g+4)) := by omega
  obtain ⟨b,z,onto,⟨w⟩⟩ := s.installedRegisters e (g+3) F large I cut plan big fit one two low
  have act := (b.operating z big low one w).1
  have power : Rotates w.data j (v*b.storage) := rot _ _ R small b z onto w
  have work := b.storage_le fit
  let N := Fintype.card (H p (e+1) (g+4))
  have bound : (3+v)*b.storage ≤ (3+v) * areaFactor s large I d u * 3 * N := by
    rw [mul_assoc _ 3 N, mul_assoc (3+v)]
    exact Nat.mul_le_mul_left _ (work.trans (Nat.mul_le_mul_left _ (by unfold N; omega)))
  rw [add_mul] at bound
  exact Room.onDeck (primary p.x).bits (primary p.y).bits (e+1) g (primary p.y).pos
    act power (by exact (Nat.le_add_right _ _).trans bound)
    (by exact (Nat.le_add_left _ _).trans bound) hi

end Factory


abbrev ratio := Cost.slope p (Fintype.card (s.Index large I)) d + 3
abbrev reserve := Fintype.card (Fixed p) * (s.ratio (d:=d) large I)
abbrev spreadBound := Cost.spread p (Fintype.card (s.Index large I)) d
abbrev recoveryBound := Cost.filling p (Fintype.card (s.Index large I)) d (s.reserve (d:=d) large I)

def Angles : Prop :=
  ∃ j v, s.Pulses F large I cut (s.spreadBound (d:=d) large I)
    (s.recoveryBound (d:=d) large I) (s.reserve (d:=d) large I) j v

theorem supported (plan : s.Plan) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (one : cut 1 = 1) (two : I.card = 2)
    (rot : s.Angles F large I cut) : ∃ k f, Protected k (primary p.x) (primary p.y) f 0 := by
  obtain ⟨j,v,h⟩ := rot
  let a := s.ratio (d:=d) large I
  let u := s.reserve (d:=d) large I
  let D := s.spreadBound (d:=d) large I
  let C := s.recoveryBound (d:=d) large I
  refine ⟨outlay s large I d D C u j v a,a,?_⟩
  intro e g _ _ he _
  cases e with
  | zero => omega
  | succ e =>
    let : Fintype (Jets.Deck p.x.k e) := Fintype.ofEquiv _ (encode (e+1) (primary p.x).bits)
    let : Fintype (Jets.Deck p.y.k (g+3)) := Fintype.ofEquiv _ (encode (g+4) (primary p.y).bits)
    let : Fintype (p.Labels (e+1) (g+4)) := Fintype.ofEquiv _ (split p (e+1) (g+4)).symm
    have hn : a ≤ Fintype.card (H p (e+1) (g+4)) := by
      rw [Fintype.card_prod,Fintype.card_eq_nat_card,Trunc.card _ (primary p.x).bits]
      exact ((Nat.le_of_lt_succ he).trans (grows e _ (primary p.x).pos)).trans
        (Nat.le_mul_of_pos_right _ Fintype.card_pos)
    obtain ⟨R,small,lo,top,hi⟩ := radius (by unfold a ratio; omega) hn
    have low : Cost.slope p (Fintype.card (s.Index large I)) d * R ≤
        Fintype.card (H p (e+1) (g+4)) := by
      unfold a ratio at lo
      rwa [Nat.add_sub_cancel] at lo
    exact plant_at plan big one two h e g small hi
      (Cost.enough (p:=p) (e+1) (g+4) low top le_rfl le_rfl)


/-- A purely physical question about adding an eighth-root diagonal
family to the already available blocks. No routing or compiler premise. -/
def PhaseSupply : Prop :=
  ∀ {M ν : ℕ} {B : Base 5 2 M ν} {p : B.Stationary}
    {K : Type} [Field K] [CharP K 2] [Algebra Bit K] [Fintype K]
    [∀ i, Fintype (B.model.Letter i)] [∀ i, Nonempty (Letters B i)]
    [Fintype (Fixed p)] (s : Setting p K) {d : ℕ} (F : K ≃ₗ[Bit] Word (Fin d))
    (large : 18 ≤ ν) (I : Finset (Fin 4)) [Fintype (s.Tests large I)]
    [DecidableEq (s.Tests large I)] (cut : Module.Dual Bit K),
    8 * Grid.Scale.mixing 5 ≤ M → cut 1 = 1 → I.card = 2 → s.Angles F large I cut

/-- Fix the two places, one field, one catalogue and one cost scale.
For all later choices the graph and the logical display come from this
same installed construction. -/
theorem from_phases (phase : PhaseSupply) : Target .cliffordT := by
  let M := 2*(8 * Grid.Scale.mixing 5 + 5)+1
  let ν := JetWalk.Return.cutoff (2+5) + 18
  have big : 8 * Grid.Scale.mixing 5 ≤ M := by unfold M; omega
  have large : 18 ≤ ν := Nat.le_add_left _ _
  have enough : JetWalk.Return.cutoff (2+5) ≤ 2^ν :=
    (Nat.le_add_right _ _).trans (Nat.lt_two_pow_self (n:=ν)).le
  obtain ⟨B,⟨p⟩⟩ := Base.Stationary.possible 5 M ν (by unfold M; omega) (by omega) enough
  let : ∀ i, Fintype (B.model.Letter i) := fun _ => @Fintype.ofFinite _ (letterFinite B.w B.unique)
  let : ∀ i, Nonempty (Letters B i) := fun i => ⟨B.model.letter (keep i) none⟩
  let : Fintype (Fixed p) := Fintype.ofFinite _
  obtain ⟨d,nd,s,⟨plan⟩⟩ := common p (show Odd M from ⟨_,rfl⟩)
  let : Fintype (GaloisField 2 d) := Fintype.ofFinite _
  let F := (Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 d)
    (GaloisField.finrank 2 (NeZero.ne d))).equivFun
  obtain ⟨cut,one⟩ := Module.Projective.exists_dual_eq_one Bit
    (one_ne_zero : (1 : GaloisField 2 d) ≠ 0)
  let I : Finset (Fin 4) := {0,1}
  have two : I.card = 2 := by decide
  let : Fintype (s.Tests large I) := Fintype.ofFinite _
  obtain ⟨_,_,works⟩ := s.supported F large I cut plan big one two
    (phase s F large I cut big one two)
  exact from_protected works

end FTQC.Walking.Setting
end
end
