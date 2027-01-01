module

public import FTQCParallel.Joint
public import FTQCParallel.Mounting

/-! # Inaccessible physical reset on the installed pair

The extra syndrome and spectators are arbitrary. The only ordinary
read at erasure has an empty mask.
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

    {p r : ℕ}

open Joint

omit [Fintype A] [DecidableEq A] in
/-- The actual history acquires only a blank read. The reset bath is
traced before the fault acts and the next program sees the history. -/
theorem erased (s : Mask I) (noise : Program.Noise I E p) (h : Past I)
    (F : Past I → Process (Word I × E) A) :
    (beginRun s []).runWith noise h (fun _ => F) =
      ((F (⟨eraseSlot s,0⟩ :: h)).comp (noise h (eraseSlot s)).run).comp
        (kraus (fun z => resetK s z ⊗ₖ (1 : Mat E))) := by
  have uniq (z : Report (eraseSlot s).observe) : z = 0 :=
    (silent 0 z).symm.trans (silent 0 0)
  rw [beginRun,Program.runWith,follow,Finset.sum_eq_single 0]
  · let f := noise h (eraseSlot s)
    apply LinearMap.ext
    intro ρ
    rw [LinearMap.sum_apply]
    change (∑ t : Report s × f.index, F (⟨eraseSlot s,0⟩ :: h)
      (act ((readK (blank I) 0 ⊗ₖ (1 : Mat E)) *
        (f.K t.2 * ((gatesOp [] * resetK s t.1) ⊗ₖ (1 : Mat E)))) ρ)) = _
    rw [Fintype.sum_prod_type]
    simp only [no_read,one_kronecker_one,Matrix.one_mul,gatesOp,← act_mul,LinearMap.comp_apply,
      Channel.run,kraus_apply,map_sum,f]
  · exact fun z _ ne => (ne (uniq z)).elim
  simp

namespace Ports

variable (b : Ports L I P)

omit [DecidableEq L] [DecidableEq P] in
theorem old_word (z : Report b.mask) :
    resetK b.mask z = b.port 0 * (b.port (b.answer z))ᴴ := by
  ext y x
  have h : project b.mask x = z ↔ (b.split x).2 = b.answer z := by
    rw [← b.faithful.eq_iff,b.measured_word]
  have a : y = clear b.mask x ↔ (b.split y).1 = (b.split x).1 ∧ (b.split y).2 = 0 := by
    rw [← b.split.injective.eq_iff,b.cleared,Prod.ext_iff]
  rw [b.at_port]
  simp only [resetK,record,of_apply,h]
  by_cases e : (b.split x).2 = b.answer z <;> by_cases d : (b.split y).2 = 0 <;>
    simp [wire,a,e,d,b.entry,Prod.ext_iff,eq_comm]

omit [Fintype A] [DecidableEq A] in
omit [DecidableEq P] in
theorem unlabel (z : Report b.mask) (V : Op (Word L) A) (x : Word L) (a : A) :
    (resetK b.mask z * V) x a =
      if (b.split x).2 = 0 then V (b.split.symm ((b.split x).1,b.answer z)) a else 0 := by
  rw [b.old_word,Matrix.mul_assoc,b.at_port,b.component]

def contents : Report b.mask ≃ Word P :=
  Equiv.ofBijective b.answer ⟨b.faithful,fun y =>
    ⟨project b.mask (b.split.symm (0,y)),by rw [b.measured_word,Equiv.apply_symm_apply]⟩⟩

end Ports

/-- Fix the finite-type dictionaries before expanding a particular
CSS product. They all refer to the extra coordinates of this frame. -/
def OnFrame {T Y : Type} [Fintype T] (s : Frame n A) (E : Type) [Fintype E]
    [DecidableEq E] (r : ℕ) (F : Process (Bits n × E) (Y × T)) (G : Process A Y) :=
  Product ((s.atMem E).chart r) F G


omit [DecidableEq A] in
theorem OnFrame.ofProduct {T Y : Type} [Fintype T] (s : Frame n A) (E : Type) [Fintype E]
    [DecidableEq E] (r : ℕ) {F : Process (Bits n × E) (Y × T)} {G : Process A Y}
    {u : Fintype ((s.atMem E).Extra r)} {v : DecidableEq ((s.atMem E).Extra r)}
    (h : @Product A Y ((s.atMem E).Extra r) T (Bits n × E) _ u v _
      ((s.atMem E).chart r) F G) : OnFrame s E r F G := by
  unfold OnFrame
  convert h using 1

namespace Bay
variable (s : Bay I A D C R) (t : Bay J B D C R)
    (o : Ports (Fin n) (I ⊕ J) P)

omit [Fintype A] in
theorem live_fibre (b : Ports (Fin n) I P) (d : s.css.Active r) (y : Word P) (e : E) :
    fibre (((s.live b).atMem E).chart r) (d,y,e) =
      ket (b.port y * (fibre (s.css.embedding r) d * s.input)) e := by
  change fibre (((b.boundary s.css E).sub s.input s.iso).chart r) (d,y,e) = _
  rw [Boundary.sub_chart,promise_fibre,b.column s.css d y e,← ket_mul,Matrix.mul_assoc]

omit [Fintype A] [Fintype B] in
theorem split_error (q : Error (I ⊕ J)) (x : Word I) (y : Word J) (a : A) (b : B) :
    (pauli q * (s.pair t).flat) ((plain I J).split.symm (x,y)) (a,b) =
      (pauli ((plain I J).left q) * s.flat) x a *
      (pauli ((plain I J).right q) * t.flat) y b := by
  let p := plain I J
  rw [pauli_apply,pauli_apply,pauli_apply,s.flat_pair,p.pair_split,sgn_add]
  change sgn (FTQC.pair (p.left q).2 (x+(p.left q).1)) *
    sgn (FTQC.pair (p.right q).2 (y+(p.right q).1)) *
    (s.flat (x+(p.left q).1) a * t.flat (y+(p.right q).1) b) = _
  ring

open Rack

abbrev keeps := focus o (plain I J)

def bathCode (r : ℕ) :
    Op (Report (keeps o).mask) (B × t.css.Active r × Word P) :=
  wire ((keeps o).contents.trans (plain J P).split).symm *
    carry (Word P) (promise (t.css.embedding r) t.input)

omit [Fintype I] [DecidableEq I] [Fintype B] in
theorem bath_iso (r : ℕ) : (t.bathCode o r)ᴴ * t.bathCode o r = 1 :=
  iso_mul (wire_isometry (Equiv.injective _))
    (carry_isometry (promise_isometry (t.css.embedding_isometry r) t.iso))

omit [Fintype I] [DecidableEq I] [Fintype B] in
theorem bath_entry (z : Report (keeps o).mask) (b : B)
    (i : t.css.Active r) (y : Word P) :
    t.bathCode o r z (b,i,y) =
      if last ((keeps o).answer z) = y then
        (fibre (t.css.embedding r) i * t.input) (first ((keeps o).answer z)) b else 0 := by
  rw [bathCode,wire_left,Equiv.symm_symm]
  change fibre (carry (Word P) (promise (t.css.embedding r) t.input)) (i,y) _ b = _
  rw [carry_fibre,promise_fibre]
  rfl

omit [Fintype I] [Fintype J] [Fintype P] [DecidableEq I] [DecidableEq J] [DecidableEq P] in
theorem cut_word (x : Word I) (y : Word (J ⊕ P)) :
    (keeps o).split.symm (x,y) = pack o (plain I J) x (first y) (last y) := by
  apply (keeps o).split.symm_apply_eq.mpr
  rw [keeps,(separated o (plain I J) _ _ _).1]
  exact Prod.ext rfl (funext fun i => by cases i <;> rfl)

omit [Fintype A] [Fintype B] in
omit [DecidableEq P] in
theorem erased_column (z : Report (keeps o).mask) (q : Error (I ⊕ J))
    (y : Word P) (x : Bits n) (a : A) (b : B) :
    (resetK (keeps o).mask z * (o.port y * (pauli q * (s.pair t).flat))) x (a,b) =
      ((keeps o).port 0 * (pauli ((plain I J).left q) * s.flat)) x a *
        (if last ((keeps o).answer z) = y then
          (pauli ((plain I J).right q) * t.flat) (first ((keeps o).answer z)) b else 0) := by
  rw [Ports.unlabel,cut_word,o.at_port,pack,Equiv.apply_symm_apply,
    s.split_error,(keeps o).at_port]
  split_ifs <;> simp

omit [Fintype A] [Fintype B] in
theorem erased_shift (q : Error (I ⊕ J)) (small : wt q ≤ r) (le : r ≤ R) (y : Word P) :
    ∃ i : s.css.Active r, ∃ j : t.css.Active r, ∃ c : ℂ,
      ∀ z x a b,
      (resetK (keeps o).mask z * (o.port y * (pauli q * (s.pair t).flat))) x (a,b) =
        ((keeps o).port 0 * (fibre (s.css.embedding r) i * s.input)) x a *
          c * t.bathCode o r z (b,j,y) := by
  let p := plain I J
  have left : wt (p.left q) ≤ r := (wt_restrict p.data q).trans small
  have right : wt (p.right q) ≤ r := (wt_restrict p.work q).trans small
  obtain ⟨u,hu⟩ := s.css.translates (s.block.dist.mono le) left
  obtain ⟨v,hv⟩ := t.css.translates (t.block.dist.mono le) right
  refine ⟨s.css.label left,t.css.label right,sgn u * sgn v,fun z x a b => ?_⟩
  rw [s.erased_column,t.bath_entry]
  unfold flat
  rw [← Matrix.mul_assoc (pauli (p.left q)),← Matrix.mul_assoc (pauli (p.right q)),
    hu,hv,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul]
  split <;> simp only [Matrix.smul_apply,smul_eq_mul] <;> ring

variable {T Y : Type} [Fintype T]


theorem live_iso {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (b : Boundary U V) (r : ℕ) [d : DecidableEq (b.Extra r)] :
    (b.chart r)ᴴ * b.chart r = 1 := by
  have h := b.isometry r
  refine Eq.trans h ?_
  ext i j
  simp only [Matrix.one_apply]
  split <;> simp_all only

/-- This applies to arbitrary entangled unused work, and to arbitrary
subspaces of the two full code spaces. In particular the right block
need not hold a classical basis state. -/
theorem secret [Nonempty A] [Nonempty B] (le : r ≤ R)
    {F : Process (Bits n × E) (Y × T)} {G : Process A Y}
    (tail : Product (((s.live (keeps o)).atMem E).chart r) F G) :
    Product ((((s.pair t).live o).atMem E).chart r)
      (F.comp (kraus (fun z => resetK (keeps o).mask z ⊗ₖ (1 : Mat E))))
      (G.comp (discard B)) := by
  refine Product.erase_columns (live_iso (((s.pair t).live o).atMem E) r)
    (live_iso ((s.live (keeps o)).atMem E) r)
    ((reset_tp (keeps o).mask).memory (E:=E)) (t.bath_iso o r) ?_ tail
  rintro ⟨d,y,e⟩
  obtain ⟨i,j,c,eq⟩ := s.erased_shift t o ((s.pair t).css.leader d.val) d.property le y
  refine ⟨(i,0,e),(j,y),c,?_⟩
  rintro z ⟨x,l⟩ a b
  let K := resetK (keeps o).mask z
  change fibre ((K ⊗ₖ (1 : Mat E)) * (((s.pair t).live o).atMem E).chart r)
    (d,y,e) (x,l) (a,b) = fibre (((s.live (keeps o)).atMem E).chart r) (i,0,e) (x,l) a * c * _
  rw [fibre_mul,(s.pair t).live_fibre o d y e,s.live_fibre (keeps o) i 0 e,
    CSS.column,Matrix.mul_assoc (pauli _),tensor_ket]
  simp only [Matrix.one_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  by_cases h : l = e <;> simp [ket,h,K]
  exact eq z x a b

/-- An immediate fault may touch the entire installed bank subject
only to the weight bound. Even a coherent displacement of the fresh
work is free in the output chart. -/
theorem fresh (b : Ports (Fin n) I P) (h : r+p ≤ R) (f : Fault (Fin n) E p) (i : f.index) :
    Termwise (((s.live b).atMem E).chart r) (((s.live b).atMem E).chart (r+p)) (1 : Mat A)
      (f.K i) := by
  change Termwise (((b.boundary s.css E).sub s.input s.iso).chart r)
    (((b.boundary s.css E).sub s.input s.iso).chart (r+p)) (1 : Mat A) _
  rw [Boundary.sub_chart,Boundary.sub_chart]
  apply b.transfer b s.css s.css s.input s.input 1 (s.block.dist.mono h)
  intro y q hq
  obtain ⟨W,eq⟩ := f.small i
  rw [eq,Matrix.sum_mul]
  apply Submodule.sum_mem
  intro j _
  rw [← mul_kronecker_mul]
  apply cloud_in
  refine ⟨y+(b.right j.val).1,b.left j.val+q,sgn (FTQC.pair (b.right j.val).2 y) *
    sgn (FTQC.pair (b.left j.val).2 q.1),?_,?_⟩
  · rw [add_comm r]
    exact (wt_add _ _).trans (Nat.add_le_add ((wt_restrict b.data _).trans j.property) hq)
  rw [← Matrix.mul_assoc,b.translate,Matrix.smul_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauli (b.left j.val)),pauli_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Matrix.mul_one,Matrix.mul_assoc]

abbrev releaseOld (o : Ports (Fin n) (I ⊕ J) P) : Program (Fin n) Unit :=
  beginRun (keeps o).mask []

omit [Fintype I] [Fintype J] [Fintype P] [DecidableEq I] [DecidableEq J] [DecidableEq P] in
theorem release_legal (G : Hardware (Fin n)) :
    (releaseOld o).Every (Layer.physical .cliffordT G) ∧ (releaseOld o).depth ≤ 1 := by
  exact ⟨⟨by simp [Layer.physical],fun _ => trivial⟩,by simp [releaseOld,beginRun,run,Program.depth]⟩

/-- A whole scheduled layer, including a noise choice at the actual
physical history. The next layer may see the report, which is empty. -/
theorem private_reset [Nonempty A] [Nonempty B] [Nonempty T] [DecidableEq T]
    {d : Frame n A} (h : r+p ≤ R)
    (out : Change (r+p) (s.live (keeps o)) d (1 : Mat A))
    (noise : Program.Noise (Fin n) E p) (hist : Past (Fin n))
    {F : Past (Fin n) → Process (Bits n × E) (Y × T)} {G : Process A Y}
    (tail : ∀ a, Product ((d.atMem E).chart (r+p)) (F a) G) :
    OnFrame ((s.pair t).live o) E r
      ((releaseOld o).runWith noise hist (fun _ => F)) (G.comp (discard B)) := by
  let f := noise hist (eraseSlot (keeps o).mask)
  have law (i : f.index) : Termwise (((s.live (keeps o)).atMem E).chart r)
      ((d.atMem E).chart (r+p)) (1 : Mat A) (f.K i) := by
    simpa only [Matrix.one_mul] using (s.fresh (keeps o) h f i).then_path (out E (r+p) le_rfl)
  have top := Product.feed (((s.live (keeps o)).atMem E).isometry r)
    ((d.atMem E).isometry (r+p)) (V:=1) (by simp) f.toChannel law
    (tail (⟨eraseSlot (keeps o).mask,0⟩ :: hist))
  have eq : G.comp (FTQC.act (1 : Mat A)) = G := by
    ext; simp [act_apply]
  rw [eq] at top
  rw [releaseOld,erased]
  have j := s.secret t o (by omega : r ≤ R) top
  exact OnFrame.ofProduct ((s.pair t).live o) E r j

end Bay


/-- One layer with no observed bit. Its next input allowance includes
the post-reset fault. -/
def Disposes (g : Bank m n) (space : Frame n (Bits m × Bits m)) : Prop :=
  ∃ δ : Program (Fin n) Unit, δ.Every (Layer.physical .cliffordT g.layout.graph) ∧
    δ.depth ≤ 1 ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (p r : ℕ), r+p ≤ g.cap →
    ∀ (noise : Program.Noise (Fin n) E p) (h : Past (Fin n))
      (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
      (F : Past (Fin n) → Process (Bits n × E) (Bits m × T)) (G : Process (Bits m) (Bits m)),
    (∀ a, Product ((g.layout.boundary E).chart (r+p)) (F a) G) →
      OnFrame space E r (δ.runWith noise h (fun _ => F))
        (G.comp (discard (Bits m)))

theorem Bay.after_erasure (x : Bay I (Bits m) D C R) (o : Ports (Fin n) (I ⊕ I) P)
    (b : Ports (Fin n) I J) (same : ∀ i, (Bay.keeps o).data i = b.data i)
    (ok : g.cap ≤ R) (a : Pin g (x.live b)) :
    Change g.cap (x.live (Bay.keeps o)) g.port (1 : Mat (Bits m)) := by
  have e := (x.work (Bay.keeps o) b same ok).trans a.leave
  rw [Matrix.one_mul] at e
  exact e

theorem Bay.disposes (x : Bay I (Bits m) D C R) (o : Ports (Fin n) (I ⊕ I) P)
    (ok : g.cap ≤ R) (a : Change g.cap (x.live (Bay.keeps o)) g.port (1 : Mat (Bits m))) :
    Disposes g ((x.pair x).live o) := by
  have h := Bay.release_legal o g.layout.graph
  refine ⟨Bay.releaseOld o,h.1,h.2,?_⟩
  intro E _ _ _ p r hp noise hist T _ _ _ F G tail
  have leave : Change (r+p) (x.live (Bay.keeps o)) g.port (1 : Mat (Bits m)) :=
    fun E _ _ w hw => a E w (hw.trans hp)
  have last : ∀ z, Product ((g.port.atMem E).chart (r+p)) (F z) G := tail
  exact x.private_reset x o (d:=g.port) (r:=r) (p:=p) (hp.trans ok) leave noise hist (F:=F) (G:=G) last

open Grouped

/-- One protected pair at the actual input ports. Pure instructions
retain their paths until the last observed report. -/
structure Duplex (g : Bank m n) (q : ℕ) where
  space : Frame n (Bits m × Bits m)
  blank : g.Lift g.port space q (attach (Bits m) (0 : Bits m))
  drop : Disposes g space
  read : g.Paths space g.port q (fun b : Bits m => (attach (Bits m) b)ᴴ)
  flip : g.Lift space space q ((1 : Mat (Bits m)) ⊗ₖ fourier (Fin m))
  add : ∀ S, g.Lift space space q (shear (part S))
  reverse : ∀ S, g.Lift space space q (reverseShear (part S))


namespace Duplex

open Flagship.Passage
variable {q : ℕ} (d : Duplex g q) (h : g.Margin)
include d h

theorem exchanged_at (S : Finset (Fin m)) :
    g.Lift d.space d.space (3*q) (wire (exchange S)) := by
  rw [← swap_program]
  exact (((d.add S).seq (d.reverse S) h).seq (d.add S) h).weaken (by omega)

theorem split (s : Mask (Fin m)) :
    g.Lift g.port d.space (3*q) (Grouped.separate s) :=
  (((d.blank.seq (d.add (Grouped.mask s)) h).seq (d.reverse (Grouped.mask s)) h)).weaken
    (by omega)

theorem hadamard (S : Finset (Fin m)) :
    g.Lift g.port g.port (9*q) (H S) := by
  have u : g.Lift g.port d.space (8*q) (exchanged S) :=
    (((d.blank.seq (d.exchanged_at h S) h).seq d.flip h).seq (d.exchanged_at h S) h).weaken
      (by omega)
  have v := thenRead u d.read h
  refine Bank.Lift.weaken (q:=8*q+q)
    (Bank.Paths.decode v (fun _ => ()) ?_) (by omega)
  intro y
  refine ⟨H Sᶜ y 0,?_⟩
  ext i x
  rw [attach_contract,exchanged_entry,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem observe (s : Mask (Fin m)) :
    g.Paths g.port g.port (3*q) (readK s) := by
  have v := thenRead (d.blank.seq (d.add (Grouped.mask s)) h) d.read h
  refine Chain.bound (v.decode (project s) ?_) (by omega)
  intro y
  rw [retained]
  split
  · exact ⟨1,(one_smul _ _).symm⟩
  exact ⟨0,(zero_smul _ _).symm⟩

theorem after_reset {k : ℕ} (u : Layer (Fin m))
    (diag : g.Lift g.port g.port k (diagonal (chord u.gates))) :
    g.Paths g.port g.port (21*q+k) (fun z => readK u.observe z * gatesOp u.gates) := by
  have mid : g.Lift g.port g.port (9*q+k+9*q) (gatesOp u.gates) := by
    rw [grouped _ u.disjoint]
    exact ((d.hadamard h _).seq diag h).seq (d.hadamard h _) h
  exact Chain.bound (thenRead mid (d.observe h _) h) (by omega)

end Duplex


namespace Duplex
abbrev finalOps (u : Layer I) (z : Report u.observe) := readK u.observe z * gatesOp u.gates

theorem free (u : Layer I) : Complete (finalOps u) ∧ Independent (finalOps u) := by
  have a : Complete (finalOps u) :=
    ((read_tp u.observe).on_input (gatesOp u.gates)).trans (gates_iso u.gates)
  refine ⟨a,independent_of_projective a ?_⟩
  intro z y ne
  rw [finalOps,finalOps,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (gatesOp u.gates),mul_eq_one_comm.mp (gates_iso u.gates),Matrix.one_mul]
  ext x t
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases e : project u.observe i = z
  · simp [conjTranspose_apply,readK,record,e,ne]
  simp [readK,record,e]

theorem splitting (s : Mask I) :
    (Grouped.separate s)ᴴ * Grouped.separate s = 1 := by
  refine iso_mul (wire_isometry (reversePair _).injective)
    (iso_mul (shear_iso _) (wire_isometry ?_))
  exact fun x y h => congrArg Prod.fst h

theorem layer_eq (u : Layer I) (z : Report u.observe) :
    ((act (finalOps u z)).comp (discard (Word I))).comp (act (Grouped.separate u.reset)) =
      u.ideal.branch z := by
  rw [private_swap]
  have a := discard_separated (clear u.reset) (project u.reset) (fill u.reset)
    (Function.LeftInverse.injective (project_fill u.reset))
  apply LinearMap.ext
  intro ρ
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← LinearMap.comp_apply (discard (Word I)),a,
    kraus_apply,map_sum]
  change _ = kraus (fun b => readK u.observe z * (gatesOp u.gates * resetK u.reset b)) ρ
  rw [kraus_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [act_mul,finalOps,Matrix.mul_assoc]
  rfl

end Duplex


namespace Duplex
variable {q K depth : ℕ} (d : Duplex g q)

abbrev radius (g : Bank m n) (p : ℕ) := g.b*(g.slots*p)

theorem slack (h : g.Margin) (slots : 1 ≤ g.slots) (rate : 2*g.denom ≤ K)
    (hp : p*K ≤ n) :
    p*g.denom ≤ n ∧ radius g p + p + g.slots*p ≤ g.cap := by
  have a := h.admission (2*p) (by
    rw [mul_comm 2 p,mul_assoc]
    exact (Nat.mul_le_mul_left _ rate).trans hp)
  have b : p ≤ g.slots*p := Nat.le_mul_of_pos_left p slots
  rw [mul_left_comm g.slots 2,mul_left_comm g.b 2] at a
  unfold radius
  exact ⟨(Nat.mul_le_mul_left p (by omega : g.denom ≤ K)).trans hp,by omega⟩

include d in
theorem serves (h : g.Margin) (slots : 1 ≤ g.slots) (rate : 2*g.denom ≤ K)
    (u : Layer (Fin m)) (diag : g.Lift g.port g.port k (diagonal (chord u.gates)))
    (size : (24*q+k)*g.price + 1 ≤ depth) :
    Serves g .cliffordT K depth (radius g) u := by
  obtain ⟨initial,legal₁,dep₁,first⟩ := d.split h u.reset
  obtain ⟨δ,legal₂,dep₂,erase⟩ := d.drop
  obtain ⟨final,legal₃,dep₃,last⟩ := d.after_reset h u diag
  let work := δ.bind (fun _ => final)
  refine ⟨initial.bind (fun _ => work),Program.every_bind legal₁
    (fun _ => Program.every_bind legal₂ (fun _ => legal₃)),?_,?_⟩
  · have cost := (δ.depth_bind (fun _ => dep₃)).trans (Nat.add_le_add_right dep₂ _)
    apply le_trans (initial.depth_bind (fun _ => cost))
    apply le_trans (Nat.add_le_add_right dep₁ _)
    rw [show 3*q*g.price + (1+(21*q+k)*g.price) = (24*q+k)*g.price + 1 by ring]
    exact size
  intro E _ _ _ p hp noise hist z T _ _ _ F G tail
  obtain ⟨paid,room⟩ := slack h slots rate hp
  let r := radius g p
  have le : r + g.slots*p ≤ g.cap := by unfold r; omega
  have cap : r+p ≤ g.cap := by unfold r; omega
  have aft (j : Past (Fin n)) : Product ((g.port.atMem E).chart (r+p))
      (final.runWith noise j (Joint.select z F)) (G.comp (act (finalOps u z))) :=
    Joint.run final noise j (finalOps u) ((g.port.atMem E).isometry (r+p))
      ((g.port.atMem E).isometry r) (free u) (last E p paid noise j (r+p) room) z F G tail
  rw [Program.runWith_bind,← layer_eq u z]
  refine Joint.run_one initial noise hist (Grouped.separate u.reset)
    ((g.port.atMem E).isometry r) ((d.space.atMem E).isometry r) (splitting _)
    (first E p paid noise hist r le) _
    ((G.comp (act (finalOps u z))).comp (discard (Bits m))) ?_
  intro j
  rw [show work = δ.bind (fun _ => final) from rfl,Program.runWith_bind]
  exact erase E p r cap noise j T _ _ aft

end Duplex

namespace Operations
open Flagship Flagship.Passage Grouped
variable {a s c d r q j : ℕ} {X : Moves m k} {Y : Moves s c} {root : Fin s}
    {b : Lanes a} {x : WordBlock I (Fin m) D C R} {t : WordBlock I (Fin a × Fin m) D C R}
    {u : WordBlock I (Cell a m d s) D C R} (op : Operations X Y root b x t u q w)

include op in
theorem duplex (f : (I ⊕ I) ↪ Fin n) (room : 2*w ≤ n) :
    Menu D C R (ioCost q D) (fun g : Bank m n => Pin g (x.bay.frame (Bay.frontSites f)) →
      Nonempty (Duplex g (ioCost q D))) := by
  have a : x.bay.area ≤ w := op.io.room
  have z := x.bay.start (m:=m) (t:=x) op.io.zero f (by omega)
  have y := x.bay.finish (m:=m) x f (show x.bay.area + x.bay.area ≤ n by omega)
  have flip := Bay.Family.run (m:=m) (Bay.Family.right op.flip x.bay) f (by omega)
  have add := Bay.Family.run (m:=m) op.add f (by omega)
  have back := Bay.Family.run (m:=m) op.back f (by omega)
  refine ((((z.both y).both flip).both (add.both back)).more (by unfold ioCost; omega)).map ?_
  rintro g h ⟨⟨⟨blank,finish⟩,turn⟩,sum,sub⟩ pin
  have rd := pin.endAt h.margin (finish false)
  rw [show CSS.measure false (Equiv.prodComm (Bits m) (Bits m)) =
    fun z : Bits m => (attach (Bits m) z)ᴴ from funext CSS.measure_right] at rd
  have le : q ≤ ioCost q D := by unfold ioCost; omega
  have one : 1 ≤ ioCost q D := by unfold ioCost; omega
  have leave := x.bay.after_erasure (choose f) (choose (Bay.frontSites f))
    (by intro i; rfl) h.room pin
  refine ⟨⟨(x.bay.pair x.bay).frame f,?_,x.bay.disposes (choose f) h.room leave,
    Chain.bound rd one,(turn ()).weaken le,fun S => (sum S).weaken le,
    fun S => (sub S).weaken le⟩⟩
  have b := pin.beginAt h.margin blank
  rw [CSS.seed_zero] at b
  exact b.weaken le

end Operations


open Flagship Flagship.Passage

variable {a q j : ℕ} {b : Lanes a} {tape : Frame n (Tape a m)}

def Duplex.raise (d : Duplex g q) (h : q ≤ j) : Duplex g j where
  space := d.space
  blank := d.blank.weaken h
  drop := d.drop
  read := Chain.bound d.read h
  flip := d.flip.weaken h
  add S := (d.add S).weaken h
  reverse S := (d.reverse S).weaken h

/-- The same three displays, with logical amplitudes retained
through the return to the original port. -/
structure Holding (g : Bank m n) (t : Frame n (Tape a m)) (b : Lanes a) (p : ℕ) where
  lift : g.Load g.port t p b.fork
  pair : Duplex g p
  phase : ∀ S, g.Lift t t p (diagonal (b.rot S))
  two : ∀ S, g.Lift t t p (diagonal (b.pair S))
  three : ∀ S, g.Lift t t p (diagonal (b.triple S))

namespace Holding

theorem combine {f u : A → ℂ} {s : Frame n A} (h : g.Margin)
    (e : g.Lift s s q (diagonal f)) (d : g.Lift s s j (diagonal u)) :
    g.Lift s s (q+j) (diagonal fun x => f x * u x) := by
  rw [← diagonal_mul_diagonal,add_comm]
  exact d.seq e h

variable (z : Holding g tape b q)

include z in
theorem pulse (h : g.Margin) (v : Mix (Fin m)) :
    g.Lift tape tape (5*q) (diagonal (b.pulse v)) := by
  have small := combine h (z.phase (v.picks .s)) (z.phase (v.picks .s))
  have e : (fun w : Tape a m => b.rot (v.picks .s) w * b.rot (v.picks .s) w) =
      fun w => omegaPhase 2 ^ Mix.power (v.picks .s) (b.read 0 w) := by
    funext w
    rw [Lanes.rot,← sq,← pow_mul,mul_comm,pow_mul,lower 2]
  rw [e] at small
  exact (combine h (combine h (combine h small (z.phase (v.picks .t)))
    (z.two (v.picks .cz))) (z.three (v.picks .ccz))).weaken (by omega)

end Holding

namespace Operations
open Flagship Flagship.Passage Grouped
variable {a s c d r q j : ℕ} {X : Moves m k} {Y : Moves s c} {root : Fin s}
    {b : Lanes a} {x : WordBlock I (Fin m) D C R} {t : WordBlock I (Fin a × Fin m) D C R}
    {u : WordBlock I (Cell a m d s) D C R} (op : Operations X Y root b x t u q w)

include op in
theorem ferry (f : (I ⊕ I) ↪ Fin n) (room : 2*w ≤ n) :
    Menu D C R (transitCost q D) (fun g : Bank m n => Pin g (x.bay.frame (Bay.frontSites f)) →
      Nonempty (g.Load g.port (t.bay.frame (tailSites f)) (transitCost q D) b.fork)) := by
  have x₀ : x.bay.area ≤ w := op.io.room
  have t₀ : t.bay.area ≤ w := op.live.room
  have a₀ := x.bay.start (m:=m) (t:=t) op.live.zero f (by omega)
  have c := op.io.zero (m:=m) t.bay f (by omega)
  have z := x.bay.finish (m:=m) t f (show t.bay.area + x.bay.area ≤ n by omega)
  have y := x.read (m:=m) t.bay f (by omega)
  have j := Bay.Family.run (m:=m) op.fork f (by omega)
  have r := Bay.Family.run (m:=m) (WordBlock.reverse (s:=t) (t:=x) op.first) f (by omega)
  refine ((((a₀.both c).both (z.both y)).both (j.both r)).more (by unfold transitCost; omega)).map ?_
  rintro g h ⟨⟨⟨v,i⟩,p,l⟩,copy,extract⟩ pin
  have e : Function.LeftInverse (b.read (m:=m) 0) b.fork := fun a => (b.read_pad a a a).1
  have go := Shuttle.load b.fork (b.read 0) e h.margin (copy ()) (extract ()) v (l false)
  have back := Shuttle.release b.fork (b.read 0) h.margin (copy ()) (extract ()) i (p false)
  have le : q+q+q+1 ≤ transitCost q D := by unfold transitCost; omega
  refine ⟨{
    take := (pin.beginAt h.margin go).weaken le
    Report := Tape a m
    uncompute := record (b.read 0) (Shuttle.residue b.fork (b.read 0))
    drop := Chain.bound (pin.endAt h.margin back) le
    restored := ?_ }⟩
  intro z
  refine ⟨if z = 0 then 1 else 0,?_⟩
  ext i y
  rw [wire_mul_entry]
  by_cases h : z = 0 <;>
    simp [record,Shuttle.residue,e y,wire,twiceWord,h,Matrix.one_apply,eq_comm]

include op in
theorem holding {p : ℕ} (f : (I ⊕ I) ↪ Fin n) (room : 2*w ≤ n)
    (phase : t.bay.Family j v (fun S => diagonal (b.rot S))) (fits : v ≤ n)
    (bound : alignCost q D j ≤ p) :
    Menu D C R (alignCost q D j) (fun g : Bank m n => Pin g (x.bay.frame (Bay.frontSites f)) →
      Nonempty (Holding g (t.bay.frame (tailSites f)) b p)) := by
  let r := tailSites f
  have c := (op.duplex f room).both (op.ferry f room)
  have z := c.both (Bay.Family.run (m:=m) phase r fits)
  refine ((z.both (Bay.Family.run op.two r (by omega))).both
    (Bay.Family.run op.three r (by omega))).map ?_
  rintro g h ⟨⟨⟨⟨pair,ride⟩,rot⟩,two⟩,three⟩ pin
  unfold alignCost at bound
  let e := (ride pin).some
  have le : transitCost q D ≤ p := by omega
  refine ⟨⟨{ e with take := e.take.weaken le, drop := Chain.bound e.drop le },
    (pair pin).some.raise (by omega),fun S => (rot S).weaken (by omega),
    fun S => (two S).weaken (by omega),fun S => (three S).weaken (by omega)⟩⟩

end Operations


namespace Holding
variable {s c h K : ℕ} {X : Moves m k} {V : Moves s c} {b : Tour V h q}

theorem batch (r : Rectangle g tape X V b p)
    (u : List (Step a m)) (ok : ∀ A ∈ u, Flagship.Local X A) (small : u.length ≤ s) :
    g.Lift tape tape (price a k h c p) (wire (product u)) := by
  obtain ⟨A,C,hw,run⟩ := pad r.base u ok (small.trans b.length)
  have testable := Passage.probe r.bench r.margin _ r.entry (Passage.source X V) r.masks (b.weights C)
  have last (x : Tape a m) :
      Passage.port a m (b.pos (Fin.last q)) (Passage.solve (b.whole hw) (Passage.start a m (b.pos 0)) x) =
      product u x := by
    obtain ⟨y,ini,steps,f⟩ := run x
    exact (b.endpoints hw x y ini steps _).trans f
  have ready := through r.bench r.margin (b.whole hw) _ _ testable r.exit (product u) last
  simpa only [Key,Fintype.card_prod,Fintype.card_fin,price] using ready

/-- Execute at least one piece, padding the final partial piece
with identity steps inside the protected rectangle. -/
theorem march (e : Rectangle g tape X V b p) (u : List (Step a m))
    (ok : ∀ A ∈ u, Flagship.Local X A) {d : ℕ} (pos : 1 ≤ d) (small : u.length ≤ d*s) :
    g.Lift tape tape (d*price a k h c p) (wire (product u)) := by
  induction d generalizing u with
  | zero => omega
  | succ d ih =>
    by_cases z : d = 0
    · subst d
      simp only [Nat.zero_add,one_mul] at small ⊢
      exact batch e u ok small
    have first := batch e (u.take s) (fun A ha => ok A (List.mem_of_mem_take ha)) (by simp)
    have last := ih (u:=u.drop s) (ok:=fun A ha => ok A (List.mem_of_mem_drop ha))
      (pos:=by omega) (small:=by rw [List.length_drop]; rw [Nat.succ_mul] at small; omega)
    have y := first.seq last e.margin
    rw [wire_mul,add_comm,← Nat.succ_mul] at y
    have eq := product_append (u.take s) (u.drop s)
    rw [List.take_append_drop] at eq
    rw [eq]
    exact y

end Holding

namespace Holding
variable {s c h K d : ℕ} {X : Moves m k} {V : Moves s c} {walk : Tour V h q}
    (z : Holding g tape b p) (e : Rectangle g tape X V walk p)

include z e in
theorem routed (a₀ : Layer (Fin m)) (hw : a₀.logical .cliffordT)
    (path : b.Route X (K*digits l)) (pos : 1 ≤ K) (hr : 1 ≤ r) (size : r ≤ s) :
    g.Lift g.port g.port (p+K*stages l r*price a k h c p+5*p+
      K*stages l r*price a k h c p+p) (diagonal (chord a₀.gates)) := by
  let v := Mix.compile a₀.gates
  obtain ⟨u,ok,small,f⟩ := path v.first v.next
  obtain ⟨w,ok',small',f'⟩ := path v.first.symm v.next.symm
  have count : 1 ≤ K*stages l r := Nat.mul_pos pos (stages_pos l hr)
  have cap : K*digits l ≤ K*stages l r*s := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((stages_cover l hr).trans (Nat.mul_le_mul_left _ size))
  have first := march e u ok count (small.trans cap)
  have last := march e w ok' count (small'.trans cap)
  have j := e.margin
  have move := ((z.lift.take.seq first j).seq (z.pulse j v) j).seq last j
  rw [b.erase a₀.gates a₀.disjoint hw _ _ f f'] at move
  have t := thenRead move z.lift.drop j
  refine t.decode (fun _ => ()) ?_
  intro i
  obtain ⟨a,ha⟩ := z.lift.restored i
  exact ⟨a,by rw [← Matrix.mul_assoc,ha,Matrix.smul_mul,Matrix.one_mul]⟩

end Holding


/-- The private interface keeps the same rectangular test. Its
load, phase, unload and pair operations expose Kraus paths until
composition. The physical graph is fixed before the walk is chosen. -/
structure PrivatePlant (K : ℕ) {m k s c : ℕ} (X : Moves m k) (Y : Moves s c) (root : Fin s) where
  n : ℕ
  a : ℕ
  p : ℕ
  lower : m*s ≤ n
  upper : n ≤ K*(m*s)
  bank : Bank m n
  tape : Frame n (Tape a m)
  lanes : Lanes a
  align : Holding bank tape lanes p
  checks : ∀ q (walk : Tour Y (c+1) q), (walk.pos 0).2 = root →
    Nonempty (Rectangle bank tape X Y walk p)
  degree : bank.layout.graph.bounded K
  price : Passage.price a k (c+1) c p * bank.price ≤ K
  correct : bank.layout.code.Corrects bank.cap
  retained : 1 ≤ bank.b
  slots : 1 ≤ bank.slots
  bound : bank.denom ≤ K

namespace Operations
open Flagship Flagship.Passage Grouped
variable {a s c r q j : ℕ} {X : Moves m k} {Y : Moves s c} {root : Fin s}
    {b : Lanes a} {x : WordBlock I (Fin m) D C R} {t : WordBlock I (Fin a × Fin m) D C R}
    {u : WordBlock I (Cell a m (c+1) s) D C R} (op : Operations X Y root b x t u q w)

include op in
theorem private_plant {A loss : ℕ} (phase : t.bay.Family j v (fun S => diagonal (b.rot S)))
    (room : 3*w ≤ n) (fits : v ≤ n) (low : m*s ≤ n) (high : n ≤ A*(m*s))
    (pos : 0 < loss) (size : Allows.lossRate D C (fee a k c D q j) * n ≤ R * loss) :
    Nonempty (PrivatePlant (total a k c D C q j A loss) X Y root) := by
  have fr : Fintype.card I ≤ w := (Nat.le_add_right _ _).trans op.io.room
  obtain ⟨f⟩ : Nonempty (((I ⊕ I) ⊕ I) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  let start := Bay.relabel (Bay.frontSites f) (Equiv.sumComm _ _)
  let d := fee a k c D q j
  have y := op.holding (p:=d) start (by omega) phase fits (by unfold d fee; omega)
  have z := op.rectangles (p:=d) f room (by unfold d fee; omega)
  obtain ⟨G,deg,work⟩ := (y.both z).more (show _ ≤ d by unfold d fee; omega)
  let inst := Number.installation x (Bay.frontSites start) G
  let g := Costs.bank inst D C (Allows.period D d) loss
  obtain ⟨_,hb,slots,_,ok⟩ := Allows.budgeted inst pos size
  have pin : Pin g (x.bay.frame (Bay.frontSites start)) :=
    Number.mounted x _ G _ _ ok.room
  obtain ⟨align,tests⟩ := work g (fun _ _ h => h) ok
  let K := total a k c D C q j A loss
  have le : d ≤ K := by unfold K total d; dsimp only; omega
  refine ⟨{
    n := n
    a := a
    p := d
    lower := low
    upper := high.trans (Nat.mul_le_mul_right _ (by unfold total; dsimp only; omega))
    bank := g
    tape := frame₀ f t
    lanes := b
    align := (align pin).some
    checks := tests
    degree := fun i => (deg i).trans le
    price := ?_
    correct := pin.dist
    retained := hb
    slots := slots
    bound := ?_ }⟩
  · change Passage.price a k (c+1) c d * Costs.period D (Allows.period D d) ≤ _
    unfold total d
    dsimp only
    omega
  change Costs.threshold D C loss ≤ _
  exact Nat.le_add_left _ _

end Operations



namespace PrivatePlant

/-- The new reset uses one additional physical slot. A full price
unit is available for it even with just one row or one logical wire. -/
theorem paid {b u d N : ℕ} (hq : q ≤ u) (h : u*b ≤ N)
    (hn : 1 ≤ N) (hd : 1 ≤ d) :
    (24*q+(q+N*d*u+5*q+N*d*u+q))*b + 1 ≤ Flagship.allowance N*d := by
  have h₁ := (Nat.mul_le_mul_right b hq).trans h
  have h₂ := Nat.mul_le_mul_left (N*d) h
  have h₃ := Nat.le_mul_of_pos_right N hd
  have h₄ : (32+2*N)*N ≤ Flagship.allowance N := Nat.le_add_left _ _
  apply le_trans _ (Nat.mul_le_mul_right d h₄)
  rw [show (24*q+(q+N*d*u+5*q+N*d*u+q))*b = 31*(q*b)+2*(N*d*(u*b)) by ring,
    show (32+2*N)*N*d = 32*(N*d)+2*(N*d*N) by ring]
  omega

variable {s c K U : ℕ} {X : Moves m k} {Y : Moves s c} {root : Fin s} (u : PrivatePlant K X Y root)

theorem installed (high : K ≤ U) (columns : m ≤ U*l) (size : r ≤ s) (hr : 1 ≤ r)
    (hor : Horizontal X) (vert : Vertical.Connected Y root) :
    let C := Flagship.allowance (Site.enlargement U)
    ∃ inst : Installation m u.n, inst.Simulates .cliffordT C (stages l r) ∧ Extra inst .cliffordT C := by
  let N := Site.enlargement U
  let C := Flagship.allowance N
  have kn : K ≤ N := high.trans (by unfold N Site.enlargement; omega)
  have pos : 1 ≤ N := by unfold N Site.enlargement; omega
  have cheap : N ≤ C := by unfold C Flagship.allowance; omega
  have rate : 2*u.bank.denom ≤ C := by
    have j := u.bound.trans kn
    unfold C Flagship.allowance
    rw [add_mul,mul_assoc]
    omega
  obtain ⟨q,z,first,_⟩ := Vertical.tour vert
  obtain ⟨e⟩ := u.checks q z first
  refine Joint.install (g:=u.bank) (radius:=Duplex.radius u.bank)
    (C:=C) (fun i => (u.degree i).trans (kn.trans cheap)) u.correct ?_ ?_
  · intro p hp
    have hs := (Duplex.slack e.margin u.slots rate hp).2
    exact ⟨(Nat.le_mul_of_pos_left p u.slots).trans
      (Nat.le_mul_of_pos_left _ u.retained),by omega⟩
  intro a legal
  have path := hor.route columns u.lanes
  have gates := u.align.routed e a legal path pos hr size
  exact u.align.pair.serves e.margin u.slots rate a gates
    (paid (by unfold Passage.price; omega) (u.price.trans kn) pos (stages_pos l hr))

def Fits (C l r : ℕ) : Prop :=
  ∃ n, 1 ≤ n ∧ l*r ≤ C*n ∧ n ≤ C*l*r ∧
    ∃ inst : Installation l n, inst.Simulates .cliffordT C (stages l r) ∧ Extra inst .cliffordT C

include u in
theorem fits (high : K ≤ U) (room : l ≤ m) (size : r ≤ s)
    (columns : m ≤ U*l) (rows : s ≤ U*r) (hl : 1 ≤ l) (hr : 1 ≤ r)
    (hor : Horizontal X) (vert : Vertical.Connected Y root) :
    Fits (Flagship.allowance (Site.enlargement U)) l r := by
  let N := Site.enlargement U
  have le : U ≤ N := by unfold N Site.enlargement; omega
  have lo := (Nat.mul_le_mul room size).trans u.lower
  obtain ⟨inst,ok,joint⟩ := u.installed high columns size hr hor vert
  let f := Fin.castLEEmb room
  refine ⟨u.n,(Nat.mul_pos hl hr).trans_le lo,
    lo.trans (Nat.le_mul_of_pos_left _ (by unfold Flagship.allowance Site.enlargement; omega)),?_,
    Installation.restrict f inst,Installation.restricted f inst ok,Joint.padded f inst joint⟩
  calc
    _ ≤ N*(N*l*(N*r)) := u.upper.trans (Nat.mul_le_mul (high.trans le)
      (Nat.mul_le_mul (columns.trans (Nat.mul_le_mul_right _ le))
        (rows.trans (Nat.mul_le_mul_right _ le))))
    _ = N*(N*N)*l*r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show N*(N*N) ≤ Flagship.allowance N by unfold Flagship.allowance; omega))

end PrivatePlant

def PrivateFamily (K : ℕ) (x y : Residue) (d f : ℕ) : Prop :=
  ∀ (e g : ℕ) [NeZero e] [NeZero g], d < e → f < g →
    Nonempty (PrivatePlant K (Deck.moves e x.bits) (Deck.moves g y.bits) (Deck.root g y.bits))

open JetGroup.Trunc in
theorem from_private {x y : Residue} {K d f : ℕ} (h : PrivateFamily K x y d f) :
    Joint.Target .cliffordT := by
  let U := K + JetGroup.Trunc.factor x.degree d + JetGroup.Trunc.factor y.degree f
  refine ⟨Flagship.allowance (Site.enlargement U),by unfold Flagship.allowance Site.enlargement; omega,?_⟩
  intro l r hl hr
  obtain ⟨e,g,he,hg,room,columns,slack,rows⟩ := cover _ _ d f l r x.pos y.pos hl hr
  let : NeZero e := ⟨by omega⟩
  let : NeZero g := ⟨by omega⟩
  obtain ⟨p⟩ := h e g he hg
  exact p.fits (U:=U) (by unfold U; omega) room slack
    (columns.trans (Nat.mul_le_mul_right _ (by unfold U; omega)))
    (rows.trans (Nat.mul_le_mul_right _ (by unfold U; omega))) hl hr
    (Deck.horizontal e x.bits) (Deck.vertical g y.bits)

end FTQC.Physical
end
end
