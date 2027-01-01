module

public import FTQCParallel.JetAction

/-! # The two raw flags on the installed sheet

The same two field embeddings, the same deck projections and the
same shift of the top label are used for the walk and its stationary
tests. In particular all orders in a fibre sum have one set of nodes.
-/

@[expose] public section
noncomputable section
namespace FTQC.RawPair

open Polynomial Geometry Geometry.Walk WalkingFlags JetGroup JetWalk JetFlags
open JetGroup.Trunc JetWalk.Taylor Chambers Scalar.Density Lines
open scoped Classical BigOperators

variable {F K : Type} [Field F] [CharP F 2] [Fintype F] [Four F]
  [Field K] [CharP K 2] {ι : F →+* K} {D E : Type} [DecidableEq D] [DecidableEq E]
  [Fintype D] [Fintype E] {w : D → Place F} {h : Function.Injective (fun i => (w i).p)}
  {ρ : E ↪ D} {P : Place F} {n : ℕ} {G H U : Type}

local instance kfin (w : D → Place F) (h : Function.Injective (fun i => (w i).p))
    (i : D) : Fintype ((alphabet w h).k i) := (w i).finite
local instance kchar (w : D → Place F) (h : Function.Injective (fun i => (w i).p))
    (i : D) : CharP ((alphabet w h).k i) 2 := (w i).binary

variable {r : Panel.Rows (alphabet w h) ρ K} (b : Profile ι r)
  {T : Tile G (Decor.Letters (alphabet w h) ρ)} {φ : G ≃ U × H}

structure Prime (ι : F →+* K) (P : Place F) (n : ℕ)
    (T : Tile G (Decor.Letters (alphabet w h) ρ)) (φ : G ≃ U × H) (π : H → Jets.Deck P.k n) where
  s : FieldAt P ι
  away : ∀ i, P.p ≠ (w i).p
  units : ∀ i, IsUnit (evalJet P.red (n+1) ((alphabet w h).p i))
  project : G → Project (A P.k (n+1))
  base : U → Special P.k
  split : ∀ g, project g = (π (φ g).2).val * Cover.embed P.k (n+1) (base (φ g).1)
  steps : ∀ i g (a : (Decor.Letters (alphabet w h) ρ) i),
    project (T.step (Chambers.Point.toggle i (Profile.zero E)) a g) =
      project g * proj _ (Transport.step (alphabet w h) (evalJet P.red (n+1)) units
        (Geometry.Point.toggle (ρ i) (fun _ => false)) a)

omit [Fintype D] [Fintype E] in
/-- Restricting to a panel of walking axes starts all unused bits
at zero. At the opposite endpoint only the chosen bit is set. -/
theorem bits (ρ : E ↪ D) (i : E) :
    Tile.Select.bits ρ (Chambers.Point.toggle i (Profile.zero E)) =
      Geometry.Point.toggle (ρ i) (fun _ => false) := by
  rw [Tile.Select.swap]
  have e : Tile.Select.bits ρ (Profile.zero E) = (fun _ => false) := by
    funext j
    simp [Tile.Select.bits,Profile.zero]
  rw [e]
  rfl

/-- The two actual projections require only the definitional step
and the identity for their common residue splitting. -/
def atPrime (ι : F →+* K) (P : Place F) (n : ℕ)
    (T : Tile G (Decor.Letters (alphabet w h) ρ)) (φ : G ≃ U × H) (π : H → Jets.Deck P.k n)
    (emb : P.k →+* K) (away : ∀ i, P.p ≠ (w i).p)
    (u : ∀ i, IsUnit (evalJet P.red (n+1) ((alphabet w h).p i)))
    (p : G → Project (A P.k (n+1))) (x : U → Special P.k)
    (split : ∀ g, p g = (π (φ g).2).val * Cover.embed P.k (n+1) (x (φ g).1))
    (move : ∀ i g t (a : (Decor.Letters (alphabet w h) ρ) i), p (T.step t a g) = p g * proj _
      (Transport.step (alphabet w h) (evalJet P.red (n+1)) u (Tile.Select.bits ρ t) a)) :
    Prime ι P n T φ π where
  s := Classical.choice (WalkingFlags.align P ι emb)
  away := away
  units := u
  project := p
  base := x
  split := split
  steps i g a := by rw [move,bits]

namespace Prime
variable {π : H → Jets.Deck P.k n} (q : Prime ι P n T φ π)

abbrev roots (i : Fin P.width) := JetAction.z q.s i
def dets (i : Fin P.width) := (Tangent.node (JetAction.basis q.s i)).det

omit [Fintype E] in
theorem disjoint (i : Fin P.width) (u : Profile.Slots w ρ) :
    b.atSlot u ≠ q.roots i := by
  intro e
  have f := b.hits u
  rw [e] at f
  exact q.s.avoids (q.away _) i.val f

def nodes (q : Prime ι P n T φ π) (b : Profile ι r) : Nodes K P.width :=
  Nodes.build (Profile.list w ρ) b.atSlot q.roots q.dets q.s.separate
    (fun _ => pow_ne_zero _ q.s.nz) (JetAction.nonsingular q.s)
    (fun i u _ => disjoint b q i u)

def station (q : Prime ι P n T φ π) (b : Profile ι r) : Jets.Station P.k K P.width where
  u := Cover.basis P
  enough := by have := P.pos; unfold Place.width; omega
  b := 1
  r := q.s.φ
  N := q.nodes b
  B := JetAction.basis q.s
  good _ := rfl

theorem lines (x : Box (Decor.Letters (alphabet w h) ρ)) : (q.station b).N.Base (b.letters x) := by
  rw [b.asList]
  exact Nodes.base (Profile.list w ρ) b.atSlot q.roots q.dets q.s.separate
    (fun _ => pow_ne_zero _ q.s.nz) (JetAction.nonsingular q.s)
    (fun i u _ => disjoint b q i u) (b.initial x) (b.simple x)

def block (q : Prime ι P n T φ π) (b : Profile ι r) (v : Fin P.width → Option K)
    (m : ℕ) (g : G) := JetAction.pieces (q.nodes b) (JetAction.data q.s (q.project g)) v m

theorem raw (v : Fin P.width → Option K) {m : ℕ} (hm : m ≤ n+1) :
    Profile.Stationary ι T (q.block b v m) := by
  constructor
  · refine ⟨JetAction.prices (q.nodes b) m,fun i => ?_,fun g => JetAction.factors _ (JetAction.data q.s (q.project g)) v m⟩
    exact weight_ne fun j _ => pow_ne_zero _ (q.s.avoids (q.away (ρ i)) j.val)
  intro i g
  refine ⟨JetAction.pieces (q.nodes b) (JetAction.result q.s (w (ρ i)).p (q.project g)) v m,
    1,fun a => ?_⟩
  rw [block,q.steps]
  apply JetAction.action q.s _ rfl _ _ _ a.val a.2.1 _
    (JetAction.resolve (alphabet w h) _ q.units _ a) _ _ hm
  have e := poly_adj (ι:=ι) (A:=((alphabet w h).back a).val) ((alphabet w h).back a).2.1
  rw [show ((alphabet w h).back a).val.adjugate = a.val from congrArg Subtype.val ((alphabet w h).back_back a)] at e
  exact e

theorem read (g : G) (x : Box (Decor.Letters (alphabet w h) ρ)) (v : Fin P.width → Option K)
    (m : ℕ) (t : Bool) :
    flag t m (Sheet.mark ((q.station b).value (q.base (φ g).1) (π (φ g).2)) v)
      (b.letters x) = JetFlags.D (shifted t (b.letters x ++ q.block b v m g)) := by
  rw [block,q.split]
  have z (u : Project (A P.k (n+1))) : Jets.locate (1 : Special P.k) u = u⁻¹ := by
    simp [Jets.locate,Jets.basis]
  unfold Jets.Station.value
  change flag t m (Sheet.mark (Tangent.columns (q.nodes b)
    (Jets.columns q.s.φ (JetAction.basis q.s) (Jets.representative (Jets.locate 1 _)))) v) _ = _
  rw [z]
  exact JetAction.fixed_order ..

variable [∀ i, Fintype ((Decor.Letters (alphabet w h) ρ) i)] [∀ i, Nonempty ((Decor.Letters (alphabet w h) ρ) i)] [Fintype G]

theorem admits (q : Prime ι P n T φ π) (m : Panel.Matches T) :
    (Jets.along ((Panel.marks r).upstairs T φ).sheet π).Admits
      (fun z => b.letters z.2) (fun z => (q.station b).value (q.base z.1)) (n+1) := by
  intro d hd k hk u v
  let f (z : Tile.Top U (Decor.Letters (alphabet w h) ρ) × H) :=
    flag false d (Sheet.mark ((q.station b).value (q.base z.1.1) (π z.2)) u) (b.letters z.1.2) *
    flag true k (Sheet.mark ((q.station b).value (q.base z.1.1) (π z.2)) v) (b.letters z.1.2)
  change f ∈ ((Panel.marks r).book T (Marks.split φ)).laws
    (((Panel.marks r).book T (Marks.split φ)).scalar 1)
  have eq : ((Panel.marks r).book T (Marks.split φ)).scalar 1 = Profile.degrees r := by
    funext i
    change 2*1*(r i).grade = 2*(r i).grade
    rw [mul_one]
  rw [eq]
  apply b.section_pair m (q.raw b u hd) (q.raw b v hk)
  intro g x
  change flag false d (Sheet.mark ((q.station b).value (q.base (φ g).1) (π (φ g).2)) u)
      (b.letters x) *
    flag true k (Sheet.mark ((q.station b).value (q.base (φ g).1) (π (φ g).2)) v)
      (b.letters x) = _
  rw [q.read,q.read,show shifted false (b.letters x ++ q.block b u d g) = _ from
    List.map_id (b.letters x ++ q.block b u d g)]
  rfl

end Prime

variable [∀ i, Fintype ((Decor.Letters (alphabet w h) ρ) i)] [∀ i, Nonempty ((Decor.Letters (alphabet w h) ρ) i)] [Fintype G]
    {P' : Place F} {k : ℕ}
    {ψ : G ≃ U × (Jets.Deck P.k n × Jets.Deck P'.k k)}

theorem pair (m : Panel.Matches T) (s : Prime ι P n T ψ Prod.fst)
    (t : Prime ι P' k T ψ Prod.snd) :
    Jets.Pair (s.station b) (t.station b) ((Panel.marks r).upstairs T ψ).sheet
      (fun z => s.base z.1) (fun z => t.base z.1) (fun z => b.letters z.2) :=
  ⟨fun _ => s.lines b _,fun _ => t.lines b _,s.admits b m,t.admits b m⟩

omit [Fintype D] in
theorem anchor [Nonempty U] (m : Panel.Matches T) (φ : G ≃ U × H) :
    (fun z : Tile.Top U (Decor.Letters (alphabet w h) ρ) × H => JetFlags.paired (b.letters z.1.2)) ∈
      ((Panel.marks r).upstairs T φ).sheet.space 1 ∧
      ∃ z : Tile.Top U (Decor.Letters (alphabet w h) ρ), JetFlags.paired (b.letters z.2) ≠ 0 := by
  refine ⟨?_,?_⟩
  · let f := fun z : Tile.Top U (Decor.Letters (alphabet w h) ρ) × H => JetFlags.paired (b.letters z.1.2)
    change f ∈ ((Panel.marks r).book T (Marks.split φ)).laws
      (((Panel.marks r).book T (Marks.split φ)).scalar 1)
    have eq : ((Panel.marks r).book T (Marks.split φ)).scalar 1 = Profile.degrees r := by
      funext i
      change 2*1*(r i).grade = 2*(r i).grade
      rw [mul_one]
    rw [eq]
    apply b.section_pair m (Profile.Stationary.empty ι T) (Profile.Stationary.empty ι T)
    intro g x
    simp only [List.append_nil]
    rfl
  obtain ⟨x,hx⟩ := b.exists_base
  exact ⟨(Classical.arbitrary U,x),hx⟩

end FTQC.RawPair
end
end
