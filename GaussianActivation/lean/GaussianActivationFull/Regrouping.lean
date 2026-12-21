module

public import GaussianActivationFull.Layout

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

/-- One direction of code transfer. The points are pulled back
on the input and pushed forward on the receiver. -/
def Transfer (N : Wire X Y) (M : Wire Z W) : Prop :=
  ∃ (A : Layout Z X) (B : Layout Y W), ∀ y,
    A.point (M.gain (B.point y)) = N.gain y ∧ M.amp (B.point y) = N.amp y

namespace Transfer

theorem refl (N : Wire X Y) : Transfer N N :=
  ⟨.id _,.id _,fun _ => ⟨rfl,rfl⟩⟩

theorem trans (h : Transfer N M) (k : Transfer M R) : Transfer N R := by
  obtain ⟨A,B,h⟩ := h
  obtain ⟨C,D,k⟩ := k
  refine ⟨A.comp C,D.comp B,fun y => ?_⟩
  exact ⟨(congrArg A.point (k (B.point y)).1).trans (h y).1,(k _).2.trans (h y).2⟩

theorem prod {P Q : System} {J : Wire P Q} (h : Transfer N M) (k : Transfer R J) :
    Transfer (N.prod R) (M.prod J) := by
  obtain ⟨A,B,h⟩ := h
  obtain ⟨C,D,k⟩ := k
  exact ⟨A.tensor C,B.tensor D,fun y =>
    ⟨Prod.ext (h y.1).1 (k y.2).1,congrArg₂ (· * ·) (h y.1).2 (k y.2).2⟩⟩

variable (A : Layout Z X) (B : Layout Y W)
    (h : ∀ y, A.point (M.gain (B.point y)) = N.gain y ∧ M.amp (B.point y) = N.amp y)

include h in
lemma pulled (f : X.V → ℂ) : B.pull (M.act (A.pull f)) = N.act f := by
  funext y
  rw [Layout.pull_eval,Wire.act,Layout.pull_eval,(h y).1,(h y).2]; rfl

include h in
lemma read (D : Decoder Y (Fin d)) (f : X.V → ℂ) :
    (B.decoder D).read (M.act (A.pull f)) = D.read (N.act f) :=
  congrArg D.read (pulled _ _ h f)

include h in
lemma split {S} (hs : Split M S) : Split N (B.pull.comp (S.comp A.pull)) := by
  intro L f hf
  obtain ⟨hp,hq⟩ := hs _ (A.normal hf)
  refine ⟨B.normal hp,?_⟩
  have ht := B.normal hq
  simp only [map_sub,pulled A B h] at ht
  exact ht

theorem codes (p : Purpose) (ht : Transfer N M) (hc : p.task N d c ε) : p.task M d c ε := by
  obtain ⟨F,G,hg⟩ := ht
  cases p with
  | quantum =>
    obtain ⟨f,D,hf,h0,hb,hq⟩ := hc
    refine ⟨fun i j => F.pull (f i j),G.decoder D,F.normal hf,
      fun i j => by simp only [Layout.pull_eval,F.zero,h0],F.budget hb,?_⟩
    have hh : (G.decoder D).output (M.run (fun i j => F.pull (f i j))) = D.output (N.run f) := by
      ext i j
      exact congrArg (fun z => z i.2 j.2) (read F G hg D (f i.1 j.1))
    rwa [hh]
  | confidential =>
    obtain ⟨f,D,hf,h0,hb,hq,hs⟩ := hc
    refine ⟨fun i => F.pull (f i),G.decoder D,fun i => F.normal (hf i),
      fun i => by simp only [Layout.pull_eval,F.zero,h0],F.budget hb,?_,?_⟩
    · simpa only [Correct,read F G hg] using hq
    intro U hu
    have hx := hs _ (fun i => split F G hg (hu i))
    simpa only [LinearMap.comp_apply,Layout.pull_eval G,G.zero] using hx

end Transfer

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

def space (X : System) : ℕ → System
  | 0 => System.unit
  | n+1 => (space X n).prod X

def wire (N : Wire X Y) : (n : ℕ) → Wire (space X n) (space Y n)
  | 0 => Wire.idle
  | n+1 => (wire N n).prod N

def modes (C : Modes X) : (n : ℕ) → Modes (space X n)
  | 0 => Modes.unit
  | n+1 => (modes C n).prod C

theorem block (N : Wire X Y) (n) : Boson.Block N (wire N n) n := by
  induction n with
  | zero => exact .zero
  | succ n h => exact h.tensor .one

theorem combine (N : Wire X Y) (m n) :
    Transfer ((wire N m).prod (wire N n)) (wire N (m+n)) := by
  induction n with
  | zero => exact ⟨Layout.addRight _,Layout.omitRight _,fun _ => ⟨rfl,(mul_one _).symm⟩⟩
  | succ n h =>
    refine Transfer.trans ?_ (h.prod (Transfer.refl N))
    exact ⟨Layout.assoc _ _ _,Layout.unassoc _ _ _,fun _ => ⟨rfl,mul_assoc _ _ _⟩⟩

theorem regroup (h : Boson.Block N M n) : Transfer M (wire N n) := by
  induction h with
  | zero => exact Transfer.refl _
  | one => exact ⟨Layout.omitLeft _,Layout.addLeft _,fun _ => ⟨rfl,one_mul _⟩⟩
  | tensor _ _ u v => exact (u.prod v).trans (combine _ _ _)

theorem fixed_order (p : Purpose) (h : Boson.Block N M n) (ht : p.task M d c ε) :
    p.task (wire N n) d c ε := (regroup h).codes p ht

end Parallel

end GaussianActivation.Oscillator

end
