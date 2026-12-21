module

public import GaussianActivationFull.NormalInstrument

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

/-- A mere change of coordinates including the labels of the
quadratures. Neither gain nor noise is absorbed in this map. -/
structure Layout (X Y : System) where
  point : X.V → Y.V
  cont : Continuous point
  sub : ∀ x y, point (x-y) = point x - point y
  phase : ∀ x y, Y.phase (point x) (point y) = X.phase x y
  axes : X.Axis ≃ Y.Axis
  line : ∀ i t, point (X.line i t) = Y.line (axes i) t

namespace Layout

def id (X : System) : Layout X X :=
  ⟨_root_.id,continuous_id,fun _ _ => rfl,fun _ _ => rfl,Equiv.refl _,fun _ _ => rfl⟩

lemma zero (A : Layout X Y) : A.point 0 = 0 := by simpa using A.sub 0 0

def comp (B : Layout Y Z) (A : Layout X Y) : Layout X Z where
  point := B.point ∘ A.point
  cont := B.cont.comp A.cont
  sub x y := by simp only [Function.comp_apply,A.sub,B.sub]
  phase x y := by simp only [Function.comp_apply,B.phase,A.phase]
  axes := A.axes.trans B.axes
  line i t := by simp only [Function.comp_apply,A.line,B.line,Equiv.trans_apply]

def tensor (A : Layout X Y) (B : Layout Z W) : Layout (X.prod Z) (Y.prod W) where
  point x := (A.point x.1,B.point x.2)
  cont := (A.cont.comp continuous_fst).prodMk (B.cont.comp continuous_snd)
  sub x y := Prod.ext (A.sub _ _) (B.sub _ _)
  phase x y := congrArg₂ (· * ·) (A.phase _ _) (B.phase _ _)
  axes := Equiv.sumCongr A.axes B.axes
  line i t := by
    change X.Axis ⊕ Z.Axis at i
    cases i with
    | inl i => exact Prod.ext (A.line i t) B.zero
    | inr i => exact Prod.ext A.zero (B.line i t)

def omitLeft (X : System) : Layout (System.unit.prod X) X where
  point := Prod.snd
  cont := continuous_snd
  sub _ _ := rfl
  phase _ _ := (one_mul _).symm
  axes := Equiv.emptySum Empty X.Axis
  line i _ := by
    change Empty ⊕ X.Axis at i
    cases i with
    | inl i => nomatch i
    | inr _ => rfl

def addLeft (X : System) : Layout X (System.unit.prod X) where
  point x := ((),x)
  cont := continuous_const.prodMk continuous_id
  sub _ _ := rfl
  phase _ _ := one_mul _
  axes := (Equiv.emptySum Empty X.Axis).symm
  line _ _ := rfl

def omitRight (X : System) : Layout (X.prod System.unit) X where
  point := Prod.fst
  cont := continuous_fst
  sub _ _ := rfl
  phase _ _ := (mul_one _).symm
  axes := Equiv.sumEmpty X.Axis Empty
  line i _ := by
    change X.Axis ⊕ Empty at i
    cases i with
    | inr i => nomatch i
    | inl _ => rfl

def addRight (X : System) : Layout X (X.prod System.unit) where
  point x := (x,())
  cont := continuous_id.prodMk continuous_const
  sub _ _ := rfl
  phase _ _ := mul_one _
  axes := (Equiv.sumEmpty X.Axis Empty).symm
  line _ _ := rfl

def assoc (X Y Z : System) : Layout ((X.prod Y).prod Z) (X.prod (Y.prod Z)) where
  point x := (x.1.1,x.1.2,x.2)
  cont := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  sub _ _ := rfl
  phase _ _ := (mul_assoc _ _ _).symm
  axes := Equiv.sumAssoc _ _ _
  line i _ := by
    change (X.Axis ⊕ Y.Axis) ⊕ Z.Axis at i
    rcases i with (i|i)|i <;> rfl

def unassoc (X Y Z : System) : Layout (X.prod (Y.prod Z)) ((X.prod Y).prod Z) where
  point x := ((x.1,x.2.1),x.2.2)
  cont := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  sub _ _ := rfl
  phase _ _ := mul_assoc _ _ _
  axes := (Equiv.sumAssoc _ _ _).symm
  line i _ := by
    change X.Axis ⊕ Y.Axis ⊕ Z.Axis at i
    rcases i with i|i|i <;> rfl

end Layout

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Layout

def pull (A : Layout X Y) : (Y.V → ℂ) →ₗ[ℂ] (X.V → ℂ) where
  toFun f x := f (A.point x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pull_eval (A : Layout X Y) (f) (x) : A.pull f x = f (A.point x) := rfl

lemma normal (A : Layout X Y) {f : Family Y L} (h : Normal Y f) :
    Normal X (fun i j => A.pull (f i j)) := by
  refine ⟨fun i j => (h.cont i j).comp A.cont,?_⟩
  intro D _ a x
  simpa only [pull_eval,A.sub,A.phase] using h.pos a (fun i => A.point (x i))

lemma photon (A : Layout X Y) (f : Y.V → ℂ) (t : ℝ) :
    Boson.photon X (A.pull f) t = Boson.photon Y f t := by
  apply Fintype.sum_equiv A.axes
  intro i
  simp only [pull_eval,A.zero,A.line]

lemma budget (A : Layout X Y) {f : Fin d → Y.V → ℂ} (h : Budget Y f c) :
    Budget X (fun i => A.pull (f i)) c := by
  cases c with
  | none => trivial
  | some c =>
    obtain ⟨z,he,hz⟩ := h
    refine ⟨z,?_,hz⟩
    exact (show HasEnergy X (A.pull (fun y => ∑ i, f i y)) z by
      unfold HasEnergy
      simp_rw [funext (A.photon _)]
      exact he)

def decoder (A : Layout X Y) (D : Decoder X (Fin d)) : Decoder Y (Fin d) where
  read := D.read.comp A.pull
  tp f := (D.tp _).trans (congrArg f A.zero)
  cp := by
    intro Z W f hf
    exact D.cp _ (((Layout.id Z).tensor A).normal hf)

end Layout

end GaussianActivation.Oscillator

end
