module

public import GaussianActivation.AllStrengths

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open Matrix Filter
open scoped Topology ENNReal

/-- Reflections of pairs of axes. They preserve each summand in the
photon form, on a full product or block and for arbitrary joint states. -/
structure Reflection (X : System) where
  turn : X.V → X.V
  invol : Function.Involutive turn
  cont : Continuous turn
  diff : ∀ x y, turn (x-y) = turn x - turn y
  phase : ∀ x y, X.phase (turn x) (turn y) = X.phase x y
  axes : ∀ i, (∀ t, turn (X.line i t) = X.line i t) ∨
    (∀ t, turn (X.line i t) = X.line i (-t))

namespace Reflection
variable {X Y : System} (R : Reflection X)

@[simp] theorem zero : R.turn 0 = 0 := by simpa using R.diff 0 0

def identity (X : System) : Reflection X where
  turn := id
  invol _ := rfl
  cont := continuous_id
  diff _ _ := rfl
  phase _ _ := rfl
  axes _ := Or.inl fun _ => rfl

def prod (S : Reflection Y) : Reflection (X.prod Y) where
  turn x := (R.turn x.1,S.turn x.2)
  invol x := Prod.ext (R.invol x.1) (S.invol x.2)
  cont := (R.cont.comp continuous_fst).prodMk (S.cont.comp continuous_snd)
  diff x y := Prod.ext (R.diff x.1 y.1) (S.diff x.2 y.2)
  phase x y := congrArg₂ (· * ·) (R.phase x.1 y.1) (S.phase x.2 y.2)
  axes i := by
    cases i with
    | inl i =>
      rcases R.axes i with h|h
      · exact Or.inl fun t => Prod.ext (h t) S.zero
      · exact Or.inr fun t => Prod.ext (h t) S.zero
    | inr i =>
      rcases S.axes i with h|h
      · exact Or.inl fun t => Prod.ext R.zero (h t)
      · exact Or.inr fun t => Prod.ext R.zero (h t)

def pull : (X.V → ℂ) →ₗ[ℂ] (X.V → ℂ) where
  toFun f x := f (R.turn x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma pull_apply (f : X.V → ℂ) (x : X.V) : R.pull f x = f (R.turn x) := rfl

lemma normal {L : Type} {f : Family X L} (hf : Normal X f) :
    Normal X (fun i j => R.pull (f i j)) := by
  refine ⟨fun i j => (hf.cont _ _).comp R.cont,?_⟩
  intro I _ a x
  convert hf.pos a (fun i => R.turn (x i)) using 1
  ext i j
  simp only [of_apply,pull_apply,R.phase,R.diff]

lemma photon_eq (f : X.V → ℂ) (t : ℝ) : photon X (R.pull f) t = photon X f t := by
  unfold photon
  apply Finset.sum_congr rfl
  intro i _
  simp only [pull_apply,zero]
  rcases R.axes i with h|h
  · rw [h,h]
  · rw [h,h,neg_neg,sub_right_comm]

lemma energy {f : X.V → ℂ} {a : ℂ} (h : HasEnergy X f a) : HasEnergy X (R.pull f) a := by
  rw [HasEnergy,funext (R.photon_eq f)]
  exact h

lemma budget {d : ℕ} {f : Fin d → X.V → ℂ} {c : Option ℝ} (h : Budget X f c) :
    Budget X (fun i => R.pull (f i)) c := by
  cases c with
  | none => trivial
  | some c =>
    change Within X f c at h
    change Within X (fun i => R.pull (f i)) c
    obtain ⟨z,hz,he⟩ := h
    refine ⟨z,?_,he⟩
    change HasEnergy X (R.pull (fun x => ∑ i, f i x)) z
    exact R.energy hz

end Reflection
end GaussianActivation.Boson
end
