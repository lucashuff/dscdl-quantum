module

public import GaussianActivation.KeyFinite

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Filter
open scoped Topology
variable {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T] {μ : Measure Ω}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma measurable_choice {D : Type} (s : Finset D) (k : Ω → D)
    (hmem : ∀ ω, k ω ∈ s) (hmeas : ∀ i, MeasurableSet {ω | k ω = i})
    (f : D → Ω → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω => f (k ω) ω) := by
  classical
  have he : (fun ω => f (k ω) ω) =
      fun ω => ∑ i ∈ s, {z | k z = i}.indicator (f i) ω := by
    funext ω
    simp [Set.indicator,Finset.sum_ite_eq,hmem]
  rw [he]
  exact s.measurable_fun_sum (fun i _ => (hf i).indicator (hmeas i))

omit [InnerProductSpace ℂ H] in
/-- Weak measurability for each fixed vector suffices, even in a
nonseparable ambient purification. Approximate only the sampled vectors. -/
theorem measurable_eval (q : Ω → H → ℝ) (hq : ∀ a, Measurable fun ω => q ω a)
    (hc : ∀ ω, Continuous (q ω)) {w : Ω → H} (hw : StronglyMeasurable w) :
    Measurable (fun ω => q ω (w ω)) := by
  refine measurable_of_tendsto_metrizable (f := fun n ω => q ω (hw.approx n ω)) ?_ ?_
  · intro n
    let a := hw.approx n
    exact measurable_choice a.range a a.mem_range_self a.measurableSet_fiber
      (fun x ω => q ω x) hq
  exact tendsto_pi_nhds.mpr (fun ω => ((hc ω).tendsto _).comp (hw.tendsto_approx ω))

variable {X Y : System} {D : Type} [Fintype D]

lemma Effect.continuous {R : Regular X H} (P : Effect R) : Continuous P.eval :=
  Complex.continuous_re.comp (continuous_id.inner (𝕜 := ℂ) P.op.continuous)

def direct (R : Regular (X.prod Y) H) (hx : Law X) (hy : Law Y) :
    Simulator R.left Y where
  obs y := (R.right.W y).toContinuousLinearMap
  unital := R.right.zero
  cp := R.right.normal hy
  commutes := R.commute hx hy

lemma prob_continuous [CompleteSpace H] (R : Regular (X.prod Y) H)
    (hx : Law X) (hy : Law Y) (B : Decoder Y D) (j : D) :
    Continuous (prob R B j) := by
  obtain ⟨P,hp⟩ := realize_povm hx (direct R hx hy) B
  have he : prob R B j = (P.test j).eval :=
    funext fun w => congrArg Complex.re (hp j w w).symm
  rw [he]
  exact Effect.continuous _

/-- A measurable family of collective receiver POVMs. Only dependence
on the public value is allowed. -/
structure Receiver (Y : System) (D T : Type) [Fintype D] [MeasurableSpace T] where
  read : T → Decoder Y D
  weak : ∀ f, PositiveState Y f → ∀ j, Measurable (fun t => ((read t).read f j j).re)

/-- Independent binary tests, with both the key and the transcript
available to the distinguisher. No normalization across key values. -/
structure Test (R : Regular X H) (d : ℕ) (T : Type) [MeasurableSpace T] where
  ask : Fin d → T → Effect R
  weak : ∀ i a, Measurable (fun t => (ask i t).eval a)

def Test.none (R : Regular X H) (d : ℕ) (T : Type) [MeasurableSpace T] : Test R d T where
  ask _ _ := Effect.none R
  weak _ _ := measurable_const

lemma integral_unit [IsProbabilityMeasure μ] {q : Ω → ℝ} (hm : Measurable q)
    (hb : ∀ᵐ ω ∂μ, 0 ≤ q ω ∧ q ω ≤ 1) : Integrable q μ := by
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs,abs_of_nonneg hω.1]
  exact hω.2

end GaussianActivation.OneWay
end
