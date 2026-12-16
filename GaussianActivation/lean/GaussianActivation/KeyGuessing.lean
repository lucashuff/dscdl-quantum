module

public import GaussianActivation.KeySource

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Filter
open scoped Topology
variable {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T] {μ : Measure Ω}

variable {X Y : System}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {R : Regular (X.prod Y) H} {v : H} {f : (X.prod Y).V → ℂ}
    {g : ((X.prod Y).prod Y.opp).V → ℂ} {D : Type} [Fintype D]

variable {d : ℕ}

/-- A genuine POVM for every transcript, measurable in the weak
operator sense. Key values are labels of this POVM, not inputs. -/
structure Guess (R : Regular (X.prod Y) H) (d : ℕ) (T : Type) [MeasurableSpace T] where
  povm : T → POVM R (Fin d)
  weak : ∀ i a, Measurable (fun t => ((povm t).test i).eval a)

def Guess.event (P : Guess R d T) : Test R d T :=
  ⟨fun i t => (P.povm t).test i,P.weak⟩

namespace Source
variable (A : Source R v d μ T) (B : Receiver Y (Fin d) T)

def hit (i : Fin d) (ω : Ω) := prob R (B.read (A.publicValue ω)) i (A.w ω)
def success := ∫ ω, A.hit B (A.key ω) ω ∂μ
def error := 1 - A.success B

lemma measurable_hit [CompleteSpace H] (hx : Law X) (hy : Law Y)
    {k : Ω → Fin d} (hk : ∀ i, MeasurableSet {ω | k ω = i}) :
    Measurable (fun ω => A.hit B (k ω) ω) := by
  refine measurable_eval (fun ω => prob R (B.read (A.publicValue ω)) (k ω)) ?_
    (fun ω => prob_continuous R hx hy _ _) A.regular
  intro a
  exact measurable_choice Finset.univ k (fun _ => Finset.mem_univ _) hk
    (fun i ω => prob R (B.read (A.publicValue ω)) i a)
    (fun i => (B.weak (received R a) (received_positive hy R a) i).comp A.public_measurable)

lemma hit_bounds (hy : Law Y) (k : Ω → Fin d) :
    ∀ᵐ ω ∂μ, 0 ≤ A.hit B (k ω) ω ∧ A.hit B (k ω) ω ≤ 1 := by
  filter_upwards [A.normalized] with ω hω
  exact ⟨prob_nn hy _ _ _ _,(prob_le hy _ _ _ _).trans_eq (by rw [hω,one_pow])⟩

variable [IsProbabilityMeasure μ]

lemma integrable_hit [CompleteSpace H] (hx : Law X) (hy : Law Y)
    {k : Ω → Fin d} (hk : ∀ i, MeasurableSet {ω | k ω = i}) :
    Integrable (fun ω => A.hit B (k ω) ω) μ :=
  integral_unit (A.measurable_hit B hx hy hk) (A.hit_bounds B hy k)

lemma success_bounds [CompleteSpace H] (hx : Law X) (hy : Law Y) :
    0 ≤ A.success B ∧ A.success B ≤ 1 := by
  have h := A.hit_bounds B hy A.key
  refine ⟨integral_nonneg_of_ae (h.mono fun _ h => h.1),?_⟩
  have ht := integral_mono_ae (A.integrable_hit B hx hy A.key_event) (integrable_const (1 : ℝ))
    (h.mono fun _ h => h.2)
  rw [integral_const,probReal_univ,one_smul] at ht
  exact ht

theorem ideal_guess (P : Guess R d T) : A.idealTest P.event = 1 / (d : ℝ) := by
  have he : (fun ω => ∑ i, A.score P.event (fun _ => i) ω) =ᵐ[μ] fun _ => (1 : ℝ) := by
    filter_upwards [A.normalized] with ω hω
    exact ((P.povm (A.publicValue ω)).mass (A.w ω)).trans (by rw [hω,one_pow])
  unfold idealTest
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

theorem guess_bound (P : Guess R d T) : A.realTest P.event ≤ 1 / (d : ℝ) + A.distance := by
  have h := A.advantage_le P.event
  rw [advantage,A.ideal_guess] at h
  linarith only [h]

end Source

variable [CompleteSpace H] [IsProbabilityMeasure μ]

/-- One measurable family, matching all outcome probabilities on
a common set of full measure for any classical transcript space. -/
theorem Extends.simulation (h : Extends X Y f g) (hx : Law X) (hy : Law Y)
    (hv : Purifies R v f) (A : Source R v d μ T) (B : Receiver Y (Fin d) T) :
    ∃ P : Guess R d T, ∀ᵐ ω ∂μ, ∀ j, A.score P.event (fun _ => j) ω = A.hit B j ω := by
  have hl : Purifies R.left v (fun x => f (x,0)) := ⟨hv.unit,fun x => hv.coeff (x,0)⟩
  obtain ⟨C⟩ := hl.support hx
  obtain ⟨M,hm⟩ := h.simulates hx hy hv C
  choose P hp using fun t => transpose_povm hx hy M (B.read t)
  have hmeas (i : Fin d) (a : H) : Measurable fun t => ((P t).test i).eval a := by
    simp_rw [hp]
    exact B.weak _ (reflected_positive M a) i
  refine ⟨⟨P,hmeas⟩,?_⟩
  filter_upwards [A.supported C] with ω hω
  intro j
  change ((P (A.publicValue ω)).test j).eval (A.w ω) = _
  rw [hp,hm _ hω]
  rfl

/-- Joint equality on each key, measurable transcript event and guess.
There is no permission to condition the secrecy constraint on success. -/
theorem Extends.events (h : Extends X Y f g) (hx : Law X) (hy : Law Y)
    (hv : Purifies R v f) (A : Source R v d μ T) (B : Receiver Y (Fin d) T) :
    ∃ P : Guess R d T, ∀ i (s : Set T), MeasurableSet s → ∀ j,
      (∫ ω in {ω | A.key ω = i ∧ A.publicValue ω ∈ s}, A.score P.event (fun _ => j) ω ∂μ) =
       ∫ ω in {ω | A.key ω = i ∧ A.publicValue ω ∈ s}, A.hit B j ω ∂μ := by
  obtain ⟨P,hp⟩ := h.simulation hx hy hv A B
  refine ⟨P,fun i s _ j => integral_congr_ae ?_⟩
  exact ae_restrict_of_ae (hp.mono fun _ h => h j)

/-- The operational inequality for arbitrary transcripts, without a
uniform-real-key assumption. -/
theorem Extends.bound (h : Extends X Y f g) (hx : Law X) (hy : Law Y)
    (hv : Purifies R v f) (A : Source R v d μ T) (B : Receiver Y (Fin d) T) :
    A.success B ≤ 1 / (d : ℝ) + A.distance := by
  obtain ⟨P,hp⟩ := h.simulation hx hy hv A B
  have he : A.realTest P.event = A.success B :=
    integral_congr_ae (hp.mono fun ω hω => hω (A.key ω))
  exact he ▸ A.guess_bound P

end GaussianActivation.OneWay
end
