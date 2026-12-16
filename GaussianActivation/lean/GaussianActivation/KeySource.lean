module

public import GaussianActivation.TranscriptMeasurability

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

/-- An ensemble description of the sender's action. A hidden refinement
ω may include any local outcomes or a pure-state decomposition. Only
`publicValue` reaches the receiver. The average on the joint commutant
of the sender is unchanged when all outcomes are retained. -/
structure Source (R : Regular (X.prod Y) H) (v : H) (d : ℕ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (T : Type) [MeasurableSpace T] where
  w : Ω → H
  regular : StronglyMeasurable w
  normalized : ∀ᵐ ω ∂μ, ‖w ω‖ = 1
  unchanged : ∀ Q, Commutes R.left Q →
    ∫ ω, (⟪w ω,Q (w ω)⟫_ℂ).re ∂μ = (⟪v,Q v⟫_ℂ).re
  key : Ω → Fin d
  key_event : ∀ i, MeasurableSet {ω | key ω = i}
  publicValue : Ω → T
  public_measurable : Measurable publicValue

namespace Source
variable [IsProbabilityMeasure μ] (A : Source R v d μ T)

/-- Every fixed bounded operator is integrable against this ensemble. -/
lemma integrable_op (Q : H →L[ℂ] H) :
    Integrable (fun ω => (⟪A.w ω,Q (A.w ω)⟫_ℂ).re) μ := by
  have hc : Continuous (fun w : H => (⟪w,Q w⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_id.inner (𝕜 := ℂ) Q.continuous)
  refine (integrable_const ‖Q‖).mono' (hc.comp_stronglyMeasurable A.regular).aestronglyMeasurable ?_
  filter_upwards [A.normalized] with ω hω
  refine (Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_)
  rw [hω,one_mul]
  simpa only [hω,mul_one] using Q.le_opNorm (A.w ω)

/-- One null set suffices for all tests and all transcript values.
No conditional states are selected separately for different POVMs. -/
theorem supported (C : Support R.left v) : ∀ᵐ ω ∂μ, C.unused (A.w ω) = 0 := by
  have he := A.unchanged C.unused C.local_op
  rw [C.zero,inner_zero_right,Complex.zero_re] at he
  have hn (ω : Ω) : 0 ≤ (⟪A.w ω,C.unused (A.w ω)⟫_ℂ).re := by
    rw [C.square,ip_square,Complex.ofReal_re]
    exact sq_nonneg _
  have hh := (integral_eq_zero_iff_of_nonneg hn (A.integrable_op _)).mp he
  filter_upwards [hh] with ω hω
  change (⟪A.w ω,C.unused (A.w ω)⟫_ℂ).re = 0 at hω
  rw [C.square,ip_square,Complex.ofReal_re] at hω
  exact norm_eq_zero.mp (by nlinarith only [hω])

/-- A test whose key input is selected by a measurable classical label.
This covers both the real label and constant labels for the ideal average. -/
def score (P : Test R d T) (k : Ω → Fin d) (ω : Ω) :=
  (P.ask (k ω) (A.publicValue ω)).eval (A.w ω)

omit [IsProbabilityMeasure μ] in
lemma score_measurable (P : Test R d T) {k : Ω → Fin d}
    (hk : ∀ i, MeasurableSet {ω | k ω = i}) : Measurable (A.score P k) := by
  refine measurable_eval (fun ω => (P.ask (k ω) (A.publicValue ω)).eval) ?_
    (fun _ => Effect.continuous _) A.regular
  intro a
  exact measurable_choice Finset.univ k (fun _ => Finset.mem_univ _) hk
    (fun i ω => (P.ask i (A.publicValue ω)).eval a)
    (fun i => (P.weak i a).comp A.public_measurable)

omit [IsProbabilityMeasure μ] in
lemma score_bounds (P : Test R d T) (k : Ω → Fin d) :
    ∀ᵐ ω ∂μ, 0 ≤ A.score P k ω ∧ A.score P k ω ≤ 1 := by
  filter_upwards [A.normalized] with ω hω
  simpa only [score,hω,one_pow] using (P.ask (k ω) (A.publicValue ω)).bounds (A.w ω)

lemma integrable_score (P : Test R d T) {k : Ω → Fin d}
    (hk : ∀ i, MeasurableSet {ω | k ω = i}) : Integrable (A.score P k) μ :=
  integral_unit (A.score_measurable P hk) (A.score_bounds P k)

def realTest (P : Test R d T) : ℝ := ∫ ω, A.score P A.key ω ∂μ

/-- Replace only the key by the uniform distribution, leaving the
original joint public register and purifying system intact. -/
def idealTest (P : Test R d T) : ℝ :=
  (∫ ω, ∑ i, A.score P (fun _ => i) ω ∂μ) / (d : ℝ)

lemma ideal_integrable (P : Test R d T) :
    Integrable (fun ω => ∑ i, A.score P (fun _ => i) ω) μ := by
  refine integrable_finsetSum _ (fun i _ => A.integrable_score P ?_)
  intro j
  by_cases h : i = j <;> simp [h]

lemma real_bounds (P : Test R d T) : 0 ≤ A.realTest P ∧ A.realTest P ≤ 1 := by
  have h := A.score_bounds P A.key
  refine ⟨integral_nonneg_of_ae (h.mono fun _ h => h.1),?_⟩
  have ht := integral_mono_ae (A.integrable_score P A.key_event) (integrable_const (1 : ℝ))
    (h.mono fun _ h => h.2)
  rw [integral_const,probReal_univ,one_smul] at ht
  exact ht

omit [IsProbabilityMeasure μ] in
lemma ideal_nonneg (P : Test R d T) : 0 ≤ A.idealTest P := by
  refine div_nonneg (integral_nonneg fun ω => Finset.sum_nonneg fun i _ => ?_) (by positivity)
  exact (Effect.bounds _ _).1

def advantage (P : Test R d T) := A.realTest P - A.idealTest P

/-- Variational trace distance against all measurable binary tests. -/
def distance := sSup (Set.range A.advantage)

lemma advantage_le (P : Test R d T) : A.advantage P ≤ A.distance := by
  have hb : BddAbove (Set.range A.advantage) := by
    refine ⟨1,?_⟩
    rintro _ ⟨Q,rfl⟩
    exact (sub_le_self _ (A.ideal_nonneg Q)).trans (A.real_bounds Q).2
  exact le_csSup hb (Set.mem_range_self P)

theorem distance_le_iff (δ : ℝ) : A.distance ≤ δ ↔ ∀ P, A.advantage P ≤ δ := by
  refine ⟨fun h P => (A.advantage_le P).trans h,fun h => ?_⟩
  refine csSup_le ⟨_,Set.mem_range_self (Test.none R d T)⟩ ?_
  rintro _ ⟨P,rfl⟩
  exact h P

theorem distance_nonneg : 0 ≤ A.distance := by
  have he := A.advantage_le (Test.none R d T)
  simpa [advantage,realTest,idealTest,score,Test.none,Effect.eval,Effect.none] using he

end Source

end GaussianActivation.OneWay
end
