module

public import GaussianActivationFull.BipartiteLaw

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology ENNReal

variable {H K I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {d : ℕ}

variable {X Y : System} {A B L F T : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {C : Chart X A} {D : Chart Y B} [MeasurableSpace T]
    {R : Regular (X.prod Y) H} {v : H}
    {V : H ≃ₗᵢ[ℂ] Tensor I C.Space} {W : H ≃ₗᵢ[ℂ] Tensor J D.Space}
    {Z : H ≃ₗᵢ[ℂ] Tensor L (C.prod D).Space}
    (b : HilbertBasis F ℂ (C.prod D).Space)
    {M : Instrument C.Space K d T} {μ : Measure T} [IsFiniteMeasure μ]
    {σ τ : Fin d → T → Trace H}

omit [IsFiniteMeasure μ] in
/-- A single exceptional null set suffices for all effects on the
untouched systems, still with no separability assumption on H. -/
lemma common_exception (U : Regular X H) {p q : T → Trace H}
    (hp : Distributed p) (hq : Distributed q)
    (h : ∀ P : OneWay.Effect U, ∀ᵐ t ∂μ, (p t).val P.op = (q t).val P.op) :
    ∀ᵐ t ∂μ, ∀ P : OneWay.Effect U, (p t).val P.op = (q t).val P.op := by
  let S : Fin 2 → T → Trace H := ![p,q]
  have hm (i : Fin 2) : Distributed (S i) := by
    fin_cases i
    · exact hp
    exact hq
  let : Nonempty (OneWay.Effect U) := ⟨OneWay.Effect.none _⟩
  obtain ⟨a,ha⟩ := countable_tests (fun (P : OneWay.Effect U) _ => localEffect P) hm
  filter_upwards [ae_all_iff.mpr (fun n => h (a n))] with t ht
  intro P
  obtain ⟨n,hn⟩ := ha P
  have hl : Tendsto (fun i => (p t).val (a (n i)).op) atTop (𝓝 ((p t).val P.op)) :=
    hn t 0 0
  have hr : Tendsto (fun i => (q t).val (a (n i)).op) atTop (𝓝 ((q t).val P.op)) :=
    hn t 1 0
  exact tendsto_nhds_unique (hl.congr (fun i => ht (n i))) hr

omit [CompleteSpace K] in
theorem Outcomes.common {U : Regular X H}
    (hs : Outcomes C U V M v μ σ) (ht : Outcomes C U V M v μ τ) :
    ∀ᵐ t ∂μ, ∀ i (P : OneWay.Effect U), (σ i t).val P.op = (τ i t).val P.op := by
  apply ae_all_iff.mpr
  intro i
  apply common_exception U (hs.distributed i) (ht.distributed i)
  intro P
  exact (hs.born i P.op P.local_op).unique (ht.born i P.op P.local_op) (fun _ _ => rfl)

variable [FiniteDimensional ℝ B]

/-- In arbitrary coordinates for a common purification, operations
confined to the receiver commute with the sender. -/
lemma receiver_commutes (hx : Law X) (hw : Multiplicity D R.right W) (B : Op D.Space) :
    OneWay.Commutes R.left (compress W.toLinearIsometry (amplify J B)) := by
  intro x a
  let T := (R.left.W x).toContinuousLinearMap
  have ht : OneWay.Commutes R.right T :=
    fun y z => (R.commute hx D.law x y z).symm
  have he := commutant D _ (lift_commutes D _ W hw T ht) B (W a)
  apply W.injective
  simp only [compress_equiv,LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.symm_apply_apply] at he
  simp only [compress_equiv,LinearIsometryEquiv.apply_symm_apply]
  exact he.symm

lemma receiver_effect (hx : Law X) (hw : Multiplicity D R.right W) (P : Effect D.Space) :
    ∃ Q : OneWay.Effect R.left, ∀ ρ : Trace H,
      ρ.val Q.op = ((marginal W.toLinearIsometry).T ρ).val P.val := by
  have hu : (1 - amplify J P.val).IsPositive := by
    have he : 1 - amplify J P.val = amplify J (1-P.val) := by
      apply ContinuousLinearMap.ext
      intro u
      exact Tensor.ext (fun i => rfl)
    rw [he]
    exact amplify_positive _ P.property.2
  let M : Effect (Tensor J D.Space) := ⟨amplify J P.val,amplify_positive _ P.property.1,hu⟩
  have hm := (effect_bounds _).mp (Effect.pull W.toLinearIsometry M).property
  exact ⟨⟨_,receiver_commutes hx hw P.val,fun x => (hm x).1,fun x => (hm x).2⟩,
    fun ρ => (marginal_eval _ ρ P.val).symm⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology ENNReal

variable {H K I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {d : ℕ}

variable {X Y : System} {A B L F T : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {C : Chart X A} {D : Chart Y B} [MeasurableSpace T]
    {R : Regular (X.prod Y) H} {v : H}
    {V : H ≃ₗᵢ[ℂ] Tensor I C.Space} {W : H ≃ₗᵢ[ℂ] Tensor J D.Space}
    {Z : H ≃ₗᵢ[ℂ] Tensor L (C.prod D).Space}
    (b : HilbertBasis F ℂ (C.prod D).Space)
    {M : Instrument C.Space K d T} {μ : Measure T} [IsFiniteMeasure μ]
    {σ τ : Fin d → T → Trace H}

variable [FiniteDimensional ℝ B]

omit [CompleteSpace K] in
theorem Outcomes.receiver_ae (hx : Law X) (hw : Multiplicity D R.right W)
    (hs : Outcomes C R.left V M v μ σ) (ht : Outcomes C R.left V M v μ τ) :
    ∀ᵐ t ∂μ, ∀ i (P : Effect D.Space),
      ((marginal W.toLinearIsometry).T (σ i t)).val P.val =
      ((marginal W.toLinearIsometry).T (τ i t)).val P.val := by
  filter_upwards [hs.common ht] with t h
  intro i P
  obtain ⟨Q,hQ⟩ := receiver_effect hx hw P
  rw [← hQ,← hQ]
  exact h i Q

omit [CompleteSpace K] [FiniteDimensional ℝ B] in
theorem Outcomes.eve_ae {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {E : Channel H G} (he : Accessible R E)
    (hs : Outcomes C R.left V M v μ σ) (ht : Outcomes C R.left V M v μ τ) :
    ∀ᵐ t ∂μ, ∀ i (P : Effect G), (E.T (σ i t)).val P.val = (E.T (τ i t)).val P.val := by
  filter_upwards [hs.common ht] with t h
  intro i P
  obtain ⟨Q,hQ⟩ := he.2 P
  rw [← hQ,← hQ]
  exact h i ⟨Q.op,Q.commutes_left,Q.nonneg,Q.bounded⟩

omit [CompleteSpace K] in
theorem Outcomes.unique_statistics [FiniteDimensional ℝ A] (hd : 0 < d)
    (hw : Multiplicity D R.right W) (hz : Multiplicity (C.prod D) R Z)
    (hs : Outcomes C R.left V M v μ σ) (ht : Outcomes C R.left V M v μ τ)
    (P : POVM D.Space d T) :
    success D W P σ μ = success D W P τ μ ∧
    integratedError (complement b Z.toLinearIsometry) σ μ =
      integratedError (complement b Z.toLinearIsometry) τ μ := by
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [hs.receiver_ae C.law hw ht] with t h
    exact congrArg Complex.re (h i (P.ask t i))
  let E := complement b Z.toLinearIsometry
  apply integral_congr_ae
  filter_upwards [hs.eve_ae (accessible _ _ _ hz b) ht] with t h
  have hx (r : ℝ) : keyDistance (fun i => E.T (σ i t)) ≤ r ↔
      keyDistance (fun i => E.T (τ i t)) ≤ r := by
    rw [keyDistance_iff _ hd (fun i => E.positive ((hs.distributed i).pos t)),
      keyDistance_iff _ hd (fun i => E.positive ((ht.distributed i).pos t))]
    exact forall_congr' fun Q => by simp only [E,h]
  exact le_antisymm ((hx _).mpr le_rfl) ((hx _).mp le_rfl)

end GaussianActivation.Oscillator

end
