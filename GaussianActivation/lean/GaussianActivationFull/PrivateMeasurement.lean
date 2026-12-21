module

public import GaussianActivationFull.ClassicalRegister

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology ENNReal

variable {H K I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {d : ℕ}

namespace RegisterOp

variable (b : HilbertBasis J ℂ H) (ρ : Fin d → Trace H)

/-- The second argument is the identity, so this is the marginal on
the message register. -/
lemma message_marginal (hp : ∀ i, State (ρ i)) (M : Op (Tensor (Fin d) ℂ)) :
    (send ρ).val (Tensor.act b M) = (d:ℂ)⁻¹ *
      ∑ i, ⟪incl i (1:ℂ),M (incl i 1)⟫_ℂ := by
  have he : (Tensor.act b M).comp (amplify _ (1 : Op H)) = Tensor.act b M := by
    rw [Tensor.one]; rfl
  rw [send,eval_smul,← he,record_pair]
  simp only [show ∀ i, (ρ i).val 1 = 1 from fun i => (hp i).2,mul_one]

theorem product_marginals (hd : 0 < d) (hp : ∀ i, State (ρ i)) :
    State (independent ρ) ∧ ∀ (M : Op (Tensor (Fin d) ℂ)) (B : Op H),
      (independent ρ).val ((Tensor.act b M).comp (amplify _ B)) =
      (send ρ).val (Tensor.act b M) * (reduce (send ρ)).val B := by
  constructor
  · have ht : State (average ρ) :=
      ⟨environment_marginal ρ ▸ (partialTrace (Fin d) H).positive (normalized hd hp).1,
        average_tr ρ hd (fun i => (hp i).2)⟩
    exact normalized hd (fun _ => ht)
  intro M B
  rw [environment_marginal,message_marginal b ρ hp,independent,send,eval_smul,record_pair,
    ← Finset.sum_mul,mul_assoc]

variable {X Y : System} {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B) {N : Wire X Y}
    {V : C.Space →ₗᵢ[ℂ] Tensor I D.Space}

theorem secret_operator (e : HilbertBasis J ℂ D.Space) (hv : N.Valid)
    (hV : IsAction C D N (marginal V).T) (hd : 0 < d) (σ : Fin d → Trace C.Space)
    (hσ : ∀ i, State (σ i)) (ε : ℝ) :
    let env := fun i => (complement e V).T (σ i)
    Secret N (fun i => C.symbol (σ i)) ε ↔
      traceNorm (send env - independent env) / 2 ≤ ε := by
  dsimp only
  rw [operator_distance]
  exact secrecy_iff C D e hv hV hd σ hσ ε

theorem key_operator (σ : Fin d → Trace H) :
    keyDistance σ =
      traceNorm (record σ - record (fun _ : Fin d => average σ)) / 2 := by
  rw [record_sub,record_norm,keyDistance]

omit [CompleteSpace H] in
theorem integral_operator {T : Type} [MeasurableSpace T]
    (E : Channel H K) (σ : Fin d → T → Trace H) (μ : Measure T) :
    integratedError E σ μ =
      ∫ t, traceNorm (record (fun i => E.T (σ i t)) -
        record (fun _ : Fin d => average (fun i => E.T (σ i t)))) / 2 ∂μ := by
  simp only [integratedError,key_operator]

end RegisterOp

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology ENNReal

variable {H K I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {d : ℕ}

namespace RegisterOp

variable (R : Readout H (Fin d))

lemma tests (i : Fin d) :
    ∃ P : Effect H, ∀ ρ, R.D ρ i i = ρ.val P.val := by
  let S : Trace H →ₗ[ℂ] ℂ :=
    { toFun := fun ρ => R.D ρ i i
      map_add' := fun u v => by simp
      map_smul' := fun z v => by simp }
  have h : DyadBound S := fun u v => R.bound u v i i
  obtain ⟨B,_,he⟩ := h.represent
  have he' (ρ : Trace H) : R.D ρ i i = ρ.val B := he ρ
  refine ⟨⟨B,(effect_bounds _).mpr ?_⟩,he'⟩
  intro x
  have hp : PositiveBlock (fun _ _ : Unit => pure x x) :=
    ⟨Unit,fun _ => incl () x,fun _ _ => rfl⟩
  have hn (j : Fin d) : 0 ≤ R.D (pure x x) j j :=
    (R.cp _ hp).diag_nonneg (i := ((),j))
  rw [← pure_eval,← he',← pure_tr,← R.tp]
  exact ⟨hn i,Finset.single_le_sum (f := fun j => R.D (pure x x) j j)
    (fun j _ => hn j) (Finset.mem_univ i)⟩

theorem readout_povm :
    ∃ P : POVM H d Unit, ∀ ρ i, R.D ρ i i = ρ.val (P.ask () i).val := by
  choose M h using tests R
  let P : POVM H d Unit := {
    ask := fun _ => M
    total := fun _ ρ => by simp_rw [← h]; exact R.tp _
    weak := fun _ _ => measurable_const }
  exact ⟨P,fun ρ i => h i ρ⟩

/-- Arbitrary mixed signal states, a finite POVM on the receiver, and
trace distance of the whole joint state from the product of its marginals. -/
def secure (b : HilbertBasis J ℂ K) (V : H →ₗᵢ[ℂ] Tensor I K)
    (d : ℕ) (A : (Fin d → Trace H) → Prop) (ε : ℝ) : Prop :=
  ∃ (ρ : Fin d → Trace H) (P : POVM K d Unit),
    (∀ i, State (ρ i)) ∧ A ρ ∧
      (d:ℝ) * (1-ε) ≤ ∑ i, (((marginal V).T (ρ i)).val (P.ask () i).val).re ∧
      let σ := fun i => (complement b V).T (ρ i)
      traceNorm (send σ - independent σ) / 2 ≤ ε

theorem private_secure (b : HilbertBasis J ℂ K) (V : H →ₗᵢ[ℂ] Tensor I K)
    (A : (Fin d → Trace H) → Prop) (ε : ℝ) :
    Private b V d A ε ↔ secure b V d A ε := by
  constructor
  · rintro ⟨ρ,D,hρ,ha,hc,hs⟩
    obtain ⟨P,hP⟩ := readout_povm D
    refine ⟨ρ,P,hρ,ha,?_,?_⟩
    · simpa only [hP] using hc
    dsimp only
    rwa [operator_distance]
  rintro ⟨ρ,P,hρ,ha,hc,hs⟩
  refine ⟨ρ,P.readout (),hρ,ha,?_,?_⟩
  · simpa only [POVM.readout,POVM.diag] using hc
  dsimp only at hs
  rwa [operator_distance] at hs

end RegisterOp

end GaussianActivation.Oscillator

end
