module

public import GaussianActivationFull.Instruments

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {X : System} {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (C : Chart X A)

abbrev Replicas (A : Type) [NormedAddCommGroup A] (n : ℕ) :=
  PiLp 2 (fun _ : Fin n => A)

def Chart.copies (n : ℕ) : Chart (OneWay.copies X n) (Replicas A n) where
  test := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => A)).toLinearEquiv.toAddEquiv.trans
    (AddEquiv.piCongrRight fun _ => C.test)
  cont := (continuous_pi fun i => C.cont.comp (continuous_apply i)).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => A)).continuous
  inv := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => A)).symm.continuous.comp
    (continuous_pi fun i => C.inv.comp (continuous_apply i))
  law := OneWay.copies_law C.law n
  ccr x y := by
    change ∏ i, X.phase (C.test (x i)) (C.test (y i)) = phase x y
    simp_rw [C.ccr,phase]
    rw [PiLp.inner_apply,Complex.im_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

variable {I J H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma reduced_purification {R : Regular X H} (V : H ≃ₗᵢ[ℂ] Tensor I C.Space)
    (h : Multiplicity C R V) (v : H) (f : X.V → ℂ) :
    OneWay.Purifies R v f ↔ ‖v‖ = 1 ∧
      C.symbol ((marginal V.toLinearIsometry).T (pure v v)) = f := by
  have he : C.symbol ((marginal V.toLinearIsometry).T (pure v v)) =
      fun x => ⟪v,R.W x v⟫_ℂ := by
    funext x
    change ((marginal _).T _).val (C.weyl.W x).toContinuousLinearMap = _
    rw [marginal_eval,pure_eval,compress_inner]
    change ⟪V v,(lifts I C.weyl).W x (V v)⟫_ℂ = _
    rw [← h,V.inner_map_map]
  rw [he]
  exact ⟨fun hp => ⟨hp.unit,funext hp.coeff⟩,fun hp => ⟨hp.1,congrFun hp.2⟩⟩

theorem vector_purification {ρ : Trace C.Space} (hp : State ρ) :
    ∃ (I : Type) (v : Tensor I C.Space), ‖v‖ = 1 ∧
      (marginal (LinearIsometry.id (R := ℂ) (E := Tensor I C.Space))).T (pure v v) = ρ := by
  obtain ⟨⟨I,w,rfl⟩,he⟩ := hp
  refine ⟨I,w,?_,?_⟩
  · rw [tr_dyad,ip_square,Complex.ofReal_eq_one] at he
    exact (sq_eq_one_iff.mp he).resolve_right (by linarith [norm_nonneg w])
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  rw [marginal_eval,pure_eval,compress_inner]
  rfl

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder ENNReal

variable {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)

def integratedError {H K T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [MeasurableSpace T]
    {d : ℕ} (E : Channel H K) (σ : Fin d → T → Trace H) (μ : Measure T) :=
  ∫ t, keyDistance (fun i => E.T (σ i t)) ∂μ

/-- A physical block experiment. The three unitary identifications give
the complete purification, the sender and the receiver in any coordinates.
The input is specified by the characteristic function of its ordinary
partial trace. All other operations are on trace-class operators. -/
def OperatorProtocol (f : (X.prod Y).V → ℂ) (d : ℕ) (ε δ : ℝ) : Prop :=
  0 < d ∧ ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (R : Regular (X.prod Y) H) (v : H) (I J L F : Type)
    (V : H ≃ₗᵢ[ℂ] Tensor I C.Space) (W : H ≃ₗᵢ[ℂ] Tensor J D.Space)
    (Z : H ≃ₗᵢ[ℂ] Tensor L (C.prod D).Space) (b : HilbertBasis F ℂ (C.prod D).Space)
    (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (T : Type) (_ : MeasurableSpace T) (M : Instrument C.Space K d T) (P : POVM D.Space d T)
    (μ : Measure T) (σ : Fin d → T → Trace H),
      Multiplicity C R.left V ∧ Multiplicity D R.right W ∧ Multiplicity (C.prod D) R Z ∧
      ‖v‖ = 1 ∧ (C.prod D).symbol ((marginal Z.toLinearIsometry).T (pure v v)) = f ∧
      IsProbabilityMeasure μ ∧ Outcomes C R.left V M v μ σ ∧
      1 - success D W P σ μ ≤ ε ∧
      integratedError (complement b Z.toLinearIsometry) σ μ ≤ δ

def Block (f : (X.prod Y).V → ℂ) (n d : ℕ) (ε δ : ℝ) : Prop :=
  OperatorProtocol (C.copies n) (D.copies n) (OneWay.iid X Y f n) d ε δ

theorem Block.attains {f : (X.prod Y).V → ℂ} {n d : ℕ} {ε δ : ℝ}
    (h : Block C D f n d ε δ) : OneWay.Attains X Y f n d ε δ := by
  obtain ⟨hd,H,_,_,_,R,v,I,J,L,F,V,W,Z,b,K,_,_,_,T,_,M,P,μ,σ,_,hw,hz,hv,hf,hμ,hs,he,ht⟩ := h
  let _ := hμ
  let A := hs.toEnsemble
  obtain ⟨B,hB⟩ := receiver_success (D.copies n) W P hw A
  have hp := (reduced_purification _ Z hz v _).mpr ⟨hv,hf⟩
  refine ⟨hd,H,_,_,inferInstance,R,v,T,_,A.register,B,hp,?_,?_⟩
  · rw [OneWay.Register.error,hB]
    exact he
  rw [transcript_distance _ R Z hz b A hv hd]
  exact ht

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder ENNReal

variable {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B) (f : (X.prod Y).V → ℂ)

def KeyAchievable (r : ℝ) : Prop :=
  ∃ (n d : ℕ → ℕ) (ε δ : ℕ → ℝ),
    Tendsto n atTop atTop ∧ (∀ i, Block C D f (n i) (d i) (ε i) (δ i)) ∧
    Tendsto ε atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
    r ≤ liminf (fun i => OneWay.bitsPerCopy (n i) (d i)) atTop

def keyCapacity : ℝ≥0∞ := ⨆ r : ℝ, ⨆ _ : KeyAchievable C D f r, ENNReal.ofReal r

theorem capacity_le : keyCapacity C D f ≤ OneWay.keyRate X Y f := by
  refine iSup_le fun r => iSup_le fun hr => le_iSup₂_of_le r ?_ le_rfl
  obtain ⟨n,d,ε,δ,hn,hb,he,ht,hlim⟩ := hr
  exact ⟨n,d,ε,δ,hn,fun i => Block.attains C D (hb i),he,ht,hlim⟩

end GaussianActivation.Oscillator

end
