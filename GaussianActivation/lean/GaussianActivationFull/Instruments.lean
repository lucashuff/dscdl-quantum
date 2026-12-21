module

public import GaussianActivationFull.Transcript

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

structure Operation (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  T : Trace H →ₗ[ℂ] Trace K
  cp : CP T
  bound : ∀ ρ, Positive ρ → (tr (T ρ)).re ≤ (tr ρ).re

namespace Operation
variable (S : Operation H K)

lemma positive {ρ : Trace H} (h : Positive ρ) : Positive (S.T ρ) := by
  obtain ⟨I,v,rfl⟩ := h
  obtain ⟨J,w,hw⟩ := S.cp (fun _ _ : Unit => dyad v v) ⟨I,fun _ => v,fun _ _ => rfl⟩
  exact ⟨J,w (),hw () ()⟩

theorem dyad_bound : DyadBound (traceMap.comp S.T) := by
  intro I u v
  let a : Bool → Tensor I H := fun i => if i then v else u
  obtain ⟨J,w,hw⟩ := S.cp (fun i j => dyad (a i) (a j)) ⟨I,a,fun _ _ => rfl⟩
  have hb (i) : ‖w i‖ ≤ ‖a i‖ := by
    have he := S.bound _ (show Positive (dyad (a i) (a i)) from ⟨I,_,rfl⟩)
    simp only [hw,tr_dyad,ip_square,Complex.ofReal_re] at he
    exact le_of_sq_le_sq he (norm_nonneg _)
  change ‖tr (S.T (dyad (a false) (a true)))‖ ≤ _
  dsimp only at hw
  rw [hw,tr_dyad]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (hb false) (hb true) (norm_nonneg _) (norm_nonneg _))

variable [CompleteSpace H]

theorem represented : ∃ P : Effect H, ∀ ρ, tr (S.T ρ) = ρ.val P.val := by
  obtain ⟨B,_,he⟩ := DyadBound.represent (S := traceMap.comp S.T) S.dyad_bound
  have hh (ρ) : tr (S.T ρ) = ρ.val B := he ρ
  refine ⟨⟨B,(effect_bounds _).mpr ?_⟩,hh⟩
  intro x
  have hp : Positive (pure x x) := by
    exact ⟨Unit,incl () x,rfl⟩
  have ha := S.bound _ hp
  obtain ⟨I,v,hv⟩ := S.positive hp
  rw [hv,tr_dyad,ip_square,pure_tr,ip_square] at ha
  rw [← pure_eval,← hh,hv,tr_dyad,ip_square,ip_square]
  exact ⟨⟨sq_nonneg _,rfl⟩,⟨ha,rfl⟩⟩

def test : Effect H := S.represented.choose

lemma test_eval (ρ) : tr (S.T ρ) = ρ.val S.test.val := S.represented.choose_spec ρ

end Operation

/-- A normal instrument in the trace predual. The retained local output
is unrestricted. For each fixed key, public events are countably additive
in every bounded pairing. -/
structure Instrument (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (d : ℕ) (T : Type) [MeasurableSpace T] where
  branch : Fin d → Set T → Operation H K
  additive : ∀ i ρ B, Series (fun S => ((branch i S).T ρ).val B)
  tp : ∀ ρ, ∑ i, tr ((branch i Set.univ).T ρ) = tr ρ

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder ENNReal

variable {H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace T] {d : ℕ}

theorem Series.measure {F : Set T → ℂ} (h : Series F)
    (hn : ∀ s, MeasurableSet s → 0 ≤ (F s).re) :
    ∃ μ : Measure T, IsFiniteMeasure μ ∧ ∀ s, MeasurableSet s → μ.real s = (F s).re := by
  let m (s : Set T) (_ : MeasurableSet s) := ENNReal.ofReal (F s).re
  have h0 : m ∅ MeasurableSet.empty = 0 := by simp [m,h.1]
  have hU (f : ℕ → Set T) (hf : ∀ i, MeasurableSet (f i))
      (hd : Pairwise (Function.onFun Disjoint f)) :
      m (⋃ i, f i) (.iUnion hf) = ∑' i, m (f i) (hf i) := by
    have he : HasSum (fun i => (F (f i)).re) (F (⋃ i, f i)).re :=
      (h.2 hf hd).mapL Complex.reCLM
    unfold m
    rw [← he.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun i => hn _ (hf i)) he.summable]
  refine ⟨Measure.ofMeasurable m h0 (fun _ => hU _),⟨?_⟩,fun s hs => ?_⟩
  · rw [Measure.ofMeasurable_apply _ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  rw [measureReal_def,Measure.ofMeasurable_apply s hs]
  exact ENNReal.toReal_ofReal (hn s hs)

lemma Series.sum {F : Fin d → Set T → ℂ} (h : ∀ i, Series (F i)) :
    Series (fun s => ∑ i, F i s) := by
  refine ⟨Finset.sum_eq_zero (fun i _ => (h i).1),?_⟩
  intro f hf hd
  exact hasSum_sum (fun i _ => (h i).2 hf hd)

theorem common_measure (ρ : Fin d → Set T → Trace H)
    (hp : ∀ i s, MeasurableSet s → Positive (ρ i s))
    (ha : ∀ i B, Series fun s => (ρ i s).val B) :
    ∃ μ : Measure T, IsFiniteMeasure μ ∧ (∀ i, TraceMeasure μ (ρ i)) ∧
      ∀ s, MeasurableSet s → μ.real s = ∑ i, (tr (ρ i s)).re := by
  have ht := Series.sum (fun i => ha i 1)
  obtain ⟨μ,hμ,he⟩ := ht.measure (fun s hs => by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => (hp i s hs).nn)
  simp_rw [Complex.re_sum] at he
  refine ⟨μ,hμ,fun i => ⟨hp i,fun s hs => ?_,ha i⟩,he⟩
  rw [he s hs]
  exact Finset.single_le_sum (fun j _ => (hp j s hs).nn) (Finset.mem_univ i)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (b : HilbertBasis J ℂ K) (V : H ≃ₗᵢ[ℂ] Tensor I K) (W : Tensor I ℂ →ₗᵢ[ℂ] H)

def postVector (P : Effect K) (v : H) : Tensor J (Tensor I ℂ) :=
  rotate b I (amplify I (CFC.sqrt P.val) (V v))

def post (P : Effect K) (v : H) : Trace H :=
  (isometric W).T (dyad (postVector b V P v) (postVector b V P v))

lemma post_positive (P : Effect K) (v : H) :
    Positive (post b V W P v) := (isometric W).positive ⟨_,_,rfl⟩

lemma post_eval (P : Effect K) (v : H) (B : Op H) :
    (post b V W P v).val B = (dyad (Tensor.act b (compress W B).adjoint (V v)) (V v)).val P.val := by
  let A := CFC.sqrt P.val
  let Q := compress W B
  have hp : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
  have hh : A.comp A = P.val := CFC.sqrt_mul_sqrt_self _
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr P.property.1)
  change (push W.toContinuousLinearMap (dyad (postVector b V P v) (postVector b V P v))).val B = _
  rw [push_eval]
  change ⟪rotate b I (amplify I A (V v)),amplify J Q (rotate b I (amplify I A (V v)))⟫_ℂ =
    ⟪Tensor.act b Q.adjoint (V v),amplify I P.val (V v)⟫_ℂ
  have hq (u z : Tensor I K) : ⟪Tensor.act b Q.adjoint u,z⟫_ℂ = ⟪u,Tensor.act b Q z⟫_ℂ := by
    rw [← (rotate b I).inner_map_map (Tensor.act b Q.adjoint u) z,rotate_act,act_inner,
      lp.inner_eq_tsum,lp.inner_eq_tsum]
    exact tsum_congr fun i => Q.adjoint_inner_left _ _
  rw [← act_inner,hq,act_commutes,act_commutes,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp only [apply_amp,hp.inner_left_eq_inner_right]
  exact congrArg (inner ℂ _) (DFunLike.congr_fun hh _)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {I J H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : System} {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℝ A] (C : Chart X A) (U : Regular X H)
    (V : H ≃ₗᵢ[ℂ] Tensor I C.Space)

def reset : Tensor I ℂ →ₗᵢ[ℂ] H :=
  V.symm.toLinearIsometry.comp (embedVac I (C.ket_self 0))

omit [CompleteSpace H] [FiniteDimensional ℝ A] in
lemma reset_basis [DecidableEq I] (i : I) :
    reset C V (incl i 1) = V.symm (incl i (C.ket 0)) := by
  exact congrArg V.symm (place_single _ _)

theorem reset_commuting (hv : Multiplicity C U V) (b : HilbertBasis J ℂ C.Space)
    {Q : Op H} (hq : OneWay.Commutes U Q) :
    Tensor.act b (compress (reset C V) Q) = compress V.symm.toLinearIsometry Q := by
  classical
  let D := compress V.symm.toLinearIsometry Q
  let S := compress (reset C V) Q
  apply ext_single
  intro i v
  apply Tensor.ext
  intro j
  rw [commutant_blocks C D (lift_commutes C U V hv _ hq),act_incl]
  congr 1
  have he : S (incl i 1) j = ⟪incl j 1,S (incl i 1)⟫_ℂ := by
    rw [incl_apply j,lp.inner_single_left]
    simp [RCLike.inner_apply]
  rw [show compress (reset C V) Q (incl i 1) j = _ from he]
  unfold S D
  rw [compress_inner,reset_basis,reset_basis]
  refine (compress_inner V.symm.toLinearIsometry Q (incl j (C.ket 0))
    (incl i (C.ket 0))).symm.trans ?_
  rw [incl_apply j,lp.inner_single_left]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {I J H K T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ} [MeasurableSpace T]
    {X : System} {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℝ A] (C : Chart X A) (U : Regular X H)
    (V : H ≃ₗᵢ[ℂ] Tensor I C.Space) (b : HilbertBasis J ℂ C.Space)
    (M : Instrument C.Space K d T) (v : H)

def outcome (i : Fin d) (s : Set T) : Trace H :=
  post b V (reset C V) (M.branch i s).test v

omit [FiniteDimensional ℝ A] in
lemma outcome_eval (B : Op H) (i : Fin d) (s : Set T) :
    (outcome C V b M v i s).val B =
      tr ((M.branch i s).T (dyad (Tensor.act b (compress (reset C V) B).adjoint (V v)) (V v))) := by
  rw [outcome,post_eval,Operation.test_eval]

omit [FiniteDimensional ℝ A] in
lemma outcome_additive (i : Fin d) (B : Op H) :
    Series fun s => (outcome C V b M v i s).val B := by
  simp_rw [outcome_eval]
  exact M.additive i _ 1

theorem outcome_law (hv : Multiplicity C U V) {Q : Op H} (hq : OneWay.Commutes U Q)
    (i : Fin d) (s : Set T) : (outcome C V b M v i s).val Q =
    tr ((M.branch i s).T (dyad (V (Q.adjoint v)) (V v))) := by
  rw [outcome_eval]
  have he : Tensor.act b (compress (reset C V) Q).adjoint (V v) = V (Q.adjoint v) := by
    apply ext_inner_right ℂ
    intro y
    have ha (B : Op (Tensor I ℂ)) :
        ⟪Tensor.act b B.adjoint (V v),y⟫_ℂ = ⟪V v,Tensor.act b B y⟫_ℂ := by
      rw [← (rotate b I).inner_map_map (Tensor.act _ _ _) y,rotate_act,act_inner,
        lp.inner_eq_tsum,lp.inner_eq_tsum]
      exact tsum_congr fun i => B.adjoint_inner_left _ _
    rw [ha,reset_commuting C U V hv b hq,compress_equiv,
      LinearIsometryEquiv.symm_symm,V.inner_map_map]
    obtain ⟨z,rfl⟩ := V.surjective y
    rw [V.symm_apply_apply,V.inner_map_map,Q.adjoint_inner_left]
  rw [he]

theorem outcome_total (hv : Multiplicity C U V) {Q : Op H} (hq : OneWay.Commutes U Q) :
    ∑ i, (outcome C V b M v i Set.univ).val Q = ⟪v,Q v⟫_ℂ := by
  simp_rw [outcome_law C U V b M v hv hq]
  rw [M.tp,tr_dyad,V.inner_map_map,Q.adjoint_inner_left]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor Matrix
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {H K T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ} [MeasurableSpace T]

structure POVM (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (d : ℕ) (T : Type) [MeasurableSpace T] where
  ask : T → Fin d → Effect H
  total : ∀ t (ρ : Trace H), ∑ j, ρ.val (ask t j).val = tr ρ
  weak : ∀ x j, Measurable fun t => (⟪x,(ask t j).val x⟫_ℂ).re

def ofOperations [CompleteSpace H] (S : T → Fin d → Operation H K)
    (ht : ∀ t ρ, ∑ j, tr ((S t j).T ρ) = tr ρ)
    (hm : ∀ ρ j, Measurable fun t => (tr ((S t j).T ρ)).re) : POVM H d T where
  ask t j := (S t j).test
  total t ρ := by simp_rw [← Operation.test_eval]; exact ht t ρ
  weak x j := measure_eq (hm (pure x x) j) fun t => by rw [Operation.test_eval,pure_eval]

namespace POVM
variable (P : POVM H d T)

def diagonal (t : T) : Trace H →ₗ[ℂ] Mat (Fin d) where
  toFun ρ := Matrix.diagonal (fun j => ρ.val (P.ask t j).val)
  map_add' ρ σ := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' c ρ := by ext i j; by_cases h : i = j <;> simp [h]

lemma diag (ρ : Trace H) (t : T) (i : Fin d) :
    P.diagonal t ρ i i = ρ.val (P.ask t i).val := Matrix.diagonal_apply_eq _ _

lemma diagonal_cp {L : Type} [Fintype L] (ρ : L → L → Trace H) (hp : PositiveBlock ρ) (t : T) :
    (Matrix.of fun i j : L × Fin d => P.diagonal t (ρ j.1 i.1) i.2 j.2).PosSemidef := by
  obtain ⟨I,v,hv⟩ := hp
  let A (k) := amplify I (P.ask t k).val
  have ha (k) : (A k).IsPositive := amplify_positive _ (P.ask t k).property.1
  have hm (k) : (Matrix.of fun i j : L × Fin d =>
      if i.2 = k then if j.2 = k then ⟪v i.1,A k (v j.1)⟫_ℂ else 0 else 0).PosSemidef := by
    convert positive_kernel (ha k) (fun i : L × Fin d => if i.2 = k then v i.1 else 0) using 1
    ext i j
    by_cases h : i.2 = k <;> by_cases g : j.2 = k <;> simp [h,g]
  have he : (Matrix.of fun i j : L × Fin d => P.diagonal t (ρ j.1 i.1) i.2 j.2) =
      (∑ k, Matrix.of fun i j : L × Fin d =>
        if i.2 = k then if j.2 = k then ⟪v i.1,A k (v j.1)⟫_ℂ else 0 else 0)ᵀ := by
    ext i j
    simp only [transpose_apply,Matrix.sum_apply,of_apply,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,hv,diagonal,LinearMap.coe_mk,AddHom.coe_mk,Matrix.diagonal_apply]
    split
    next h => rw [h]; rfl
    · rfl
  rw [he]
  exact (Matrix.posSemidef_sum _ (fun k _ => hm k)).transpose

def readout (t : T) : Readout H (Fin d) where
  D := P.diagonal t
  tp ρ := by simp_rw [diag]; exact P.total t ρ
  cp ρ h := P.diagonal_cp ρ h t

end POVM
end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {I H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X Y : System} {A : Type} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [FiniteDimensional ℝ A] {d : ℕ} [MeasurableSpace T]

theorem scalar_bochner (C : Chart X A) (f : X.V → ℂ) :
    OneWay.PositiveState X f ↔ ∃ ρ : Trace C.Space, Positive ρ ∧ C.symbol ρ = f := by
  constructor
  · intro hp
    obtain ⟨ρ,⟨⟨I,v,hv⟩,he⟩,_⟩ := (matrix_trace_bochner C _).mp hp
    exact ⟨ρ () (),⟨I,v (),hv () ()⟩,congrFun (congrFun he ()) ()⟩
  rintro ⟨ρ,⟨I,v,rfl⟩,rfl⟩
  exact C.normal (ρ := fun _ _ : Unit => dyad v v) ⟨I,fun _ => v,fun _ _ => rfl⟩

theorem fixed_measurable (P : POVM H d T) {ρ : Trace H} (hp : Positive ρ) (j : Fin d) :
    Measurable fun t => (ρ.val (P.ask t j).val).re := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨U,hc,hu⟩ := basis_support b hp
  let := hc.to_subtype
  have hh : Measurable fun t => ρ.val (P.ask t j).val := by
    have hw : Weak (fun t => (P.ask t j).val) :=
      weak_of_symm (fun t => (P.ask t j).property.1) fun x => P.weak x j
    simp_rw [fun t => hu.pair_formula b U hp (P.ask t j).val]
    exact Measurable.tsum fun _ => Measurable.tsum fun _ => (hw _ _).mul measurable_const
  exact Complex.continuous_re.measurable.comp hh

theorem receiver (D : Chart Y A) (P : POVM D.Space d T) :
    ∃ B : OneWay.Receiver Y (Fin d) T, ∀ t (ρ : Trace D.Space) i,
      (B.read t).read (D.symbol ρ) i i = ρ.val (P.ask t i).val := by
  choose S hS using fun t => decoder_of_readout D (P.readout t)
  have he (t) (ρ : Trace D.Space) (i) :
      (S t).read (D.symbol ρ) i i = ρ.val (P.ask t i).val :=
    (hS t ρ i i).trans (P.diag ρ t i)
  refine ⟨⟨S,?_⟩,he⟩
  intro f hf j
  obtain ⟨ρ,hp,rfl⟩ := (scalar_bochner D f).mp hf
  simp_rw [he]
  exact fixed_measurable P hp j

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {I H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X Y : System} {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℝ A] {d : ℕ} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    (D : Chart Y A) {R : Regular (X.prod Y) H} {v : H}
    (V : H ≃ₗᵢ[ℂ] Tensor I D.Space) (P : POVM D.Space d T)
    (σ : Fin d → T → Trace H)

def success (μ : Measure T) :=
  ∑ i, ∫ t, (((marginal V.toLinearIsometry).T (σ i t)).val (P.ask t i).val).re ∂μ

theorem receiver_success (hv : Multiplicity D R.right V) (A : Ensemble R.left v d μ) :
    ∃ B : OneWay.Receiver Y (Fin d) T,
      A.register.success B = success D V P A.state μ := by
  obtain ⟨B,hB⟩ := receiver D P
  have he (x : H) : OneWay.received R x = D.symbol (dyad (V x) (V x)) := by
    funext y
    rw [OneWay.received,D.symbol_dyad,← hv,V.inner_map_map]
  refine ⟨B,?_⟩
  unfold OneWay.Register.success success
  change ∑ i, ∫ t, expect (A.state i t) (B.correct R i t) ∂μ = _
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [marginal_eval]
  apply expect_eval ((A.law i).pos t)
  intro x
  rw [OneWay.Receiver.correct,OneWay.prob,he,hB,compress_inner]
  rfl

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {I H K T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ} [MeasurableSpace T]
    {X : System} {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℝ A] (C : Chart X A) (U : Regular X H)
    (V : H ≃ₗᵢ[ℂ] Tensor I C.Space) (M : Instrument C.Space K d T) (v : H)

/-- The Born law of each key and transcript event, with an arbitrary bounded
observable on all other systems. The trace-class representatives need only
agree on the commutant of the sender. -/
structure Outcomes (μ : Measure T) (σ : Fin d → T → Trace H) : Prop where
  distributed : ∀ i, Distributed (σ i)
  born : ∀ i Q, OneWay.Commutes U Q →
    RN μ (fun s => tr ((M.branch i s).T (dyad (V (Q.adjoint v)) (V v))))
      (fun t => (σ i t).val Q)

theorem outcomes (hv : Multiplicity C U V) (h : ‖v‖ = 1) :
    ∃ (μ : Measure T) (σ : Fin d → T → Trace H), IsProbabilityMeasure μ ∧
      Outcomes C U V M v μ σ ∧ ∀ s, MeasurableSet s → μ.real s =
        ∑ i, (tr ((M.branch i s).T (dyad (V v) (V v)))).re := by
  obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ C.Space
  let ρ := outcome C V b M v
  obtain ⟨μ,hμ,hm,he⟩ := common_measure ρ (fun i s _ => post_positive _ _ _ _ _)
    (outcome_additive C V b M v)
  let : IsFiniteMeasure μ := hμ
  have hq : OneWay.Commutes U 1 := fun _ _ => rfl
  have ht : μ.real Set.univ = 1 := by
    rw [he _ MeasurableSet.univ,← Complex.re_sum]
    change (∑ i, (outcome C V b M v i Set.univ).val 1).re = _
    rw [outcome_total C U V b M v hv hq,one_apply_eq_self,ip_square,Complex.ofReal_re,h,one_pow]
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),← measureReal_def,ht,ENNReal.ofReal_one]
  obtain ⟨P,hP⟩ := ensemble ρ hm (fun Q hQ => outcome_total C U V b M v hv hQ)
  refine ⟨μ,P.state,hprob,⟨P.law,?_⟩,?_⟩
  · intro i Q hQ
    simp_rw [← outcome_law C U V b M v hv hQ]
    exact hP i Q
  intro s hs
  rw [he s hs]
  apply Finset.sum_congr rfl
  intro i _
  change ((outcome C V b M v i s).val 1).re = _
  rw [outcome_law C U V b M v hv hq,ContinuousLinearMap.adjoint_one,one_apply_eq_self]

namespace Outcomes
variable {C U V M v} {μ : Measure T} [IsFiniteMeasure μ] {σ : Fin d → T → Trace H}

def toEnsemble (h : Outcomes C U V M v μ σ) : Ensemble U v d μ where
  state := σ
  law := h.distributed
  unchanged Q hQ := by
    rw [← Q.adjoint_inner_left,← V.inner_map_map,← tr_dyad,← M.tp,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he := h.born i Q hQ
    have hl := he.integral _ MeasurableSet.univ
    rw [MeasureTheory.setIntegral_univ] at hl
    exact (Complex.reCLM.integral_comp_comm he.integrable).trans (congrArg Complex.re hl)

end Outcomes
end GaussianActivation.Oscillator

end
