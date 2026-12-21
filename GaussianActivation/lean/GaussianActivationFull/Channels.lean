module

public import GaussianActivationFull.Trace

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {I L B : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma dyad_add (u v w : Tensor I H) : dyad u (v+w) = dyad u v + dyad u w := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  change ⟪u,amplify I B (v+w)⟫_ℂ = ⟪u,amplify I B v⟫_ℂ + ⟪u,amplify I B w⟫_ℂ
  rw [map_add,inner_add_right]

lemma dyad_scale (u v : Tensor I H) (c : ℂ) : dyad u (c • v) = c • dyad u v :=
  Subtype.ext (pair_scale u v c)

lemma dyad_zero (u : Tensor I H) : dyad u 0 = 0 := by
  simpa using dyad_scale u u 0

/-- Conventional Schrödinger readout. The output matrix is in ordinary
row-column order. Only positivity on finite matrix extensions is required. -/
structure Readout (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Type) [Fintype B] where
  D : Trace H →ₗ[ℂ] Mat B
  tp : ∀ ρ, ∑ i, D ρ i i = tr ρ
  cp : ∀ {L : Type} [Fintype L] (ρ : L → L → Trace H), PositiveBlock ρ →
    (Matrix.of fun i j : L × B => D (ρ j.1 i.1) i.2 j.2).PosSemidef

namespace Readout
variable [Fintype B] (R : Readout H B)

theorem array_pos [Fintype L] (ρ : L → L → Trace H) (h : PositiveBlock ρ) :
    (Matrix.of fun i j : L × B => R.D (ρ i.1 j.1) j.2 i.2).PosSemidef :=
  (R.cp ρ h).transpose

theorem kernel (I : Type) :
    PositiveKernel (fun i j : Tensor I H × B => R.D (dyad i.1 j.1) j.2 i.2) := by
  intro L _ v
  let ρ (i j : L) := dyad (v i).1 (v j).1
  exact (R.array_pos ρ ⟨I,fun i => (v i).1,fun _ _ => rfl⟩).submatrix
    (fun i => (i,(v i).2))

theorem bound (u v : Tensor I H) (b c : B) :
    ‖R.D (dyad u v) c b‖ ≤ ‖u‖ * ‖v‖ := by
  let k := fun i j : Tensor I H × B => R.D (dyad i.1 j.1) j.2 i.2
  let : Fact (PositiveKernel k) := ⟨R.kernel I⟩
  let a := PositiveKernel.ray k
  have hn (w : Tensor I H) (i : B) : ‖a (w,i)‖ ≤ ‖w‖ := by
    have he : ∑ j, ‖a (w,j)‖^2 = ‖w‖^2 := by
      have h := R.tp (dyad w w)
      have e (j : B) : R.D (dyad w w) j j = (↑(‖a (w,j)‖ ^2) : ℂ) := by
        rw [← ip_square]
        exact (PositiveKernel.ray_ip (g := k) (w,j) (w,j)).symm
      simp_rw [e,tr_dyad,ip_square] at h
      exact_mod_cast h
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← he]
    exact Finset.single_le_sum (f := fun j => ‖a (w,j)‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  change ‖k (u,b) (v,c)‖ ≤ _
  rw [← PositiveKernel.ray_ip (g := k)]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (hn _ _) (hn _ _) (norm_nonneg _) (norm_nonneg _))

def entry (u : Tensor I H) (b c : B) : Tensor I H →L[ℂ] ℂ :=
  LinearMap.mkContinuous {
    toFun := fun v => R.D (dyad u v) c b
    map_add' := by intro v w; rw [dyad_add,map_add,Matrix.add_apply]
    map_smul' := by intro a v; rw [dyad_scale,map_smul,Matrix.smul_apply]; rfl }
    ‖u‖ (fun v => R.bound u v b c)

end Readout
end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

variable {Z H : Type} [PseudoMetricSpace Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : Z → H)

def continuousTests : Submodule ℂ H where
  carrier := {w | Continuous fun z => ⟪w,v z⟫_ℂ}
  zero_mem' := by simp; exact continuous_const
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq,inner_add_left] at *
    exact ha.add hb
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq,inner_smul_left] at *
    exact continuous_const.mul ha

theorem continuousTests_closed (r : ℝ) (hv : ∀ z, ‖v z‖ ≤ r) :
    IsClosed (continuousTests v : Set H) := by
  refine isClosed_of_closure_subset (fun w hw => ?_)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hr := (norm_nonneg _).trans (hv x)
  obtain ⟨a,ha,hs⟩ := Metric.mem_closure_iff.mp hw (ε/3/(r+1)) (by positivity)
  have hb (z : Z) : dist ⟪w,v z⟫_ℂ ⟪a,v z⟫_ℂ < ε/3 := by
    rw [dist_eq_norm,← inner_sub_left]
    rw [dist_eq_norm,lt_div_iff₀ (by positivity : 0 < r+1)] at hs
    exact (norm_inner_le_norm _ _).trans_lt ((mul_le_mul_of_nonneg_left
      ((hv z).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)).trans_lt hs)
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (show Continuous fun z => ⟪a,v z⟫_ℂ from ha).continuousAt (ε/3) (by positivity)
  refine ⟨δ,hδ,fun z hz => ?_⟩
  have e := dist_triangle ⟪w,v z⟫_ℂ ⟪a,v z⟫_ℂ ⟪w,v x⟫_ℂ
  have e' := dist_triangle ⟪a,v z⟫_ℂ ⟪a,v x⟫_ℂ ⟪w,v x⟫_ℂ
  rw [dist_comm ⟪a,v x⟫_ℂ ⟪w,v x⟫_ℂ] at e'
  linarith only [e,e',hb z,hb x,h hz]

variable {X : System} {A I B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℝ A] (C : Chart X A)

/-- On a bounded family with one fixed purification column, pointwise
continuity of Weyl coefficients suffices for continuity after *every*
finite-output channel. No topology is imposed on the retained multiplier. -/
theorem readout_continuity [Fintype B] (R : Readout C.Space B)
    (u : Tensor I C.Space) (v : Z → Tensor I C.Space)
    (r : ℝ) (hv : ∀ z, ‖v z‖ ≤ r)
    (h : ∀ x, Continuous fun z => C.symbol (dyad u (v z)) x) (b c : B) :
    Continuous fun z => R.D (dyad u (v z)) c b := by
  let K := continuousTests v
  let : CompleteSpace K := (continuousTests_closed v r hv).completeSpace_coe
  let w := (toDual ℂ (Tensor I C.Space)).symm (R.entry u b c)
  have hw (t : Tensor I C.Space) : ⟪w,t⟫_ℂ = R.D (dyad u t) c b := toDual_symm_apply
  have hm : w ∈ K := by
    rw [← K.orthogonal_orthogonal]
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro t ht
    have ht' : dyad u t = 0 := by
      apply C.injective
      rw [map_zero]
      funext x
      rw [C.symbol_dyad,weyl_adjoint (lifts I C.weyl) C.law]
      apply (Submodule.mem_orthogonal _ _).mp ht
      change Continuous fun z => ⟪(lifts I C.weyl).W (-x) u,v z⟫_ℂ
      simp_rw [← weyl_adjoint (lifts I C.weyl) C.law x]
      exact h x
    rw [hw,ht',map_zero]
    rfl
  change Continuous fun z => ⟪w,v z⟫_ℂ at hm
  simpa only [hw] using hm

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix
open scoped InnerProductSpace ComplexConjugate

variable {X Z : System} {A L B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (C : Chart X A)

def tagged (Z X : System) (f : Family (Z.prod X) L) : Family X (L × Z.V) :=
  fun i j y => Z.phase i.2 j.2 * f i.1 j.1 (j.2-i.2,y)

theorem tagged_normal {f : Family (Z.prod X) L} (hf : Normal (Z.prod X) f) :
    Normal X (tagged Z X f) := by
  refine ⟨fun i j => continuous_const.mul ((hf.cont _ _).comp
    (continuous_const.prodMk continuous_id)),?_⟩
  intro I _ a y
  convert hf.pos (fun i => (a i).1) (fun i => ((a i).2,y i)) using 1
  ext i j
  simp only [tagged,Matrix.of_apply,System.prod]
  rw [← mul_assoc,mul_comm (X.phase _ _)]
  rfl

variable [Fintype B]

def Agrees (R : Readout C.Space B) (S : (X.V → ℂ) →ₗ[ℂ] Mat B) : Prop :=
  ∀ ρ b c, S (C.symbol ρ) b c = R.D ρ c b

variable [FiniteDimensional ℝ A] {R : Readout C.Space B} {S : (X.V → ℂ) →ₗ[ℂ] Mat B}

theorem retained_cp (hS : Agrees C R S)
    (f : Family (Z.prod X) L) (hf : Normal (Z.prod X) f) :
    Normal Z (liftRead Z X S f) := by
  unfold Agrees at hS
  obtain ⟨ρ,⟨⟨I,v,hv⟩,he⟩,_⟩ := (matrix_trace_bochner C _).mp (tagged_normal hf)
  have hs (i j : L × Z.V) : C.symbol (dyad (v i) (v j)) =
      Z.phase i.2 j.2 • (fun x => f i.1 j.1 (j.2-i.2,x)) := by
    rw [← hv]
    exact congrFun (congrFun he i) j
  constructor
  · rintro ⟨i,b⟩ ⟨j,c⟩
    let u := v (i,0)
    let w (z : Z.V) := (Z.phase 0 z)⁻¹ • v (j,z)
    have hw (z : Z.V) : ‖w z‖ ≤ ‖v (j,0)‖ := by
      have hm (z : Z.V) : (↑(‖v (j,z)‖^2) : ℂ) = f j j (0,0) := by
        have ha := congrFun (hs (j,z) (j,z)) 0
        simpa only [Chart.symbol_zero,tr_dyad,ip_square,Pi.smul_apply,Z.diag,one_smul,sub_self]
          using ha
      unfold w
      rw [norm_smul,norm_inv,Z.unit_phase,inv_one,one_mul]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      exact (Complex.ofReal_injective ((hm z).trans (hm 0).symm)).le
    have hk (z : Z.V) : C.symbol (dyad u (w z)) = (fun x => f i j (z,x)) := by
      have hn : Z.phase 0 z ≠ 0 := norm_ne_zero_iff.mp (by rw [Z.unit_phase]; exact one_ne_zero)
      unfold u w
      rw [dyad_scale,map_smul,hs]
      simp only [sub_zero,inv_smul_smul₀ hn]
    change Continuous fun z => S (fun x => f i j (z,x)) b c
    simp_rw [← hk,hS]
    apply readout_continuity C R u w _ hw
    intro x
    simp_rw [hk]
    exact (hf.cont i j).comp (continuous_id.prodMk continuous_const)
  · intro T _ a z
    let t (i : T) := ((a i).1,z i)
    let g := fun i j => dyad (v (t i)) (v (t j))
    have hp := R.array_pos g ⟨I,v ∘ t,fun _ _ => rfl⟩
    convert hp.submatrix (fun i => (i,(a i).2)) using 1
    ext i j
    simp only [Matrix.of_apply,Matrix.submatrix_apply,liftRead,g,← hS,hs,map_smul,Matrix.smul_apply,
      smul_eq_mul,t]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {X : System} {A L B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (C : Chart X A)

def pure {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) : Trace H :=
  dyad (incl () u) (incl () v)

lemma pure_eval {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H)
    (D : Op H) : (pure u v).val D = ⟪u,D v⟫_ℂ := by
  change ⟪incl () u,amplify Unit D (incl () v)⟫_ℂ = _
  rw [incl_apply,lp.inner_single_left,apply_amp,incl_apply,lp.single_apply_self]

lemma pure_tr {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) :
    tr (pure u v) = ⟪u,v⟫_ℂ := pure_eval _ _ 1

def Chart.vacuum := pure (C.ket 0) (C.ket 0)

lemma Chart.tr_vacuum : tr C.vacuum = 1 := (pure_tr _ _).trans (C.ket_self _)

def traceMap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Trace H →ₗ[ℂ] ℂ where
  toFun := tr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


variable [Fintype B] [FiniteDimensional ℝ A]

theorem trace_retraction :
    ∃ P : (X.V → ℂ) →ₗ[ℂ] Trace C.Space,
      (∀ ρ, P (C.symbol ρ) = ρ) ∧ (∀ f, tr (P f) = f 0) := by
  obtain ⟨Q,hQ⟩ := C.symbol.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr C.injective)
  let e : (X.V → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0 - traceMap.comp Q
  let P := Q + e.smulRight C.vacuum
  have hp (f) : P f = Q f + (f 0 - traceMap (Q f)) • C.vacuum := rfl
  refine ⟨P,?_,?_⟩
  · intro ρ
    have he : Q (C.symbol ρ) = ρ := DFunLike.congr_fun hQ ρ
    rw [hp,he,C.symbol_zero,show traceMap ρ = tr ρ from rfl,sub_self,zero_smul,add_zero]
  · intro f
    change traceMap (P f) = _
    rw [hp,map_add,map_smul,show traceMap C.vacuum = 1 from C.tr_vacuum,smul_eq_mul,mul_one]
    ring

/-- Every ordinary CP trace-preserving map to a finite matrix algebra
gives a decoder with the full retained-system test of the capacity theorem. -/
theorem decoder_of_readout (R : Readout C.Space B) :
    ∃ S : Decoder X B, Agrees C R S.read := by
  obtain ⟨P,hP,ht⟩ := trace_retraction C
  let E : (X.V → ℂ) →ₗ[ℂ] Mat B := {
    toFun := fun f => (R.D (P f))ᵀ
    map_add' := fun _ _ => by rw [map_add,map_add,transpose_add]
    map_smul' := fun _ _ => by rw [map_smul,map_smul,transpose_smul]; rfl }
  have hE : Agrees C R E := by
    intro ρ b c
    change R.D (P (C.symbol ρ)) c b = _
    rw [hP]
  exact ⟨⟨E,fun f => (R.tp (P f)).trans (ht f),fun _ h => retained_cp C hE _ h⟩,hE⟩

omit [FiniteDimensional ℝ A] in
def readout (S : Decoder X B) : Readout C.Space B where
  D := {
    toFun := fun ρ => (S.read (C.symbol ρ))ᵀ
    map_add' := fun _ _ => by rw [map_add,map_add,transpose_add]
    map_smul' := fun _ _ => by rw [map_smul,map_smul,transpose_smul]; rfl }
  tp ρ := (S.tp _).trans (C.symbol_zero ρ)
  cp ρ h := (S.pos (C.normal h)).transpose

omit [FiniteDimensional ℝ A] in
theorem readout_of_decoder (S : Decoder X B) : Agrees C (readout C S) S.read :=
  fun _ _ _ => rfl

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {H A L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype L]

structure Encoder (H L : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype L] where
  E : Mat L →ₗ[ℂ] Trace H
  tp : ∀ M, tr (E M) = ∑ i, M i i
  cp : ∀ {J : Type} [Fintype J] (M : Mat (J × L)), M.PosSemidef →
    PositiveBlock (fun i j => E (M.submatrix (Prod.mk j) (Prod.mk i)))

variable [DecidableEq L]

def units (E : Mat L →ₗ[ℂ] Trace H) (i j : L) := E (single j i 1)

lemma encoder_units (E : Encoder H L) : PositiveBlock (units E.E) := by
  let a := fun p : L × L => (1 : Mat L) p.1 p.2
  have h := E.cp _ (psd_rank a)
  convert h using 1
  funext i j
  unfold units
  apply congrArg E.E
  ext k m
  simp [Matrix.single_apply,Matrix.one_apply,a,eq_comm,ite_and]
  split_ifs <;> rfl

lemma encoder_tp (E : Encoder H L) (i j : L) : tr (units E.E i j) = (1 : Mat L) i j := by
  rw [units,E.tp]
  simp [Matrix.single_apply,Matrix.one_apply,ite_and]

def from_units (ρ : L → L → Trace H) : Mat L →ₗ[ℂ] Trace H where
  toFun M := ∑ i, ∑ j, M j i • ρ i j
  map_add' M N := by simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]

lemma units_apply (ρ : L → L → Trace H) : units (from_units ρ) = ρ := by
  funext i j
  change (∑ a, ∑ b, (single j i (1:ℂ)) b a • ρ a b) = _
  simp [Matrix.single_apply,ite_and,ite_smul]

lemma from_units_tp {ρ : L → L → Trace H} (h : ∀ i j, tr (ρ i j) = (1 : Mat L) i j) (M : Mat L) :
    tr (from_units ρ M) = ∑ i, M i i := by
  change traceMap (∑ i, ∑ j, M j i • ρ i j) = _
  simp only [map_sum,map_smul,show ∀ i j, traceMap (ρ i j) = _ from h,smul_eq_mul,Matrix.one_apply]
  simp

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {X : System} {A L J : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (C : Chart X A) [FiniteDimensional ℝ A]

theorem symbols_iff (ρ : L → L → Trace C.Space) :
    Normal X (C.symbols ρ) ↔ PositiveBlock ρ := by
  refine ⟨fun h => ?_,C.normal⟩
  obtain ⟨σ,⟨hp,he⟩,_⟩ := (matrix_trace_bochner C _).mp h
  have hs : σ = ρ := funext fun i => funext fun j =>
    C.injective (congrFun (congrFun he i) j)
  rwa [← hs]

variable [Fintype L]

theorem from_units_cp [Fintype J] {ρ : L → L → Trace C.Space} (h : PositiveBlock ρ)
    (M : Mat (J × L)) (hM : M.PosSemidef) :
    PositiveBlock (fun i j => from_units ρ (M.submatrix (Prod.mk j) (Prod.mk i))) := by
  obtain ⟨K,hK⟩ := factor hM.transpose
  let B (k : J × L) := Matrix.of fun (l : L) (i : J) => K k (i,l)
  apply (symbols_iff C _).mp
  convert Boson.Normal.sum (fun k => (C.normal h).prepare (B k)) using 1
  funext i j x
  change C.symbol (∑ l, ∑ m, M (j,m) (i,l) • ρ l m) x = _
  have he (l m : L) : M (j,m) (i,l) = ∑ k, star (B k l i) * B k m j :=
    congrArg (fun T => T (i,l) (j,m)) hK
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    he,Boson.prepare,Chart.symbols,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun (k : J × L) (l : L) => ∑ m, _)]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]

variable [DecidableEq L]

theorem encoder_equivalence (f : Family X L) :
    Normal X f ∧ (∀ i j, f i j 0 = (1 : Mat L) i j) ↔
    ∃ E : Encoder C.Space L, C.symbols (units E.E) = f := by
  constructor
  · rintro ⟨hp,ht⟩
    obtain ⟨ρ,⟨hρ,he⟩,_⟩ := (matrix_trace_bochner C _).mp hp
    have hu (i j) : tr (ρ i j) = (1 : Mat L) i j := by
      rw [← C.symbol_zero,← ht]
      exact congrFun (congrFun (congrFun he i) j) 0
    exact ⟨⟨from_units ρ,from_units_tp hu,from_units_cp C hρ⟩,by
      change C.symbols (units (from_units ρ)) = _
      rw [units_apply,he]⟩
  · rintro ⟨E,rfl⟩
    exact ⟨C.normal (encoder_units E),fun i j =>
      (C.symbol_zero _).trans (encoder_tp E i j)⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexConjugate

variable {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def CP (T : Trace H →ₗ[ℂ] Trace K) : Prop :=
  ∀ {L : Type} [Fintype L] (ρ : L → L → Trace H), PositiveBlock ρ →
    PositiveBlock (fun i j => T (ρ i j))

structure Channel (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  T : Trace H →ₗ[ℂ] Trace K
  tp : ∀ ρ, tr (T ρ) = tr ρ
  cp : CP T

variable {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)


theorem cp_all {T : Trace H →ₗ[ℂ] Trace D.Space} (hT : CP T)
    {ρ : L → L → Trace H} (h : PositiveBlock ρ) :
    PositiveBlock (fun i j => T (ρ i j)) := by
  obtain ⟨I,v,hv⟩ := h
  have hh {J : Type} [Fintype J] (a : J → L) :
      Normal Y (fun i j => D.symbol (T (ρ (a i) (a j)))) :=
    D.normal (hT _ ⟨I,v ∘ a,fun i j => hv _ _⟩)
  apply (symbols_iff D _).mp
  constructor
  · intro i j
    exact (hh (fun b : Bool => if b then i else j)).cont true false
  · intro J _ a y
    exact (hh a).pos id y

def IsAction (N : Wire X Y) (T : Trace C.Space →ₗ[ℂ] Trace D.Space) : Prop :=
  ∀ ρ, D.symbol (T ρ) = N.act (C.symbol ρ)

def onFunctions (N : Wire X Y) : (X.V → ℂ) →ₗ[ℂ] (Y.V → ℂ) where
  toFun := N.act
  map_add' a b := by funext x; exact mul_add _ _ _
  map_smul' c a := by funext x; exact mul_left_comm _ _ _

theorem mixed {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ρ : Trace F) :
    ∃ σ : Bool → Bool → Trace F, PositiveBlock σ ∧ σ true false = ρ := by
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  let a := fun b : Bool => if b then u else v
  exact ⟨fun i j => dyad (a i) (a j),⟨I,a,fun _ _ => rfl⟩,rfl⟩

omit [FiniteDimensional ℝ A] in
theorem channel_exists {N : Wire X Y} (h : N.Valid) :
    ∃! T : Channel C.Space D.Space, IsAction C D N T.T := by
  obtain ⟨P,hP,_⟩ := trace_retraction D
  let T := P.comp ((onFunctions N).comp C.symbol)
  have ha : IsAction C D N T := by
    intro ρ
    obtain ⟨σ,hσ,rfl⟩ := mixed ρ
    obtain ⟨ω,⟨_,he⟩,_⟩ := (matrix_trace_bochner D _).mp (h.apply (C.normal hσ))
    have hh : D.symbol (ω true false) = N.act (C.symbol (σ true false)) :=
      congrFun (congrFun he true) false
    change D.symbol (P (N.act (C.symbol (σ true false)))) = _
    rw [← hh,hP]
  have hp : CP T := by
    intro J _ ρ hρ
    apply (symbols_iff D _).mp
    have he : D.symbols (fun i j => T (ρ i j)) = N.run (C.symbols ρ) :=
      funext fun i => funext fun j => ha _
    rw [he]
    exact h.apply (C.normal hρ)
  have ht (ρ) : tr (T ρ) = tr ρ := by rw [← D.symbol_zero,ha,h.unital,C.symbol_zero]
  refine ⟨⟨T,ht,hp⟩,ha,?_⟩
  rintro ⟨S,hS,hc⟩ he
  have he' : S = T := LinearMap.ext fun ρ => D.injective ((he ρ).trans (ha ρ).symm)
  subst S
  rfl

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)

def Preserves (N : Wire X Y) : Prop :=
  ∀ {L : Type} [Fintype L] (f : Family X L), Normal X f → Normal Y (N.run f)

omit [FiniteDimensional ℝ B] in
theorem preserves_of_channel {N : Wire X Y} {T : Channel C.Space D.Space}
    (h : IsAction C D N T.T) : Preserves N := by
  intro L _ f hf
  obtain ⟨ρ,⟨hp,rfl⟩,_⟩ := (matrix_trace_bochner C _).mp hf
  have he : N.run (C.symbols ρ) = D.symbols (fun i j => T.T (ρ i j)) :=
    funext fun i => funext fun j => (h _).symm
  rw [he]
  exact D.normal (T.cp ρ hp)

def residual (N : Wire X Y) : System where
  V := Y.V
  phase x y := Y.phase x y * X.phase (N.gain y) (N.gain x)
  diag x := by rw [Y.diag,X.diag,one_mul]
  unit_phase x y := by rw [norm_mul,X.unit_phase,Y.unit_phase,one_mul]
  Axis := Y.Axis
  line := Y.line

omit [FiniteDimensional ℝ A] in
lemma cancel (a b : X.V) :
    ⟪C.weyl.W (-a) (C.ket 0),C.weyl.W (b-a) (C.weyl.W (-b) (C.ket 0))⟫_ℂ =
      X.phase b a := by
  have hs : X.phase (-b) (b-a) = X.phase b a := by
    have hp := C.law.left b (-b) (b-a)
    rw [add_neg_cancel,C.law.left_zero] at hp
    have he : X.phase (b-a) b = X.phase b a := by
      have hq := C.law.left (b-a) a b
      rw [sub_add_cancel,X.diag] at hq
      exact mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [X.unit_phase]; exact one_ne_zero))
        (hq.symm.trans (C.law.collapse b a).symm)
    apply mul_left_cancel₀ (show X.phase b (b-a) ≠ 0 from norm_ne_zero_iff.mp (by rw [X.unit_phase]; exact one_ne_zero))
    exact
      (hp.symm.trans ((C.law.collapse b (b-a)).symm.trans (by rw [he])))
  rw [Regular.mul,show b-a + -b = -a by abel,inner_smul_right,LinearIsometry.inner_map_map,
    C.ket_self,mul_one,hs]

omit [FiniteDimensional ℝ A] in
/-- Necessity of positive residual noise. The labels are counter-displaced
input vectors, so no regularity or nonsingularity of a noise square root is needed. -/
theorem residual_normal (C : Chart X A) {N : Wire X Y} (h : Preserves N)
    (hd : ∀ x y, N.gain (x-y) = N.gain x - N.gain y)
    (hc : Continuous N.gain) :
    Normal (residual N) (fun _ _ : Unit => N.amp) := by
  constructor
  · intro _ _
    have hh := h _ (C.weyl.normal C.law (fun _ : Unit => C.ket 0))
    have hn (y : Y.V) : gaussian (C.test.symm (N.gain y)) ≠ 0 := Complex.exp_ne_zero _
    have he : N.amp = fun y => N.run (fun _ _ : Unit => fun x =>
        ⟪C.ket 0,C.weyl.W x (C.ket 0)⟫_ℂ) () () y / gaussian (C.test.symm (N.gain y)) := by
      funext y
      rw [Wire.run,Wire.act,C.vac_eval,mul_div_cancel_right₀ _ (hn y)]
    change Continuous N.amp
    rw [he]
    apply (hh.cont () ()).div _ hn
    exact (show Continuous (gaussian (A := A)) by unfold gaussian; fun_prop).comp (C.inv.comp hc)
  · intro I _ a y
    change I → Y.V at y
    let v := fun i => C.weyl.W (-N.gain (y i)) (C.ket 0)
    convert (h _ (C.weyl.normal C.law v)).pos id y using 1
    ext i j
    change Y.phase (y i) (y j) * X.phase (N.gain (y j)) (N.gain (y i)) *
      N.amp (y j-y i) = Y.phase (y i) (y j) * (N.amp (y j-y i) *
      ⟪v i,C.weyl.W (N.gain (y j-y i)) (v j)⟫_ℂ)
    unfold v
    rw [hd,cancel C]
    ring

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson OneWay
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {A B I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    [Fintype I] [Fintype J] (N : Gaussian A B) (e : I → A) (u : J → B)

def opposite (X Y : System) (M : Wire X Y) : Wire X Y.opp where
  gain y := M.gain (-y)
  amp y := M.amp (-y)

omit [FiniteDimensional ℝ A] in
theorem cp_necessary (h : Preserves (channel N e u)) : N.CP := by
  have hr := residual_normal (standard e) h (fun x y => map_sub N.M x y)
    N.M.continuous_of_finiteDimensional
  apply OneWay.uncertainty N.G N.d hr (@id B)
  · intro x y
    change Complex.exp (((Form.vacuum A) (N.M (y-x)) (N.M (y-x)) - N.C (y-x) (y-x))/2 + _) =
      Complex.exp (-(N.C.minus N.V) (y-x) (y-x) / 2 + _)
    simp only [Form.minus_apply,Gaussian.V,Form.pull_apply,neg_sub]
    rfl
  · intro x y
    change (modes u).phase x y * Complex.exp (skew N.V y x) = _
    rw [phase_eq N u,← Complex.exp_add]
    congr 1
    simp only [skew,Gaussian.G,Form.minus_apply]
    ring


omit [FiniteDimensional ℝ A] in
theorem ppt_necessary (h : Preserves (opposite _ _ (channel N e u))) : N.PPT := by
  have hr := residual_normal (standard e) h
    (fun x y => by
      change B at x y
      change N.M (-(x-y)) = N.M (-x) - N.M (-y)
      rw [neg_sub,map_sub,map_neg,map_neg,neg_sub_neg])
    (N.M.continuous_of_finiteDimensional.comp continuous_neg)
  apply OneWay.uncertainty N.Gt (-N.d) hr (@id B)
  · intro x y
    change Complex.exp (((Form.vacuum A) (N.M (-(y-x))) (N.M (-(y-x))) -
      N.C (-(y-x)) (-(y-x)))/2 + (N.d (-(y-x)) : ℂ) * Complex.I) =
      Complex.exp (-(N.C.flip.minus N.V) (y-x) (y-x) / 2 + ((-N.d) (y-x) : ℂ) * Complex.I)
    simp only [map_neg,LinearMap.neg_apply,Form.neg_left,Form.neg_right,neg_neg,
      Form.minus_apply,Gaussian.V,Form.pull_apply,Form.flip_apply]
    rw [neg_sub]
  · intro x y
    change (modes u).phase y x * Complex.exp (skew (Form.vacuum A) (N.M (-y)) (N.M (-x))) = _
    rw [phase_eq N u,← Complex.exp_add]
    congr 1
    simp only [skew,Gaussian.Gt,Form.minus_apply,Form.flip_apply,Gaussian.V,Form.pull_apply,
      map_neg,Form.neg_left,Form.neg_right,neg_neg]
    ring

omit [FiniteDimensional ℝ A] in
theorem ppt_valid (h : N.PPT) : (opposite _ _ (channel N e u)).Valid := by
  let M := make (V := B) e (modes u).opp (fun x => -x) N.M N.C.flip N.d
  have he : opposite _ _ (channel N e u) = M := rfl
  rw [he]
  apply make_valid (V := B) _ _ _ _ _ _ continuous_neg _ _ h
  · intro x y
    exact (neg_sub x y).trans (neg_sub_neg _ _).symm
  · exact fun x y => (phase_eq N u y x).trans (congrArg Complex.exp (skew_rev N.C x y).symm)

theorem cp_iff_physical :
    N.CP ↔ ∃ T : Channel (standard e).Space (standard u).Space,
      IsAction (standard e) (standard u) (channel N e u) T.T := by
  exact ⟨fun h => (channel_exists (standard e) (standard u) (valid N e u h)).exists,
    fun ⟨_,h⟩ => cp_necessary N e u (preserves_of_channel _ _ h)⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis J ℂ H)

def mirror (x : H) : H :=
  b.repr.symm ⟨fun j => conj (b.repr x j),Tensor.mem (by
    simp only [RCLike.norm_conj]
    exact (norm_sum (b.repr x)).summable)⟩

lemma mirror_repr (x : H) (j : J) : b.repr (mirror b x) j = conj (b.repr x j) := by
  unfold mirror
  rw [LinearIsometryEquiv.apply_symm_apply]

lemma mirror_inner (x y : H) : ⟪mirror b x,mirror b y⟫_ℂ = ⟪y,x⟫_ℂ := by
  rw [← b.repr.inner_map_map,← b.repr.inner_map_map y x,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [mirror_repr,mirror_repr]
  simp [RCLike.inner_apply,mul_comm]

@[simp] lemma mirror_invol (x : H) : mirror b (mirror b x) = x := by
  apply b.repr.injective
  exact Tensor.ext fun i => by rw [mirror_repr,mirror_repr,Complex.conj_conj]

@[simp] lemma mirror_norm (x : H) : ‖mirror b x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  rw [← ip_square,mirror_inner,ip_square]

lemma mirror_add (x y : H) : mirror b (x+y) = mirror b x + mirror b y := by
  apply b.repr.injective
  apply Tensor.ext
  intro i
  simp only [mirror_repr,map_add,lp.coeFn_add,Pi.add_apply]

lemma mirror_scale (c : ℂ) (x : H) : mirror b (c • x) = conj c • mirror b x := by
  apply b.repr.injective
  apply Tensor.ext
  intro i
  simp only [mirror_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,map_mul]

variable [CompleteSpace H]

def flip (B : Op H) : Op H :=
  LinearMap.mkContinuous {
    toFun := fun x => mirror b (B.adjoint (mirror b x))
    map_add' := by intro x y; rw [mirror_add,map_add,mirror_add]
    map_smul' := by intro c x; rw [mirror_scale,map_smul,mirror_scale,Complex.conj_conj]; rfl }
    ‖B.adjoint‖ (fun x => by
      change ‖mirror b (B.adjoint (mirror b x))‖ ≤ _
      rw [mirror_norm,← mirror_norm b x]
      exact B.adjoint.le_opNorm _)

lemma flip_inner (B : Op H) (x y : H) :
    ⟪x,flip b B y⟫_ℂ = ⟪mirror b y,B (mirror b x)⟫_ℂ := by
  change ⟪x,mirror b (B.adjoint (mirror b y))⟫_ℂ = _
  conv_lhs => lhs; rw [← mirror_invol b x]
  rw [mirror_inner,B.adjoint_inner_left]

def conjugates (v : Tensor I H) : Tensor I H :=
  ⟨fun i => mirror b (v i), Tensor.mem (by simp only [mirror_norm]; exact (norm_sum v).summable)⟩

omit [CompleteSpace H] in
lemma conjugates_apply (v : Tensor I H) (i : I) : conjugates b v i = mirror b (v i) := rfl

lemma mirror_expect (B : Op H) (u v : Tensor I H) :
    (dyad u v).val (flip b B) = (dyad (conjugates b v) (conjugates b u)).val B := by
  apply HasSum.unique (inner_sum (flip b B) u v)
  simp_rw [flip_inner]
  exact inner_sum B (conjugates b v) (conjugates b u)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

variable {H I J L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis J ℂ H)

lemma transpose_exists (ρ : Trace H) :
    ∃ σ : Trace H, ∀ B, σ.val B = ρ.val (flip b B) := by
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  exact ⟨_,fun B => (mirror_expect b B u v).symm⟩

def trans : Trace H →ₗ[ℂ] Trace H where
  toFun ρ := (transpose_exists b ρ).choose
  map_add' ρ σ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro B
    change _ = (transpose_exists b ρ).choose.val B + (transpose_exists b σ).choose.val B
    simp only [(transpose_exists b _).choose_spec]
    rfl
  map_smul' c ρ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro B
    change _ = c • (transpose_exists b ρ).choose.val B
    simp only [(transpose_exists b _).choose_spec]
    rfl

lemma trans_eval (ρ : Trace H) (B : Op H) : (trans b ρ).val B = ρ.val (flip b B) :=
  (transpose_exists b ρ).choose_spec _

lemma trans_dyad (u v : Tensor I H) :
    trans b (dyad u v) = dyad (conjugates b v) (conjugates b u) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  rw [trans_eval,mirror_expect]

@[simp] lemma trans_trans (ρ : Trace H) : trans b (trans b ρ) = ρ := by
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  have he (w : Tensor I H) : conjugates b (conjugates b w) = w :=
    Tensor.ext fun i => mirror_invol b (w i)
  rw [trans_dyad,trans_dyad,he,he]

omit [CompleteSpace H] in
lemma mirror_basis (j : J) : mirror b (b j) = b j := by
  classical
  apply b.repr.injective
  apply Tensor.ext
  intro i
  rw [mirror_repr,b.repr_self]
  by_cases h : i = j <;> simp [lp.single_apply,h]

lemma trans_elements (ρ : Trace H) (x y : H) :
    ⟪x,operator (trans b ρ) y⟫_ℂ = ⟪mirror b y,operator ρ (mirror b x)⟫_ℂ := by
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  rw [trans_dyad,← (dyad_elements _ _ _ _).tsum_eq,← (dyad_elements u v _ _).tsum_eq]
  apply tsum_congr
  intro i
  rw [conjugates_apply,conjugates_apply]
  conv_lhs =>
    lhs
    rhs
    rw [← mirror_invol b y]
  conv_lhs =>
    rhs
    lhs
    rw [← mirror_invol b x]
  rw [mirror_inner,mirror_inner,mul_comm]

theorem transpose_matrix (ρ : Trace H) (i j : J) :
    ⟪b i,operator (trans b ρ) (b j)⟫_ℂ = ⟪b j,operator ρ (b i)⟫_ℂ := by
  rw [trans_elements,mirror_basis,mirror_basis]

theorem trans_block (ρ : L → L → Trace H) :
    PositiveBlock (fun i j => trans b (ρ i j)) ↔ PositiveBlock (fun i j => ρ j i) := by
  constructor
  · rintro ⟨I,v,h⟩
    refine ⟨I,fun i => conjugates b (v i),fun i j => ?_⟩
    dsimp only at h ⊢
    rw [← trans_trans b (ρ j i),h,trans_dyad]
  · rintro ⟨I,v,h⟩
    refine ⟨I,fun i => conjugates b (v i),fun i j => ?_⟩
    dsimp only at h ⊢
    rw [h j i,trans_dyad]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

variable {X Y : System} {A B I J K : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B) (b : HilbertBasis K ℂ D.Space)

def oppositeWeyl (y : Y.V) : Op D.Space := flip b (D.weyl.W (-y)).toContinuousLinearMap

omit [FiniteDimensional ℝ B] in
lemma opposite_expect (ρ : Trace D.Space) (y : Y.V) :
    (trans b ρ).val (oppositeWeyl D b y) = D.symbol ρ (-y) := by
  unfold oppositeWeyl
  rw [← trans_eval,trans_trans]
  rfl

theorem trans_cp {N : Wire X Y} {T : Channel C.Space D.Space}
    (h : IsAction C D N T.T) :
    CP ((trans b).comp T.T) ↔ Preserves (opposite _ _ N) := by
  constructor
  · intro hp L _ f hf
    obtain ⟨ρ,⟨hρ,rfl⟩,_⟩ := (matrix_trace_bochner C _).mp hf
    have ht := (trans_block b (fun i j => T.T (ρ i j))).mp (hp _ hρ)
    have he : (opposite _ _ N).run (C.symbols ρ) =
        fun i j y => D.symbol (T.T (ρ i j)) (-y) :=
      funext fun i => funext fun j => funext fun y => (congrFun (h _) _).symm
    rw [he]
    exact (D.normal ht).reverse
  · intro hp L _ ρ hρ
    apply (trans_block b (fun i j => T.T (ρ i j))).mpr
    apply (symbols_iff D _).mp
    have hh : Normal Y (fun i j y => N.act (C.symbol (ρ j i)) (- -y)) :=
      (hp _ (C.normal hρ)).reverse
    simp only [neg_neg] at hh
    have he : D.symbols (fun i j => T.T (ρ j i)) =
        (fun i j => N.act (C.symbol (ρ j i))) := funext fun i => funext fun j => h _
    rw [he]
    exact hh

variable [Fintype I] [Fintype J] (N : Gaussian A B) (e : I → A) (u : J → B)

/-- PPT of a Gaussian map agrees with complete positivity after
ordinary matrix transposition in every output basis. -/
theorem ppt_iff_physical (b : HilbertBasis K ℂ (standard u).Space)
    {T : Channel (standard e).Space (standard u).Space}
    (h : IsAction (standard e) (standard u) (channel N e u) T.T) :
    N.PPT ↔ CP ((trans b).comp T.T) := by
  rw [trans_cp (standard e) (standard u) b h]
  exact ⟨fun hp _ _ _ hf => (ppt_valid N e u hp).apply hf,ppt_necessary N e u⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {X Y : System} {A B L : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    [Fintype L] [DecidableEq L]

def choiMatrix {L : Type} [DecidableEq L] (M : Mat L →ₗ[ℂ] Mat L) : Mat (L × L) :=
  Matrix.of fun i j => M (single i.1 j.1 1) i.2 j.2

def maximallyEntangled (L : Type) [DecidableEq L] (p : L × L) := (1 : Mat L) p.1 p.2

def entanglementFidelity (M : Mat L →ₗ[ℂ] Mat L) : ℝ :=
  (star (maximallyEntangled L) ⬝ᵥ
    ((choiMatrix M) *ᵥ maximallyEntangled L)).re / (Fintype.card L : ℝ)^2

theorem entanglement_overlap (M : Mat L →ₗ[ℂ] Mat L) :
    entanglementFidelity M = fidelity (choiMatrix M)ᵀ := by
  simp only [entanglementFidelity,fidelity,dotProduct,Pi.star_apply,
    Matrix.mulVec,Fintype.sum_prod_type,maximallyEntangled,Matrix.one_apply,apply_ite star,
    star_one,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,mul_one,one_mul,Matrix.transpose_apply]
  simp [Complex.re_sum]

theorem full_transpose {N : Wire X Y} {T : Channel C.Space D.Space}
    (h : IsAction C D N T.T) (E : Encoder C.Space L)
    (R : Readout D.Space L) (S : Decoder Y L) (hs : Agrees D R S.read) :
    S.output (N.run (C.symbols (units E.E))) =
      (choiMatrix (R.D.comp (T.T.comp E.E)))ᵀ := by
  ext i j
  change S.read (N.act (C.symbol (units E.E i.1 j.1))) i.2 j.2 = _
  rw [← h,hs]
  rfl

theorem fidelity_eq {N : Wire X Y} {T : Channel C.Space D.Space}
    (h : IsAction C D N T.T) (E : Encoder C.Space L)
    (R : Readout D.Space L) (S : Decoder Y L) (hs : Agrees D R S.read) :
    fidelity (S.output (N.run (C.symbols (units E.E)))) =
      entanglementFidelity (R.D.comp (T.T.comp E.E)) := by
  rw [full_transpose C D h E R S hs,entanglement_overlap]

end GaussianActivation.Oscillator

end
