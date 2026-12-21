module

public import GaussianActivationFull.Plancherel

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem complex_dual (f : Trace H →L[ℂ] ℂ) :
    ∃ B : Op H, ∀ ρ : Trace H, f ρ = ρ.val B := by
  let r := ‖f‖ + 1
  have hr : 0 < r := by unfold r; positivity
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  let S := (r:ℂ)⁻¹ • f.toLinearMap
  have hb : DyadBound S := by
    intro I u v
    change ‖(r:ℂ)⁻¹ • f (dyad u v)‖ ≤ _
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr]
    exact (f.le_opNorm _).trans (mul_le_mul (by unfold r; linarith)
      (traceNorm_dyad u v) (norm_nonneg _) hr.le)
  obtain ⟨B,_,h⟩ := hb.represent
  refine ⟨(r:ℂ) • B,fun ρ => ?_⟩
  rw [map_smul,← h]
  exact (smul_inv_smul₀ hn (f ρ)).symm

theorem real_dual (f : Trace H →L[ℝ] ℝ) :
    ∃ B : Op H, ∀ ρ : Trace H, f ρ = (ρ.val B).re := by
  obtain ⟨B,h⟩ := complex_dual (StrongDual.extendRCLike f)
  refine ⟨B,fun ρ => ?_⟩
  rw [← h]
  exact (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) f ρ).symm

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The trace-norm closed convex hull of unnormalized pure product operators.
Reference space is the Hilbert sum of scalar lines over any basis. -/
def Separable (ρ : Trace (Tensor I H)) : Prop :=
  ρ ∈ closure (convexHull ℝ {τ | ∃ (a : Tensor I ℂ) (x : H),
    τ = pure (place I x a) (place I x a)})

def BlockPositive (B : Op (Tensor I H)) : Prop :=
  ∀ a x, 0 ≤ (⟪place I x a,B (place I x a)⟫_ℂ).re

theorem separable_iff (ρ : Trace (Tensor I H)) :
    Separable ρ ↔ ∀ B : Op (Tensor I H), BlockPositive B → 0 ≤ (ρ.val B).re := by
  let P : Set (Trace (Tensor I H)) :=
    {τ | ∃ (a : Tensor I ℂ) (x : H), τ = pure (place I x a) (place I x a)}
  have hp (a : Tensor I ℂ) (x : H) :
      pure (place I x a) (place I x a) ∈ closure (convexHull ℝ P) :=
    subset_closure (subset_convexHull ℝ P (show _ ∈ P from ⟨a,x,rfl⟩))
  constructor
  · intro h B hB
    let g := Complex.reCLM.comp ((atOp B).restrictScalars ℝ)
    have hs : IsClosed {τ | 0 ≤ g τ} := isClosed_le continuous_const g.continuous
    have hcv : Convex ℝ {τ | 0 ≤ g τ} := by
      intro x hx y hy a b ha hb _
      change 0 ≤ g (a • x + b • y)
      rw [map_add,map_smul,map_smul]
      exact add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)
    refine closure_minimal (convexHull_min ?_ hcv) hs h
    rintro _ ⟨a,x,rfl⟩
    change 0 ≤ ((pure _ _).val B).re
    rw [pure_eval]
    exact hB _ _
  · intro h
    by_contra hn
    obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ P).closure isClosed_closure hn
    obtain ⟨B,hB⟩ := real_dual f
    have hc (a : Tensor I ℂ) (x : H) (r : ℝ) (hr : 0 ≤ r) :
        u < r * (⟪place I x a,B (place I x a)⟫_ℂ).re := by
      have ht := hu _ (hp a ((Real.sqrt r : ℂ) • x))
      rw [hB,pure_eval,← embed_apply,map_smul,map_smul,inner_smul_left,inner_smul_right,
        Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,Real.mul_self_sqrt hr,
        Complex.re_ofReal_mul] at ht
      exact ht
    have neg : u < 0 := by simpa using hc 0 0 0 le_rfl
    have hb : BlockPositive B := by
      intro a x
      by_contra! hn
      have ht := hc a x _ (div_nonneg_of_nonpos neg.le hn.le)
      rw [div_mul_cancel₀ _ hn.ne] at ht
      exact (lt_irrefl u) ht
    rw [hB] at hf
    exact (not_lt.mpr (h B hb)) (hf.trans neg)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {L : Type}

def Linked (T : Channel H K) (x : Tensor J (Tensor I H)) (y : Tensor L (Tensor I K)) : Prop :=
  ∀ i j, T.T (dyad (cut x i) (cut x j)) = dyad (cut y i) (cut y j)

/-- Arbitrary reference, arbitrary input density (with any purification).
The output is fixed by its trace-class blocks. -/
def EntanglementBreaking (T : Channel H K) : Prop :=
  ∀ {I J L : Type} (x : Tensor J (Tensor I H)) (y : Tensor L (Tensor I K)),
    Linked T x y → Separable (dyad y y)

omit [CompleteSpace H] in
theorem Linked.unique {T : Channel H K} {x : Tensor J (Tensor I H)}
    {y : Tensor L (Tensor I K)} {M : Type} {z : Tensor M (Tensor I K)}
    (hy : Linked T x y) (hz : Linked T x z) : dyad y y = dyad z z := by
  classical
  apply operator_injective
  apply Blocks.unique (ρ := fun i j => T.T (dyad (cut x i) (cut x j)))
  · intro i j a b
    simp only [hy i j,block_elements]
  · intro i j a b
    simp only [hz i j,block_elements]

theorem linked_exists (V : H →ₗᵢ[ℂ] Tensor L K) (x : Tensor J (Tensor I H)) :
    ∃ y : Tensor (J × L) (Tensor I K), Linked (marginal V) x y ∧
      tr (dyad y y) = tr (dyad x x) := by
  let G := amplify I V.toContinuousLinearMap
  let v : J → Tensor L (Tensor I K) := fun j => swap (G (x j))
  have hn (j : J) : ‖v j‖^2 = ‖x j‖^2 := by
    apply Complex.ofReal_injective
    rw [← ip_square,← ip_square]
    unfold v
    rw [swap_inner,lp.inner_eq_tsum,lp.inner_eq_tsum]
    exact tsum_congr fun i => V.inner_map_map (x j i) (x j i)
  let w : Tensor J (Tensor L (Tensor I K)) := ⟨v,Tensor.mem (by
    simp_rw [hn]; exact (norm_sum x).summable)⟩
  refine ⟨flat w,?_,?_⟩
  · intro i k
    have he (i : I) : cut (flat w) i =
        flat (amplify J V.toContinuousLinearMap (cut x i)) := Tensor.ext fun _ => rfl
    rw [he,he]
    apply Subtype.ext
    apply LinearMap.ext
    intro B
    rw [marginal_eval]
    change ⟪cut x i,amplify J (compress V (amplify L B)) (cut x k)⟫_ℂ =
      ⟪flat _,amplify (J × L) B (flat _)⟫_ℂ
    have ha (u : Tensor J (Tensor L K)) :
        amplify (J × L) B (flat u) = flat (amplify J (amplify L B) u) := Tensor.ext fun _ => rfl
    rw [ha,flat_inner,lp.inner_eq_tsum,lp.inner_eq_tsum]
    exact tsum_congr fun j => compress_inner _ _ _ _
  · rw [tr_dyad,tr_dyad,flat_inner,ip_square,ip_square,
      ← (norm_sum w).tsum_eq,← (norm_sum x).tsum_eq]
    exact congrArg Complex.ofReal (tsum_congr hn)

theorem action_linked {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B) {N : Wire X Y} (h : N.Valid)
    {T : Channel C.Space D.Space} (ht : IsAction C D N T.T)
    (x : Tensor J (Tensor I C.Space)) :
    ∃ (L : Type) (y : Tensor L (Tensor I D.Space)), Linked T x y ∧
      tr (dyad y y) = tr (dyad x x) := by
  obtain ⟨L,V,hV,_⟩ := minimal_dilation C D h
  rw [(channel_exists C D h).unique ht hV]
  exact ⟨_,linked_exists V x⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {L : Type} [Fintype L]

def ProductTest (B : L → L → Op K) : Prop :=
  ∀ (a : L → ℂ) (x : K),
    0 ≤ (∑ i, ∑ j, conj (a i) * a j * ⟪x,B i j x⟫_ℂ).re

def BreaksFinite (T : Channel H K) : Prop :=
  ∀ {L : Type} [Fintype L] (ρ : L → L → Trace H), PositiveBlock ρ →
    ∀ (B : L → L → Op K), ProductTest B → 0 ≤ (∑ i, ∑ j, (T.T (ρ i j)).val (B i j)).re

variable [DecidableEq I]

def entry (B : Op (Tensor I K)) (i j : I) := (coord i).comp (B.comp (incl j))

omit [CompleteSpace K] in
lemma entry_apply (B : Op (Tensor I K)) (i j : I) (x y : K) :
    ⟪x,entry B i j y⟫_ℂ = ⟪incl i x,B (incl j y)⟫_ℂ := by
  rw [incl_apply,lp.inner_single_left]
  rfl

omit [CompleteSpace K] in
lemma entry_test {B : Op (Tensor I K)} (h : BlockPositive B) (f : L → I) :
    ProductTest (fun i j => entry B (f i) (f j)) := by
  intro a x
  have ht := h (∑ i, incl (f i) (a i)) x
  have he (i : L) : place I x (incl (f i) (a i)) = a i • incl (f i) x := by
    rw [← place_single x (f i),← map_smul (place I x),← map_smul (incl (f i)),smul_eq_mul,mul_one]
  rw [map_sum,map_sum,sum_inner] at ht
  simp only [he,map_smul,_root_.inner_sum,inner_smul_left,inner_smul_right] at ht
  simp_rw [entry_apply,mul_assoc,mul_left_comm (conj _)]
  exact ht

omit [CompleteSpace K] in
lemma amp_entry (B : Op (Tensor I K)) (i j : I) (u v : Tensor J K) :
    ⟪amplify J (incl i) u,amplify J B (amplify J (incl j) v)⟫_ℂ =
      (dyad u v).val (entry B i j) := by
  change _ = ⟪u,amplify J _ v⟫_ℂ
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun k => (entry_apply B _ _ (u k) (v k)).symm

omit [CompleteSpace K] in
lemma reference_sum (v : Tensor J (Tensor I K)) :
    HasSum (fun i => amplify J (incl i) (cut v i)) v := by
  let S : Tensor I (Tensor J K) →L[ℂ] Tensor J (Tensor I K) :=
    LinearMap.mkContinuous {
      toFun := swap
      map_add' := fun _ _ => Tensor.ext fun _ => Tensor.ext fun _ => rfl
      map_smul' := fun _ _ => Tensor.ext fun _ => Tensor.ext fun _ => rfl }
      1 (fun w => by
        change ‖swap w‖ ≤ _
        rw [one_mul]
        have h := swap_inner w w
        rw [ip_square,ip_square,Complex.ofReal_inj] at h
        exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h))
  have he (i : I) : S (incl i (swap v i)) = amplify J (incl i) (cut v i) := by
    apply Tensor.ext
    intro j
    apply Tensor.ext
    intro k
    change incl i (swap v i) k j = incl i (v j i) k
    by_cases h : k = i
    · subst k; simp only [incl_apply,lp.single_apply_self]; rfl
    · simp [incl_apply,lp.single_apply,h]
  have hv : S (swap v) = v := Tensor.ext fun _ => Tensor.ext fun _ => rfl
  have ht := (lp.hasSum_single (by norm_num) (swap v)).mapL S
  change HasSum (fun i => S (incl i (swap v i))) (S (swap v)) at ht
  simpa only [he,hv] using ht

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
theorem BreaksFinite.all {T : Channel H K} (h : BreaksFinite T) : EntanglementBreaking T := by
  classical
  intro I J L x y hy
  apply (separable_iff _).mpr
  intro B hB
  let w (s : Finset I) := ∑ i ∈ s, amplify L (incl i) (cut y i)
  have ht : Tendsto w atTop (𝓝 y) := reference_sum y
  have hc := (Complex.continuous_re.tendsto _).comp
    (ht.inner (𝕜 := ℂ) (((amplify L B).continuous.tendsto _).comp ht))
  refine ge_of_tendsto hc (Eventually.of_forall fun s => ?_)
  change 0 ≤ (⟪w s,amplify L B (w s)⟫_ℂ).re
  have he : w s = ∑ i : ↥s, amplify L (incl i.val) (cut y i.val) :=
    (Finset.sum_attach s (fun i => amplify L (incl i) (cut y i))).symm
  rw [he,map_sum,sum_inner]
  simp only [_root_.inner_sum,amp_entry,← show ∀ i j, _ = _ from fun i j => hy i j]
  exact h _ ⟨J,fun i : ↥s => cut x i.val,fun _ _ => rfl⟩ _ (entry_test hB Subtype.val)

end GaussianActivation.Oscillator

end
