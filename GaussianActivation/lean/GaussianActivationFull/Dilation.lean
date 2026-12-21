module

public import GaussianActivationFull.Channels

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator.Tensor
open scoped InnerProductSpace ComplexConjugate

variable {I J H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def flat (v : Tensor I (Tensor J H)) : Tensor (I × J) H :=
  ⟨fun p => v p.1 p.2,mem (by
    rw [summable_prod_of_nonneg (fun p => sq_nonneg _)]
    refine ⟨fun i => (norm_sum (v i)).summable,?_⟩
    simp_rw [(norm_sum _).tsum_eq]
    exact (norm_sum v).summable)⟩

@[simp] lemma flat_apply (v : Tensor I (Tensor J H)) (i : I) (j : J) :
    flat v (i,j) = v i j := rfl

def nest (v : Tensor (I × J) H) : Tensor I (Tensor J H) := by
  let w : I → Tensor J H := fun i =>
    ⟨fun j => v (i,j),mem ((norm_sum v).summable.prod_factor i)⟩
  refine ⟨w,mem ?_⟩
  have he (i : I) : ‖w i‖^2 = ∑' j, ‖v (i,j)‖^2 := (norm_sum (w i)).tsum_eq.symm
  simp_rw [he]
  exact (norm_sum v).summable.prod

@[simp] lemma nest_apply (v : Tensor (I × J) H) (i : I) (j : J) :
    nest v i j = v (i,j) := rfl

@[simp] lemma flat_nest (v : Tensor (I × J) H) : flat (nest v) = v := ext fun _ => rfl
@[simp] lemma nest_flat (v : Tensor I (Tensor J H)) : nest (flat v) = v :=
  ext fun _ => ext fun _ => rfl

theorem flat_inner (u v : Tensor I (Tensor J H)) :
    ⟪flat u,flat v⟫_ℂ = ⟪u,v⟫_ℂ :=
  ((lp.hasSum_inner (𝕜 := ℂ) (flat u) (flat v)).prod_fiberwise
    (g := fun i => ⟪u i,v i⟫_ℂ) (fun i => lp.hasSum_inner (u i) (v i))).unique
    (lp.hasSum_inner u v)

def flatten (I J H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Tensor I (Tensor J H) ≃ₗᵢ[ℂ] Tensor (I × J) H :=
  let F : Tensor I (Tensor J H) →ₗ[ℂ] Tensor (I × J) H := {
    toFun := flat
    map_add' := fun _ _ => ext fun _ => rfl
    map_smul' := fun _ _ => ext fun _ => rfl }
  LinearIsometryEquiv.ofSurjective (F.isometryOfInner flat_inner) (fun v => ⟨nest v,flat_nest v⟩)

def permute (e : J ≃ I) (v : Tensor I H) : Tensor J H :=
  ⟨fun j => v (e j),mem ((e.summable_iff).mpr (norm_sum v).summable)⟩

lemma permute_apply (e : J ≃ I) (v : Tensor I H) (j : J) : permute e v j = v (e j) := rfl

lemma permute_inner (e : J ≃ I) (u v : Tensor I H) :
    ⟪permute e u,permute e v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact e.tsum_eq (fun i => ⟪u i,v i⟫_ℂ)

def swap (v : Tensor I (Tensor J H)) : Tensor J (Tensor I H) :=
  nest (permute (Equiv.prodComm _ _) (flat v))

lemma swap_apply (v : Tensor I (Tensor J H)) (i : I) (j : J) :
    swap v j i = v i j := rfl

lemma swap_inner (u v : Tensor I (Tensor J H)) : ⟪swap u,swap v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [← flat_inner]
  unfold swap
  rw [flat_nest,flat_nest,permute_inner,flat_inner]

end GaussianActivation.Oscillator.Tensor

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexConjugate

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma flat_pair (u v : Tensor J (Tensor I H)) (B : Op H) :
    (dyad (flat u) (flat v)).val B = (dyad u v).val (amplify I B) :=
  flat_inner u (amplify J (amplify I B) v)

lemma reduce_exists (ρ : Trace (Tensor I H)) :
    ∃ σ : Trace H, ∀ B, σ.val B = ρ.val (amplify I B) := by
  obtain ⟨J,u,v,rfl⟩ := expansion ρ
  exact ⟨_,flat_pair u v⟩

def reduce : Trace (Tensor I H) →ₗ[ℂ] Trace H where
  toFun ρ := (reduce_exists ρ).choose
  map_add' ρ σ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro B
    change _ = (reduce_exists ρ).choose.val B + (reduce_exists σ).choose.val B
    simp only [(reduce_exists _).choose_spec]
    rfl
  map_smul' c ρ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro B
    change _ = c • (reduce_exists ρ).choose.val B
    simp only [(reduce_exists _).choose_spec]
    rfl

lemma reduce_eval (ρ : Trace (Tensor I H)) (B : Op H) :
    (reduce ρ).val B = ρ.val (amplify I B) := (reduce_exists ρ).choose_spec _

lemma reduce_dyad (u v : Tensor J (Tensor I H)) :
    reduce (dyad u v) = dyad (flat u) (flat v) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  rw [reduce_eval,flat_pair]

lemma reduce_pure (u v : Tensor I H) : reduce (pure u v) = dyad u v := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  rw [reduce_eval,pure_eval]
  rfl

def partialTrace (I H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Channel (Tensor I H) H where
  T := reduce
  tp ρ := by rw [tr,reduce_eval,Tensor.one]; rfl
  cp := by
    rintro _ _ _ ⟨J,v,hv⟩
    exact ⟨J × I,fun i => flat (v i),fun i j => by dsimp only; rw [hv,reduce_dyad]⟩

variable [CompleteSpace H] [CompleteSpace K]

lemma push_pair (T : H →L[ℂ] K) (u v : Tensor I H) (B : Op K) :
    (dyad (amplify I T u) (amplify I T v)).val B =
      (dyad u v).val (T.adjoint.comp (B.comp T)) := by
  exact (inner_sum B (amplify I T u) (amplify I T v)).unique (by
    simp_rw [apply_amp,← T.adjoint_inner_right]
    exact inner_sum (T.adjoint.comp (B.comp T)) u v)

lemma push_exists (T : H →L[ℂ] K) (ρ : Trace H) :
    ∃ σ : Trace K, ∀ B, σ.val B = ρ.val (T.adjoint.comp (B.comp T)) := by
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  exact ⟨_,push_pair T u v⟩

def push (T : H →L[ℂ] K) : Trace H →ₗ[ℂ] Trace K where
  toFun ρ := (push_exists T ρ).choose
  map_add' ρ σ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro B
    change _ = (push_exists T ρ).choose.val B + (push_exists T σ).choose.val B
    simp only [(push_exists T _).choose_spec]
    rfl
  map_smul' c ρ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro B
    change _ = c • (push_exists T ρ).choose.val B
    simp only [(push_exists T _).choose_spec]
    rfl

lemma push_eval (T : H →L[ℂ] K) (ρ : Trace H) (B : Op K) :
    (push T ρ).val B = ρ.val (T.adjoint.comp (B.comp T)) := (push_exists T ρ).choose_spec _

lemma push_dyad (T : H →L[ℂ] K) (u v : Tensor I H) :
    push T (dyad u v) = dyad (amplify I T u) (amplify I T v) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  rw [push_eval,push_pair]

lemma push_pure (T : H →L[ℂ] K) (u v : H) :
    push T (pure u v) = pure (T u) (T v) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  rw [push_eval,pure_eval,pure_eval,ContinuousLinearMap.comp_apply,T.adjoint_inner_right]
  rfl

lemma push_cp (T : H →L[ℂ] K) : CP (push T) := by
  rintro _ _ _ ⟨I,v,hv⟩
  exact ⟨I,fun i => amplify I T (v i),fun i j => by dsimp only; rw [hv,push_dyad]⟩

def isometric (T : H →ₗᵢ[ℂ] K) : Channel H K where
  T := push T.toContinuousLinearMap
  tp ρ := by
    obtain ⟨I,u,v,rfl⟩ := expansion ρ
    rw [push_dyad,tr_dyad,tr_dyad,lp.inner_eq_tsum,lp.inner_eq_tsum]
    exact tsum_congr fun i => T.inner_map_map _ _
  cp := push_cp _

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Tensor
open InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

variable {I J H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis J ℂ H)

def rotate (I : Type) : Tensor I H ≃ₗᵢ[ℂ] Tensor J (Tensor I ℂ) := by
  let R := b.repr.toLinearIsometry.toContinuousLinearMap
  let S := b.repr.symm.toLinearIsometry.toContinuousLinearMap
  let F : Tensor I H →ₗ[ℂ] Tensor J (Tensor I ℂ) := {
    toFun := fun v => swap (amplify I R v)
    map_add' := by
      intro u v
      apply ext
      intro j
      apply ext
      intro i
      exact congrArg (fun w : Tensor J ℂ => w j) (map_add R (u i) (v i))
    map_smul' := by
      intro c v
      apply ext
      intro j
      apply ext
      intro i
      exact congrArg (fun w : Tensor J ℂ => w j) (map_smul R c (v i)) }
  have he (u v : Tensor I H) : ⟪F u,F v⟫_ℂ = ⟪u,v⟫_ℂ := by
    change ⟪swap (amplify I R u),swap (amplify I R v)⟫_ℂ = _
    rw [swap_inner,lp.inner_eq_tsum,lp.inner_eq_tsum]
    exact tsum_congr fun i => b.repr.inner_map_map (u i) (v i)
  refine LinearIsometryEquiv.ofSurjective (F.isometryOfInner he) ?_
  intro v
  refine ⟨amplify I S (swap v),ext fun j => ext fun i => ?_⟩
  exact congrArg (fun w : Tensor J ℂ => w j) (b.repr.apply_symm_apply (swap v i))

lemma rotate_apply (v : Tensor I H) (j : J) (i : I) : rotate b I v j i =
    ⟪b j,v i⟫_ℂ := HilbertBasis.repr_apply_apply _ _ _

def act (S : Op (Tensor I ℂ)) : Op (Tensor I H) :=
  (rotate b I).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((amplify J S).comp (rotate b I).toLinearIsometry.toContinuousLinearMap)

lemma rotate_act (S : Op (Tensor I ℂ)) (v : Tensor I H) :
    rotate b I (Tensor.act b S v) = amplify J S (rotate b I v) :=
  (rotate b I).apply_symm_apply _

lemma act_inner (S : Op (Tensor I ℂ)) (v w : Tensor I H) :
    ⟪v,Tensor.act b S w⟫_ℂ = ⟪rotate b I v,amplify J S (rotate b I w)⟫_ℂ := by
  rw [← rotate_act,(rotate b I).inner_map_map]

def place (I : Type) (x : H) : Tensor I ℂ →L[ℂ] Tensor I H :=
  amplify I (ContinuousLinearMap.toSpanSingleton ℂ x)

lemma place_apply (x : H) (a : Tensor I ℂ) (i : I) : place I x a i = a i • x := rfl

lemma place_single [DecidableEq I] (x : H) (i : I) :
    place I x (incl i 1) = incl i x := by
  apply ext
  intro j
  rw [place_apply,incl_apply,incl_apply]
  by_cases h : j = i <;> simp [lp.single_apply,h]

lemma rotate_place (x : H) (a : Tensor I ℂ) (j : J) :
    rotate b I (place I x a) j = ⟪b j,x⟫_ℂ • a := by
  apply ext
  intro i
  rw [rotate_apply,place_apply,inner_smul_right,mul_comm]
  rfl

lemma act_place (S : Op (Tensor I ℂ)) (x : H) (a : Tensor I ℂ) :
    Tensor.act b S (place I x a) = place I x (S a) := by
  apply (rotate b I).injective
  rw [rotate_act]
  apply ext
  intro j
  rw [apply_amp,rotate_place,rotate_place,map_smul]

lemma act_incl [DecidableEq I] (S : Op (Tensor I ℂ)) (x : H) (i j : I) :
    Tensor.act b S (incl i x) j = S (incl i 1) j • x := by
  rw [← place_single,act_place,place_apply]

lemma act_commutes (S : Op (Tensor I ℂ)) (B : Op H) (v : Tensor I H) :
    Tensor.act b S (amplify I B v) = amplify I B (Tensor.act b S v) := by
  classical
  have he : (Tensor.act b S).comp (amplify I B) = (amplify I B).comp (Tensor.act b S) := by
    apply ext_single
    intro i w
    apply ext
    intro j
    change Tensor.act b S (amplify I B (incl i w)) j = B (Tensor.act b S (incl i w) j)
    rw [show amplify I B (incl i w) = incl i (B w) from Tensor.single B i w,
      act_incl,act_incl,map_smul]
  exact DFunLike.congr_fun he v

end GaussianActivation.Oscillator.Tensor

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev Effect (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  {B : Op H // B.IsPositive ∧ (1-B).IsPositive}

lemma effect_bounds (B : Op H) :
    (B.IsPositive ∧ (1-B).IsPositive) ↔ ∀ x, 0 ≤ ⟪x,B x⟫_ℂ ∧ ⟪x,B x⟫_ℂ ≤ ⟪x,x⟫_ℂ := by
  rw [positive_iff,positive_iff,← forall_and]
  simp only [_root_.sub_apply,show ∀ v : H, (1 : Op H) v = v from fun _ => rfl,inner_sub_right,sub_nonneg]

lemma amplify_positive (I : Type) {B : Op H} (hB : B.IsPositive) :
    (amplify I B).IsPositive := by
  rw [positive_iff]
  intro v
  rw [← (Tensor.inner_sum B v v).tsum_eq]
  exact tsum_nonneg (fun _ => hB.inner_nonneg_right _)

lemma act_positive (b : HilbertBasis J ℂ H) {B : Op (Tensor I ℂ)} (hB : B.IsPositive) :
    (Tensor.act b B).IsPositive := by
  rw [positive_iff]
  intro v
  rw [act_inner]
  exact (amplify_positive J hB).inner_nonneg_right _

lemma act_compl (b : HilbertBasis J ℂ H) (B : Op (Tensor I ℂ)) :
    Tensor.act b (1-B) = 1 - Tensor.act b B := by
  apply ContinuousLinearMap.ext
  intro v
  apply (rotate b I).injective
  rw [rotate_act,_root_.sub_apply,show ∀ v : Tensor I H, (1 : Op (Tensor I H)) v = v from fun _ => rfl,map_sub,rotate_act]
  exact Tensor.ext fun j => rfl

variable [CompleteSpace H] [CompleteSpace K]

def compress (T : H →ₗᵢ[ℂ] K) (B : Op K) : Op H :=
  T.toContinuousLinearMap.adjoint.comp (B.comp T.toContinuousLinearMap)

lemma compress_inner (T : H →ₗᵢ[ℂ] K) (B : Op K) (u v : H) :
    ⟪u,compress T B v⟫_ℂ = ⟪T u,B (T v)⟫_ℂ := by
  rw [compress,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

def Effect.pull (T : H →ₗᵢ[ℂ] K) (P : Effect K) : Effect H :=
  ⟨compress T P.val, (effect_bounds _).mpr fun v => by
    rw [compress_inner,← T.inner_map_map v v]
    exact (effect_bounds _).mp P.property _⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {I J H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def embedVac (I : Type) {x : H} (h : ⟪x,x⟫_ℂ = 1) : Tensor I ℂ →ₗᵢ[ℂ] Tensor I H :=
  (place I x).toLinearMap.isometryOfInner (fun u v => by
    change ⟪place I x u,place I x v⟫_ℂ = _
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    rw [place_apply,place_apply,inner_smul_left,inner_smul_right,h]
    simp [RCLike.inner_apply,mul_comm])

lemma embedVac_coeff {x : H} (h : ⟪x,x⟫_ℂ = 1)
    (v : Tensor I ℂ) (i : I) :
    ⟪x,embedVac I h v i⟫_ℂ = v i := by
  change ⟪x,v i • x⟫_ℂ = _
  rw [inner_smul_right,h,mul_one]

variable {X : System} {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℝ A] (C : Chart X A)

/-- A positive contraction in the Weyl commutant is an ordinary
ancillary binary effect. Its entries are recovered by a vacuum compression. -/
theorem effect_on_ancilla (b : HilbertBasis J ℂ C.Space) (P : Effect (Tensor I C.Space))
    (hp : ∀ x v, P.val ((lifts I C.weyl).W x v) = (lifts I C.weyl).W x (P.val v)) :
    ∃ S : Effect (Tensor I ℂ), P.val = Tensor.act b S.val := by
  classical
  let T := embedVac I (C.ket_self 0)
  let S := Effect.pull T P
  refine ⟨S,?_⟩
  apply ext_single
  intro i v
  apply Tensor.ext
  intro j
  rw [commutant_blocks C P.val hp,act_incl]
  congr 1
  have he : S.val (incl i 1) j = ⟪incl j 1,S.val (incl i 1)⟫_ℂ := by
    rw [incl_apply j,lp.inner_single_left]
    simp [RCLike.inner_apply]
  rw [he]
  change _ = ⟪incl j 1,compress T P.val (incl i 1)⟫_ℂ
  rw [compress_inner]
  have hk (k : I) : T (incl k 1) = incl k (C.ket 0) := place_single _ _
  rw [hk,hk,incl_apply j,lp.inner_single_left]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexConjugate

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K]

def serial (R : Channel H K) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : Channel K F) : Channel H F where
  T := S.T.comp R.T
  tp ρ := (S.tp _).trans (R.tp ρ)
  cp := fun _ h => S.cp _ (R.cp _ h)

def marginal (V : H →ₗᵢ[ℂ] Tensor I K) : Channel H K :=
  serial (isometric V) (partialTrace I K)

def complement (b : HilbertBasis J ℂ K) (V : H →ₗᵢ[ℂ] Tensor I K) :
    Channel H (Tensor I ℂ) :=
  marginal ((rotate b I).toLinearIsometry.comp V)

lemma marginal_eval (V : H →ₗᵢ[ℂ] Tensor I K) (ρ : Trace H) (B : Op K) :
    ((marginal V).T ρ).val B = ρ.val (compress V (amplify I B)) := by
  change (reduce (push V.toContinuousLinearMap ρ)).val B = _
  rw [reduce_eval,push_eval]
  rfl

lemma complement_eval (b : HilbertBasis J ℂ K) (V : H →ₗᵢ[ℂ] Tensor I K)
    (ρ : Trace H) (B : Op (Tensor I ℂ)) :
    ((complement b V).T ρ).val B = ρ.val (compress V (Tensor.act b B)) := by
  rw [complement,marginal_eval]
  congr 1
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [compress_inner,compress_inner,act_inner]
  rfl

variable {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    {N : Wire X Y} {V : C.Space →ₗᵢ[ℂ] Tensor I D.Space}

theorem physical_dilation :
    IsAction C D N (marginal V).T ↔ Dilates N C.weyl (lifts I D.weyl) V := by
  have he (y : Y.V) (a c : C.Space) :
      ⟪a,compress V (amplify I (D.weyl.W y).toContinuousLinearMap) c⟫_ℂ =
      ⟪V a,(lifts I D.weyl).W y (V c)⟫_ℂ :=
    compress_inner _ _ _ _
  constructor
  · intro h a c y
    have hh := congrFun (h (pure a c)) y
    change ((marginal V).T (pure a c)).val (D.weyl.W y).toContinuousLinearMap =
      N.amp y * (pure a c).val (C.weyl.W (N.gain y)).toContinuousLinearMap at hh
    rw [marginal_eval,pure_eval,pure_eval,he] at hh
    exact hh
  · intro h ρ
    funext y
    change ((marginal V).T ρ).val (D.weyl.W y).toContinuousLinearMap =
      N.amp y * ρ.val (C.weyl.W (N.gain y)).toContinuousLinearMap
    rw [marginal_eval,← smul_eq_mul,← map_smul]
    apply congrArg ρ.val
    ext c
    apply ext_inner_left ℂ
    intro a
    rw [he,h,_root_.smul_apply,inner_smul_right]
    rfl

theorem minimal_dilation [FiniteDimensional ℝ B] (h : N.Valid) :
    ∃ (I : Type) (V : C.Space →ₗᵢ[ℂ] Tensor I D.Space),
      IsAction C D N (marginal V).T ∧ Minimal (lifts I D.weyl) V := by
  obtain ⟨G,n,k,m,R,F,hF,hmin⟩ := stinespring h C.law D.law C.weyl
  obtain ⟨I,T,hT⟩ := stone_von_neumann D R
  have hw (y v) : (lifts I D.weyl).W y (T v) = T (R.W y v) :=
    Tensor.ext fun _ => (hT _ _ _).symm
  let V := T.toLinearIsometry.comp F
  refine ⟨I,V,(physical_dilation C D).mpr ?_,?_⟩
  · intro a c y
    change ⟪T (F a),(lifts I D.weyl).W y (T (F c))⟫_ℂ = _
    rw [hw,T.inner_map_map,hF]
  intro p hp hz ha hm hr w
  obtain ⟨v,rfl⟩ := T.surjective w
  exact hmin (fun x => p (T x)) (hp.preimage T.continuous) (by rwa [map_zero])
    (fun x y hx hy => by rw [map_add]; exact ha _ _ hx hy)
    (fun c x hx => by rw [map_smul]; exact hm _ _ hx)
    (fun x y => by rw [← hw]; exact hr x y) v

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {X Y : System} {H K L I : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma weighted_normal (U : Regular X H) (hX : Law X) (v : L → H) (P : Op H)
    (hp : P.IsPositive) (hw : ∀ x w, P (U.W x w) = U.W x (P w)) :
    Normal X (fun i j x => ⟪v i,P (U.W x (v j))⟫_ℂ) := by
  refine ⟨fun i j => continuous_const.inner (P.continuous.comp (U.cont _)),?_⟩
  intro J _ a y
  convert positive_kernel hp (fun j => U.W (y j) (v (a j))) using 1
  ext i j
  simp only [Matrix.of_apply,hw,U.pairing hX]

variable [CompleteSpace H] [CompleteSpace K]

def testBranch (U : Regular Y K) (V : H →ₗᵢ[ℂ] K) (P : Op K) :
    Trace H →ₗ[ℂ] (Y.V → ℂ) where
  toFun ρ y := (push V.toContinuousLinearMap ρ).val (P.comp (U.W y).toContinuousLinearMap)
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

lemma testBranch_pure (U : Regular Y K) (V : H →ₗᵢ[ℂ] K) (P : Op K) (x y : H) (z : Y.V) :
    testBranch U V P (pure x y) z = ⟪V x,P (U.W z (V y))⟫_ℂ := by
  change (push V.toContinuousLinearMap (pure x y)).val _ = _
  rw [push_pure,pure_eval]
  rfl

lemma testBranch_normal (U : Regular Y K) (V : H →ₗᵢ[ℂ] K) (P : Op K)
    (hY : Law Y) (hp : P.IsPositive) (hw : ∀ x w, P (U.W x w) = U.W x (P w))
    {ρ : L → L → Trace H} (hρ : PositiveBlock ρ) :
    Normal Y (fun i j => testBranch U V P (ρ i j)) := by
  obtain ⟨J,v,hv⟩ := hρ
  let w := fun i => amplify J V.toContinuousLinearMap (v i)
  have h (x : Y.V) (t : Tensor J K) :
      amplify J P ((lifts J U).W x t) = (lifts J U).W x (amplify J P t) :=
    Tensor.ext fun j => hw x (t j)
  convert weighted_normal (lifts J U) hY w _ (amplify_positive J hp) h using 1
  funext i j y
  change (push V.toContinuousLinearMap (ρ i j)).val _ = _
  rw [hv,push_dyad]
  rfl

variable {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    {N : Wire X Y} {V : C.Space →ₗᵢ[ℂ] Tensor I D.Space}

theorem commutant_branch (h : IsAction C D N (marginal V).T)
    (P : Effect (Tensor I D.Space))
    (hw : ∀ x w, P.val ((lifts I D.weyl).W x w) = (lifts I D.weyl).W x (P.val w)) :
    ∃ U, Split N U ∧ ∀ ρ, U (C.symbol ρ) = testBranch (lifts I D.weyl) V P.val ρ := by
  obtain ⟨F,hF,_⟩ := trace_retraction C
  let R := lifts I D.weyl
  let U := (testBranch R V P.val).comp F
  have hu (ρ) : U (C.symbol ρ) = testBranch R V P.val ρ := by
    unfold U
    rw [LinearMap.comp_apply,hF]
  refine ⟨U,?_,hu⟩
  intro L f hf
  obtain ⟨ρ,⟨hρ,rfl⟩,_⟩ := (matrix_trace_bochner C _).mp hf
  constructor
  · convert testBranch_normal R V P.val D.law P.property.1 hw hρ using 1
    exact funext fun i => funext fun j => hu _
  · have he (x w) : (1-P.val) (R.W x w) = R.W x ((1-P.val) w) := by
      change R.W x w - P.val (R.W x w) = R.W x (w-P.val w)
      rw [hw,map_sub]
    convert testBranch_normal R V (1-P.val) D.law P.property.2 he hρ using 1
    funext i j y
    change (N.act (C.symbol (ρ i j)) - U (C.symbol (ρ i j))) y = _
    rw [← h,hu,Pi.sub_apply]
    let B := (D.weyl.W y).toContinuousLinearMap
    let σ := push V.toContinuousLinearMap (ρ i j)
    change (reduce σ).val B - σ.val (P.val.comp (amplify I B)) =
      σ.val ((1-P.val).comp (amplify I B))
    rw [reduce_eval,← map_sub]
    rfl

theorem environment_split {J : Type} (b : HilbertBasis J ℂ D.Space)
    (h : IsAction C D N (marginal V).T) (S : Effect (Tensor I ℂ)) :
    ∃ U, Split N U ∧ ∀ ρ, U (C.symbol ρ) 0 = ((complement b V).T ρ).val S.val := by
  let P : Effect (Tensor I D.Space) := ⟨Tensor.act b S.val,act_positive b S.property.1,
    by rw [← act_compl]; exact act_positive b S.property.2⟩
  obtain ⟨U,hU,hu⟩ := commutant_branch C D h P
    (fun x w => act_commutes b S.val (D.weyl.W x).toContinuousLinearMap w)
  refine ⟨U,hU,fun ρ => ?_⟩
  rw [hu,complement_eval]
  change (push V.toContinuousLinearMap ρ).val
    (P.val.comp ((lifts I D.weyl).W 0).toContinuousLinearMap) = _
  rw [show ((lifts I D.weyl).W 0).toContinuousLinearMap = 1 from
    ContinuousLinearMap.ext (lifts I D.weyl).zero,push_eval]
  rfl

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Tensor
open Boson InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Projection onto a direct summand, to store the classical branch. -/
def mask (p : I → Prop) [DecidablePred p] : Op (Tensor I H) :=
  let F : Tensor I H →ₗ[ℂ] Tensor I H := {
    toFun := fun v => ⟨fun i => if p i then v i else 0, (lp.memℓp v).mono' (fun i => by
      split <;> simp)⟩
    map_add' := fun u v => ext fun i => by
      change (if p i then u i + v i else 0) = (if p i then u i else 0) + (if p i then v i else 0)
      by_cases h : p i <;> simp [h]
    map_smul' := fun c v => ext fun i => by
      change (if p i then c • v i else 0) = c • (if p i then v i else 0)
      by_cases h : p i <;> simp [h] }
  F.mkContinuous 1 (fun v => by
    rw [one_mul]
    apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    intro i
    change ‖if p i then v i else 0‖ ≤ ‖v i‖
    split <;> simp)

lemma mask_eval (p : I → Prop) [DecidablePred p] (v : Tensor I H) (i : I) :
    mask p v i = if p i then v i else 0 := rfl

lemma mask_effect (p : I → Prop) [DecidablePred p] :
    (mask p (H := H)).IsPositive ∧ (1-mask p (H := H)).IsPositive := by
  constructor
  · apply (positive_iff _).mpr
    intro v
    rw [lp.inner_eq_tsum]
    apply tsum_nonneg
    intro i
    rw [mask_eval]
    split
    · rw [ip_square]; exact ⟨sq_nonneg _,rfl⟩
    · simp
  · apply (positive_iff _).mpr
    intro v
    change 0 ≤ ⟪v,v - mask p v⟫_ℂ
    rw [lp.inner_eq_tsum]
    apply tsum_nonneg
    intro i
    change 0 ≤ ⟪v i,v i - mask p v i⟫_ℂ
    rw [mask_eval]
    split
    · simp
    · rw [sub_zero,ip_square]; exact ⟨sq_nonneg _,rfl⟩

def flag (I J H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Effect (Tensor (I ⊕ J) H) :=
  ⟨mask (fun k => k.isLeft),mask_effect _⟩

lemma flag_commutes (B : Op H) (v : Tensor (I ⊕ J) H) :
    (flag I J H).val (amplify _ B v) = amplify _ B ((flag I J H).val v) := by
  apply ext
  intro k
  change mask (fun k : I ⊕ J => k.isLeft) (amplify _ B v) k =
    B (mask (fun k : I ⊕ J => k.isLeft) v k)
  rw [mask_eval,mask_eval,apply_amp]
  split <;> simp

lemma flag_cat (u : Tensor I H) (v : Tensor J H) :
    (flag I J H).val (cat u v) = cat u (0 : Tensor J H) := by
  apply ext
  rintro (i|j) <;> rfl

lemma cat_amp (B : Op H) (u : Tensor I H) (v : Tensor J H) :
    amplify (I ⊕ J) B (cat u v) = cat (amplify I B u) (amplify J B v) := by
  apply ext
  rintro (i|j) <;> rfl

lemma cat_inner (u v : Tensor I H) (x y : Tensor J H) :
    ⟪cat u x,cat v y⟫_ℂ = ⟪u,v⟫_ℂ + ⟪x,y⟫_ℂ := by
  rw [← pair_one,pair_cat,LinearMap.add_apply,pair_one,pair_one]

end GaussianActivation.Oscillator.Tensor

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)
    {N : Wire X Y} {U : (X.V → ℂ) →ₗ[ℂ] (Y.V → ℂ)}

lemma columns {L : Type} (g : Family Y L) (h : Normal Y g) :
    ∃ (I : Type) (w : L → Tensor I D.Space), ∀ a c y,
      ⟪w a,(lifts I D.weyl).W y (w c)⟫_ℂ = g a c y := by
  obtain ⟨ρ,⟨⟨I,w,hw⟩,he⟩,_⟩ := (matrix_trace_bochner D g).mp h
  refine ⟨I,w,fun a c y => ?_⟩
  rw [← D.symbol_dyad,← hw,← he]
  rfl

theorem purify_branch (hv : N.Valid) (h : Split N U) :
    ∃ (I : Type) (V : C.Space →ₗᵢ[ℂ] Tensor I D.Space) (P : Effect (Tensor I D.Space)),
      Dilates N C.weyl (lifts I D.weyl) V ∧
      (∀ x w, P.val ((lifts I D.weyl).W x w) = (lifts I D.weyl).W x (P.val w)) ∧
      ∀ a c y, ⟪V a,P.val ((lifts I D.weyl).W y (V c))⟫_ℂ = U (matrixInput C.weyl a c) y := by
  let f := matrixInput C.weyl
  have hf : Normal X f := C.weyl.normal C.law id
  obtain ⟨h₁,h₂⟩ := h _ hf
  obtain ⟨I,u,hu⟩ := columns D _ h₁
  obtain ⟨J,v,hv'⟩ := columns D _ h₂
  let w := fun a => cat (u a) (v a)
  have he (a c : C.Space) (y : Y.V) :
      ⟪w a,(lifts (I ⊕ J) D.weyl).W y (w c)⟫_ℂ = N.act (f a c) y := by
    change ⟪w a,amplify (I ⊕ J) (D.weyl.W y).toContinuousLinearMap (w c)⟫_ℂ = _
    unfold w
    rw [cat_amp,cat_inner]
    exact (congrArg₂ (· + ·) (hu a c y) (hv' a c y)).trans (add_sub_cancel _ _)
  obtain ⟨V,hV⟩ := linear_of_ip w (fun a c => by
    have e := he a c 0
    rw [Regular.zero,hv.unital] at e
    exact e.trans (congrArg (fun z => ⟪a,z⟫_ℂ) (C.weyl.zero c)))
  refine ⟨I ⊕ J,V,flag I J D.Space,fun a c y => by rw [hV,hV]; exact he a c y,
    fun x z => flag_commutes (D.weyl.W x).toContinuousLinearMap z,?_⟩
  intro a c y
  rw [hV,hV]
  change ⟪w a,(flag _ _ _).val (amplify (I ⊕ J) (D.weyl.W y).toContinuousLinearMap (w c))⟫_ℂ = _
  unfold w
  rw [cat_amp,flag_cat,cat_inner,inner_zero_right,add_zero]
  exact hu _ _ _

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {Y : System} {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {R : Regular Y H} {S : Regular Y K}

theorem adjoint_intertwines (hY : Law Y) (T : H →L[ℂ] K)
    (ht : ∀ y v, T (R.W y v) = S.W y (T v)) (y : Y.V) (w : K) :
    T.adjoint (S.W y w) = R.W y (T.adjoint w) := by
  apply ext_inner_left ℂ
  intro v
  rw [T.adjoint_inner_right,weyl_adjoint S hY,weyl_adjoint R hY,
    T.adjoint_inner_right,ht]

theorem sandwich_effect (T : H →L[ℂ] K) (h : ∀ v, ‖T v‖ ≤ ‖v‖) (P : Effect K) :
    (T.adjoint.comp (P.val.comp T)).IsPositive ∧
      (1 - T.adjoint.comp (P.val.comp T)).IsPositive := by
  rw [effect_bounds]
  intro x
  rw [ContinuousLinearMap.comp_apply,T.adjoint_inner_right,ContinuousLinearMap.comp_apply]
  obtain ⟨ha,hb⟩ := (effect_bounds P.val).mp P.property (T x)
  refine ⟨ha,hb.trans ?_⟩
  rw [ip_square,ip_square]
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) (h x) 2,rfl⟩

theorem isometry_adjoint (T : H →ₗᵢ[ℂ] K) (v : H) :
    T.toContinuousLinearMap.adjoint (T v) = v := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact T.inner_map_map w v

theorem adjoint_contraction (T : H →ₗᵢ[ℂ] K) (v : K) :
    ‖T.toContinuousLinearMap.adjoint v‖ ≤ ‖v‖ := by
  let w := T.toContinuousLinearMap.adjoint v
  have he := norm_inner_le_norm (𝕜 := ℂ) (T.toContinuousLinearMap w) v
  rw [← ContinuousLinearMap.adjoint_inner_right] at he
  change ‖⟪w,w⟫_ℂ‖ ≤ ‖T w‖ * ‖v‖ at he
  rw [ip_square,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),T.norm_map] at he
  change ‖w‖ ≤ _
  nlinarith [norm_nonneg v]

variable {X A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    {Z : System} {N : Wire Z Y} {U : Regular Z A}
    {V : A →ₗᵢ[ℂ] H} {W : A →ₗᵢ[ℂ] K}

theorem dilation_link (hY : Law Y) (hv : N.Valid) (hZ : Law Z)
    (hV : Dilates N U R V) (hW : Dilates N U S W) :
    ∃ T : H →L[ℂ] K, (∀ v, ‖T v‖ ≤ ‖v‖) ∧ (∀ x, T (V x) = W x) ∧
      ∀ y v, T (R.W y v) = S.W y (T v) := by
  obtain ⟨G,n,k,m,F,B,hB,hm⟩ := stinespring hv hZ hY U
  obtain ⟨L,hl,hl'⟩ := Minimal.embed hY hB hm hV
  obtain ⟨M,hm,hm'⟩ := Minimal.embed hY hB hm hW
  let T := M.toContinuousLinearMap.comp L.toContinuousLinearMap.adjoint
  refine ⟨T,?_,?_,?_⟩
  · intro v
    exact (M.norm_map _).le.trans (adjoint_contraction L v)
  · intro x
    change M (L.toContinuousLinearMap.adjoint (V x)) = _
    rw [← hl,isometry_adjoint,hm]
  · intro y v
    change M (L.toContinuousLinearMap.adjoint (R.W y v)) = _
    rw [adjoint_intertwines (R := F) (S := R) hY L.toContinuousLinearMap hl',hm']
    rfl

theorem transfer_effect (hY : Law Y) (hv : N.Valid) (hZ : Law Z)
    (hV : Dilates N U R V) (hW : Dilates N U S W)
    (P : Effect K) (hp : ∀ y w, P.val (S.W y w) = S.W y (P.val w)) :
    ∃ Q : Effect H, (∀ y v, Q.val (R.W y v) = R.W y (Q.val v)) ∧
      ∀ a c y, ⟪V a,Q.val (R.W y (V c))⟫_ℂ = ⟪W a,P.val (S.W y (W c))⟫_ℂ := by
  obtain ⟨T,ht,he,hw⟩ := dilation_link hY hv hZ hV hW
  refine ⟨⟨_,sandwich_effect T ht P⟩,?_,?_⟩
  · intro y v
    change T.adjoint (P.val (T (R.W y v))) = R.W y (T.adjoint (P.val (T v)))
    rw [hw,hp,adjoint_intertwines hY T hw]
  · intro a c y
    change ⟪V a,T.adjoint (P.val (T (R.W y (V c))))⟫_ℂ = _
    rw [T.adjoint_inner_right,hw,he,he]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma dyad_swap (u v : Tensor I H) (B : Op H) [CompleteSpace H] :
    (dyad v u).val B = conj ((dyad u v).val B.adjoint) := by
  change ⟪v,amplify I B u⟫_ℂ = conj ⟪u,amplify I B.adjoint v⟫_ℂ
  rw [inner_conj_symm,lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun i => (B.adjoint_inner_left (u i) (v i)).symm

lemma dyad_add_left (u v w : Tensor I H) :
    dyad (u+v) w = dyad u w + dyad v w := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  exact inner_add_left (𝕜 := ℂ) u v (amplify I B w)

lemma dyad_scale_left (u v : Tensor I H) (c : ℂ) :
    dyad (c • u) v = conj c • dyad u v := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  exact inner_smul_left (𝕜 := ℂ) u (amplify I B v) c

lemma incl_dyad [DecidableEq I] (x y : H) (i j : I) :
    dyad (incl i x) (incl j y) = if i = j then pure x y else 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  change ⟪incl i x,amplify I B (incl j y)⟫_ℂ = _
  rw [incl_apply,lp.inner_single_left,apply_amp,incl_apply]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,pure_eval,lp.single_apply_self]
  · rw [ite_eq_right h,lp.single_apply,Pi.single_eq_of_ne h,map_zero,inner_zero_right]
    rfl

def DyadBound (S : Trace H →ₗ[ℂ] ℂ) : Prop :=
  ∀ {I : Type} (u v : Tensor I H), ‖S (dyad u v)‖ ≤ ‖u‖ * ‖v‖

def DyadBound.right {S : Trace H →ₗ[ℂ] ℂ} (h : DyadBound S) (u : Tensor I H) :
    Tensor I H →L[ℂ] ℂ :=
  LinearMap.mkContinuous {
    toFun := fun v => S (dyad u v)
    map_add' := by intro v w; rw [dyad_add,map_add]
    map_smul' := by intro c v; rw [dyad_scale,map_smul]; rfl }
    ‖u‖ (fun v => h u v)

def DyadBound.left {S : Trace H →ₗ[ℂ] ℂ} (h : DyadBound S) (v : Tensor I H) :
    Tensor I H →L[ℂ] ℂ :=
  LinearMap.mkContinuous {
    toFun := fun u => conj (S (dyad u v))
    map_add' := by intro u w; rw [dyad_add_left,map_add,map_add]
    map_smul' := by
      intro c u
      rw [dyad_scale_left,map_smul,smul_eq_mul,map_mul,Complex.conj_conj]; rfl }
    ‖v‖ (fun u => by
      change ‖conj (S (dyad u v))‖ ≤ _
      rw [RCLike.norm_conj,mul_comm]
      exact h u v)

theorem trace_determination {S T : Trace H →ₗ[ℂ] ℂ}
    (hS : DyadBound S) (hT : DyadBound T)
    (h : ∀ x y, S (pure x y) = T (pure x y)) : S = T := by
  classical
  apply LinearMap.ext
  intro ρ
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  suffices he : hS.right u = hT.right u from DFunLike.congr_fun he v
  apply ext_single
  intro j y
  suffices he : hS.left (incl j y) = hT.left (incl j y) from
    (starRingEnd ℂ).injective (DFunLike.congr_fun he u)
  apply ext_single
  intro i x
  change conj (S (dyad (incl i x) (incl j y))) = conj (T (dyad (incl i x) (incl j y)))
  rw [incl_dyad]
  split
  · rw [h]
  · simp only [map_zero]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)
    {N : Wire X Y} {U F : (X.V → ℂ) →ₗ[ℂ] (Y.V → ℂ)}

include D in
theorem branch_bound (hv : N.Valid) (h : Split N U) (y : Y.V) :
    DyadBound ((LinearMap.proj y).comp (U.comp C.symbol)) := by
  intro I u v
  let ρ (i j : Tensor I C.Space) := dyad i j
  have hp : PositiveBlock ρ := ⟨I,id,fun _ _ => rfl⟩
  obtain ⟨h₁,h₂⟩ := h _ (C.normal hp)
  obtain ⟨J,w,hw⟩ := columns D _ h₁
  obtain ⟨K,z,hz⟩ := columns D _ h₂
  have ht (a : Tensor I C.Space) : ‖w a‖ ≤ ‖a‖ := by
    have he : ⟪w a,w a⟫_ℂ + ⟪z a,z a⟫_ℂ = ⟪a,a⟫_ℂ := by
      have e := congrArg₂ (· + ·) (hw a a 0) (hz a a 0)
      simp only [Regular.zero,Pi.sub_apply,hv.unital,add_sub_cancel] at e
      exact e.trans ((C.symbol_zero _).trans (tr_dyad a a))
    rw [ip_square,ip_square,ip_square,← Complex.ofReal_add,Complex.ofReal_inj] at he
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖z a‖]) (norm_nonneg _)
  change ‖U (C.symbols ρ u v) y‖ ≤ _
  have he : ⟪w u,(lifts J D.weyl).W y (w v)⟫_ℂ = U (C.symbols ρ u v) y := hw u v y
  rw [← he]
  apply (norm_inner_le_norm _ _).trans
  rw [LinearIsometry.norm_map]
  exact mul_le_mul (ht u) (ht v) (norm_nonneg _) (norm_nonneg _)


include D in
theorem branches_agree (hv : N.Valid) (h : Split N U) (k : Split N F)
    (he : ∀ x y, U (matrixInput C.weyl x y) = F (matrixInput C.weyl x y))
    (ρ : Trace C.Space) : U (C.symbol ρ) = F (C.symbol ρ) := by
  funext y
  have hh (x z : C.Space) : C.symbol (pure x z) = matrixInput C.weyl x z :=
    funext fun _ => pure_eval x z _
  exact DFunLike.congr_fun (trace_determination (branch_bound C D hv h y)
    (branch_bound C D hv k y) (fun x z => congrFun (by rw [hh,he] :
      U (C.symbol (pure x z)) = F (C.symbol (pure x z))) y)) ρ

variable [FiniteDimensional ℝ A] {I J : Type}
    {V : C.Space →ₗᵢ[ℂ] Tensor I D.Space}

/-- Every dominated CP branch is obtained from an environment effect in
any Stinespring dilation. Equality is on all trace-class inputs and all
output Weyl coefficients, including off-diagonal inputs. -/
theorem split_environment (b : HilbertBasis J ℂ D.Space) (hv : N.Valid)
    (hV : IsAction C D N (marginal V).T) (h : Split N U) :
    ∃ S : Effect (Tensor I ℂ),
      (∀ ρ, U (C.symbol ρ) = testBranch (lifts I D.weyl) V (Tensor.act b S.val) ρ) ∧
      ∀ ρ, U (C.symbol ρ) 0 = ((complement b V).T ρ).val S.val := by
  obtain ⟨J',W,P,hW,hP,hU⟩ := purify_branch C D hv h
  obtain ⟨Q,hQ,he⟩ := transfer_effect D.law hv C.law ((physical_dilation C D).mp hV) hW P hP
  obtain ⟨S,hs⟩ := effect_on_ancilla D b Q hQ
  obtain ⟨F,hF,hf⟩ := commutant_branch C D hV Q hQ
  have ha (x y : C.Space) : U (matrixInput C.weyl x y) = F (matrixInput C.weyl x y) := by
    have hh : C.symbol (pure x y) = matrixInput C.weyl x y := funext fun _ => pure_eval x y _
    have hx := hf (pure x y)
    rw [hh] at hx
    funext z
    rw [hx,testBranch_pure,he,hU]
  have hall (ρ) := (branches_agree C D hv h hF ha ρ).trans (hf ρ)
  simp only [hs] at hall
  refine ⟨S,hall,fun ρ => ?_⟩
  rw [hall,complement_eval]
  change (push V.toContinuousLinearMap ρ).val
    ((Tensor.act b S.val).comp ((lifts I D.weyl).W 0).toContinuousLinearMap) = _
  rw [show ((lifts I D.weyl).W 0).toContinuousLinearMap = 1 from
    ContinuousLinearMap.ext (lifts I D.weyl).zero,push_eval]
  rfl

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B) {N : Wire X Y}
    {T : Channel C.Space D.Space}

def Represents (U : (X.V → ℂ) →ₗ[ℂ] (Y.V → ℂ))
    (M : Trace C.Space →ₗ[ℂ] Trace D.Space) : Prop :=
  ∀ ρ, D.symbol (M ρ) = U (C.symbol ρ)

theorem split_of_dominated (ht : IsAction C D N T.T) (U : (X.V → ℂ) →ₗ[ℂ] (Y.V → ℂ))
    (M : Trace C.Space →ₗ[ℂ] Trace D.Space) (h : Represents C D U M)
    (hp : CP M) (hq : CP (T.T-M)) : Split N U := by
  intro L f hf
  obtain ⟨ρ,⟨hρ,rfl⟩,_⟩ := (matrix_trace_bochner C _).mp hf
  constructor
  · convert D.normal (cp_all D hp hρ) using 1
    exact funext fun i => funext fun j => (h _).symm
  · convert D.normal (cp_all D hq hρ) using 1
    funext i j
    change N.act (C.symbol (ρ i j)) - U (C.symbol (ρ i j)) =
      D.symbol ((T.T-M) (ρ i j))
    rw [LinearMap.sub_apply,map_sub,ht,h]

theorem dominated_extension (ht : IsAction C D N T.T)
    (M : Trace C.Space →ₗ[ℂ] Trace D.Space) (hp : CP M) (hq : CP (T.T-M)) :
    ∃ U, Split N U ∧ Represents C D U M := by
  obtain ⟨P,hP,_⟩ := trace_retraction C
  let U := D.symbol.comp (M.comp P)
  have he : Represents C D U M := by
    intro ρ
    change _ = D.symbol (M (P (C.symbol ρ)))
    rw [hP]
  exact ⟨U,split_of_dominated C D ht U M he hp hq,he⟩

theorem dominated_iff (ht : IsAction C D N T.T)
    (U : (X.V → ℂ) →ₗ[ℂ] (Y.V → ℂ)) :
    Split N U ↔ ∃! M, Represents C D U M ∧ CP M ∧ CP (T.T-M) := by
  constructor
  · intro h
    obtain ⟨P,hP,_⟩ := trace_retraction D
    let M := P.comp (U.comp C.symbol)
    have he : Represents C D U M := by
      intro ρ
      obtain ⟨σ,hσ,rfl⟩ := mixed ρ
      obtain ⟨τ,⟨_,hh⟩,_⟩ := (matrix_trace_bochner D _).mp (h _ (C.normal hσ)).1
      have he : D.symbol (τ true false) = U (C.symbol (σ true false)) :=
        congrFun (congrFun hh true) false
      change D.symbol (P (U (C.symbol (σ true false)))) = _
      rw [← he,hP]
    refine ⟨M,⟨he,?_,?_⟩,?_⟩
    · intro L _ ρ hρ
      apply (symbols_iff D _).mp
      convert (h _ (C.normal hρ)).1 using 1
      exact funext fun i => funext fun j => he _
    · intro L _ ρ hρ
      apply (symbols_iff D _).mp
      convert (h _ (C.normal hρ)).2 using 1
      funext i j
      change D.symbol ((T.T-M) (ρ i j)) =
        N.act (C.symbol (ρ i j)) - U (C.symbol (ρ i j))
      rw [LinearMap.sub_apply,map_sub,ht,he]
    · intro M' h'
      exact LinearMap.ext fun ρ => D.injective ((h'.1 ρ).trans (he ρ).symm)
  · rintro ⟨M,⟨h,hp,hq⟩,_⟩
    exact split_of_dominated C D ht U M h hp hq

end GaussianActivation.Oscillator

end
