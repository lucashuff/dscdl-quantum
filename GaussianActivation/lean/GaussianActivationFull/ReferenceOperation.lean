module

public import GaussianActivationFull.Stinespring

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


lemma matrix_slices (ρ : Trace (Tensor I H)) (i j : I) :
    ∃ σ : Trace H, ∀ B, σ.val B = ρ.val ((coord i).adjoint.comp (B.comp (coord j))) := by
  obtain ⟨J,u,v,rfl⟩ := expansion ρ
  refine ⟨dyad (cut u i) (cut v j),fun B => ?_⟩
  apply (Tensor.inner_sum _ _ _).unique
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    coord_apply,cut_apply] using!
    (Tensor.inner_sum ((coord i).adjoint.comp (B.comp (coord j))) u v)

def slice (ρ : Trace (Tensor I H)) (i j : I) := (matrix_slices ρ i j).choose

lemma slice_eval (ρ : Trace (Tensor I H)) (i j : I) (B) :
    (slice ρ i j).val B = ρ.val ((coord i).adjoint.comp (B.comp (coord j))) :=
  (matrix_slices ρ i j).choose_spec _

lemma slice_dyad (u v : Tensor J (Tensor I H)) (i j : I) :
    slice (dyad u v) i j = dyad (cut u i) (cut v j) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  rw [slice_eval]
  symm
  apply (Tensor.inner_sum _ _ _).unique
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    coord_apply,cut_apply] using!
    (Tensor.inner_sum ((coord i).adjoint.comp (B.comp (coord j))) u v)

lemma slice_blocks [DecidableEq I] (ρ : Trace (Tensor I H)) : Blocks (operator ρ) (slice ρ) := by
  obtain ⟨J,u,v,rfl⟩ := expansion ρ
  intro i j x y
  rw [slice_dyad,← (dyad_elements _ _ _ _).tsum_eq,← (dyad_elements (cut u i) _ _ _).tsum_eq]
  apply tsum_congr
  intro k
  rw [incl_apply,incl_apply,lp.inner_single_left,lp.inner_single_right]
  rfl

lemma slice_unique {ρ σ : Trace (Tensor I H)} (h : ∀ i j, slice ρ i j = slice σ i j) : ρ = σ := by
  classical
  exact operator_injective ((slice_blocks ρ).unique (by rw [funext fun i => funext (h i)]; exact slice_blocks σ))

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


open Boson.PositiveKernel

namespace Operation
variable (S : Operation H K)

def over (I : Type) (U : H →L[ℂ] Tensor J K) : Tensor I H →L[ℂ] Tensor J (Tensor I K) := by
  let W : Tensor I H →ₗ[ℂ] Tensor J (Tensor I K) := {
    toFun := fun x => swap (amplify I U x)
    map_add' := fun x y => by
      rw [map_add]; exact Tensor.ext fun _ => Tensor.ext fun _ => rfl
    map_smul' := fun c x => by
      rw [map_smul]; exact Tensor.ext fun _ => Tensor.ext fun _ => rfl }
  refine W.mkContinuous ‖amplify I U‖ fun x => ?_
  have he : ‖W x‖^2 = ‖amplify I U x‖^2 := by
    apply Complex.ofReal_injective
    rw [← ip_square,← ip_square]
    exact swap_inner _ _
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he]
  exact (amplify I U).le_opNorm x

omit [CompleteSpace H] [CompleteSpace K] in
lemma over_norm (I : Type) (U : H →L[ℂ] Tensor J K) (h : ∀ x, ‖U x‖ ≤ ‖x‖) (x : Tensor I H) :
    ‖over I U x‖ ≤ ‖x‖ := by
  have he : ‖over I U x‖^2 = ‖amplify I U x‖^2 := by
    apply Complex.ofReal_injective
    rw [← ip_square,← ip_square]
    exact swap_inner _ _
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he]
  exact lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0) fun i => h (x i)

def Lifts (R : Operation (Tensor I H) (Tensor I K)) :=
  ∀ ρ i j, slice (R.T ρ) i j = S.T (slice ρ i j)

lemma branch_dyad (U : H →L[ℂ] Tensor J K) (h : ∀ x, ‖U x‖ ≤ ‖x‖) (u v : Tensor I H) :
    (branch U h).T (dyad u v) = dyad (flat (amplify I U u)) (flat (amplify I U v)) :=
  (congrArg reduce (push_dyad U u v)).trans (reduce_dyad _ _)

lemma over_lifts (I : Type) (U : H →L[ℂ] Tensor J K) (h : ∀ x, ‖U x‖ ≤ ‖x‖) :
    (branch U h).Lifts (branch (over I U) (over_norm I U h)) := by
  intro ρ i j
  obtain ⟨D,u,v,rfl⟩ := expansion ρ
  have hs (w : Tensor D (Tensor I H)) (k) :
      cut (flat (amplify D (over I U) w)) k = flat (amplify D U (cut w k)) :=
    Tensor.ext fun _ => rfl
  simp only [branch_dyad,slice_dyad,hs]

/-- Complete positivity against every finite matrix algebra already gives
a unique operation with an arbitrary reference Hilbert space. -/
theorem amplification (I : Type) : ∃! R : Operation (Tensor I H) (Tensor I K), S.Lifts R := by
  obtain ⟨J,U,h,rfl⟩ := S.stinespring
  refine ⟨_,over_lifts I U h,fun R hR => ?_⟩
  apply determined
  intro u v
  exact slice_unique fun i j =>
    (hR _ i j).trans ((over_lifts I U h) _ i j).symm

def extension (I : Type) := (S.amplification I).choose

lemma extension_lifts (I : Type) : S.Lifts (S.extension I) :=
  (S.amplification I).choose_spec.1

end Operation

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


open Boson.PositiveKernel

namespace Operation
variable (S : Operation H K)

omit [CompleteSpace H] [CompleteSpace K] in
lemma reference {D : Type} (a : HilbertBasis D ℂ H) (b : HilbertBasis J ℂ K) (T : H →L[ℂ] K)
    (P : Op (Tensor I ℂ)) (v : Tensor I H) :
    amplify I T (Tensor.act a P v) = Tensor.act b P (amplify I T v) := by
  classical
  have he : (amplify I T).comp (Tensor.act a P) = (Tensor.act b P).comp (amplify I T) := by
    apply ext_single
    intro i x
    apply Tensor.ext
    intro j
    change T (Tensor.act a P (incl i x) j) = Tensor.act b P (amplify I T (incl i x)) j
    rw [show amplify I T (incl i x) = incl i (T x) from Tensor.single T i x,
      act_incl,act_incl,map_smul]
  exact DFunLike.congr_fun he v

end Operation

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


open Boson.PositiveKernel

namespace Operation
variable (S : Operation H K)

omit [CompleteSpace H] [CompleteSpace K] in
lemma over_act {D : Type} (a : HilbertBasis D ℂ H) (b : HilbertBasis J ℂ K)
    {F : Type} (U : H →L[ℂ] Tensor F K) (P : Op (Tensor I ℂ)) (v : Tensor I H) :
    over I U (Tensor.act a P v) = amplify F (Tensor.act b P) (over I U v) := by
  apply Tensor.ext
  intro j
  exact reference a b ((coord j).comp U) P v

lemma branch_dual (U : H →L[ℂ] Tensor J K) (h : ∀ x, ‖U x‖ ≤ ‖x‖) (B : Op K) :
    (branch U h).adj B = U.adjoint.comp ((amplify J B).comp U) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [← pure_eval,← adj_eval,branch_pure,ContinuousLinearMap.comp_apply,U.adjoint_inner_right]
  rfl

theorem extension_dual {D : Type} (a : HilbertBasis D ℂ H) (b : HilbertBasis J ℂ K)
    (P : Op (Tensor I ℂ)) (B : Op K) :
    (S.extension I).adj ((amplify I B).comp (Tensor.act b P)) =
      (amplify I (S.adj B)).comp (Tensor.act a P) := by
  obtain ⟨F,U,h,rfl⟩ := S.stinespring
  have he : (branch U h).extension I = branch (over I U) (over_norm I U h) :=
    ((branch U h).amplification I).unique ((branch U h).extension_lifts I) (over_lifts I U h)
  rw [he,branch_dual,branch_dual]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  have hh : amplify F ((amplify I B).comp (Tensor.act b P)) (over I U v) =
      swap (amplify I (amplify F B) (amplify I U (Tensor.act a P v))) := by
    rw [show swap (amplify I (amplify F B) (amplify I U (Tensor.act a P v))) =
      amplify F (amplify I B) (over I U (Tensor.act a P v)) from Tensor.ext fun _ => Tensor.ext fun _ => rfl,
      over_act a b]
    rfl
  rw [hh]
  change ⟪swap (amplify I U u),swap _⟫_ℂ = _
  rw [swap_inner,lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun i => (U.adjoint_inner_right (u i) (amplify F B (U (Tensor.act a P v i)))).symm

end Operation

end GaussianActivation.Oscillator

end
