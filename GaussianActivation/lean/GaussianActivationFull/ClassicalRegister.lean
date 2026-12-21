module

public import GaussianActivationFull.GaussianAction

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology ENNReal

variable {H K I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {d : ℕ}

namespace RegisterOp

variable [Fintype I] [DecidableEq I]

/-- Classical and quantum registers as a single trace-class operator.
The blocks can have arbitrary trace, including zero. -/
def record (ρ : I → Trace H) : Trace (Tensor I H) :=
  ∑ i, push (incl i) (ρ i)

def diagonal (B : I → Op H) : Op (Tensor I H) :=
  ∑ i, (incl i).comp ((B i).comp (coord i))

omit [CompleteSpace H] in
lemma diagonal_apply (B : I → Op H) (u : Tensor I H) (j : I) :
    diagonal B u j = B j (u j) := by
  change coord j _ = _
  rw [diagonal,_root_.sum_apply,map_sum]
  rw [Finset.sum_eq_single j]
  · simp [coord_apply,incl_apply,lp.single_apply]
  · intro i _ h
    simp [coord_apply,incl_apply,lp.single_apply,Ne.symm h]
  simp

omit [CompleteSpace H] in
lemma diagonal_contractive {B : I → Op H} (h : ∀ i, Contractive (B i)) :
    Contractive (diagonal B) := by
  intro u
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  rw [diagonal_apply]
  exact h i _

omit [Fintype I] in
lemma embed_adjoint (i : I) : (incl i : H →L[ℂ] Tensor I H).adjoint = coord i := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,incl_apply,lp.inner_single_left]
  rfl

omit [Fintype I] [CompleteSpace H] in
lemma embed_norm (i : I) (x : H) : ‖incl i x‖ = ‖x‖ := by
  rw [incl_apply,lp.norm_single (by norm_num)]

lemma record_eval (ρ : I → Trace H) (B : Op (Tensor I H)) :
    (record ρ).val B = ∑ i, (ρ i).val ((coord i).comp (B.comp (incl i))) := by
  simp only [record,eval_sum,push_eval,embed_adjoint]

lemma record_diag (ρ : I → Trace H) (B : I → Op H) :
    (record ρ).val (diagonal B) = ∑ i, (ρ i).val (B i) := by
  rw [record_eval]
  refine Finset.sum_congr rfl fun i _ => congrArg (ρ i).val ?_
  apply ContinuousLinearMap.ext
  intro x
  simp [coord_apply,diagonal_apply,incl_apply,lp.single_apply]

end RegisterOp

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology ENNReal

variable {H K I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {d : ℕ}

namespace RegisterOp

lemma norm_attained (ρ : Trace H) : ∃ V : Op H, Contractive V ∧ (ρ.val V).re = traceNorm ρ := by
  obtain ⟨σ,hσ,_,h⟩ := trace_modulus ρ
  obtain ⟨_,V,_,hV,_,hv⟩ := polar (operator ρ)
  have he : left V ρ = σ := operator_injective (by rw [operator_left,hv,hσ])
  refine ⟨V,hV,?_⟩
  rw [h,← he,tr,left_eval]
  rfl

variable [Fintype I] [DecidableEq I]

theorem record_norm (ρ : I → Trace H) : traceNorm (record ρ) = ∑ i, traceNorm (ρ i) := by
  apply le_antisymm
  · refine traceNorm_le fun B hB => ?_
    rw [record_eval,Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => eval_le_traceNorm _ (fun x => ?_)
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,coord_apply]
    exact (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) _ _).trans
      ((hB _).trans_eq (embed_norm _ _))
  choose V hV hv using fun i => norm_attained (ρ i)
  have h := eval_le_traceNorm (record ρ) (diagonal_contractive hV)
  rwa [record_diag,Complex.re_sum,Finset.sum_congr rfl (fun i _ => hv i)] at h

lemma record_sub (ρ σ : I → Trace H) :
    record ρ - record σ = record (fun i => ρ i - σ i) := by
  simp only [record,map_sub,Finset.sum_sub_distrib]

lemma tr_record (ρ : I → Trace H) : tr (record ρ) = ∑ i, tr (ρ i) := by
  unfold tr
  rw [record_eval]
  refine Finset.sum_congr rfl fun i _ => congrArg (ρ i).val ?_
  apply ContinuousLinearMap.ext
  intro x
  change incl i x i = x
  simp [incl_apply,lp.single_apply]

theorem reduce_record (ρ : I → Trace H) : reduce (record ρ) = ∑ i, ρ i := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  rw [reduce_eval,record_eval,eval_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg (ρ i).val ?_
  apply ContinuousLinearMap.ext
  intro x
  simp [coord_apply,incl_apply,lp.single_apply]

end RegisterOp

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology ENNReal

variable {H K I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {d : ℕ}

namespace RegisterOp

variable [Fintype I] [DecidableEq I]

lemma record_pair (b : HilbertBasis J ℂ H) (ρ : I → Trace H) (M : Op (Tensor I ℂ)) (B : Op H) :
    (record ρ).val ((Tensor.act b M).comp (amplify I B)) =
      ∑ i, ⟪incl i (1:ℂ), M (incl i 1)⟫_ℂ * (ρ i).val B := by
  rw [record_eval]
  apply Finset.sum_congr rfl
  intro i _
  have he : (coord i).comp (((Tensor.act b M).comp (amplify I B)).comp (incl i)) =
      ⟪incl i (1:ℂ), M (incl i 1)⟫_ℂ • B := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,coord_apply]
    rw [show amplify I B (incl i x) = incl i (B x) from Tensor.single B i x,act_incl,
      _root_.smul_apply,incl_apply,lp.inner_single_left]
    simp
  rw [he,map_smul,smul_eq_mul]

lemma record_positive {ρ : I → Trace H} (hp : ∀ i, Positive (ρ i)) : Positive (record ρ) := by
  apply (positive_operator _).mpr
  rw [positive_iff]
  intro x
  rw [matrix_element,record_eval]
  refine Finset.sum_nonneg fun i _ => ?_
  obtain ⟨L,u,h⟩ := hp i
  rw [h,← embed_adjoint,← push_pair]
  rw [← matrix_element]
  exact (positive_iff _).mp (operator_positive _) _

def send (ρ : Fin d → Trace H) : Trace (Tensor (Fin d) H) :=
  (d:ℂ)⁻¹ • record ρ

def independent (ρ : Fin d → Trace H) := send (fun _ : Fin d => average ρ)

theorem normalized {ρ : Fin d → Trace H} (hd : 0 < d) (hp : ∀ i, State (ρ i)) :
    State (send ρ) := by
  constructor
  · obtain ⟨L,u,h⟩ := record_positive (fun i => (hp i).1)
    unfold send
    rw [h,← Complex.ofReal_natCast,← Complex.ofReal_inv,← KeyModel.scale_dyad _ _ _ (by positivity)]
    exact ⟨_,_,rfl⟩
  change (d:ℂ)⁻¹ * tr (record ρ) = 1
  rw [tr_record]
  simp [fun i => (hp i).2, show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne']

lemma environment_marginal (ρ : Fin d → Trace H) : reduce (send ρ) = average ρ := by
  unfold send average
  rw [map_smul,reduce_record]

theorem operator_distance (ρ : Fin d → Trace H) :
    traceNorm (send ρ - independent ρ) / 2 = secrecyError ρ := by
  simp only [independent,send,← smul_sub,record_sub,scalar_norm,norm_inv,Complex.norm_natCast,
    record_norm,secrecyError,← Finset.sum_div]
  ring

end RegisterOp

end GaussianActivation.Oscillator

end
