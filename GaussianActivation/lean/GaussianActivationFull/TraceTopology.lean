module

public import GaussianActivationFull.PhysicalOneWay
public import Mathlib.Analysis.Normed.Group.Completeness
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma traceNorm_scalar (ρ : Trace H) (z : ℂ) :
    traceNorm (z • ρ) ≤ ‖z‖ * traceNorm ρ := by
  apply traceNorm_le
  intro B hB
  rw [eval_smul]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (abs_eval ρ hB) (norm_nonneg _)

lemma scalar_norm (ρ : Trace H) (z : ℂ) :
    traceNorm (z • ρ) = ‖z‖ * traceNorm ρ := by
  apply le_antisymm (traceNorm_scalar _ _)
  by_cases hz : z = 0
  · rw [hz,norm_zero,zero_mul]
    exact traceNorm_nonneg _
  have he := traceNorm_scalar (z • ρ) z⁻¹
  rw [inv_smul_smul₀ hz,norm_inv,inv_mul_eq_div] at he
  rw [mul_comm]
  exact (le_div_iff₀ (norm_pos_iff.mpr hz)).mp he

lemma eval_op (ρ : Trace H) (B : Op H) :
    ‖ρ.val B‖ ≤ ‖B‖ * traceNorm ρ := by
  by_cases hz : ‖B‖ = 0
  · rw [norm_eq_zero.mp hz,map_zero,norm_zero,norm_zero,zero_mul]
  have hp : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  let z := ((‖B‖ : ℂ))⁻¹
  have hn : ‖z‖ = ‖B‖⁻¹ := by simp [z]
  have hb : Contractive (z • B) := by
    intro x
    rw [_root_.smul_apply,norm_smul,hn,inv_mul_le_iff₀ hp]
    exact B.le_opNorm x
  have he := abs_eval ρ hb
  rwa [map_smul,norm_smul,hn,inv_mul_le_iff₀ hp] at he

namespace TraceTopology

scoped instance : Norm (Trace H) := ⟨traceNorm⟩

theorem core : NormedSpace.Core ℂ (Trace H) where
  norm_nonneg := traceNorm_nonneg
  norm_smul := fun z ρ => scalar_norm ρ z
  norm_triangle ρ σ := by
    apply traceNorm_le
    intro B hB
    change (ρ.val B + σ.val B).re ≤ _
    rw [Complex.add_re]
    exact add_le_add (eval_le_traceNorm ρ hB) (eval_le_traceNorm σ hB)
  norm_eq_zero_iff ρ := by
    change traceNorm ρ = 0 ↔ _
    constructor
    · intro h
      apply Subtype.ext
      apply LinearMap.ext
      intro B
      exact norm_le_zero_iff.mp ((eval_op ρ B).trans_eq (by rw [h,mul_zero]))
    rintro rfl
    exact le_antisymm (traceNorm_le fun _ _ => le_rfl) (traceNorm_nonneg _)

scoped instance : NormedAddCommGroup (Trace H) := .ofCore (core (H := H))
scoped instance : NormedSpace ℂ (Trace H) := .ofCore (core (H := H))

end TraceTopology

open scoped TraceTopology

lemma trace_norm (ρ : Trace H) : ‖ρ‖ = traceNorm ρ := rfl

def atOp (B : Op H) : Trace H →L[ℂ] ℂ :=
  LinearMap.mkContinuous {
    toFun := fun ρ => ρ.val B
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } ‖B‖ (fun ρ => eval_op ρ B)

lemma atOp_apply (ρ : Trace H) (B : Op H) : atOp B ρ = ρ.val B := rfl

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem balanced (ρ : Trace H) :
    ∃ (I : Type) (u v : Tensor I H), ρ = dyad u v ∧ ‖u‖^2 ≤ ‖ρ‖ ∧ ‖v‖^2 ≤ ‖ρ‖ := by
  obtain ⟨σ,hσ,⟨I,u,rfl⟩,he⟩ := trace_modulus ρ
  obtain ⟨U,V,hU,_,hu,_⟩ := polar (operator ρ)
  have hn : ‖u‖^2 = ‖ρ‖ := by
    rw [trace_norm,he,tr_dyad,ip_square,Complex.ofReal_re]
  refine ⟨I,u,amplify I U u,?_,hn.le,(pow_le_pow_left₀ (norm_nonneg _)
    (amp_contract hU u) 2).trans_eq hn⟩
  have hh : left U (dyad u u) = ρ := operator_injective (by rw [operator_left,hσ,hu])
  refine hh.symm.trans (Subtype.ext (LinearMap.ext fun B => ?_))
  rw [left_eval]
  rfl

omit [CompleteSpace H] in
lemma branches_lp {I : ℕ → Type} (u : ∀ i, Tensor (I i) H)
    {c : ℕ → ℝ} (hc : Summable c) (hu : ∀ i, ‖u i‖^2 ≤ c i) :
    Memℓp (fun p : Sigma I => u p.1 p.2) 2 := by
  apply Tensor.mem
  apply (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun i => (norm_sum (u i)).summable,?_⟩
  simp_rw [(norm_sum _).tsum_eq]
  exact Summable.of_nonneg_of_le (fun i => sq_nonneg _) hu hc

theorem absolute_weak (ρ : ℕ → Trace H) (hs : Summable fun i => ‖ρ i‖) :
    ∃ σ : Trace H, ∀ B, HasSum (fun i => (ρ i).val B) (σ.val B) := by
  choose I u v hv using fun i => balanced (ρ i)
  let U : Tensor (Sigma I) H :=
    ⟨fun p => u p.1 p.2,branches_lp u hs (fun i => (hv i).2.1)⟩
  let V : Tensor (Sigma I) H :=
    ⟨fun p => v p.1 p.2,branches_lp v hs (fun i => (hv i).2.2)⟩
  refine ⟨dyad U V,fun B => ?_⟩
  apply (Tensor.inner_sum B U V).sigma
  intro i
  rw [(hv i).1]
  exact Tensor.inner_sum B (u i) (v i)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem absolute (ρ : ℕ → Trace H) (hs : Summable fun i => ‖ρ i‖) : Summable ρ := by
  obtain ⟨σ,hσ⟩ := absolute_weak ρ hs
  let c := ∑' i, ‖ρ i‖
  have ht : Tendsto (fun s : Finset ℕ => c - ∑ i ∈ s, ‖ρ i‖) atTop (𝓝 0) := by
    simpa only [c,sub_self] using (tendsto_const_nhds (x := c) (f := atTop)).sub hs.hasSum
  refine ⟨σ,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with s h
  rw [dist_comm,dist_eq_norm,trace_norm]
  refine lt_of_le_of_lt (traceNorm_le ?_) h
  intro B hB
  have hd : HasSum (fun i => ‖ρ i‖ - ((ρ i).val B).re) (c - (σ.val B).re) :=
    hs.hasSum.sub ((hσ B).mapL Complex.reCLM)
  have hu := hd.summable.sum_le_tsum s
    (fun i _ => show 0 ≤ ‖ρ i‖ - ((ρ i).val B).re from sub_nonneg.mpr (eval_le_traceNorm (ρ i) hB))
  rw [hd.tsum_eq,Finset.sum_sub_distrib] at hu
  rw [eval_sub,eval_sum,Complex.sub_re,Complex.re_sum]
  linarith only [hu]

namespace TraceTopology

scoped instance : CompleteSpace (Trace H) :=
  NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun ρ h =>
    ⟨_,(absolute ρ h).hasSum.tendsto_sum_nat⟩

end TraceTopology

lemma trace_integral {T : Type} [MeasurableSpace T] {μ : Measure T} {f : T → Trace H}
    (h : Integrable f μ) (B : Op H) :
    (∫ t, f t ∂μ).val B = ∫ t, (f t).val B ∂μ :=
  ((atOp B).integral_comp_comm h).symm

end GaussianActivation.Oscillator

end
