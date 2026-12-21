module

public import GaussianActivationFull.ManyUses

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Tensor InnerProductSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ρ : Trace H} {s t : ℝ}

omit [CompleteSpace H] in
lemma compact_rank (x y : H) : IsCompactOperator (rankOne ℂ y x) :=
  (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ x)).continuous_comp
    (show Continuous fun c : ℂ => c • y by fun_prop)

theorem operator_compact (ρ : Trace H) : IsCompactOperator (operator ρ) := by
  classical
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  obtain ⟨D,hD⟩ := (nuclear_sum u v).of_norm
  have he : operator (dyad u v) = D := by
    ext y
    apply ext_inner_left ℂ
    intro x
    apply (dyad_elements u v x y).unique
    have hh := (hD.mapL (ContinuousLinearMap.apply ℂ H y)).mapL (innerSL ℂ x)
    simpa only [Function.comp_def,ContinuousLinearMap.apply_apply,innerSL_apply_apply,
      rankOne_apply,inner_smul_right] using hh
  rw [he]
  refine isCompactOperator_of_tendsto hD (Eventually.of_forall ?_)
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (compact_rank _ _).add ih

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Tensor InnerProductSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ρ : Trace H} {s t : ℝ}

open Module

lemma spectral_subspace (P : Op H) (z : ℂ) :
    CompleteSpace (End.eigenspace P.toLinearMap z) := by
  have hh : IsClosed (End.eigenspace P.toLinearMap z : Set H) := by
    change IsClosed {x | x ∈ End.eigenspace P.toLinearMap z}
    simp_rw [End.mem_eigenspace_iff]
    exact isClosed_eq P.continuous (continuous_const.smul continuous_id)
  exact hh.completeSpace_coe

theorem spectral_basis (P : Op H) (hc : IsCompactOperator P) (hp : P.IsPositive) :
    ∃ (I : Type) (b : HilbertBasis I ℂ H) (p : I → ℝ), ∀ i, P (b i) = (p i:ℂ) • b i := by
  let F := End.eigenspace P.toLinearMap
  let : ∀ z, CompleteSpace (F z) := spectral_subspace P
  choose J b hb using fun z => exists_hilbertBasis ℂ (F z)
  let f : (Σ z, J z) → H := fun i => ↑(b i.1 i.2)
  have h : Orthonormal ℂ f :=
    hp.isSymmetric.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (fun z => (b z).orthonormal)
  have ht : (Submodule.span ℂ (Set.range f))ᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hp.isSymmetric,
      ← Submodule.iInf_orthogonal]
    rw [Submodule.mem_iInf]
    intro z
    refine (Submodule.mem_orthogonal _ _).mpr fun y hy => ?_
    let w : F z := ⟨y,hy⟩
    have ha := (((b z).hasSum_repr w).mapL (F z).subtypeL).mapL (innerSL ℂ x)
    have hh (i : J z) : ⟪x,↑(b z i)⟫_ℂ = 0 := by
      rw [← inner_conj_symm]
      exact (congrArg (conj : ℂ → ℂ) ((Submodule.mem_orthogonal _ _).mp hx (f ⟨z,i⟩)
        (Submodule.subset_span ⟨⟨z,i⟩,rfl⟩))).trans (map_zero _)
    rw [← inner_conj_symm]
    suffices ⟪x,y⟫_ℂ = 0 by rw [this,map_zero]
    apply ha.unique
    simp [hh]
  refine ⟨_,HilbertBasis.mkOfOrthogonalEqBot h ht,fun i => i.1.re,fun i => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have he : P (f i) = i.1 • (f i) := End.mem_eigenspace_iff.mp (b i.1 i.2).property
  have hg := hp.inner_nonneg_right (f i)
  rw [he,inner_smul_right,ip_one (h.norm_eq_one i),mul_one] at hg
  have hn : (i.1.re:ℂ) = i.1 := Complex.ext rfl (Complex.nonneg_iff.mp hg).2
  change P (f i) = (i.1.re:ℂ) • (f i)
  rw [he,hn]

end GaussianActivation.Oscillator

end
