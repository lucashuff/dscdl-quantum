module

public import GaussianActivationFull.ReferenceOperation

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


namespace Observables

def PositiveMatrix (F : I → I → Op H) : Prop :=
  PositiveKernel (fun a b : I × H => ⟪a.2,F a.1 b.1 b.2⟫_ℂ)

omit [CompleteSpace H] in
lemma rank_positive (e : I → H) : PositiveMatrix (fun i j => rankOne ℂ (e i) (e j)) := by
  intro Z _ x
  let v (i) := ⟪e (x i).1,(x i).2⟫_ℂ
  have he (i j : Z) : ⟪(x i).2,rankOne ℂ (e (x i).1) (e (x j).1) (x j).2⟫_ℂ =
      ⟪v i,v j⟫_ℂ := by
    unfold v
    rw [rankOne_apply,inner_smul_right,RCLike.inner_apply,inner_conj_symm]
  simp_rw [he]
  exact positive_kernel (D := 1) ContinuousLinearMap.isPositive_one v

omit [CompleteSpace H] in
lemma PositiveMatrix.amp {F : I → I → Op H} (h : PositiveMatrix F) (J : Type) :
    PositiveMatrix (fun i j => amplify J (F i j)) := by
  intro Z _ x
  let A (j : J) : Mat Z := Matrix.of fun i k =>
    ⟪(x i).2 j,F (x i).1 (x k).1 ((x k).2 j)⟫_ℂ
  have hp (j : J) : (A j).PosSemidef := h (fun i => ((x i).1,(x i).2 j))
  have ht : HasSum A (Matrix.of fun i k =>
      ⟪(x i).2,amplify J (F (x i).1 (x k).1) (x k).2⟫_ℂ) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
    simp only [Matrix.sum_apply]
    exact Tensor.inner_sum _ _ _
  apply posSemidef_is_closed.mem_of_tendsto ht
  filter_upwards with s
  change (∑ j ∈ s, A j).PosSemidef
  exact Matrix.posSemidef_sum _ fun j _ => hp j

theorem positive_block (ρ : I → I → Trace H)
    (h : PositiveKernel (fun x y : I × H => (ρ x.1 y.1).val (rankOne ℂ x.2 y.2))) :
    PositiveBlock ρ := by
  obtain ⟨F,_,_,_,q,hq,_⟩ := Operation.factor_kernel
    (fun x y : I × H => (ρ x.1 y.1).val (rankOne ℂ x.2 y.2)) h
  obtain ⟨D,a,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨E,c,_⟩ := exists_hilbertBasis ℂ F
  have hh (i j : I) (k l : D) :
      ⟪q (i,a k),q (j,a l)⟫_ℂ = ⟪a l,operator (ρ i j) (a k)⟫_ℂ := by
    rw [matrix_element]; exact hq _ _
  have hs (i : I) : HasSum (fun k => ‖q (i,a k)‖^2) (tr (ρ i i)).re := by
    have he := Complex.hasSum_re (basis_trace a (ρ i i) 1)
    simp only [one_apply_eq_self,← hh,ip_square,Complex.ofReal_re] at he
    exact he
  let v (i) : Tensor D F := ⟨fun k => q (i,a k),Tensor.mem (hs i).summable⟩
  refine ⟨E,fun i => Tensor.reverse a c (v i),fun i j => ?_⟩
  apply operator_injective
  apply Operation.basis_identifies a
  exact fun k l => (hh _ _ _ _).symm.trans (Operation.reverse_element a c (v i) (v j) k l).symm

end Observables

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


namespace Observables

/-- Complete positivity, subunitality, and normality in the ultraweak
topology, the dual pairing being with trace-class operators. -/
structure NormalBranch (Φ : Op K →ₗ[ℂ] Op H) : Prop where
  cp : ∀ {L : Type} [Fintype L] (F : L → L → Op K), PositiveMatrix F →
    PositiveMatrix (fun i j => Φ (F i j))
  sub : ∀ x : H, (⟪x,Φ 1 x⟫_ℂ).re ≤ ‖x‖^2
  normal : ∀ ρ : Trace H, ∃ σ : Trace K, ∀ B, σ.val B = ρ.val (Φ B)

theorem by_adjoint (S : Operation H K) : NormalBranch S.adj := by
  refine ⟨?_,?_,fun ρ => ⟨S.T ρ,S.adj_eval ρ⟩⟩
  · obtain ⟨J,U,h,rfl⟩ := S.stinespring
    intro D _ F hF Z _ x
    simp only [Operation.branch_dual,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    exact hF.amp J (fun i => ((x i).1,U (x i).2))
  intro x
  rw [← pure_eval,← Operation.adj_eval]
  have hh := S.bound (pure x x) ⟨Unit,incl () x,rfl⟩
  rw [pure_tr,ip_square,Complex.ofReal_re] at hh
  exact hh

variable {Φ : Op K →ₗ[ℂ] Op H}

omit [CompleteSpace H] in
theorem NormalBranch.predual (h : NormalBranch Φ) :
    ∃ S : Operation H K, ∀ ρ B, (S.T ρ).val B = ρ.val (Φ B) := by
  choose σ he using h.normal
  let T : Trace H →ₗ[ℂ] Trace K := {
    toFun := σ
    map_add' ρ η := Subtype.ext (LinearMap.ext fun B => by
      change (σ (ρ+η)).val B = (σ ρ).val B + (σ η).val B
      rw [he,he,he]; rfl)
    map_smul' c ρ := Subtype.ext (LinearMap.ext fun B => by
      change (σ (c • ρ)).val B = c • (σ ρ).val B
      rw [he,he]; rfl) }
  have hp : CP T := by
    rintro D _ ρ ⟨J,v,hv⟩
    apply positive_block
    intro Z _ x
    let e : Z → K := fun i => (x i).2
    have hm : PositiveMatrix (fun i j => Φ (rankOne ℂ (e i) (e j))) :=
      h.cp (L := Z) (fun i j => rankOne ℂ (e i) (e j)) (rank_positive e)
    have hj := hm.amp J (fun i : Z => (i,v (x i).1))
    change (Matrix.of fun i j =>
      (σ (ρ (x i).1 (x j).1)).val (rankOne ℂ (x i).2 (x j).2)).PosSemidef
    simp only [he,hv]
    exact hj
  refine ⟨⟨T,hp,?_⟩,he⟩
  rintro _ ⟨J,v,rfl⟩
  change ((σ (dyad v v)).val 1).re ≤ _
  rw [he,tr_dyad,ip_square,Complex.ofReal_re]
  exact hasSum_le (fun j => h.sub (v j)) (Complex.hasSum_re (Tensor.inner_sum (Φ 1) v v)) (norm_sum v)

theorem duality (Φ : Op K →ₗ[ℂ] Op H) :
    NormalBranch Φ ↔ ∃! S : Operation H K, S.adj = Φ := by
  constructor
  · intro h
    obtain ⟨S,he⟩ := h.predual
    have hh : S.adj = Φ := by
      apply LinearMap.ext
      intro B
      exact (S.adjoint_exists B).unique (S.adj_eval · B) (fun ρ => he ρ B)
    refine ⟨S,hh,fun R hR => R.determined S (fun u v => ?_)⟩
    exact Subtype.ext (LinearMap.ext fun B => by rw [R.adj_eval,he,hR])
  rintro ⟨S,rfl,_⟩
  exact by_adjoint S

end Observables

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


namespace Observables

omit [CompleteSpace H] in
theorem matrix_order [DecidableEq L] (Q : Op (Tensor L H)) :
    Q.IsPositive ↔ PositiveMatrix (fun i j => (coord i).comp (Q.comp (incl j))) := by
  constructor
  · intro hp D _ x
    have ht := positive_kernel hp (fun i => incl (x i).1 (x i).2)
    simpa only [ContinuousLinearMap.comp_apply,incl_apply,lp.inner_single_left,coord_apply] using ht
  intro hp
  rw [positive_iff]
  intro v
  have hv : ∑ i, incl i (v i) = v := (hasSum_fintype _).unique (lp.hasSum_single (by norm_num) v)
  have ht := (hp (fun i : L => (i,v i))).dotProduct_mulVec_nonneg (fun _ => 1)
  simp only [dotProduct,mulVec,Pi.star_apply,star_one,one_mul,mul_one,Matrix.of_apply,
    ContinuousLinearMap.comp_apply,coord_apply] at ht
  have he : ⟪v,Q v⟫_ℂ = ∑ i, ∑ j, ⟪v i,Q (incl j (v j)) i⟫_ℂ := by
    calc
      _ = ⟪∑ i, incl i (v i),Q (∑ j, incl j (v j))⟫_ℂ := by rw [hv]
      _ = _ := by
        simp only [map_sum,sum_inner,_root_.inner_sum,incl_apply,lp.inner_single_left]
        rw [Finset.sum_comm]
  rw [he]; exact ht

end Observables

end GaussianActivation.Oscillator

end
