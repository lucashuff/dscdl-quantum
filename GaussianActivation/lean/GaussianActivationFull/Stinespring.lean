module

public import GaussianActivationFull.OperationKernel

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


open Boson.PositiveKernel

namespace Operation
variable (S : Operation H K)

omit [CompleteSpace H] in
theorem columns (b : HilbertBasis I ℂ K) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
    (_ : CompleteSpace F) (W : H →ₗ[ℂ] Tensor I F),
    (∀ u, ‖W u‖ ≤ ‖u‖) ∧ ∀ u v i j,
      ⟪W u i,W v j⟫_ℂ = ⟪b j,operator (S.T (pure u v)) (b i)⟫_ℂ := by
  obtain ⟨F,_,_,_,q,hq⟩ := S.vectors
  have h (u : H) : HasSum (fun i => ‖q (b i) u‖^2) (tr (S.T (pure u u))).re := by
    have hh := Complex.hasSum_re (basis_trace b (S.T (pure u u)) 1)
    simp only [one_apply_eq_self,← hq,ip_square,Complex.ofReal_re] at hh
    exact hh
  let W : H →ₗ[ℂ] Tensor I F := {
    toFun u := ⟨fun i => q (b i) u,Tensor.mem (h u).summable⟩
    map_add' := fun u v => Tensor.ext fun i => map_add (q (b i)) u v
    map_smul' := fun z u => Tensor.ext fun i => map_smul (q (b i)) z u }
  refine ⟨F,_,_,inferInstance,W,fun u => ?_,fun u v i j => hq _ _ _ _⟩
  have hb := S.bound (pure u u) ⟨Unit,incl () u,rfl⟩
  rw [pure_tr,ip_square,Complex.ofReal_re] at hb
  exact le_of_sq_le_sq (((norm_sum (W u)).unique (h u)).le.trans hb) (norm_nonneg _)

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

omit [CompleteSpace H] in
lemma reverse_element (a : HilbertBasis I ℂ K) (c : HilbertBasis J ℂ H)
    (v w : Tensor I H) (i k : I) :
    ⟪a k,operator (dyad (Tensor.reverse a c v) (Tensor.reverse a c w)) (a i)⟫_ℂ =
      ⟪v i,w k⟫_ℂ := by
  rw [← (dyad_elements _ _ _ _).tsum_eq,← (c.hasSum_inner_mul_inner (v i) (w k)).tsum_eq]
  apply tsum_congr
  intro j
  rw [reverse_coord,← inner_conj_symm (𝕜 := ℂ) (Tensor.reverse a c v j) (a i),reverse_coord,
    inner_conj_symm]

omit [CompleteSpace H] [CompleteSpace K] in
lemma rev_norm (a : HilbertBasis I ℂ K) (c : HilbertBasis J ℂ H) (v : Tensor I H) :
    ‖Tensor.reverse a c v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (norm_sum _).tsum_eq,← (rotate c I).norm_map v,← (norm_sum _).tsum_eq]
  exact tsum_congr fun j => congrArg (· ^ 2) (a.repr.symm.norm_map (rotate c I v j))

omit [CompleteSpace H] in
lemma basis_eq (b : HilbertBasis I ℂ H) (x y : H)
    (he : ∀ i, ⟪b i,x⟫_ℂ = ⟪b i,y⟫_ℂ) : x = y := by
  apply b.repr.injective
  exact Tensor.ext fun i => by rw [b.repr_apply_apply,b.repr_apply_apply,he]

lemma basis_identifies (b : HilbertBasis I ℂ H) (A B : Op H)
    (he : ∀ i j, ⟪b j,A (b i)⟫_ℂ = ⟪b j,B (b i)⟫_ℂ) : A = B := by
  ext x
  apply basis_eq b
  intro j
  rw [← A.adjoint_inner_left,← B.adjoint_inner_left]
  suffices A.adjoint (b j) = B.adjoint (b j) by rw [this]
  apply basis_eq b
  intro i
  rw [← inner_conj_symm (𝕜 := ℂ) (b i) (A.adjoint (b j)),← inner_conj_symm (𝕜 := ℂ) (b i) (B.adjoint (b j)),
    A.adjoint_inner_left,B.adjoint_inner_left,he]

omit [CompleteSpace H] in
theorem representation : ∃ (J : Type) (U : H →L[ℂ] Tensor J K), (∀ x, ‖U x‖ ≤ ‖x‖) ∧
    ∀ u v, S.T (pure u v) = dyad (U u) (U v) := by
  obtain ⟨I,a,_⟩ := exists_hilbertBasis ℂ K
  obtain ⟨F,_,_,_,W,hw,hc⟩ := S.columns a
  obtain ⟨J,c,_⟩ := exists_hilbertBasis ℂ F
  let Q := (amplify J a.repr.symm.toLinearIsometry.toContinuousLinearMap).comp
    (rotate c I).toLinearIsometry.toContinuousLinearMap
  let V := Q.toLinearMap.comp W
  have hn (x) : ‖V x‖ ≤ ‖x‖ := (rev_norm a c (W x)).le.trans (hw x)
  let U := V.mkContinuous 1 fun x => (hn x).trans_eq (one_mul _).symm
  refine ⟨J,U,hn,fun u v => operator_injective (basis_identifies a _ _ fun i j => ?_)⟩
  exact (hc u v i j).symm.trans (reverse_element a c (W u) (W v) i j).symm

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

def branch (U : H →L[ℂ] Tensor J K) (h : ∀ x, ‖U x‖ ≤ ‖x‖) : Operation H K where
  T := reduce.comp (push U)
  cp _ hρ := (partialTrace J K).cp _ (push_cp U _ hρ)
  bound := by
    rintro _ ⟨I,v,rfl⟩
    change (tr ((partialTrace J K).T (push U (dyad v v)))).re ≤ _
    rw [(partialTrace J K).tp,push_dyad,tr_dyad,tr_dyad,ip_square,ip_square,
      Complex.ofReal_re,Complex.ofReal_re]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0) fun i => h (v i)

lemma branch_pure (U : H →L[ℂ] Tensor J K) (h : ∀ x, ‖U x‖ ≤ ‖x‖) (u v : H) :
    (branch U h).T (pure u v) = dyad (U u) (U v) := by
  change reduce (push U (pure u v)) = _
  rw [push_pure,reduce_pure]

theorem stinespring :
    ∃ (J : Type) (U : H →L[ℂ] Tensor J K) (h : ∀ x, ‖U x‖ ≤ ‖x‖), S = branch U h := by
  obtain ⟨J,U,h,hU⟩ := S.representation
  exact ⟨J,U,h,S.determined _ fun u v => (hU _ _).trans (branch_pure U h u v).symm⟩

end Operation

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


def Channel.toOperation (T : Channel H K) : Operation H K :=
  ⟨T.T,T.cp,fun ρ _ => by rw [T.tp]⟩

theorem Channel.stinespring (T : Channel H K) :
    ∃ (J : Type) (V : H →ₗᵢ[ℂ] Tensor J K), T = marginal V := by
  obtain ⟨J,U,h,hU⟩ := T.toOperation.stinespring
  have he : T.T = (Operation.branch U h).T := congrArg Operation.T hU
  have hn (u) : ‖U u‖ = ‖u‖ := by
    have hp := T.tp (pure u u)
    rw [he,Operation.branch_pure,tr_dyad,pure_tr,ip_square,ip_square] at hp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective hp)
  let V : H →ₗᵢ[ℂ] Tensor J K := ⟨U.toLinearMap,hn⟩
  have hh : T.T = (marginal V).T := he
  exact ⟨J,V,by cases T; unfold marginal; congr⟩

theorem Channel.general_linked (T : Channel H K) (x : Tensor J (Tensor I H)) :
    ∃ (L : Type) (y : Tensor L (Tensor I K)), Linked T x y ∧ tr (dyad y y) = tr (dyad x x) := by
  obtain ⟨L,V,rfl⟩ := T.stinespring
  exact ⟨_,linked_exists V x⟩

end GaussianActivation.Oscillator

end
