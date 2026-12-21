module

public import GaussianActivationFull.Heisenberg

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


variable {D : Type} {X : System} {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℝ A] (C : Chart X A) (U : Regular X H)
    (V : H ≃ₗᵢ[ℂ] Tensor I C.Space) (c : HilbertBasis D ℂ K) (v : H)

/-- The scalar law used for arbitrary transcript events is exactly the
local branch applied to the purification and paired with the remote
observable tensored with identity on the retained local output. -/
theorem branch_probability (hv : Multiplicity C U V) (S : Operation C.Space K)
    {Q : Op H} (hq : OneWay.Commutes U Q) :
    ((S.extension I).T (pure (V v) (V v))).val (Tensor.act c (compress (reset C V) Q)) =
    tr (S.T (dyad (V (Q.adjoint v)) (V v))) := by
  obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ C.Space
  let P := compress (reset C V) Q
  have he : (amplify I (1 : Op K)).comp (Tensor.act c P) = Tensor.act c P := by
    rw [Tensor.one]; rfl
  change ((S.extension I).T (pure _ _)).val (Tensor.act c P) = (S.T _).val 1
  rw [← he,Operation.adj_eval,S.extension_dual b c,Operation.adj_eval,pure_eval,
    ContinuousLinearMap.comp_apply,← Tensor.act_commutes b P]
  change ⟪V v,Tensor.act b (compress (reset C V) Q) (amplify I (S.adj 1) (V v))⟫_ℂ =
    ⟪V (Q.adjoint v),amplify I (S.adj 1) (V v)⟫_ℂ
  rw [reset_commuting C U V hv b hq,compress_equiv,LinearIsometryEquiv.symm_symm]
  generalize amplify I (S.adj 1) (V v) = y
  obtain ⟨x,rfl⟩ := V.surjective y
  rw [V.symm_apply_apply,V.inner_map_map,V.inner_map_map,Q.adjoint_inner_left]

open MeasureTheory

theorem Outcomes.on_purification {T : Type} [MeasurableSpace T] {d : ℕ}
    (M : Instrument C.Space K d T) {μ : Measure T} {σ : Fin d → T → Trace H}
    (hv : Multiplicity C U V) (h : Outcomes C U V M v μ σ)
    (i : Fin d) (Q : Op H) (hq : OneWay.Commutes U Q) :
    RN μ (fun s => (((M.branch i s).extension I).T (pure (V v) (V v))).val
      (Tensor.act c (compress (reset C V) Q))) (fun t => (σ i t).val Q) := by
  simp_rw [branch_probability C U V c v hv _ hq]
  exact h.born i Q hq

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
lemma act_one (b : HilbertBasis J ℂ H) : Tensor.act b (1 : Op (Tensor I ℂ)) = 1 := by
  ext x : 1
  apply (rotate b I).injective
  rw [rotate_act,Tensor.one]; rfl

theorem extension_trace (ρ : Trace (Tensor I H)) :
    tr ((S.extension I).T ρ) = tr (S.T (reduce ρ)) := by
  obtain ⟨D,a,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨F,b,_⟩ := exists_hilbertBasis ℂ K
  have hh := S.extension_dual a b (1 : Op (Tensor I ℂ)) 1
  rw [Tensor.one,act_one,act_one] at hh
  change (S.extension I).adj 1 = amplify I (S.adj 1) at hh
  rw [tr,tr,adj_eval,adj_eval,hh,reduce_eval]

omit [CompleteSpace H] [CompleteSpace K] in
theorem branch_norm (u v : Tensor I H) : ‖S.T (dyad u v)‖ ≤
    (tr (S.T (dyad u u))).re + (tr (S.T (dyad v v))).re := by
  let a : Bool → Tensor I H := fun i => if i then v else u
  obtain ⟨J,w,hw⟩ := S.cp (fun i j => dyad (a i) (a j)) ⟨I,a,fun _ _ => rfl⟩
  change traceNorm (S.T (dyad (a false) (a true))) ≤
    (tr (S.T (dyad (a false) (a false)))).re + (tr (S.T (dyad (a true) (a true)))).re
  dsimp only at hw
  simp only [hw,tr_dyad,ip_square,Complex.ofReal_re]
  exact (traceNorm_dyad _ _).trans (by nlinarith [sq_nonneg (‖w false‖ - ‖w true‖)])

end Operation

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


open MeasureTheory
namespace Instrument
variable {T : Type} [MeasurableSpace T] {d : ℕ} (M : Instrument H K d T)

/-- Countable additivity persists in trace norm on the entire
reference-output space, for every trace-class argument. -/
theorem extension_sum (i : Fin d) (ρ : Trace (Tensor I H)) {f : ℕ → Set T}
    (hf : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Function.onFun Disjoint f)) :
    HasSum (fun n => ((M.branch i (f n)).extension I).T ρ)
      (((M.branch i (⋃ n, f n)).extension I).T ρ) := by
  let S n := ((M.branch i (f n)).extension I)
  have hs : Summable fun n => (S n).T ρ := by
    obtain ⟨J,u,v,rfl⟩ := expansion ρ
    have ha (w : Tensor J (Tensor I H)) :
        Summable (fun n => (tr ((S n).T (dyad w w))).re) := by
      simp only [S,Operation.extension_trace]
      exact (Complex.hasSum_re ((M.additive i (reduce (dyad w w)) 1).2 hf hd)).summable
    exact Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => (S n).branch_norm u v) ((ha u).add (ha v)))
  convert hs.hasSum using 1
  apply slice_unique
  intro j k
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  rw [Operation.extension_lifts,slice_eval]
  apply HasSum.unique ((M.additive i (slice ρ j k) B).2 hf hd)
  have he := hs.hasSum.mapL (atOp ((coord j).adjoint.comp (B.comp (coord k))))
  have eq (s : Set T) := (M.branch i s).extension_lifts I ρ j k
  simpa only [Function.comp_def,atOp_apply,← slice_eval,S,eq] using he

def extension (I : Type) : Instrument (Tensor I H) (Tensor I K) d T where
  branch i s := (M.branch i s).extension I
  additive i ρ B := by
    constructor
    · have hz : ((M.branch i ∅).extension I).T ρ = 0 := by
        apply slice_unique
        intro j k
        apply Subtype.ext
        apply LinearMap.ext
        intro A
        rw [Operation.extension_lifts,slice_eval]
        exact (M.additive i (slice ρ j k) A).1
      simp only [hz]; rfl
    intro f hf hd
    exact (M.extension_sum i ρ hf hd).mapL (atOp B)
  tp ρ := by
    simp only [Operation.extension_trace]
    exact (M.tp (reduce ρ)).trans ((partialTrace I H).tp ρ)

end Instrument

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


namespace Observables

open MeasureTheory
variable {T : Type} [MeasurableSpace T] {d : ℕ}

structure IsInstrument (F : Fin d → Set T → Op K →ₗ[ℂ] Op H) : Prop where
  branch : ∀ i s, NormalBranch (F i s)
  additive : ∀ i ρ B, Series (fun s => (ρ : Trace H).val (F i s B))
  total : ∑ i, F i Set.univ 1 = 1

theorem instrument_iff (F : Fin d → Set T → Op K →ₗ[ℂ] Op H) :
    IsInstrument F ↔ ∃ M : Instrument H K d T, ∀ i s, (M.branch i s).adj = F i s := by
  constructor
  · intro h
    choose S hs using fun i s => ((duality _).mp (h.branch i s)).exists
    refine ⟨⟨S,?_,?_⟩,hs⟩
    · intro i ρ B
      simp only [Operation.adj_eval,hs]
      exact h.additive i ρ B
    intro ρ
    simp only [tr,Operation.adj_eval,hs,← map_sum,h.total]
  rintro ⟨M,hM⟩
  refine ⟨fun i s => hM i s ▸ by_adjoint (M.branch i s),?_,?_⟩
  · intro i ρ B
    simp only [← hM,← Operation.adj_eval]
    exact M.additive i ρ B
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [← pure_eval,← pure_eval,map_sum]
  simp only [← hM,← Operation.adj_eval]
  exact M.tp (pure u v)

end Observables

end GaussianActivation.Oscillator

end
