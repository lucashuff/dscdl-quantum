module

public import GaussianActivationFull.Response

@[expose] public section
noncomputable section

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

open Oscillator

theorem directions [FiniteDimensional ℝ V] (h : Short.Symmetric W) (hn : Nonnegative W) :
    ∃ (s : Finset (Fin (finrank ℝ V))) (r q : Fin (finrank ℝ V) → V →ₗ[ℝ] ℝ),
      W = ∑ i ∈ s, ((r i).smulRight (r i) + (q i).smulRight (q i)) := by
  have hp : (symmetricForm h).Positive := by
    intro x y
    simpa [symmetricForm] using add_nonneg (hn x) (hn y)
  obtain ⟨T,hT⟩ := OneWay.finite_gram _ hp
  let f (i) := ((PiLp.projₗ (𝕜 := ℂ) 2 _ i).restrictScalars ℝ).comp T
  refine ⟨Finset.univ,fun i => Complex.reLm.comp (f i),fun i => Complex.imLm.comp (f i),?_⟩
  ext x y
  have he := congrArg Complex.re (hT x y)
  rw [PiLp.inner_apply,Complex.re_sum] at he
  rw [LinearMap.sum_apply,LinearMap.sum_apply]
  simp only [symmetricForm,Complex.ofReal_re] at he
  rw [← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (⟪T x i,T y i⟫_ℂ).re =
    (T x i).re * (T y i).re + (T x i).im * (T y i).im
  simp [RCLike.inner_apply,Complex.mul_re,mul_comm]

theorem increasing [FiniteDimensional ℝ V] {R : Cross V} (P : Cross V → Prop)
    (step : ∀ F, Covers F J → P F → ∀ r, P (addDirection F r))
    (h : Covers W J) (hw : P W) (hr : Covers R J) (hl : ∀ x, W x x ≤ R x x) : P R := by
  have hs : Short.Symmetric (R-W) := by
    intro x y
    simp only [LinearMap.sub_apply,hr.1 x y,h.1 x y]
  have hp : Nonnegative (R-W) := fun x => sub_nonneg.mpr (hl x)
  obtain ⟨s,r,q,he⟩ := directions hs hp
  have HH (u : Finset _) :
      let F := W + ∑ i ∈ u, ((r i).smulRight (r i) + (q i).smulRight (q i))
      Covers F J ∧ P F := by
    induction u using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,add_zero]; exact ⟨h,hw⟩
    | @insert i u hi ih =>
      rw [Finset.sum_insert hi,add_comm (_ + _) (∑ _ ∈ _, _),← add_assoc,← add_assoc]
      exact ⟨addDirection_cover (addDirection_cover ih.1 _) _,
        step _ (addDirection_cover ih.1 (r i)) (step _ ih.1 ih.2 (r i)) (q i)⟩
  rw [show R = W + ∑ i ∈ s, ((r i).smulRight (r i) + (q i).smulRight (q i)) by
    rw [← he]; abel]
  exact (HH s).2


end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

variable {K : Cross U} {L : U →ₗ[ℝ] V} [FiniteDimensional ℝ U]

lemma Canonical.bijective (hk : Canonical K) : Function.Bijective K := by
  have hi : Function.Injective K := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx => ?_)
    exact hk.sep x fun y => by rw [hx,LinearMap.zero_apply]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := U)).symm).mp hi⟩

def proj (hk : Canonical K) (J : Cross V) (L : U →ₗ[ℝ] V) : V →ₗ[ℝ] U :=
  (LinearEquiv.ofBijective K hk.bijective).symm.toLinearMap.comp (L.dualMap.comp J)

lemma proj_val (hk : Canonical K) (v : V) (x : U) :
    K (proj hk J L v) x = J v (L x) := by
  let e := LinearEquiv.ofBijective K hk.bijective
  exact congrArg (fun f : Dual ℝ U => f x) (e.apply_symm_apply (L.dualMap (J v)))

lemma proj_right (hk : Canonical K) (hL : ∀ x y, J (L x) (L y) = K x y) (x : U) :
    proj hk J L (L x) = x := by
  apply hk.bijective.1
  ext y
  rw [proj_val,hL]

abbrev orthKer (hk : Canonical K) (J : Cross V) (L : U →ₗ[ℝ] V) :=
  (proj hk J L).ker

lemma orth_right {hk : Canonical K} (v : orthKer hk J L) (x : U) :
    J v.val (L x) = 0 := by
  rw [← proj_val hk,LinearMap.mem_ker.mp v.property,map_zero,LinearMap.zero_apply]

lemma orth_iff (hk : Canonical K) (v : V) : v ∈ orthKer hk J L ↔ ∀ x, J v (L x) = 0 :=
  ⟨fun h => orth_right (hk := hk) ⟨v,h⟩,fun h => hk.sep _ fun x => by rw [proj_val,h]⟩

lemma orth_canonical (hk : Canonical K) (hj : Canonical J)
    (hL : ∀ x y, J (L x) (L y) = K x y) :
    Canonical (restrict J (orthKer hk J L)) := by
  refine ⟨fun u v => hj.alt u v,?_⟩
  intro u hu
  apply Subtype.ext
  apply hj.sep
  intro z
  obtain ⟨⟨x,v⟩,rfl⟩ := (split (proj hk J L) L (proj_right hk hL)).symm.surjective z
  change J u.val (L x + v.val) = 0
  rw [map_add,orth_right,zero_add]
  exact hu v


end GaussianActivation.Williamson

end
