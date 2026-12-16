module

public import GaussianActivation.Stinespring

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open PositiveKernel
open scoped InnerProductSpace ComplexConjugate

variable {A H K : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {X Y Z : System} {N : Wire X Y}
    {U : Regular X A} {R : Regular Y H} {V : A →ₗᵢ[ℂ] H}
    {S : Regular Y K} {B : A →ₗᵢ[ℂ] K}

lemma Dilates.gram (h : Dilates N U R V) (hy : Law Y) (a b : A × Y.V) :
    ⟪R.W a.2 (V a.1), R.W b.2 (V b.1)⟫_ℂ =
    characteristicKernel Y (N.run (matrixInput U)) a b := by
  rw [R.pairing hy,h]
  rfl

lemma Minimal.onto {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (h : Minimal R V) (T : F →ₗᵢ[ℂ] H) (hv : ∀ a y, ∃ v, T v = R.W y (V a)) :
    Function.Surjective T := by
  refine h (fun x => x ∈ Set.range T) T.isometry.isClosedEmbedding.isClosed_range
    ⟨0,map_zero T⟩ ?_ ?_ hv
  · rintro x y ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u+v,map_add _ _ _⟩
  rintro c x ⟨u,rfl⟩
  exact ⟨c • u,map_smul _ _ _⟩

theorem Minimal.embed [CompleteSpace H] [CompleteSpace K] (hy : Law Y)
    (h : Dilates N U R V) (hm : Minimal R V) (hs : Dilates N U S B) :
    ∃ T : H →ₗᵢ[ℂ] K, (∀ a, T (V a) = B a) ∧
      ∀ y v, T (R.W y v) = S.W y (T v) := by
  let g := characteristicKernel Y (N.run (matrixInput U))
  let : Fact (PositiveKernel g) := ⟨by
    intro I _ a
    convert (Form.vacuum_positive H).gram (fun i => R.W (a i).2 (V (a i).1)) using 1
    ext i j
    exact (h.gram hy (a i) (a j)).symm⟩
  obtain ⟨T,hT⟩ := PositiveKernel.isometry (g := g)
    (fun a : A × Y.V => R.W a.2 (V a.1)) (h.gram hy)
  obtain ⟨J,hJ⟩ := PositiveKernel.isometry (g := g)
    (fun a : A × Y.V => S.W a.2 (B a.1)) (hs.gram hy)
  let Q := LinearIsometryEquiv.ofSurjective T (hm.onto T (fun a y => ⟨ray g (a,y),hT (a,y)⟩))
  let F := J.comp Q.symm.toLinearIsometry
  have he (a : A) (y : Y.V) : F (R.W y (V a)) = S.W y (B a) := by
    change J (Q.symm (R.W y (V a))) = _
    have ht : R.W y (V a) = Q (ray g (a,y)) := (hT (a,y)).symm
    rw [ht,Q.symm_apply_apply]
    exact hJ (a,y)
  refine ⟨F,fun a => ?_,?_⟩
  · simpa only [R.zero,S.zero] using he a 0
  intro y
  refine hm (fun v => F (R.W y v) = S.W y (F v))
    (isClosed_eq (F.continuous.comp (R.W y).continuous)
      ((S.W y).continuous.comp F.continuous)) (by simp) ?_ ?_ ?_
  · intro x z hx hz
    rw [map_add,map_add,map_add,map_add,hx,hz]
  · intro c v hv
    rw [map_smul,map_smul,map_smul,map_smul,hv]
  intro a z
  rw [R.mul,map_smul,he,he,S.mul]

end GaussianActivation.Boson
end
