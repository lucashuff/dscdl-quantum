module

public import GaussianActivation.Representation

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open Matrix PositiveKernel
open scoped InnerProductSpace ComplexConjugate

variable {A H K : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {X Y Z : System} {N : Wire X Y}

lemma linear_of_ip (v : A → H) (h : ∀ x y, ⟪v x,v y⟫_ℂ = ⟪x,y⟫_ℂ) :
    ∃ V : A →ₗᵢ[ℂ] H, ∀ x, V x = v x := by
  let T : A →ₗ[ℂ] H := {
    toFun := v
    map_add' x y := by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,h]
      ring
    map_smul' c x := by
      change v (c • x) = c • v x
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,h]
      ring }
  exact ⟨T.isometryOfInner h,fun _ => rfl⟩

lemma Law.twist (h : Law X) (t : Bool) : Law (X.twist t) := by
  cases t with
  | false => exact h
  | true =>
    refine ⟨h.cont.comp continuous_swap,fun x y z => h.right z x y,fun x y z => h.left y z x,?_⟩
    exact fun x y => h.swap y x

def matrixInput (U : Regular X A) : Family X A := fun i j x => ⟪i,U.W x j⟫_ℂ

/-- Stinespring representation of a full wire. The input indices run
over the entire Hilbert space. -/
def Dilates (N : Wire X Y) (U : Regular X A) (R : Regular Y H) (V : A →ₗᵢ[ℂ] H) : Prop :=
  ∀ i j y, ⟪V i,R.W y (V j)⟫_ℂ = N.act (matrixInput U i j) y

def Minimal (R : Regular Y H) (V : A →ₗᵢ[ℂ] H) : Prop :=
  ∀ p : H → Prop, IsClosed {x | p x} → p 0 →
    (∀ x y, p x → p y → p (x+y)) → (∀ c : ℂ, ∀ x, p x → p (c • x)) →
    (∀ x y, p (R.W y (V x))) → ∀ x, p x

theorem stinespring (hv : N.Valid) (hX : Law X) (hY : Law Y) (U : Regular X A) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (R : Regular Y H) (V : A →ₗᵢ[ℂ] H), Dilates N U R V ∧ Minimal R V := by
  let f := N.run (matrixInput U)
  have hf : Normal Y f := hv.apply (U.normal hX id)
  let g := characteristicKernel Y f
  let : Fact (PositiveKernel g) := ⟨hf.positiveKernel⟩
  obtain ⟨R,hR⟩ := hf.translation hY
  have he (i j : A) (y : Y.V) : ⟪ray g (i,0),ray g (j,y)⟫_ℂ =
      N.act (matrixInput U i j) y := by
    rw [ray_ip]
    simp only [g,characteristicKernel,hY.left_zero,one_mul,sub_zero]
    rfl
  obtain ⟨V,hV⟩ := linear_of_ip (fun i => ray g (i,0)) (fun i j =>
    (he i j 0).trans ((hv.unital _).trans (congrArg (fun x => ⟪i,x⟫_ℂ) (U.zero j))))
  have hy (i : A) (y : Y.V) : R.W y (V i) = ray g (i,y) :=
    (congrArg (R.W y) (hV i)).trans (hR i y)
  refine ⟨Hilbert g,inferInstance,inferInstance,inferInstance,R,V,?_,?_⟩
  · intro i j y
    rw [hy,hV]
    exact he _ _ _
  intro p hp hz ha hm hr
  refine by_rays hp hz ha hm ?_
  rintro ⟨i,y⟩
  rw [← hy]
  exact hr _ _

end GaussianActivation.Boson
end
