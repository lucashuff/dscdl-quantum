module

public import GaussianActivation.LimEquivalence

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson.PositiveKernel
open UniformSpace
open scoped InnerProductSpace ComplexConjugate

variable {A F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {g : A → A → ℂ} [hg : Fact (PositiveKernel g)]

lemma linear_ip (v : A → F) (hv : ∀ x y, ⟪v x,v y⟫_ℂ = g x y) (a b : Pre g) :
    ⟪Finsupp.linearCombination ℂ v a,Finsupp.linearCombination ℂ v b⟫_ℂ = ⟪a,b⟫_ℂ := by
  change _ = a.sum (fun i x => b.sum fun j y => star x * g i j * y)
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,hv,Complex.star_def,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem isometry [CompleteSpace F] (v : A → F) (hv : ∀ x y, ⟪v x,v y⟫_ℂ = g x y) :
    ∃ U : Hilbert g →ₗᵢ[ℂ] F, ∀ a, U (ray g a) = v a := by
  let T := (Finsupp.linearCombination ℂ v).isometryOfInner (linear_ip (g := g) v hv)
  let U : Hilbert g → F := Completion.extension T
  have hU : Continuous U := Completion.continuous_extension
  have he (x : Pre g) : U x = T x := Completion.extension_coe T.isometry.uniformContinuous x
  let J : Hilbert g →ₗᵢ[ℂ] F := {
    toFun := U
    map_add' x y := by
      refine Completion.induction_on₂ x y (isClosed_eq (hU.comp (continuous_fst.add continuous_snd))
        ((hU.comp continuous_fst).add (hU.comp continuous_snd))) ?_
      intro u v
      rw [← Completion.coe_add,he,he,he,map_add]
    map_smul' c x := by
      change U (c • x) = c • U x
      refine Completion.induction_on x (isClosed_eq (hU.comp (continuous_id.const_smul c))
        (hU.const_smul c)) ?_
      intro u
      rw [← Completion.coe_smul,he,he,map_smul]
    norm_map' x := by
      change ‖U x‖ = ‖x‖
      refine Completion.induction_on x (isClosed_eq hU.norm continuous_norm) ?_
      intro u
      rw [he,Completion.norm_coe,T.norm_map] }
  refine ⟨J,fun a => ?_⟩
  change U (↑(Finsupp.single a (1:ℂ) : Pre g)) = _
  rw [he]
  exact (Finsupp.linearCombination_single ℂ (v := v) 1 a).trans (one_smul _ _)

theorem ray_induction {p : Hilbert g → Prop}
    (hz : p 0) (ha : ∀ x y, p x → p y → p (x+y)) (hm : ∀ c : ℂ, ∀ x, p x → p (c • x))
    (hr : ∀ a, p (ray g a)) (x : Pre g) : p (↑x) := by
  induction x using Finsupp.induction_linear with
  | zero => simpa
  | add x y hx hy => rw [Completion.coe_add]; exact ha _ _ hx hy
  | single i c =>
    have h := hm c _ (hr i)
    change p (c • (↑(Finsupp.single i (1:ℂ) : Pre g) : Hilbert g)) at h
    rw [← Completion.coe_smul,Finsupp.smul_single,smul_eq_mul,mul_one] at h
    exact h

theorem by_rays {p : Hilbert g → Prop} (hp : IsClosed {x | p x})
    (hz : p 0) (ha : ∀ x y, p x → p y → p (x+y)) (hm : ∀ c : ℂ, ∀ x, p x → p (c • x))
    (hr : ∀ a, p (ray g a)) (x : Hilbert g) : p x :=
  Completion.induction_on x hp (ray_induction hz ha hm hr)

theorem continuous_action {X : Type} [PseudoMetricSpace X] (U : X → Hilbert g →ₗᵢ[ℂ] F)
    (hr : ∀ a, Continuous fun x => U x (ray g a)) (z : Hilbert g) :
    Continuous fun x => U x z := by
  have hc (v : Pre g) : Continuous (fun x => U x (↑v)) := by
    refine ray_induction (p := fun w => Continuous (fun x => U x w)) ?_ ?_ ?_ hr v
    · simp only [map_zero]; exact continuous_const
    · intro v w hv hw
      simp only [map_add]
      exact hv.add hw
    · intro c v hv
      simp only [map_smul]
      exact continuous_const.smul hv
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε he => ?_
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp (Completion.denseRange_coe z) (ε/3) (by positivity)
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp (hc v).continuousAt (ε/3) (by positivity)
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have ha := dist_triangle (U y z) (U y (↑v)) (U x z)
  have hb := dist_triangle (U y (↑v)) (U x (↑v)) (U x z)
  rw [(U y).isometry.dist_eq] at ha
  rw [(U x).isometry.dist_eq,dist_comm _ z] at hb
  linarith only [ha,hb,hv,hh hy]

end GaussianActivation.Boson.PositiveKernel
end
