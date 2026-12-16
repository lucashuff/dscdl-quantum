module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Uniform scalar transfer for two kernels, with no bound on either ambient dimension. -/
noncomputable section
namespace Variance.Gram
open scoped InnerProductSpace

variable {X E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Sum of absolute coefficients in a finite linear combination. -/
def mass (c : X →₀ ℂ) : ℝ := c.sum (fun _ a => ‖a‖)

lemma mass_nonneg (c : X →₀ ℂ) : 0 ≤ mass c :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

lemma mass_add (c b : X →₀ ℂ) : mass (c+b) ≤ mass c + mass b := by
  classical
  let s := c.support ∪ b.support
  have h : (c+b).support ⊆ s := Finsupp.support_add
  have h₁ : c.support ⊆ s := Finset.subset_union_left
  have h₂ : b.support ⊆ s := Finset.subset_union_right
  unfold mass
  rw [Finsupp.sum_of_support_subset _ h _ (by simp),
    Finsupp.sum_of_support_subset _ h₁ _ (by simp),
    Finsupp.sum_of_support_subset _ h₂ _ (by simp), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => norm_add_le (c x) (b x)

lemma mass_smul (r : ℂ) (c : X →₀ ℂ) : mass (r • c) = ‖r‖ * mass c := by
  unfold mass
  rw [Finsupp.sum_smul_index (by simp)]
  simp [Finsupp.sum, Finset.mul_sum]

lemma mass_single (x : X) : mass (Finsupp.single x 1) = 1 := by
  simp [mass]

/-- The sum norm on the graph of the synthesis map. -/
def graphBound (X E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (δ : ℝ) (hδ : 0 ≤ δ) : Seminorm ℂ (E × (X →₀ ℂ)) :=
  Seminorm.of (𝕜 := ℂ) (fun v : E × (X →₀ ℂ) => ‖v.1‖ + δ * mass v.2)
    (fun v w => by
      simp only [Prod.fst_add,Prod.snd_add]
      linarith [norm_add_le v.1 w.1, mul_le_mul_of_nonneg_left (mass_add v.2 w.2) hδ])
    (fun c v => by simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, mass_smul]; ring)

/-- Scalar comparison on an arbitrary index set. The error does not grow with its size. -/
theorem lift_scalar (v : X → E) (a : X → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ c : X →₀ ℂ, ‖Finsupp.linearCombination ℂ a c‖ ≤
      ‖Finsupp.linearCombination ℂ v c‖ + δ * mass c) :
    ∃ L : E →L[ℂ] ℂ, (∀ y, ‖L y‖ ≤ ‖y‖) ∧ ∀ x, ‖a x - L (v x)‖ ≤ δ := by
  let j : (X →₀ ℂ) →ₗ[ℂ] (E × (X →₀ ℂ)) :=
    (Finsupp.linearCombination ℂ v).prod LinearMap.id
  have inj : Function.Injective j := by
    intro c b eq
    exact congrArg Prod.snd eq
  let e := LinearEquiv.ofInjective j inj
  let f : Module.Dual ℂ (LinearMap.range j) :=
    (Finsupp.linearCombination ℂ a).comp e.symm.toLinearMap
  have bound : ∀ x : LinearMap.range j, ‖f x‖ ≤ graphBound X E δ hδ x := by
    intro x
    obtain ⟨c,rfl⟩ := e.surjective x
    change ‖Finsupp.linearCombination ℂ a (e.symm (e c))‖ ≤
      ‖Finsupp.linearCombination ℂ v c‖ + δ * mass c
    rw [e.symm_apply_apply]
    exact h c
  obtain ⟨g,hg,hg'⟩ := Module.Dual.exists_extension_of_le_seminorm _ f bound
  let L := g.comp (LinearMap.inl ℂ E (X →₀ ℂ))
  have hl : ∀ y : E, ‖L y‖ ≤ ‖y‖ := by
    intro y
    have t : ‖L y‖ ≤ ‖y‖ + δ * mass (0 : X →₀ ℂ) := hg' (y,0)
    simpa [mass] using t
  refine ⟨L.mkContinuous 1 (by simpa using hl), hl, ?_⟩
  intro x
  let c := Finsupp.single x (1:ℂ)
  have eq : g (v x,c) = a x := by
    have t : g (Finsupp.linearCombination ℂ v c,c) =
        Finsupp.linearCombination ℂ a (e.symm (e c)) := hg (e c)
    rw [e.symm_apply_apply] at t
    simpa [c] using t
  change ‖a x - g (v x,0)‖ ≤ δ
  rw [← eq, ← map_sub]
  have t : ‖g ((v x,c) - (v x,0))‖ ≤ ‖(v x - v x)‖ + δ * mass (c-0) :=
    hg' ((v x,c) - (v x,0))
  simpa [c,mass_single] using t

lemma synthesis_square (v : X → E) (c : X →₀ ℂ) :
    ((‖Finsupp.linearCombination ℂ v c‖^2 : ℝ) : ℂ) =
    ∑ i ∈ c.support, ∑ j ∈ c.support,
      star (c i) * (c j * inner ℂ (v i) (v j)) := by
  rw [Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Finsupp.linearCombination ℂ v c)).symm.trans ?_
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, Complex.star_def]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma kernel_bound (v : X → E) (w : X → F) (δ : ℝ)
    (h : ∀ i j, ‖inner ℂ (w i) (w j) - inner ℂ (v i) (v j)‖ ≤ δ^2)
    (c : X →₀ ℂ) :
    |‖Finsupp.linearCombination ℂ w c‖^2 - ‖Finsupp.linearCombination ℂ v c‖^2| ≤
    (δ * mass c)^2 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    synthesis_square, synthesis_square, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ c.support, ∑ j ∈ c.support, ‖c i‖ * (‖c j‖ * δ^2) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_sub, ← mul_sub, norm_mul, norm_star, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h i j)
        (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, mass, Finsupp.sum]
      ring

theorem uniform_transfer (v : X → E) (w : X → F) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ i j, ‖inner ℂ (w i) (w j) - inner ℂ (v i) (v j)‖ ≤ δ^2)
    (t : F →ₗ[ℂ] ℂ) (ht : ∀ y, ‖t y‖ ≤ ‖y‖) :
    ∃ L : E →L[ℂ] ℂ, (∀ y, ‖L y‖ ≤ ‖y‖) ∧ ∀ x, ‖t (w x) - L (v x)‖ ≤ δ := by
  apply lift_scalar v (fun x => t (w x)) δ hδ
  intro c
  have eq : Finsupp.linearCombination ℂ (fun x => t (w x)) c =
      t (Finsupp.linearCombination ℂ w c) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  rw [eq]
  apply (ht _).trans
  have k := (abs_le.mp (kernel_bound v w δ h c)).2
  have hn := mul_nonneg hδ (mass_nonneg c)
  nlinarith [norm_nonneg (Finsupp.linearCombination ℂ v c), norm_nonneg
    (Finsupp.linearCombination ℂ w c),
    mul_nonneg (norm_nonneg (Finsupp.linearCombination ℂ v c)) hn]

/-- Pull back an arbitrary wrong-answer measurement amplitude. No common choice of
the optimal measurement or compactness of the ambient space is needed. -/
theorem effect_transfer {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (v : X → E) (w : X → F) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ i j, ‖inner ℂ (w i) (w j) - inner ℂ (v i) (v j)‖ ≤ δ^2)
    (D : F →ₗ[ℂ] G) (hd : ∀ y, ‖D y‖ ≤ ‖y‖) (x₀ : X) :
    ∃ L : E →L[ℂ] ℂ, (∀ y, ‖L y‖ ≤ ‖y‖) ∧
    ‖D (w x₀)‖ - δ ≤ ‖L (v x₀)‖ ∧ ∀ x, ‖L (v x)‖ ≤ ‖D (w x)‖ + δ := by
  obtain ⟨t,ht,ht0⟩ := exists_dual_vector'' ℂ (D (w x₀))
  let a := t.toLinearMap.comp D
  have ha (y : F) : ‖a y‖ ≤ ‖D y‖ :=
    (t.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ht)
  obtain ⟨L,hL,hcmp⟩ := uniform_transfer v w δ hδ h a (fun y => (ha y).trans (hd y))
  refine ⟨L,hL,?_,?_⟩
  · have eq : ‖a (w x₀)‖ = ‖D (w x₀)‖ := by
      change ‖t (D (w x₀))‖ = _
      rw [ht0]
      change ‖(‖D (w x₀)‖ : ℂ)‖ = ‖D (w x₀)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    linarith [(norm_sub_norm_le (a (w x₀)) (L (v x₀))).trans (hcmp x₀)]
  · intro x
    have hm := norm_sub_norm_le (L (v x)) (a (w x))
    rw [norm_sub_rev] at hm
    linarith [hm.trans (hcmp x),ha (w x)]

/-- The origin test for the two complementary error operators. -/
theorem pick_side {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (v : X → E) (w : X → F) (δ : ℝ) (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/10)
    (h : ∀ i j, ‖inner ℂ (w i) (w j) - inner ℂ (v i) (v j)‖ ≤ δ^2)
    (D : Bool → F →ₗ[ℂ] G) (hd : ∀ y, ‖D true y‖^2 + ‖D false y‖^2 = ‖y‖^2)
    (x₀ : X) (h0 : ‖v x₀‖ = 1) :
    ∃ (s : Bool) (L : E →L[ℂ] ℂ), (∀ y, ‖L y‖ ≤ ‖y‖) ∧
    1/2 ≤ ‖L (v x₀)‖ ∧ ∀ x, ‖L (v x)‖ ≤ ‖D s (w x)‖ + δ := by
  have hm := h x₀ x₀
  have g : |‖w x₀‖^2 - ‖v x₀‖^2| ≤ δ^2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_pow]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hm
    exact hm
  obtain ⟨s,hs⟩ : ∃ s, 3/5 ≤ ‖D s (w x₀)‖ := by
    by_cases hp : 3/5 ≤ ‖D true (w x₀)‖
    · exact ⟨true,hp⟩
    refine ⟨false,?_⟩
    by_contra! hn
    rw [h0] at g
    nlinarith [(abs_le.mp g).1, hd (w x₀), norm_nonneg (D true (w x₀)),
      norm_nonneg (D false (w x₀))]
  have hc (y : F) : ‖D s y‖ ≤ ‖y‖ := by
    cases s <;> nlinarith [hd y, sq_nonneg ‖D false y‖, sq_nonneg ‖D true y‖, norm_nonneg y]
  obtain ⟨L,hL,hL0,hcmp⟩ := effect_transfer v w δ hδ h (D s) hc x₀
  exact ⟨s,L,hL,by linarith,hcmp⟩

end Variance.Gram
end
