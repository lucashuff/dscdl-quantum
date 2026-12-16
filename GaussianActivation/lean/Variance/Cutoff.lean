module

public import Variance.Sign

@[expose] public section

noncomputable section
namespace Variance.Cutoff

open Variance.Normal Real MeasureTheory Set
variable {M y r L R c k ε : ℝ} {χ : ℝ → ℝ}

structure Profile (ε R : ℝ) (χ : ℝ → ℝ) : Prop where
  cont : Continuous χ
  range : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1
  plateau : ∀ x, ε ≤ |x| → |x| ≤ R → χ x = 1

def surviving (χ : ℝ → ℝ) (k y c q : ℝ) := χ (q-k) * χ (q+k) * density y (q-c)

lemma surviving_bounds (h : Profile ε R χ) (k y c q : ℝ) :
    0 ≤ surviving χ k y c q ∧ surviving χ k y c q ≤ density y (q-c) := by
  have hx := h.range (q-k)
  have hz := h.range (q+k)
  have hg := density_nonneg y (q-c)
  exact ⟨mul_nonneg (mul_nonneg hx.1 hz.1) hg,
    mul_le_of_le_one_left hg ((mul_le_of_le_one_left hz.1 hx.2).trans hz.2)⟩

lemma surviving_int (h : Profile ε R χ) (hy : 0 < y) (k c : ℝ) :
    Integrable (surviving χ k y c) := by
  have hc : Continuous (surviving χ k y c) := by
    unfold surviving
    exact ((h.cont.comp (continuous_id'.sub continuous_const)).mul
      (h.cont.comp (continuous_id'.add continuous_const))).mul
      ((Sign.cont_density y).comp (continuous_id'.sub continuous_const))
  apply ((int_density hy).comp_sub_right c).mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q => by
    rw [Real.norm_of_nonneg (surviving_bounds h _ _ _ _).1]
    exact (surviving_bounds h _ _ _ _).2

lemma slit (hy : 0 < y) (hε : 0 ≤ ε) (k c : ℝ) :
    (∫ q in Icc (k-ε) (k+ε), density y (q-c)) ≤ 2*ε*(sqrt (2*π*y))⁻¹ := by
  have hi : IntegrableOn (fun _ : ℝ => (sqrt (2*π*y))⁻¹) (Icc (k-ε) (k+ε)) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hs := setIntegral_mono_on ((int_density hy).comp_sub_right c).integrableOn hi
    measurableSet_Icc (fun q _ => density_max y (q-c))
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
    show k+ε-(k-ε) = 2*ε by ring] at hs
  exact hs

lemma removed (h : Profile ε R χ) (hk : |c|+|k|+L ≤ R) (q : ℝ) :
    let f := fun x => density y (x-c)
    f q - surviving χ k y c q ≤
      (Icc (k-ε) (k+ε)).indicator f q + (Icc (-k-ε) (-k+ε)).indicator f q +
      (Iic (c-L)).indicator f q + (Ioi (c+L)).indicator f q := by
  intro f
  have hn : 0 ≤ f q := density_nonneg _ _
  have ht := (surviving_bounds h k y c q).1
  have hp (s : Set ℝ) : 0 ≤ s.indicator f q := Set.indicator_nonneg (fun _ _ => density_nonneg _ _) _
  have ha := hp (Icc (k-ε) (k+ε))
  have hb := hp (Icc (-k-ε) (-k+ε))
  have hc := hp (Iic (c-L))
  have hd := hp (Ioi (c+L))
  by_cases h₁ : q ∈ Icc (k-ε) (k+ε)
  · rw [indicator_of_mem h₁]; linarith
  by_cases h₂ : q ∈ Icc (-k-ε) (-k+ε)
  · rw [indicator_of_mem h₂]; linarith
  by_cases h₃ : q ∈ Iic (c-L)
  · rw [indicator_of_mem h₃]; linarith
  by_cases h₄ : q ∈ Ioi (c+L)
  · rw [indicator_of_mem h₄]; linarith
  have hx : |q-c| ≤ L := by
    simp only [mem_Iic, mem_Ioi, not_le, not_lt] at h₃ h₄
    rw [abs_le]
    constructor <;> linarith
  have hq : |q| + |k| ≤ R := by linarith [abs_sub_abs_le_abs_sub q c]
  have hm : ε ≤ |q-k| := by
    by_contra! h'
    exact h₁ (by rw [abs_lt] at h'; constructor <;> linarith)
  have hu : ε ≤ |q+k| := by
    by_contra! h'
    exact h₂ (by rw [abs_lt] at h'; constructor <;> linarith)
  rw [surviving, h.plateau _ hm ((abs_sub _ _).trans hq),
    h.plateau _ hu ((abs_add_le _ _).trans hq), one_mul, one_mul]
  change f q - f q ≤ _
  linarith

theorem retained_weight (h : Profile ε R χ) (hy : 0 < y) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hk : |c|+|k|+L ≤ R) :
    0 ≤ 1 - (∫ q, surviving χ k y c q) ∧
    1 - (∫ q, surviving χ k y c q) ≤
      4*ε*(sqrt (2*π*y))⁻¹ + exp (-(1/(2*y))*L^2) := by
  let f := fun x => density y (x-c)
  have hi : Integrable f := (int_density hy).comp_sub_right c
  have hn : (∫ q, f q) = 1 := by
    unfold f
    rw [integral_sub_right_eq_self, density_mass hy]
  have ht := surviving_int h hy k c
  constructor
  · rw [← hn, sub_nonneg]
    exact integral_mono ht hi fun q => (surviving_bounds h _ _ _ _).2
  have hs := integral_mono (hi.sub ht)
    ((((hi.indicator (measurableSet_Icc (a := k-ε) (b := k+ε))).add
       (hi.indicator (measurableSet_Icc (a := -k-ε) (b := -k+ε)))).add
        (hi.indicator (measurableSet_Iic (a := c-L)))).add
        (hi.indicator (measurableSet_Ioi (a := c+L))))
    (fun q => removed (y := y) h hk q)
  simp only [Pi.sub_apply, Pi.add_apply, integral_sub hi ht, hn] at hs
  rw [integral_add, integral_add, integral_add,
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi] at hs
  · unfold f at hs
    linarith [slit hy hε k c, slit hy hε (-k) c, translate_tail hy c hL, translate_left_tail hy c hL]
  all_goals repeat' first
    | apply Integrable.add
    | exact hi.indicator measurableSet_Icc
    | exact hi.indicator measurableSet_Iic
    | exact hi.indicator measurableSet_Ioi

end Variance.Cutoff
end
