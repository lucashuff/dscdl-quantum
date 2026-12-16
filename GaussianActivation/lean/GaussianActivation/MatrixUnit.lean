module

public import GaussianActivation.PhaseSpace

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson.Receiver
open MeasureTheory Fixed
open scoped InnerProductSpace ComplexConjugate

/-- Combine two projected Weyl vectors. Translation by the half
difference removes all mixed real terms. The imaginary terms retain
the alternating form at the *sum* variable. -/
def factor (h z : Phase) (b d : Point) :=
  osc (-size (h-z)/4) (-dotR (b+d) z.1)

def mid (h z : Phase) : Phase := (1/2:ℝ) • (h-z)

lemma argument (a b c d : Point) (x z : Phase) :
    z + (x - move c a) + move c d - (x + move a b) = z + move b d := by
  ext <;> simp [move] <;> ring

lemma complete (a b c d : Point) (l z : Phase) :
    let h := move c a
    let x := l + mid h z
    let y := z + (x-h)
    conj (weight a b x) * weight c d y * cocycle (x + move a b) (y + move c d) =
      window (h+z) l * factor h z b d := by
  dsimp only
  simp only [weight,cocycle,window,factor,osc_star,osc_mul]
  congr 1 <;> simp [size,sq,area,dotR,mid,move] <;> ring

lemma remainder (a b c d : Point) (z : Phase) :
    osc (-size (move c a + z)/4) 0 * factor (move c a) z b d =
      (coherent a c : ℂ) * weight b d z := by
  unfold factor weight coherent
  rw [← osc_real,osc_mul,osc_mul]
  congr 1
  simp [size,sq,move]
  ring

def sandwich (a b c d : Point) (x y : Phase) :=
  conj (weight a b x) * weight c d y * cocycle (x+move a b) (y+move c d)

local instance volume_invariant : (volume : Measure Phase).IsAddRightInvariant := by
  have : (volume : Measure Point).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    apply Measure.prod.instIsAddRightInvariant
  rw [Measure.volume_eq_prod Point Point]
  apply Measure.prod.instIsAddRightInvariant

lemma sandwich_int (a b c d : Point) (z : Phase) :
    (∫ x, sandwich a b c d x (z + (x-move c a))) =
      (Real.pi:ℂ)^2 * ((coherent a c:ℂ) * weight b d z) := by
  rw [← integral_add_right_eq_self _ (mid (move c a) z)]
  unfold sandwich
  simp_rw [complete]
  rw [integral_mul_const,window_eval,mul_assoc,remainder]

lemma sandwich_cont (a b c d : Point) :
    Continuous (Function.uncurry (sandwich a b c d)) := by
  unfold Function.uncurry sandwich cocycle area osc dotR
  fun_prop

lemma sandwich_norm (a b c d : Point) (x y : Phase) :
    ‖sandwich a b c d x y‖ = base x * base y := by
  simp [sandwich]

theorem shift_fubini (F : Phase → Phase → ℂ)
    (h : Continuous (Function.uncurry F)) (hi : Integrable (Function.uncurry F))
    (u : Phase → Phase) (hu : Continuous u) :
    (∫ x, ∫ y, F x y) = ∫ z, ∫ x, F x (z + u x) := by
  have hh : (∫ x, ∫ y, F x y) = ∫ x, ∫ z, F x (z + u x) := by
    congr 1
    funext x
    exact (integral_add_right_eq_self (F x) (u x)).symm
  rw [hh]
  apply integral_integral_swap
  have hm : Continuous (fun p : Phase × Phase => F p.1 (p.2 + u p.1)) :=
    h.comp (continuous_fst.prodMk (continuous_snd.add (hu.comp continuous_fst)))
  rw [Measure.volume_eq_prod] at hi
  obtain ⟨h1,h2⟩ := (integrable_prod_iff h.aestronglyMeasurable).mp hi
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [h1] with x hx
    exact hx.comp_add_right (u x)
  · convert h2 using 1
    funext x
    exact integral_add_right_eq_self (fun y => ‖F x y‖) (u x)

end GaussianActivation.Boson.Receiver

namespace GaussianActivation.Boson.Receiver
open MeasureTheory Fixed
open scoped InnerProductSpace ComplexConjugate

/-- Integrated Weyl matrix unit, with the two displacements taken
on the commuting position plane. -/
def unitValue (a b : Point) (f : Phase → ℂ) :=
  normalizer * ∫ x, weight a b x * f (x+move a b)

theorem matrix_unit (a b c d : Point) {f : Phase → ℂ}
    (hc : Continuous f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    normalizer * normalizer *
      (∫ x, ∫ y, sandwich a b c d x y * f (y+move c d-(x+move a b))) =
      (coherent a c:ℂ) * unitValue b d f := by
  obtain ⟨C,hC⟩ := hb
  let F (x y : Phase) := sandwich a b c d x y * f (y+move c d-(x+move a b))
  have h : Continuous (Function.uncurry F) :=
    (sandwich_cont a b c d).mul (hc.comp ((continuous_snd.add continuous_const).sub
      (continuous_fst.add continuous_const)))
  have hi : Integrable (Function.uncurry F) := by
    rw [Measure.volume_eq_prod]
    refine ((base_integrable.mul_prod base_integrable).mul_const C).mono'
      h.aestronglyMeasurable (.of_forall fun z => ?_)
    change ‖_ * f _‖ ≤ _
    rw [norm_mul,sandwich_norm]
    exact mul_le_mul_of_nonneg_left (hC _) (by unfold base; positivity)
  rw [shift_fubini F h hi (fun x => x-move c a) (by fun_prop)]
  simp only [F,argument,integral_mul_const,sandwich_int]
  have hsw : (fun z => (Real.pi:ℂ)^2 * ((coherent a c:ℂ) * weight b d z) * f (z+move b d)) =
      fun z => (Real.pi:ℂ)^2 * ((coherent a c:ℂ) * (weight b d z * f (z+move b d))) := by
    funext z
    ring
  rw [hsw,integral_const_mul,integral_const_mul,unitValue,
    mul_assoc normalizer normalizer,← mul_assoc normalizer ((Real.pi:ℂ)^2),cancel]
  ring

end GaussianActivation.Boson.Receiver
end
