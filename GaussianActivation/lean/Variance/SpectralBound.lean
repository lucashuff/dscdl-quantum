module

public import Variance.Limit
public import Variance.RegularWords
public import Variance.WindowBound

@[expose] public section

noncomputable section
namespace Variance.SpectralBound

open MeasureTheory Real Scales Budget Regularity Frequency Limit
variable {M a z j η k : ℝ}

lemma size_M (h : 10000 ≤ M) : 100*M^2 ≤ size M := by
  apply le_trans _ (size_lower h)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (cutoff_ge M))

def normalMean (f : ℝ → ℂ) := ∫ q, (Normal.density 1 q : ℂ)*f q

theorem normal_slot (C : ℝ) : Slot C 1 normalMean := by
  apply measured_slot (x := id) (w := fun q => (Normal.density 1 q : ℂ))
    (Normal.int_density zero_lt_one).ofReal measurable_id _ C
  simp only [Complex.norm_real, Real.norm_of_nonneg (Normal.density_nonneg _ _)]
  exact (Normal.density_mass zero_lt_one).le

lemma normal_tone (s : ℝ) : normalMean (tone s) = (exp (-s^2/2) : ℂ) := by
  simpa only [normalMean, tone, wave, neg_mul, one_mul] using Normal.characteristic zero_lt_one s

theorem close_mass {T : (ℝ → ℂ) → ℂ} {W : ℝ}
    (h : 10000 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ M)
    (hT : Slot (2*size M) 1 T)
    (ht : ∀ s, |s| ≤ (size M)^50 → ‖T (tone s)-(exp (-s^2/2) : ℂ)‖ ≤ 1/(size M)^300)
    (hw : T (fun x => ((Words.joint M a x ^ 2 : ℝ) : ℂ)) = W) :
    |W - ∫ q, Normal.density 1 q * (Words.joint M a q)^2| ≤ error M := by
  have hb := one_compare (size_large h) hT (normal_slot _) (regular_mass h ha ha') (by
    intro s hs
    rw [normal_tone]
    exact ht s hs)
  rw [hw, normalMean] at hb
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

def tracks (S a z j k : ℝ) (P : Response) : Prop :=
  ∀ b', |b'| ≤ S^50 → ∀ s', |s'| ≤ S^50 → ∀ s, |s| ≤ S^50 → ∀ b, |b| ≤ S^50 →
    ‖P (tone b') (tone s') (tone s) (tone b) - phase a z j k b' s' s b‖ ≤ 1/S^300

theorem close_kernel {B : ℝ → ℝ} {x u : ℝ} {P : Response}
    (h : 10000 ≤ M) (hη : 1/M ≤ η) (hη' : η ≤ 1) (hz : 0 ≤ z) (he : 2*j*k = u-x)
    (hB : Regular (size M) (asComplex B))
    (hP : Four (2*size M) ((2*size M)^3) P) (ht : tracks (size M) a z j k P) :
    ‖P (asComplex B) (readout η x) (readout η u) (asComplex B) -
      (Comparison.kernel B (η+a^2) z k ((x+u)/2) : ℂ)‖ ≤ error M := by
  have hm := size_ge M
  have hp : 0 < M := by linarith
  have hw (t) : Regular (size M) (readout η t) :=
    regular_window (by linarith : 1 ≤ M) hη hη' (size_M h) t
  rw [← kernel_eval (lt_of_lt_of_le (by positivity) hη) he (hB.bound hm)
    ((hw x).bound hm) ((hw u).bound hm)]
  apply four_compare (size_large h) hP (test_four (by linarith) hz _ _ _) hB (hw x) (hw u) hB
  intro b' hb' s' hs' s hs b hb
  rw [phase_value]
  exact ht b' hb' s' hs' s hs b hb

lemma difference_bound (h : 10000 ≤ M) (hj : 1/M ≤ j) {x u : ℝ}
    (hx : |x| ≤ 4*reach M) (hu : |u| ≤ 4*reach M) : |Comparison.difference j x u| ≤ (size M)^2 := by
  have hp : 0 < M := by linarith
  have hjp : 0 < j := lt_of_lt_of_le (by positivity) hj
  have hr : 0 < reach M := by unfold reach; linarith [cutoff_ge M]
  have hb : 4*reach M ≤ size M := by
    unfold reach
    linarith [size_ge_cutoff h,cutoff_ge M]
  apply le_trans _ (show (4*reach M)*M ≤ (size M)^2 by
    rw [sq]
    exact mul_le_mul hb (by nlinarith [size_M h]) hp.le (by linarith))
  rw [Comparison.difference, abs_div, abs_of_pos (by positivity : 0 < 2*j),
    div_le_iff₀ (by positivity)]
  linarith [abs_sub u x, mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hj) hr.le]

theorem compare_field {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {B : ℝ → ℝ} {Z : ℝ → E} {P : ℝ → Response}
    (h : 10000 ≤ M) (hη : 1/M ≤ η) (hη' : η ≤ 1) (hz : 0 ≤ z) (hj : 1/M ≤ j)
    (hB : Regular (size M) (asComplex B))
    (hP : ∀ t, Four (2*size M) ((2*size M)^3) (P t))
    (ht : ∀ t, |t| ≤ (size M)^2 → tracks (size M) a z j t (P t))
    (hZ : ∀ x u, inner ℂ (Z x) (Z u) = P (Comparison.difference j x u)
      (asComplex B) (readout η x) (readout η u) (asComplex B)) :
    Words.conforms M (η+a^2) z j B Z := by
  intro x hx u hu
  have hp : 0 < M := by linarith
  have hjp : 0 < j := lt_of_lt_of_le (by positivity) hj
  rw [hZ]
  exact close_kernel h hη hη' hz (by
    rw [Comparison.difference, mul_div_cancel₀ _ (by positivity : 2*j ≠ 0)])
    hB (hP _) (ht _ (difference_bound h hj hx hu))

end Variance.SpectralBound
end
