module

public import GaussianActivation.SmithSmolinYard

@[expose] public section
noncomputable section

namespace GaussianActivation.Phase
open scoped InnerProductSpace

lemma minimum_noise (τ : ℝ) : (|1-2*τ|+1)/2 = max τ (1-τ) := by
  rcases le_total τ (1-τ) with h|h
  · rw [max_eq_right h,abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_left h,abs_of_nonpos (by linarith)]; ring

theorem physical {τ y : ℝ} (ht : 0 ≤ τ) (hy : max τ (1-τ) ≤ y) : (phase τ y).CP := by
  rw [cp_iff ht,abs_le]
  obtain ⟨h1,h2⟩ := max_le_iff.mp hy
  constructor <;> linarith

def link (τ : ℝ) : Cross ℂ := (τ + (|1-2*τ|-1)/2) • v.reLin

lemma link_value (τ : ℝ) (x u : ℂ) :
    link τ x u = (τ + (|1-2*τ|-1)/2)*(v x u).re := rfl

lemma weighted_vacuum (a : ℝ) (x u : ℂ) :
    2*(a*(v x u).im) ≤ |a| *((v x x).re + (v u u).re) := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (vacuum x u) h
  · rw [abs_of_nonpos h]
    linarith only [mul_le_mul_of_nonneg_left (conjugate x u) (neg_nonneg.mpr h)]

/-- In sum and difference coordinates use noise |1−2τ| and vacuum.
After the beam splitter the remaining diagonal noise is nonnegative. -/
theorem all_split {τ y : ℝ} (hy : max τ (1-τ) ≤ y) (x u w z : ℂ) :
    2*((v x w).im + (v u z).im - τ*(v (x+u) (w+z)).im) ≤
      y*(v x x).re + y*(v u u).re + 2*((τ+(|1-2*τ|-1)/2)*(v x u).re - τ*(v x u).re) +
      (y*(v w w).re + y*(v z z).re + 2*((τ+(|1-2*τ|-1)/2)*(v w z).re - τ*(v w z).re)) := by
  have hp := weighted_vacuum (1-2*τ) (x+u) (w+z)
  have hm := vacuum (x-u) (w-z)
  rw [← minimum_noise] at hy
  have hn := mul_le_mul_of_nonneg_right hy
    (add_nonneg (add_nonneg (nn x) (nn u)) (add_nonneg (nn w) (nn z)))
  simp only [v.add,v.add_right,v.sub,v.sub_right,Complex.add_im,Complex.add_re,
    Complex.sub_im,Complex.sub_re,v.re_comm u x,v.re_comm z w] at hp hm ⊢
  linarith only [hp,hm,hn]

theorem two_outputs {τ y : ℝ} (ht : 0 ≤ τ) (hy : max τ (1-τ) ≤ y) :
    Coupled (phase τ y).M (phase τ y).C (link τ) false := by
  change ((phase τ y).jointNoise (link τ) false).Positive
  rintro ⟨x,u⟩ ⟨w,z⟩
  simp only [Gaussian.joint_diag,Gaussian.joint_im,Gaussian.C_im,Bool.false_eq_true,ite_false,
    noise,link_value,moment ht,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  exact all_split hy x u w z

end GaussianActivation.Phase
end
