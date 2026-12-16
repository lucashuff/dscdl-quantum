module

public import GaussianActivation.JointForm

@[expose] public section
noncomputable section
namespace GaussianActivation

namespace Phase
open scoped InnerProductSpace

def correlation (τ : ℝ) : Cross ℂ := (2*τ-1) • v.reLin
lemma correlation_apply (τ : ℝ) (x u : ℂ) : correlation τ x u = (2*τ-1)*(v x u).re := rfl

/-- The sum mode carries amplified noise, the difference mode is vacuum.
The additional diagonal noise is nonnegative also at the lower endpoint. -/
theorem split_bound {τ y : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) (x u w z : ℂ) :
    2*((v x w).im + (v u z).im - τ*(v (x+u) (w+z)).im) ≤
      y*(v x x).re + y*(v u u).re + 2*((2*τ-1)*(v x u).re - τ*(v x u).re) +
      (y*(v w w).re + y*(v z z).re + 2*((2*τ-1)*(v w z).re - τ*(v w z).re)) := by
  have hp := mul_le_mul_of_nonneg_left (conjugate (x+u) (w+z)) (by linarith : 0 ≤ 2*τ-1)
  have hm := vacuum (x-u) (w-z)
  have hn := mul_le_mul_of_nonneg_right hy
    (add_nonneg (add_nonneg (nn x) (nn u)) (add_nonneg (nn w) (nn z)))
  simp only [v.add,v.add_right,v.sub,v.sub_right,Complex.add_im,Complex.add_re,
    Complex.sub_im,Complex.sub_re,v.re_comm u x,v.re_comm z w] at hp hm ⊢
  linarith only [hp,hm,hn]

theorem broadcast {τ y : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) :
    Coupled (phase τ y).M (phase τ y).C (correlation τ) false := by
  change ((phase τ y).jointNoise (correlation τ) false).Positive
  rintro ⟨x,u⟩ ⟨w,z⟩
  have ht' := zero_le_one.trans ht
  simp only [Gaussian.joint_diag,Gaussian.joint_im,Gaussian.C_im,Bool.false_eq_true,ite_false,
    noise,correlation_apply,moment ht',Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  exact split_bound ht hy x u w z

theorem extension {τ y : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) :
    ∀ D c, (phase τ y).alphabet D c → D.Extend false :=
  (phase τ y).extend_all (broadcast ht hy)

theorem zero {τ y : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) :
    ¬Unrestricted (phase τ y).alphabet := joint_zero (extension ht hy)

theorem zero_ent {τ y : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) (E : ℝ) :
    ¬EntPositive (phase τ y).alphabet E := ent_zero (joint_holds (extension ht hy))

theorem valid {τ y : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) : (phase τ y).CP :=
  (cp_iff (zero_le_one.trans ht)).mpr (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem product_iff {τ y E : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) (he : 0 < E) :
    EntPositive (phase τ y).withHelper E ↔ y < 1+τ := by
  rw [Gaussian.universal_ent _ (valid ht hy) he,ppt_iff (zero_le_one.trans ht),not_le]

theorem past_upper {τ y : ℝ} (ht : 1 ≤ τ) (hu : 1+τ ≤ y) :
    ¬Unrestricted (phase τ y).withHelper ∧ ∀ E, ¬EntPositive (phase τ y).withHelper E := by
  have hp := (ppt_iff (y := y) (zero_le_one.trans ht)).mpr hu
  exact ⟨(phase τ y).obstruction hp,(phase τ y).obstruction_ent hp⟩

end Phase

/-- Both individual obstructions, and both transmission conventions
for the product, at the specified total per-use budget. -/
def Superactivation (S T : Alphabet) (E : ℝ) : Prop :=
  ¬Unrestricted S ∧ ¬Unrestricted T ∧ ¬EntPositive S E ∧ ¬EntPositive T E ∧
    Positive (parallel S T) E ∧ EntPositive (parallel S T) E

theorem strip {τ y E : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) (hu : y < 1+τ) (he : 0 < E) :
    Superactivation (phase τ y).alphabet Fixed.alphabet E := by
  have hn := mt (Phase.ppt_iff (y := y) (zero_le_one.trans ht)).mp (not_le.mpr hu)
  have hp := (phase τ y).activate (Phase.valid ht hy) hn he
  exact ⟨Phase.zero ht hy,Fixed.zero,Phase.zero_ent ht hy E,Fixed.zero_ent E,hp,hp.ent⟩

theorem amplifier {τ y E : ℝ} (ht : 1 < τ) (hy : τ ≤ y) (hu : y < 1+τ) (he : 0 < E) :
    Superactivation (phase τ y).alphabet Fixed.alphabet E := strip ht.le hy hu he

theorem additive {y E : ℝ} (hy : 1 ≤ y) (hu : y < 2) (he : 0 < E) :
    Superactivation (phase 1 y).alphabet Fixed.alphabet E :=
  strip le_rfl hy (by linarith) he

theorem one_one {E : ℝ} (he : 0 < E) :
    Superactivation (phase 1 1).alphabet Fixed.alphabet E := additive le_rfl (by norm_num) he

theorem two_two {E : ℝ} (he : 0 < E) :
    Superactivation (phase 2 2).alphabet Fixed.alphabet E :=
  amplifier (by norm_num) le_rfl (by norm_num) he

end GaussianActivation
end
