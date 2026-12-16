module

public import GaussianActivation.KeyExamples

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace PPTState

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- Vacuum plus arbitrary nonnegative isotropic noise on each side.
Setting either noise to zero includes a singular vacuum Gram factor.
The two mode spaces can independently have dimension zero. -/
def thermalProduct (A B : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (d : (A × B) →ₗ[ℝ] ℝ) : PPTState A B where
  H := (((Form.vacuum A).plus (noiseForm A p)).pull (LinearMap.fst ℝ A B)).plus
    (((Form.vacuum B).plus (noiseForm B q)).pull (LinearMap.snd ℝ A B))
  d := d
  canonical a b c e := by
    simp [Form.plus_apply,Form.pull_apply,noiseForm,Form.even_apply]
    rfl
  physical := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    simp only [Form.plus_apply,Form.pull_apply,LinearMap.fst_apply,LinearMap.snd_apply,
      noiseForm,Form.even_apply,Complex.add_im,Complex.add_re,Complex.re_ofReal_mul,
      Complex.im_ofReal_mul,Complex.ofReal_re,Complex.ofReal_im]
    have hA := Form.vacuum_positive A
    have hB := Form.vacuum_positive B
    linarith only [hA a c,hB b e,mul_nonneg hp (hA.diag a),mul_nonneg hp (hA.diag c),
      mul_nonneg hq (hB.diag b),mul_nonneg hq (hB.diag e)]
  ppt a b c e := by
    simp only [Form.plus_apply,Form.pull_apply,LinearMap.fst_apply,LinearMap.snd_apply,
      noiseForm,Form.even_apply,Complex.add_re,Complex.re_ofReal_mul,Complex.ofReal_re]
    have hA := Form.vacuum_positive A
    have hB := Form.vacuum_positive B
    change 2 * (((Form.vacuum A) a c).im - ((Form.vacuum B) b e).im) ≤ _
    linarith only [hA a c,hB e b,(Form.vacuum B).im_swap b e,
      mul_nonneg hp (hA.diag a),mul_nonneg hp (hA.diag c),
      mul_nonneg hq (hB.diag b),mul_nonneg hq (hB.diag e)]

end PPTState

end GaussianActivation.OneWay
end
