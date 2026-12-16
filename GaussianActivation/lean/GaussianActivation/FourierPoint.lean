module

public import GaussianActivation.KernelSpace

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson.Fourier
open MeasureTheory Real
open scoped ComplexConjugate

def gaussian (a : ℝ) (b : ℂ) (v x : Point) : ℂ :=
  Complex.exp (-(a:ℂ)*(sq x : ℂ) + b*(dotR v x : ℂ))

lemma line (a : ℝ) (b : ℂ) (v x : Point) :
    gaussian a b v x =
      Complex.exp (-(a:ℂ)*(x.1:ℂ)^2 + (b*v.1)*x.1 + 0) *
      Complex.exp (-(a:ℂ)*(x.2:ℂ)^2 + (b*v.2)*x.2 + 0) := by
  rw [gaussian,← Complex.exp_add]
  congr 1
  simp only [sq,dotR,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_mul]
  ring

lemma integrable {a : ℝ} (ha : 0 < a) (b : ℂ) (v : Point) : Integrable (gaussian a b v) := by
  have h : 0 < (a:ℂ).re := ha
  convert (integrable_cexp_quadratic h (b*v.1) 0).mul_prod
    (integrable_cexp_quadratic h (b*v.2) 0) using 1
  funext x
  exact line _ _ _ _

lemma integral {a : ℝ} (ha : 0 < a) (b : ℂ) (v : Point) :
    ∫ x, gaussian a b v x = (π:ℂ)/a * Complex.exp (b^2*sq v/(4*a)) := by
  have h : (-(a:ℂ)).re < 0 := by rw [Complex.neg_re,Complex.ofReal_re]; linarith
  have h0 : (π:ℂ)/a ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne')
    (Complex.ofReal_ne_zero.mpr ha.ne')
  simp_rw [line]
  rw [Measure.volume_eq_prod,integral_prod_mul
    (fun x : ℝ => Complex.exp (-(a:ℂ)*(x:ℂ)^2 + (b*v.1)*x + 0))
    (fun x : ℝ => Complex.exp (-(a:ℂ)*(x:ℂ)^2 + (b*v.2)*x + 0)),
    integral_cexp_quadratic h,integral_cexp_quadratic h,neg_neg,mul_mul_mul_comm,
    ← Complex.cpow_add _ _ h0,show (1:ℂ)/2+1/2=1 by norm_num,Complex.cpow_one,
    ← Complex.exp_add]
  congr 2
  simp only [sq,Complex.ofReal_add,Complex.ofReal_pow]
  ring

end GaussianActivation.Boson.Fourier
end
