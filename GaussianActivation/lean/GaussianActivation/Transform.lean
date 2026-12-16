module

public import GaussianActivation.LocalView

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson.Lab
open MeasureTheory Real Fixed Receiver
open scoped InnerProductSpace ComplexConjugate ComplexOrder

def field (n : ℝ) (L S : Point) (x : Receiver.Phase) :=
  osc (dotR L x.2 - n*size x/2) (dotR S x.1)

lemma separate (n : ℝ) (L S a b : Point) (x : Receiver.Phase) :
    weight a b x * field n L S (x + move a b) =
      (Real.exp (-n*sq (a-b)/2 - dotR L (a-b)):ℂ) *
        (Fourier.gaussian ((n+1)/2) Complex.I (S-(a+b)) x.1 *
          Fourier.gaussian ((n+1)/2) 1 (L + n • (a-b)) x.2) := by
  rw [weight,field,osc_mul]
  simp only [osc,Fourier.gaussian,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  simp [move,size,dotR,sq]
  ring

def exponent (n : ℝ) (L D h : Point) :=
  (-sq h + sq L - n*sq D - 2*dotR D L)/(2*(n+1))

lemma complete_exp {n : ℝ} (hn : 0 < n) (L D h : Point) :
    -n*sq D/2-dotR L D +
      (-sq h/(4*((n+1)/2))+sq (L+n • D)/(4*((n+1)/2))) =
        exponent n L D h := by
  simp [exponent,sq,dotR]
  field_simp
  ring

lemma prefactor {n : ℝ} (hn : 0 < n) :
    normalizer * (((π:ℂ)/((n+1)/2)) * ((π:ℂ)/((n+1)/2))) =
      (((2/(n+1))^2:ℝ):ℂ) := by
  have h1 : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have h2 : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by positivity)
  unfold normalizer
  push_cast
  field_simp

theorem integrate {n : ℝ} (hn : 0 < n) (L S a b : Point) :
    unitValue a b (field n L S) =
      ((((2/(n+1))^2 * Real.exp (exponent n L (a-b) (S-(a+b)))) : ℝ) : ℂ) := by
  have ht : 0 < (n+1)/2 := by positivity
  simp only [unitValue,separate]
  rw [integral_const_mul,Measure.volume_eq_prod,integral_prod_mul,
    Fourier.integral ht,Fourier.integral ht,mul_mul_mul_comm,← Complex.exp_add,
    Complex.I_sq,one_pow,Complex.ofReal_mul,← prefactor hn,← complete_exp hn]
  simp only [Complex.ofReal_exp,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_neg,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_mul,Complex.ofReal_one,
    neg_one_mul,one_mul,Complex.exp_add]
  ring

lemma scaled_unit (c : ℂ) (a b : Point) (f : Receiver.Phase → ℂ) :
    unitValue a b (fun x => c * f x) = c * unitValue a b f := by
  simp only [unitValue,mul_left_comm (weight a b _) c,integral_const_mul,mul_left_comm normalizer c]

end GaussianActivation.Boson.Lab
end
