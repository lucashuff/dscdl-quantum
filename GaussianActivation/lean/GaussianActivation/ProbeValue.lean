module

public import GaussianActivation.Transform

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson.Lab
open MeasureTheory Fixed Receiver
open scoped InnerProductSpace ComplexConjugate ComplexOrder

lemma thermal_eq {z : ℝ} (hz : 0 < z) (hu : z < 1) :
    2/(nu z+1) = q0 z ∧ (nu z+1)*z = gamma z ∧ (nu z+1)*z^2 = nu z-1 := by
  have h := sq_gap hz hu
  unfold nu q0 gamma
  refine ⟨?_,?_,?_⟩
  · have hh : (1+z^2)/(1-z^2)+1 = 2/(1-z^2) := by field_simp; ring
    rw [hh]
    field_simp
  · field_simp
    ring
  · field_simp
    ring

lemma sq_difference (u v : ℝ) (D r : Point) :
    sq (u • act D r - v • r) =
      (u^2 * sq D + v^2 - 2*u*v*D.1)*sq r := by
  rw [sq_dist,sq_smul,sq_smul,sq_act,dot_scaled,dotR_comm,dotR_act_self]
  ring

def gap (w : ℝ) (r : Point) := act (shiftD w) r - ratio w • r

lemma coeff_sq {w : ℝ} (hw : 0 < w) (r : Point) :
    (nu (ratio w)+1)*lambda w*sq r - sq (coeff w r) =
      sq r + (nu (ratio w)+1)*sq (gap w r) := by
  obtain ⟨hz,hu⟩ := ratio_range hw
  obtain ⟨_,h1,h2⟩ := thermal_eq hz hu
  have ha : sq (gap w r) =
      (1^2 * sq (shiftD w) + ratio w^2 - 2*1*ratio w*(shiftD w).1)*sq r := by
    simpa [gap] using sq_difference 1 (ratio w) (shiftD w) r
  rw [lambda,← overlap_scale hw,coeff_eq hw,sq_difference,ha]
  linear_combination sq r * (sq (shiftD w)*Fixed.pure hz hu - h2 + 2*(shiftD w).1*h1)

lemma coeff_gap {w : ℝ} (hw : 0 < w) (r : Point) :
    coeff w r = ((nu (ratio w)+1)*ratio w) • gap w r - r := by
  obtain ⟨hz,hu⟩ := ratio_range hw
  obtain ⟨_,h1,h2⟩ := thermal_eq hz hu
  rw [coeff_eq hw,gap,smul_sub,smul_smul,mul_assoc,← pow_two,h2,h1,sub_smul,one_smul]
  abel

lemma env_eq (z : ℝ) (D r s a b : Point) :
    env z D r a - env z D s b =
      (act D (r-s) - z • (r-s)) + z • (a-b) := by
  rw [env,env,act_sub,smul_sub,smul_sub,smul_sub,smul_sub]
  abel

lemma paral (r s a b : Point) :
    2*(sq (a-r) + sq (b-s)) = sq (r+s-(a+b)) + sq (a-b-(r-s)) := by
  simp [sq]
  ring

end GaussianActivation.Boson.Lab

namespace GaussianActivation.Boson.Lab
open Fixed Receiver
open scoped ComplexConjugate ComplexOrder

lemma bilinear (n z : ℝ) (h : (n+1)*z^2 = n-1) (D r A : Point) :
    -sq r - (n+1)*sq A - n*sq D - 2*dotR D (((n+1)*z) • A-r) +
      sq (D-r) + (n+1)*sq (A+z • D) = 0 := by
  simp [dotR,sq]
  linear_combination (D.1^2+D.2^2) * h

lemma exponents {w : ℝ} (hw : 0 < w) (r s a b : Point) :
    -lambda w * sq (r-s)/2 +
    exponent (nu (ratio w)) (coeff w (r-s)) (a-b) (r+s-(a+b)) =
      -q0 (ratio w)*sq (a-r)/2 + -q0 (ratio w)*sq (b-s)/2 +
        -sq (env (ratio w) (shiftD w) r a - env (ratio w) (shiftD w) s b)/2 := by
  obtain ⟨hz,hu⟩ := ratio_range hw
  obtain ⟨h0,_,h2⟩ := thermal_eq hz hu
  have he := bilinear _ _ h2 (a-b) (r-s) (gap w (r-s))
  rw [← coeff_gap hw] at he
  have hx : env (ratio w) (shiftD w) r a - env (ratio w) (shiftD w) s b =
      gap w (r-s) + ratio w • (a-b) := env_eq _ _ _ _ _ _
  have hn := nu_pos hz hu
  rw [← h0,hx,exponent]
  field_simp
  linear_combination he + paral r s a b - coeff_sq hw (r-s)

theorem integral_value {w : ℝ} (hw : 0 < w) (r s a b : Point) :
    unitValue a b (outgoing w r s) =
      ((amp (ratio w) r a * amp (ratio w) s b *
        coherent (env (ratio w) (shiftD w) r a) (env (ratio w) (shiftD w) s b) : ℝ):ℂ) := by
  obtain ⟨hz,hu⟩ := ratio_range hw
  change unitValue a b (fun x => (inputOverlap w r s:ℂ) *
    field (nu (ratio w)) (coeff w (r-s)) (r+s) x) = _
  rw [scaled_unit,integrate (nu_pos hz hu),(thermal_eq hz hu).1,← Complex.ofReal_mul]
  change ((Real.exp (-lambda w * sq (r-s)/2) * _ : ℝ):ℂ) = _
  rw [amp,amp,coherent,mul_mul_mul_comm (q0 _) _ (q0 _),mul_assoc (q0 _ * q0 _),
    ← Real.exp_add,← Real.exp_add,mul_left_comm,← Real.exp_add,exponents hw,pow_two]

end GaussianActivation.Boson.Lab
end
