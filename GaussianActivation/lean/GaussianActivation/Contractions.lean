module

public import GaussianActivation.LocalAxes

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Fixed Boson Boson.Receiver Boson.Lab
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {κ w : ℝ}

def gap (κ w : ℝ) (r : Point) := act (D κ w) r - z κ w • r

lemma coeff_sq (hk : 0 < κ) (hw : 0 < w) (r : Point) :
    (nu (z κ w)+1)*overlap κ w*sq r - sq (coeff κ w r) =
      sq r + (nu (z κ w)+1)*sq (gap κ w r) := by
  obtain ⟨hz,hu⟩ := z_range hk hw
  obtain ⟨_,h1,h2⟩ := thermal_eq hz hu
  have ha : sq (gap κ w r) =
      (1^2 * sq (D κ w) + z κ w^2 - 2*1*z κ w*(D κ w).1)*sq r := by
    simpa [gap] using sq_difference 1 (z κ w) (D κ w) r
  rw [← overlap_scale hk hw,coeff_eq hk hw,sq_difference,ha]
  linear_combination sq r * (sq (D κ w)*Fixed.pure hz hu - h2 + 2*(D κ w).1*h1)

lemma coeff_gap (hk : 0 < κ) (hw : 0 < w) (r : Point) :
    coeff κ w r = ((nu (z κ w)+1)*z κ w) • gap κ w r - r := by
  obtain ⟨hz,hu⟩ := z_range hk hw
  obtain ⟨_,h1,h2⟩ := thermal_eq hz hu
  rw [coeff_eq hk hw,gap,smul_sub,smul_smul,mul_assoc,← pow_two,h2,h1,sub_smul,one_smul]
  abel

lemma exponents (hk : 0 < κ) (hw : 0 < w) (r s a b : Point) :
    -overlap κ w * sq (r-s)/2 +
    Lab.exponent (nu (z κ w)) (coeff κ w (r-s)) (a-b) (r+s-(a+b)) =
      -q0 (z κ w)*sq (a-r)/2 + -q0 (z κ w)*sq (b-s)/2 +
        -sq (env (z κ w) (D κ w) r a - env (z κ w) (D κ w) s b)/2 := by
  obtain ⟨hz,hu⟩ := z_range hk hw
  obtain ⟨h0,_,h2⟩ := thermal_eq hz hu
  have he := bilinear _ _ h2 (a-b) (r-s) (gap κ w (r-s))
  rw [← coeff_gap hk hw] at he
  have hx : env (z κ w) (D κ w) r a - env (z κ w) (D κ w) s b =
      gap κ w (r-s) + z κ w • (a-b) := env_eq _ _ _ _ _ _
  have hn := nu_pos hz hu
  rw [← h0,hx,Lab.exponent]
  field_simp
  linear_combination he + paral r s a b - coeff_sq hk hw (r-s)

theorem integral_value (hk : 0 < κ) (hw : 0 < w) (r s a b : Point) :
    unitValue a b (outgoing κ w r s) =
      ((amp (z κ w) r a * amp (z κ w) s b *
        coherent (env (z κ w) (D κ w) r a) (env (z κ w) (D κ w) s b) : ℝ):ℂ) := by
  obtain ⟨hz,hu⟩ := z_range hk hw
  change unitValue a b (fun x => (inputOverlap κ w r s:ℂ) *
    field (nu (z κ w)) (coeff κ w (r-s)) (r+s) x) = _
  rw [scaled_unit,integrate (nu_pos hz hu),(thermal_eq hz hu).1,← Complex.ofReal_mul]
  change ((Real.exp (-overlap κ w * sq (r-s)/2) * _ : ℝ):ℂ) = _
  rw [amp,amp,coherent,mul_mul_mul_comm (q0 _) _ (q0 _),mul_assoc (q0 _ * q0 _),
    ← Real.exp_add,← Real.exp_add,mul_left_comm,← Real.exp_add,exponents hk hw,pow_two]

def pick (κ w : ℝ) (r s : Point) (x : Receiver.Phase) :=
  (wire κ).act (Lab.letter w (label κ w r) (label κ w s)) (view κ w x)

theorem pick_value (hk : 0 < κ) (hw : 0 < w) (r s a b : Point) :
    unitRead a b (pick κ w r s) =
      ((amp (z κ w) r a * amp (z κ w) s b *
        coherent (env (z κ w) (D κ w) r a) (env (z κ w) (D κ w) s b):ℝ):ℂ) := by
  have h := (wire_valid hk).apply (Lab.letter_normal hw ![label κ w r,label κ w s])
  have hu (x y : Modes) : ‖Port.phase x y‖ = 1 := by rw [phase_value,cocycle_norm]
  obtain ⟨C,hC⟩ := h.bounded hu 0 1
  have hc : Continuous (pick κ w r s) :=
    (h.cont 0 1).comp ((view κ w).continuous_of_finiteDimensional)
  rw [unit_exact a b hc ⟨C,fun x => hC (view κ w x)⟩,
    show pick κ w r s = outgoing κ w r s from funext (physical hk hw _ _),integral_value hk hw]

end GaussianActivation.Strength
end
