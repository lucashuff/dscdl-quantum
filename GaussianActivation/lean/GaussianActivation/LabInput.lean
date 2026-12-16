module

public import GaussianActivation.Reference

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson.Lab
open Fixed Receiver Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

abbrev Port := modes Boson.axes

def coords : Modes →ₗ[ℝ] Receiver.Phase where
  toFun x := (q x,p x)
  map_add' _ _ := rfl
  map_smul' t x := Prod.ext (q_smul t x) (p_smul t x)

def device (t : ℝ) : Receiver.Phase →ₗ[ℝ] Modes where
  toFun x := join (t • x.1) (t⁻¹ • x.2)
  map_add' x y := by apply eq_of_qp <;> simp [smul_add]
  map_smul' r x := by apply eq_of_qp <;> simp [smul_smul,mul_comm]

lemma phase_value (x y : Modes) :
    Port.phase x y = cocycle (coords x) (coords y) := by
  change Complex.exp (skew (Form.vacuum Modes) x y) = _
  rw [skew_im]
  change Complex.exp ((⟪x,y⟫_ℂ).im * Complex.I) = _
  rw [mode_im,cocycle,osc,Complex.ofReal_zero,zero_add]
  rfl

lemma preserve {t : ℝ} (ht : 0 < t) (x y : Receiver.Phase) :
    Port.phase (device t x) (device t y) = cocycle x y := by
  rw [phase_value]
  change osc 0 (area (t • x.1,t⁻¹ • x.2) (t • y.1,t⁻¹ • y.2)) = osc 0 _
  simp [area,dot_scaled,ht.ne']

def chart {t : ℝ} (ht : 0 < t) : Chart Port where
  put := device t
  diff := map_sub _
  cont := (device t).continuous_of_finiteDimensional
  phase := preserve ht

theorem scale {t : ℝ} (ht : 0 < t) {L : Type} {f : Family Port L} (hf : Normal Port f) :
    Normal Port (fun i j x => f i j (device t (coords x))) := by
  refine ⟨fun i j => (hf.cont i j).comp
    ((device t).continuous_of_finiteDimensional.comp coords.continuous_of_finiteDimensional),?_⟩
  intro I _ a x
  convert hf.pos a (fun i => device t (coords (x i))) using 1
  ext i j
  simp only [of_apply,preserve ht,phase_value (x i) (x j)]
  exact congrArg (fun z => cocycle (coords (x i)) (coords (x j)) * f (a i) (a j) z)
    (map_sub ((device t).comp coords) (x j) (x i))

def shift (w : ℝ) (r : Point) :=
  join 0 ((-(squeeze w * Real.sqrt w)⁻¹) • r)

def letter (w : ℝ) (r s : Point) (x : Modes) :=
  coherentIn (shift w r) (shift w s) (device (Real.sqrt w) (coords x))

theorem letter_normal {L : Type} {w : ℝ} (hw : 0 < w) (r : L → Point) :
    Normal Port (fun i j x => letter w (r i) (r j) x) :=
  scale (Real.sqrt_pos.mpr hw) (coherentIn_normal Boson.axes (fun i => shift w (r i)))

end GaussianActivation.Boson.Lab

namespace GaussianActivation.Boson.Lab
open Fixed Receiver Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

lemma ip_modes (x y : Modes) :
    (Form.vacuum Modes) x y =
      ((dotR (q x) (q y) + dotR (p x) (p y) : ℝ) : ℂ) +
      ((dotR (q x) (p y) - dotR (p x) (q y) : ℝ) : ℂ) * Complex.I := by
  rw [← mode_re,← mode_im,Complex.re_add_im]
  rfl

lemma real_coherent (r s : Point) (x : Modes) :
    coherentIn (join 0 (-r)) (join 0 (-s)) x = (coherent r s : ℂ) *
      osc (-dotR (r-s) (p x) - (sq (q x) + sq (p x))/2) (dotR (r+s) (q x)) := by
  simp only [coherentIn,coh,Form.corr,Form.delta,moment,ip_modes,q_join,p_join,
    coherent,osc,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  simp [sq,dotR]
  ring

lemma scaled_coherent {t : ℝ} (r s : Point) (x : Modes) (b : ℝ) :
    coherentIn (join 0 (-(b • r))) (join 0 (-(b • s))) (device t (coords x)) =
    (Real.exp (-b^2 * sq (r-s)/2):ℂ) *
      osc (-(b*t⁻¹)*dotR (r-s) (p x) - (t^2 * sq (q x) + (t^2)⁻¹ * sq (p x))/2)
        (b*t*dotR (r+s) (q x)) := by
  rw [real_coherent,coherent,← smul_sub,← smul_add]
  change (_:ℂ) * osc (-dotR _ (t⁻¹ • (p x)) - (sq (t • q x) + sq (t⁻¹ • p x))/2)
    (dotR _ (t • q x)) = _
  simp only [sq_smul,dot_scaled,inv_pow,neg_mul]

end GaussianActivation.Boson.Lab

namespace GaussianActivation.Boson.Lab
open Fixed Receiver Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

def lambda (w : ℝ) := (w+mass)/(w*nu (ratio w))
lemma squeeze_lambda {w : ℝ} (hw : 0 < w) :
    1/(w*squeeze w^2) = lambda w := by
  obtain ⟨hz,ht⟩ := ratio_range hw
  have hm := mass_pos
  have hn := nu_pos hz ht
  rw [squeeze_sq hw,lambda]
  field_simp

theorem letter_value {w : ℝ} (hw : 0 < w) (r s : Point) (x : Modes) :
    letter w r s x = (inputOverlap w r s:ℂ) *
      osc (-dotR (r-s) (p x)/(squeeze w*w) - (w*sq (q x)+sq (p x)/w)/2)
        (dotR (r+s) (q x)/squeeze w) := by
  have ht := Real.sqrt_pos.mpr hw
  have hh := squeeze_pos hw
  have h1 : ((squeeze w * Real.sqrt w)⁻¹)^2 = lambda w := by
    rw [inv_pow,mul_pow,Real.sq_sqrt hw.le,← squeeze_lambda hw,mul_comm,one_div]
  have h2 : (squeeze w * Real.sqrt w)⁻¹ * (Real.sqrt w)⁻¹ = (squeeze w*w)⁻¹ := by
    rw [← mul_inv, mul_assoc,← pow_two, Real.sq_sqrt hw.le]
  simp only [letter,shift,neg_smul,scaled_coherent,h1,h2,Real.sq_sqrt hw.le]
  unfold inputOverlap lambda
  congr 2 <;> field_simp

theorem letter_zero {w : ℝ} (hw : 0 < w) (r s : Point) :
    letter w r s 0 = (inputOverlap w r s:ℂ) := by
  simp [letter_value hw,osc,Fixed.q,Fixed.p,dotR,sq]

end GaussianActivation.Boson.Lab
end
