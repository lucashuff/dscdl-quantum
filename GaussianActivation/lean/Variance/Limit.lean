module

public import Variance.Inversion
public import Variance.Comparison

@[expose] public section

noncomputable section
namespace Variance.Frequency

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {w : Ω → ℂ} {x₁ x₂ x₃ x₄ : Ω → ℝ} {C : ℝ}

def averaged (μ : Measure Ω) (w : Ω → ℂ) (x₁ x₂ x₃ x₄ : Ω → ℝ) : Response :=
  fun f g h i => ∫ q, w q * f (x₁ q) * g (x₂ q) * h (x₃ q) * i (x₄ q) ∂μ

omit [SFinite μ] in
lemma weight_mul {x : Ω → ℝ} {f : ℝ → ℂ}
    (hw : Integrable w μ) (hx : Measurable x) (hf : Bounded C f) :
    (∫ q, ‖w q * f (x q)‖ ∂μ) ≤ (∫ q, ‖w q‖ ∂μ)*C := by
  rw [← integral_mul_const]
  exact integral_mono (measurable_int hw hx hf).norm (hw.norm.mul_const C) fun q => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf.2 _) (norm_nonneg _)

lemma averaged_final (hw : Integrable w μ) (hw' : (∫ q, ‖w q‖ ∂μ) ≤ 1)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hx₃ : Measurable x₃) (hx₄ : Measurable x₄)
    (hc : 0 ≤ C) {f g h} (hf : Bounded C f) (hg : Bounded C g) (hh : Bounded C h) :
    Slot C (C^3) (fun i => averaged μ w x₁ x₂ x₃ x₄ f g h i) := by
  have h₁ := measurable_int hw hx₁ hf
  have h₂ := measurable_int h₁ hx₂ hg
  apply measured_slot (measurable_int h₂ hx₃ hh) hx₄
  have hb := (weight_mul hw hx₁ hf).trans (mul_le_mul_of_nonneg_right hw' hc)
  have hb' := (weight_mul h₁ hx₂ hg).trans (mul_le_mul_of_nonneg_right hb hc)
  apply le_trans (weight_mul h₂ hx₃ hh)
  exact (mul_le_mul_of_nonneg_right hb' hc).trans_eq (by ring)

theorem measured_four (hw : Integrable w μ) (hw' : (∫ q, ‖w q‖ ∂μ) ≤ 1)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hx₃ : Measurable x₃) (hx₄ : Measurable x₄)
    (hc : 0 ≤ C) : Four C (C^3) (averaged μ w x₁ x₂ x₃ x₄) := by
  constructor
  · intro g h i hg hh hi
    have he : (fun f => averaged μ w x₁ x₂ x₃ x₄ f g h i) =
        (fun f => averaged μ w x₂ x₃ x₄ x₁ g h i f) := by
      funext f
      unfold averaged
      congr 1
      funext q
      ring
    rw [he]
    exact averaged_final hw hw' hx₂ hx₃ hx₄ hx₁ hc hg hh hi
  · intro f h i hf hh hi
    have he : (fun g => averaged μ w x₁ x₂ x₃ x₄ f g h i) =
        (fun g => averaged μ w x₁ x₃ x₄ x₂ f h i g) := by
      funext g
      unfold averaged
      congr 1
      funext q
      ring
    rw [he]
    exact averaged_final hw hw' hx₁ hx₃ hx₄ hx₂ hc hf hh hi
  · intro f g i hf hg hi
    have he : (fun h => averaged μ w x₁ x₂ x₃ x₄ f g h i) =
        (fun h => averaged μ w x₁ x₂ x₄ x₃ f g i h) := by
      funext h
      unfold averaged
      congr 1
      funext q
      ring
    rw [he]
    exact averaged_final hw hw' hx₁ hx₂ hx₄ hx₃ hc hf hg hi
  · exact fun hf hg hh => averaged_final hw hw' hx₁ hx₂ hx₃ hx₄ hc hf hg hh

end Variance.Frequency
end

noncomputable section
namespace Variance.Limit

open Variance.Normal Frequency Real MeasureTheory
open scoped ComplexConjugate

abbrev Plane := ℝ × ℝ
def law : Measure Plane := (volume : Measure ℝ).prod (volume : Measure ℝ)
instance : SFinite law := by unfold law; infer_instance

def prefactor (z k : ℝ) := exp (-(1+z)*k^2/2)

def gaussianWeight (z k : ℝ) (q : Plane) : ℂ :=
  (prefactor z k : ℂ) * ((density 1 q.1 : ℂ) * density 1 q.2)

def X₁ (k : ℝ) (q : Plane) := q.1-k
def X₂ (a j k : ℝ) (q : Plane) := q.1+a*q.2-j*k
def X₃ (a j k : ℝ) (q : Plane) := q.1+a*q.2+j*k
def X₄ (k : ℝ) (q : Plane) := q.1+k

def test (a z j k : ℝ) : Response :=
  averaged law (gaussianWeight z k) (X₁ k) (X₂ a j k) (X₃ a j k) (X₄ k)

lemma weight_int (z k : ℝ) : Integrable (gaussianWeight z k) law := by
  have h : Integrable (fun q => (density 1 q : ℂ)) := (int_density zero_lt_one).ofReal
  exact (h.mul_prod h).const_mul (prefactor z k : ℂ)

lemma weight_total (z k : ℝ) : (∫ q, ‖gaussianWeight z k q‖ ∂law) = prefactor z k := by
  unfold law
  simp only [gaussianWeight, norm_mul, Complex.norm_real, Real.norm_of_nonneg (density_nonneg _ _),
    Real.norm_of_nonneg (by exact (exp_pos _).le : 0 ≤ prefactor z k)]
  rw [integral_const_mul, integral_prod_mul, density_mass zero_lt_one, one_mul, mul_one]

lemma test_four {C z : ℝ} (hc : 0 ≤ C) (hz : 0 ≤ z) (a j k : ℝ) :
    Four C (C^3) (test a z j k) := by
  apply measured_four (weight_int z k) _ _ _ _ _ hc
  · rw [weight_total, prefactor, exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
  · unfold X₁; fun_prop
  · unfold X₂; fun_prop
  · unfold X₃; fun_prop
  · unfold X₄; fun_prop

def phase (a z j k b' s' s b : ℝ) : ℂ :=
  (exp (-((b'+s'+s+b)^2 + a^2*(s'+s)^2 + (1+z)*k^2)/2) : ℂ) *
    wave (-k*(b'+j*s'-j*s-b))

lemma single_int (c : ℝ) :
    Integrable (fun q => (density 1 q : ℂ) * tone c q) := by
  have hc := (int_density zero_lt_one).ofReal (𝕜 := ℂ)
  exact hc.norm.mono' (hc.aestronglyMeasurable.mul (tone_cont c).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => by simp)

lemma phase_value (a z j k b' s' s b : ℝ) :
    test a z j k (tone b') (tone s') (tone s) (tone b) = phase a z j k b' s' s b := by
  let u := b'+s'+s+b
  let v := a*(s'+s)
  let c := -k*(b'+j*s'-j*s-b)
  have hf (q : Plane) : tone b' (X₁ k q) * tone s' (X₂ a j k q) *
      tone s (X₃ a j k q) * tone b (X₄ k q) = wave c * tone u q.1 * tone v q.2 := by
    simp only [tone, ← wave_add]
    unfold u v c X₁ X₂ X₃ X₄
    congr 1
    ring
  have he (q : Plane) :
      gaussianWeight z k q * tone b' (X₁ k q) * tone s' (X₂ a j k q) *
      tone s (X₃ a j k q) * tone b (X₄ k q) =
      (prefactor z k : ℂ) * wave c * (((density 1 q.1 : ℂ)*tone u q.1) *
        ((density 1 q.2 : ℂ)*tone v q.2)) := by
    rw [mul_assoc (gaussianWeight _ _ _), mul_assoc (gaussianWeight _ _ _),
      mul_assoc (gaussianWeight _ _ _), hf]
    unfold gaussianWeight
    ring
  have h0 (x : ℝ) : (∫ t, (density 1 t : ℂ) * tone x t) = (exp (-(1:ℝ)*x^2/2) : ℂ) :=
    characteristic zero_lt_one x
  unfold test averaged law
  simp only [he]
  rw [integral_const_mul, integral_prod_mul (fun t => (density 1 t : ℂ) * tone u t)
    (fun t => (density 1 t : ℂ) * tone v t), h0, h0,
    phase, prefactor]
  rw [mul_right_comm, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← exp_add, ← exp_add]
  unfold u v c
  congr 3
  ring

def asComplex (B : ℝ → ℝ) (q : ℝ) : ℂ := B q

def readout (η x q : ℝ) : ℂ := window η (x-q)

lemma kernel_eval {η a z j k x u C : ℝ} {B : ℝ → ℝ}
    (hη : 0 < η) (he : 2*j*k = u-x)
    (hB : Bounded C (asComplex B)) (hx : Bounded C (readout η x))
    (hu : Bounded C (readout η u)) :
    test a z j k (asComplex B) (readout η x) (readout η u) (asComplex B) =
    (Comparison.kernel B (η+a^2) z k ((x+u)/2) : ℂ) := by
  let R := fun q : Plane => gaussianWeight z k q * asComplex B (X₁ k q) *
    readout η x (X₂ a j k q) * readout η u (X₃ a j k q) * asComplex B (X₄ k q)
  have hi : Integrable R law := by
    unfold R
    apply measurable_int _ _ hB
    · apply measurable_int _ _ hu
      · apply measurable_int _ _ hx
        · apply measurable_int (weight_int z k) _ hB
          unfold X₁
          fun_prop
        · unfold X₂
          fun_prop
      · unfold X₃
        fun_prop
    · unfold X₄
      fun_prop
  let b := (x+u)/2
  have hR (q n : ℝ) :
      R (q,n) = ((prefactor z k * (density 1 q * B (q-k) * B (q+k)) : ℝ) : ℂ) *
        ((density 1 n * density η ((b-q)-a*n) : ℝ) : ℂ) := by
    unfold R gaussianWeight asComplex X₁ X₂ X₃ X₄ readout
    simp only
    rw [show x-(q+a*n-j*k) = b-q-a*n by unfold b; linarith,
      show u-(q+a*n+j*k) = b-q-a*n by unfold b; linarith, ← window_sq η]
    push_cast
    ring
  change (∫ q, R q ∂law) = _
  unfold law at hi ⊢
  rw [integral_prod R hi]
  simp only [hR, integral_const_mul, integral_complex_ofReal, smear hη]
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, Comparison.kernel, prefactor, b,
    mul_assoc, integral_const_mul]

end Variance.Limit
end
