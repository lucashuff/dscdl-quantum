module

public import Variance.Frequency

@[expose] public section

noncomputable section
namespace Variance.Frequency

open MeasureTheory
variable {S : ℝ} {f k : ℝ → ℂ} {T U : (ℝ → ℂ) → ℂ}

/-- Interchanging one scalar inversion with a linear response. The
integrability assertion matters when two responses are subtracted. -/
def Interchanges (T : (ℝ → ℂ) → ℂ) : Prop :=
  ∀ k : ℝ → ℂ, Integrable k →
    Integrable (fun s => k s * T (tone s)) ∧
    T (invert k) = ∫ s, k s * T (tone s)

lemma Interchanges.sub (hT : Interchanges T) (hU : Interchanges U) :
    Interchanges (fun f => T f - U f) := by
  intro k hk
  obtain ⟨hi,he⟩ := hT k hk
  obtain ⟨hi',he'⟩ := hU k hk
  simp only [mul_sub, he, he', integral_sub hi hi', and_true]
  exact hi.sub hi'

lemma Interchanges.subst (hT : Interchanges T) (h : ∀ f, U f = T f) :
    Interchanges U := funext h ▸ hT

lemma Interchanges.point (x : ℝ) : Interchanges (fun f => f x) :=
  fun _ hk => ⟨modulated hk x, rfl⟩

lemma Interchanges.mul (hT : Interchanges T) (c : ℂ) :
    Interchanges (fun f => T f * c) := by
  intro k hk
  obtain ⟨hi,he⟩ := hT k hk
  simp only [← mul_assoc, he, integral_mul_const, and_true]
  exact hi.mul_const _

theorem Interchanges.sum {α : Type*} [Fintype α] (T : α → (ℝ → ℂ) → ℂ)
    (hT : ∀ i, Interchanges (T i)) : Interchanges (fun f => ∑ i, T i f) := by
  intro k hk
  have hi : ∀ i ∈ Finset.univ, Integrable (fun s => k s * T i (tone s)) :=
    fun i _ => (hT i k hk).1
  simp only [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => (hT i k hk).2

theorem finite_response {α : Type*} [Fintype α] (x : α → ℝ) (c : α → ℂ) :
    Interchanges (fun f => ∑ i, f (x i) * c i) :=
  Interchanges.sum _ fun i => (Interchanges.point (x i)).mul (c i)

theorem measured_response {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {w : Ω → ℂ} {x : Ω → ℝ} (hw : Integrable w μ) (hx : Measurable x) :
    Interchanges (fun f => ∫ q, w q * f (x q) ∂μ) := by
  intro k hk
  have hi : Integrable (fun z : Ω × ℝ => w z.1 * (k z.2 * tone z.2 (x z.1)))
      (μ.prod volume) := by
    apply (hw.norm.mul_prod hk.norm).mono'
    · have hc : Continuous (fun y : ℝ × ℝ => tone y.1 y.2) := by unfold tone wave; fun_prop
      have hm : Measurable (fun z : Ω × ℝ => tone z.2 (x z.1)) :=
        hc.measurable.comp (measurable_snd.prodMk (hx.comp measurable_fst))
      exact hw.aestronglyMeasurable.comp_fst.mul
        (hk.aestronglyMeasurable.comp_snd.mul hm.aestronglyMeasurable)
    · exact Filter.Eventually.of_forall fun z => by simp
  have he (q : Ω) (s : ℝ) : w q * (k s * tone s (x q)) = k s * (w q * tone s (x q)) :=
    mul_left_comm _ _ _
  constructor
  · have h := hi.integral_prod_right
    simpa only [he, integral_const_mul] using h
  · have h := integral_integral_swap
      (f := fun q s => w q * (k s * tone s (x q))) hi
    simp only [integral_const_mul] at h
    simp only [invert]
    rw [h]
    simp only [he, integral_const_mul]

/-- A frequency estimate lifts one variable at a time, while uniform
errors can be accounted for after every variable has been lifted. -/
theorem extend_one (hT : Interchanges T) (ha : Approx S f k) {C : ℝ}
    (hC : 0 ≤ C) (ht : ∀ s, |s| ≤ S^50 → ‖T (tone s)‖ ≤ C) :
    ‖T (invert k)‖ ≤ S^21 * C := by
  rw [(hT k ha.int).2]
  have hb (s : ℝ) : ‖k s * T (tone s)‖ ≤ ‖k s‖*C := by
    by_cases h : k s = 0
    · simp [h]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ht s (ha.band s h)) (norm_nonneg _)
  apply le_trans (norm_integral_le_of_norm_le (ha.int.norm.mul_const C)
    (Filter.Eventually.of_forall hb))
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right ha.mass hC

/-- A single variable response with a sup norm estimate. -/
def Bounded (C : ℝ) (f : ℝ → ℂ) : Prop := Continuous f ∧ ∀ x, ‖f x‖ ≤ C

structure Slot (C A : ℝ) (T : (ℝ → ℂ) → ℂ) : Prop where
  swap : Interchanges T
  stable : ∀ f g, Bounded C f → Bounded C g → ∀ δ : ℝ, 0 ≤ δ →
    (∀ x, ‖f x - g x‖ ≤ δ) → ‖T f - T g‖ ≤ A*δ

lemma Slot.sub {C A B : ℝ} (hT : Slot C A T) (hU : Slot C B U) :
    Slot C (A+B) (fun f => T f - U f) := by
  refine ⟨hT.swap.sub hU.swap, ?_⟩
  intro f g hf hg δ hd hx
  rw [sub_sub_sub_comm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hT.stable _ _ hf hg δ hd hx)
    (hU.stable _ _ hf hg δ hd hx))

lemma bounded_tone (h : 1 ≤ S) (t : ℝ) : Bounded (2*S) (tone t) :=
  ⟨tone_cont t, fun x => by rw [tone_norm]; linarith⟩

lemma Regular.bound (h : 1 ≤ S) (hr : Regular S f) : Bounded (2*S) f :=
  ⟨hr.cont, fun x => le_trans (hr.bounded x) (by linarith)⟩

lemma Regular.approx_bound (h : 1 ≤ S) (hr : Regular S f) (ha : Approx S f k) :
    Bounded (2*S) (invert k) :=
  ⟨invert_cont ha.int, ha.bound h hr.bounded⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {w : Ω → ℂ} {x : Ω → ℝ} {C A : ℝ}

omit [SFinite μ] in
lemma measurable_int (hw : Integrable w μ) (hx : Measurable x) (h : Bounded C f) :
    Integrable (fun q => w q * f (x q)) μ := by
  exact (hw.norm.mul_const C).mono'
    (hw.aestronglyMeasurable.mul (h.1.measurable.comp hx).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h.2 _) (norm_nonneg _))

theorem measured_slot (hw : Integrable w μ) (hx : Measurable x)
    (hm : (∫ q, ‖w q‖ ∂μ) ≤ A) (C : ℝ) :
    Slot C A (fun g => ∫ q, w q * g (x q) ∂μ) := by
  refine ⟨measured_response hw hx, ?_⟩
  intro f g hf hg δ hδ he
  rw [← integral_sub (measurable_int hw hx hf) (measurable_int hw hx hg)]
  apply le_trans (norm_integral_le_of_norm_le (hw.norm.mul_const δ)
    (Filter.Eventually.of_forall fun q => by
      rw [← mul_sub, norm_mul]; exact mul_le_mul_of_nonneg_left (he _) (norm_nonneg _)))
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hm hδ

end

abbrev Response := (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → ℂ

/-- Separate inversion and continuity estimates on the four scalar factors. -/
structure Four (C A : ℝ) (P : Response) : Prop where
  first : ∀ {g h i}, Bounded C g → Bounded C h → Bounded C i → Slot C A (fun f => P f g h i)
  second : ∀ {f h i}, Bounded C f → Bounded C h → Bounded C i → Slot C A (fun g => P f g h i)
  third : ∀ {f g i}, Bounded C f → Bounded C g → Bounded C i → Slot C A (fun h => P f g h i)
  fourth : ∀ {f g h}, Bounded C f → Bounded C g → Bounded C h → Slot C A (fun i => P f g h i)

theorem Four.sub {C A B : ℝ} {P Q : Response} (hP : Four C A P) (hQ : Four C B Q) :
    Four C (A+B) (fun f g h i => P f g h i - Q f g h i) where
  first a b c := (hP.first a b c).sub (hQ.first a b c)
  second a b c := (hP.second a b c).sub (hQ.second a b c)
  third a b c := (hP.third a b c).sub (hQ.third a b c)
  fourth a b c := (hP.fourth a b c).sub (hQ.fourth a b c)

variable {P : Response} {f₁ f₂ f₃ f₄ k₁ k₂ k₃ k₄ : ℝ → ℂ} {A : ℝ}

theorem four_lift (h : 1 ≤ S) (hP : Four (2*S) A P)
    (h₁ : Regular S f₁) (h₂ : Regular S f₂) (h₃ : Regular S f₃)
    (a₁ : Approx S f₁ k₁) (a₂ : Approx S f₂ k₂)
    (a₃ : Approx S f₃ k₃) (a₄ : Approx S f₄ k₄)
    {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ s₁, |s₁| ≤ S^50 → ∀ s₂, |s₂| ≤ S^50 → ∀ s₃, |s₃| ≤ S^50 →
       ∀ s₄, |s₄| ≤ S^50 → ‖P (tone s₁) (tone s₂) (tone s₃) (tone s₄)‖ ≤ C) :
    ‖P (invert k₁) (invert k₂) (invert k₃) (invert k₄)‖ ≤ S^84*C := by
  have hp : 0 < S := by linarith
  have b₁ := h₁.approx_bound h a₁
  have b₂ := h₂.approx_bound h a₂
  have b₃ := h₃.approx_bound h a₃
  rw [show S^84*C = S^21*(S^21*(S^21*(S^21*C))) by ring]
  apply extend_one (hP.fourth b₁ b₂ b₃).swap a₄ (by positivity)
  intro t₄ ht₄
  have b₄ := bounded_tone h t₄
  apply extend_one (hP.third b₁ b₂ b₄).swap a₃ (by positivity)
  intro t₃ ht₃
  have b₃' := bounded_tone h t₃
  apply extend_one (hP.second b₁ b₃' b₄).swap a₂ (by positivity)
  intro t₂ ht₂
  apply extend_one (hP.first (bounded_tone h t₂) b₃' b₄).swap a₁ hC
  exact fun t₁ ht₁ => ht t₁ ht₁ t₂ ht₂ t₃ ht₃ t₄ ht₄

lemma four_stability (h : 1 ≤ S) (hP : Four (2*S) A P)
    (h₁ : Regular S f₁) (h₂ : Regular S f₂) (h₃ : Regular S f₃) (h₄ : Regular S f₄)
    (a₁ : Approx S f₁ k₁) (a₂ : Approx S f₂ k₂)
    (a₃ : Approx S f₃ k₃) (a₄ : Approx S f₄ k₄) :
    ‖P f₁ f₂ f₃ f₄‖ ≤ ‖P (invert k₁) (invert k₂) (invert k₃) (invert k₄)‖ + 4*A*(1/S^18) := by
  have hp : 0 < S := by linarith
  have hs : 0 ≤ 1/S^18 := by positivity
  have b₁ := h₁.approx_bound h a₁
  have b₂ := h₂.approx_bound h a₂
  have b₃ := h₃.approx_bound h a₃
  have e₁ := (hP.first (h₂.bound h) (h₃.bound h) (h₄.bound h)).stable _ _ (h₁.bound h) b₁
    _ hs a₁.err
  have e₂ := (hP.second b₁ (h₃.bound h) (h₄.bound h)).stable _ _ (h₂.bound h) b₂
    _ hs a₂.err
  have e₃ := (hP.third b₁ b₂ (h₄.bound h)).stable _ _ (h₃.bound h) b₃ _ hs a₃.err
  have e₄ := (hP.fourth b₁ b₂ b₃).stable _ _ (h₄.bound h) (h₄.approx_bound h a₄) _ hs a₄.err
  have hc {x y : ℂ} (he : ‖x-y‖ ≤ A*(1/S^18)) : ‖x‖-‖y‖ ≤ A*(1/S^18) :=
    (norm_sub_norm_le _ _).trans he
  linarith only [hc e₁, hc e₂, hc e₃, hc e₄]

lemma four_budget (h : 10000 ≤ S) :
    S^84*(1/S^300) + 4*((2*S)^3+(2*S)^3)*(1/S^18) ≤ 1/S^10 := by
  have hp : 0 < S := by linarith
  have h1 : S^84*(1/S^300) ≤ 1/S^15 := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
      ← pow_add, one_mul]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have h2 : 65 ≤ S^5 := by
    linarith [le_self_pow₀ (by linarith : 1 ≤ S) (by decide : 5 ≠ 0)]
  apply le_trans (add_le_add h1 le_rfl)
  field_simp
  linarith

/-- Replace a four-factor characteristic estimate by an estimate for
genuine compactly cut or translated scalar functions. -/
theorem four_compare (h : 10000 ≤ S) {Q : Response}
    (hP : Four (2*S) ((2*S)^3) P) (hQ : Four (2*S) ((2*S)^3) Q)
    (h₁ : Regular S f₁) (h₂ : Regular S f₂) (h₃ : Regular S f₃) (h₄ : Regular S f₄)
    (ht : ∀ s₁, |s₁| ≤ S^50 → ∀ s₂, |s₂| ≤ S^50 → ∀ s₃, |s₃| ≤ S^50 →
       ∀ s₄, |s₄| ≤ S^50 →
       ‖P (tone s₁) (tone s₂) (tone s₃) (tone s₄) -
        Q (tone s₁) (tone s₂) (tone s₃) (tone s₄)‖ ≤ 1/S^300) :
    ‖P f₁ f₂ f₃ f₄ - Q f₁ f₂ f₃ f₄‖ ≤ 1/S^10 := by
  have hm : 1 ≤ S := by linarith
  have hp : 0 < S := by linarith
  have a₁ := regular_approx h h₁
  have a₂ := regular_approx h h₂
  have a₃ := regular_approx h h₃
  have a₄ := regular_approx h h₄
  have hΔ := hP.sub hQ
  apply le_trans (four_stability hm hΔ h₁ h₂ h₃ h₄ a₁ a₂ a₃ a₄)
  exact (add_le_add (four_lift hm hΔ h₁ h₂ h₃ a₁ a₂ a₃ a₄ (by positivity : 0 ≤ 1/S^300) ht)
    le_rfl).trans (four_budget h)

/-- A corresponding one-factor estimate for the squared input multiplier. -/
theorem one_compare (h : 10000 ≤ S) (hT : Slot (2*S) 1 T) (hU : Slot (2*S) 1 U)
    (hf : Regular S f)
    (ht : ∀ s, |s| ≤ S^50 → ‖T (tone s)-U (tone s)‖ ≤ 1/S^300) :
    ‖T f - U f‖ ≤ 1/S^10 := by
  have hm : 1 ≤ S := by linarith
  have hp : 0 < S := by linarith
  have ha := regular_approx h hf
  have hΔ := hT.sub hU
  have h₁ := extend_one hΔ.swap ha (by positivity : 0 ≤ 1/S^300) ht
  have h₂ := hΔ.stable _ _ (hf.bound hm) (hf.approx_bound hm ha) _ (by positivity) ha.err
  have hs : (2:ℝ) ≤ 4*((2*S)^3+(2*S)^3) := by
    linarith [one_le_pow₀ (by linarith : 1 ≤ 2*S) (n := 3)]
  have hd := (norm_sub_norm_le _ _).trans h₂
  linarith only [four_budget h, h₁, hd, mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ 1/S^18), mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hm (by decide : 21 ≤ 84)) (by positivity : 0 ≤ 1/S^300)]

end Variance.Frequency
end
