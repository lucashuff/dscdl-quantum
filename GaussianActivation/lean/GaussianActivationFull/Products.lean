module

public import GaussianActivationFull.Skew

@[expose] public section
noncomputable section

namespace GaussianActivation.GaussianInputs
open Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

lemma quadratic {a b c : ℝ} (ha : 0 < a) (h : c^2 ≤ a*b) (x z : ℝ) :
    2*c*x*z ≤ a*x^2 + b*z^2 := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [sq_nonneg (a*x-c*z),mul_le_mul_of_nonneg_right h (sq_nonneg z)]

lemma contraction {τ t a : ℝ} (h : 1 ≤ τ) (ht : t ∈ interval) (ha : a^2 = 1 - t^2)
    (x z : ℝ) :
    2*(a*τ^2)*x*z ≤ (τ^2-t^2)*x^2 + (τ^2-t^2*(τ-1)^2)*z^2 := by
  apply quadratic
  · rw [sq_sub_sq]
    exact mul_pos (by linarith [ht.1]) (by linarith [ht.2])
  rw [mul_pow,ha]
  have hm := mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg τ)) (sub_nonneg.mpr h)
  linarith only [hm,sq_nonneg (t^2*(τ-1))]

lemma scalar_skew {τ t a : ℝ} (h : 1 ≤ τ) (ht : t ∈ interval) (ha : a^2 = 1 - t^2)
    (x y z w : ℝ) :
    2*a*(τ*(z*x)) + 2*t*(x*y) + 2*t*(τ-1)*(z*w) ≤
      τ*(x^2+y^2+z^2+w^2) := by
  apply le_of_mul_le_mul_left _ (show 0 < τ by linarith)
  linarith only [contraction h ht ha x z,sq_nonneg (τ*y-t*x),sq_nonneg (τ*w-t*(τ-1)*z)]

lemma omega_le (x y : B) : omega B x y ≤ ‖x‖ * ‖y‖ := by
  rw [omega_eq]
  exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _))

lemma scalar_area {τ t a u : ℝ} (h : 1 ≤ τ) (hu : τ ≤ u) (ht : t ∈ interval)
    (ha : 0 ≤ a) (he : a^2 = 1 - t^2) (x y z w : B) :
    2*a*(τ*omega B z x) ≤ (u*‖x‖^2 + u*‖y‖^2 - 2*t*omega B x y) +
      (u*‖z‖^2 + u*‖w‖^2 - 2*(-t)*(omega B z w - τ*omega B z w)) := by
  have hh := scalar_skew h ht he ‖x‖ ‖y‖ ‖z‖ ‖w‖
  have tp : 0 < t := ht.1
  have ta : 0 ≤ τ := by linarith
  have hn : 0 ≤ τ-1 := by linarith
  linarith only [hh,
    mul_le_mul_of_nonneg_left (omega_le z x) (show 0 ≤ a*τ by positivity),
    mul_le_mul_of_nonneg_left (omega_le x y) tp.le,
    mul_le_mul_of_nonneg_left (omega_le z w) (show 0 ≤ t*(τ-1) by positivity),
    mul_le_mul_of_nonneg_right hu
      (show 0 ≤ ‖x‖^2 + ‖y‖^2 + ‖z‖^2 + ‖w‖^2 by positivity)]

end GaussianActivation.GaussianInputs

namespace GaussianActivation.GaussianInputs
open Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

lemma phase_pull {τ : ℝ} (ht : 0 ≤ τ) (u : ℝ) (x y : ℂ) :
    pull (phase τ u) x y = τ * omega ℂ x y := by
  change ((phase τ u).V x y).im = _
  rw [Phase.moment ht,Complex.im_ofReal_mul]
  rfl

lemma phase_diag (τ u : ℝ) (x : ℂ) : (phase τ u).Y.reLin x x = u * ‖x‖^2 :=
  (Phase.noise τ u x x).trans (congrArg (u * ·) (metric_self x))

theorem good_phase {τ u : ℝ} (h : 1 ≤ τ) (hu : τ ≤ u) : Good (phase τ u) := by
  refine ⟨Phase.valid h hu,⟨(phase τ u).Y.re_comm,fun x hx => ?_⟩,?_⟩
  · rw [phase_diag]
    exact mul_pos (by linarith) (pow_pos (norm_pos_iff.mpr hx) _)
  intro t ht a ha he x y z w
  simp only [cost,defect,LinearMap.sub_apply,phase_pull (zero_le_one.trans h),phase_diag]
  exact scalar_area h hu ht ha he x y z w

end GaussianActivation.GaussianInputs

namespace GaussianActivation.GaussianInputs
open Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

def box (N : Gaussian A B) (M : Gaussian E F) :
    Gaussian (PairSpace A E) (PairSpace B F) where
  M := pairMap (N.M.comp (left B F)) (M.M.comp (right B F))
  Y := (N.Y.pull (left B F)).plus (M.Y.pull (right B F))
  realY x y := by
    rw [Form.plus_apply,Form.pull_apply,Form.pull_apply,Complex.add_im,N.realY,M.realY,add_zero]
  d := N.d.comp (left B F) + M.d.comp (right B F)

variable {M : Gaussian E F}

lemma box_gain (N : Gaussian A B) (M : Gaussian E F) (x : PairSpace B F) :
    (box N M).M x = pair (N.M x.ofLp.1) (M.M x.ofLp.2) := rfl

lemma box_noise (x y : PairSpace B F) :
    (box N M).Y.reLin x y = N.Y.reLin x.ofLp.1 y.ofLp.1 + M.Y.reLin x.ofLp.2 y.ofLp.2 := rfl

lemma box_pull (x y : PairSpace B F) :
    pull (box N M) x y = pull N x.ofLp.1 y.ofLp.1 + pull M x.ofLp.2 y.ofLp.2 := by
  rw [pull_val,box_gain,box_gain,omega_parts]
  rfl

lemma box_defect (x y : PairSpace B F) :
    defect (box N M) x y = defect N x.ofLp.1 y.ofLp.1 + defect M x.ofLp.2 y.ofLp.2 := by
  simp only [defect,LinearMap.sub_apply,box_pull,omega_pair]
  ring

theorem box_cp (h : N.CP) (g : M.CP) : (box N M).CP := by
  apply (box N M).cp_iff.mpr
  intro x y
  change 2 * defect (box N M) x y ≤ (box N M).Y.reLin x x + (box N M).Y.reLin y y
  rw [box_defect,box_noise,box_noise]
  linarith only [(cp_cover h).2 x.ofLp.1 y.ofLp.1,(cp_cover g).2 x.ofLp.2 y.ofLp.2]

lemma Good.prod (h : Good N) (g : Good M) : Good (box N M) := by
  refine ⟨box_cp h.cp g.cp,⟨(box N M).Y.re_comm,fun x hx => ?_⟩,?_⟩
  · rw [box_noise]
    by_cases h₁ : x.ofLp.1 = 0
    · have h₂ : x.ofLp.2 ≠ 0 := fun hz => hx ((WithLp.linearEquiv 2 ℝ _).injective
        (Prod.ext h₁ hz))
      exact add_pos_of_nonneg_of_pos (h.definite.nonneg _) (g.definite.pos _ h₂)
    exact add_pos_of_pos_of_nonneg (h.definite.pos _ h₁) (g.definite.nonneg _)
  intro t ht a ha he x y z w
  have h₁ := h.skew t ht a ha he x.ofLp.1 y.ofLp.1 z.ofLp.1 w.ofLp.1
  have h₂ := g.skew t ht a ha he x.ofLp.2 y.ofLp.2 z.ofLp.2 w.ofLp.2
  simp only [cost,box_noise,box_defect,box_pull,omega_pair] at *
  linarith only [h₁,h₂]

end GaussianActivation.GaussianInputs

namespace GaussianActivation.GaussianInputs
open Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

/-- Any finite binary product, with arbitrary association, heterogeneity and repeated factors.
The trivial factor is covered by the PPT constructor. -/
inductive Factors : {A B : Type} → [NormedAddCommGroup A] → [InnerProductSpace ℂ A] →
    [NormedAddCommGroup B] → [InnerProductSpace ℂ B] → Gaussian A B → Prop where
  | ppt {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] {N : Gaussian H K} (h : N.CP) (p : N.PPT) : Factors N
  | phaseFactor {τ y : ℝ} (h : 1 ≤ τ) (hy : τ ≤ y) : Factors (phase τ y)
  | parallel {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] 
      {G R : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      [NormedAddCommGroup R] [InnerProductSpace ℂ R] {N : Gaussian H K} {M : Gaussian G R} (h : Factors N) (g : Factors M) :
      Factors (box N M)

theorem Factors.good (h : Factors N) : Good N := by
  induction h with
  | ppt h p => exact good_ppt h p
  | phaseFactor h hy => exact good_phase h hy
  | parallel _ _ h g => exact h.prod g

end GaussianActivation.GaussianInputs

end
