module

public import GaussianActivation.KeyGuessing

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory
variable {X Y : System} {T : Type} [MeasurableSpace T] {d : ℕ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {U : Regular X H} {v : H}

/-- A field of real quadratic forms indexed by classical outcomes.
Using just its diagonal makes the order on observables pointwise. -/
abbrev Field (d : ℕ) (T H : Type) := Fin d → T → H → ℝ

def fixed (d : ℕ) (T : Type) (Q : H →L[ℂ] H) : Field d T H :=
  fun _ _ w => (⟪w,Q w⟫_ℂ).re

/-- Bounded weakly measurable observables on the classical registers
and the commutant of the sender. For a general Q take its Hermitian part. -/
structure Observable (U : Regular X H) (F : Field d T H) : Prop where
  form : ∀ i t, ∃ Q : H →L[ℂ] H, Commutes U Q ∧ ∀ w, F i t w = (⟪w,Q w⟫_ℂ).re
  weak : ∀ i a, Measurable (fun t => F i t a)
  bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ i t w, |F i t w| ≤ c * ‖w‖ ^ 2

namespace Observable
variable {F G : Field d T H}

theorem const (d : ℕ) (T : Type) [MeasurableSpace T] {Q : H →L[ℂ] H}
    (hc : Commutes U Q) : Observable U (fixed d T Q) := by
  refine ⟨fun _ _ => ⟨Q,hc,fun _ => rfl⟩,fun _ _ => measurable_const,‖Q‖,norm_nonneg _,?_⟩
  intro i t w
  refine (Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_left (Q.le_opNorm w) (norm_nonneg w)).trans_eq (by ring)

theorem sub (hf : Observable U F) (hg : Observable U G) : Observable U (F-G) := by
  refine ⟨?_,fun i a => (hf.weak i a).sub (hg.weak i a),?_⟩
  · intro i t
    obtain ⟨P,hp,he⟩ := hf.form i t
    obtain ⟨Q,hq,hj⟩ := hg.form i t
    refine ⟨P-Q,fun x w => ?_,fun w => ?_⟩
    · simp only [_root_.sub_apply,hp x w,hq x w,map_sub]
    simp only [Pi.sub_apply,he,hj,_root_.sub_apply,inner_sub_right,Complex.sub_re]
  obtain ⟨a,ha,hs⟩ := hf.bound
  obtain ⟨b,hb,hr⟩ := hg.bound
  refine ⟨a+b,add_nonneg ha hb,fun i t w => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hs i t w) (hr i t w))

theorem scale (hf : Observable U F) (c : ℝ) : Observable U (c • F) := by
  refine ⟨?_,fun i a => measurable_const.mul (hf.weak i a),?_⟩
  · intro i t
    obtain ⟨P,hp,he⟩ := hf.form i t
    refine ⟨(c : ℂ) • P,fun x w => ?_,fun w => ?_⟩
    · simp only [_root_.smul_apply,hp x w,map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,he,_root_.smul_apply,inner_smul_right,
      Complex.re_ofReal_mul]
  obtain ⟨a,ha,hs⟩ := hf.bound
  refine ⟨|c| * a,by positivity,fun i t w => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs i t w) (abs_nonneg _)

lemma continuous (hf : Observable U F) (i : Fin d) (t : T) : Continuous (F i t) := by
  obtain ⟨P,_,he⟩ := hf.form i t
  rw [funext he]
  exact Complex.continuous_re.comp (continuous_id.inner (𝕜 := ℂ) P.continuous)

end Observable

/-- The expectation after the sender's operation. Only its values on
observables are constrained or used. Positivity and linearity hold on
that space. No signalling fixes the full receiver–purifier marginal.
This formulation needs no disintegration or choice of outcome vectors. -/
structure Register (U : Regular X H) (v : H) (d : ℕ) (T : Type) [MeasurableSpace T] where
  expect : Field d T H → ℝ
  positive : ∀ {F}, Observable U F → (∀ i t w, 0 ≤ F i t w) → 0 ≤ expect F
  sub : ∀ {F G}, Observable U F → Observable U G → expect (F-G) = expect F - expect G
  scale : ∀ {F}, Observable U F → ∀ c : ℝ, expect (c • F) = c * expect F
  unchanged : ∀ Q, Commutes U Q → expect (fixed d T Q) = (⟪v,Q v⟫_ℂ).re

theorem Register.mono (A : Register U v d T) {F G : Field d T H}
    (hf : Observable U F) (hg : Observable U G) (hle : ∀ i t w, F i t w ≤ G i t w) :
    A.expect F ≤ A.expect G := by
  have hp := A.positive (hg.sub hf) (fun i t w => sub_nonneg.mpr (hle i t w))
  rw [A.sub hg hf] at hp
  exact sub_nonneg.mp hp

end GaussianActivation.OneWay
end
