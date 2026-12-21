module

public import GaussianActivationFull.TraceDensity

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {J H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace T]

lemma measure_eq {E : Type} [MeasurableSpace E] {f g : T → E} (hf : Measurable f)
    (h : ∀ t, f t = g t) : Measurable g := funext h ▸ hf

def Weak (A : T → Op H) : Prop := ∀ x y, Measurable (fun t => ⟪x,A t y⟫_ℂ)

lemma weak_of_real {Q : T → Op H} (hq : ∀ x, Measurable fun t => (⟪x,Q t x⟫_ℂ).re) :
    Weak (fun t => Q t + (Q t).adjoint) := by
  have hr (x y : H) :
      Measurable (fun t => (⟪x,(Q t + (Q t).adjoint) y⟫_ℂ).re) := by
    refine measure_eq ((hq (x+y)).sub ((hq x).add (hq y))) ?_
    intro t
    simp only [Pi.sub_apply,Pi.add_apply,map_add,_root_.add_apply,inner_add_left,inner_add_right,Complex.add_re,
      (Q t).adjoint_inner_right,← inner_conj_symm (𝕜 := ℂ) (Q t x) y,Complex.conj_re]
    ring
  intro x y
  have hi : Measurable (fun t => (⟪x,(Q t + (Q t).adjoint) y⟫_ℂ).im) := by
    refine measure_eq (hr (Complex.I • x) y) ?_
    intro t
    simp [inner_smul_left]
  exact measure_eq ((hr x y).complex_ofReal.add (hi.complex_ofReal.mul (measurable_const (a := Complex.I))))
    fun t => Complex.re_add_im ⟪x,(Q t + (Q t).adjoint) y⟫_ℂ

lemma weak_of_symm {Q : T → Op H} (hs : ∀ t, (Q t).IsPositive)
    (hq : ∀ x, Measurable fun t => (⟪x,Q t x⟫_ℂ).re) : Weak Q := by
  intro x y
  refine measure_eq ((weak_of_real hq x y).div_const 2) ?_
  intro t
  rw [_root_.add_apply,inner_add_right,(Q t).adjoint_inner_right,
    (hs t).inner_left_eq_inner_right]
  ring

structure Distributed (σ : T → Trace H) : Prop where
  pos : ∀ t, Positive (σ t)
  bound : ∀ t, (tr (σ t)).re ≤ 1
  fixed : ∀ B, Measurable fun t => (σ t).val B
  support : ∃ (I : Type) (b : HilbertBasis I ℂ H) (U : Set I), U.Countable ∧
    ∀ t, Supported b U (σ t)

theorem Distributed.pair {σ : T → Trace H} (h : Distributed σ)
    {Q : T → Op H} (hq : Weak Q) : Measurable fun t => (σ t).val (Q t) := by
  obtain ⟨I,b,U,hc,hu⟩ := h.support
  let := hc.to_subtype
  simp_rw [fun t => (hu t).pair_formula b U (h.pos t) (Q t),matrix_element]
  exact Measurable.tsum fun _ => Measurable.tsum fun _ => (hq _ _).mul (h.fixed _)

theorem Distributed.real {σ : T → Trace H} (h : Distributed σ)
    {Q : T → Op H} (hq : ∀ x, Measurable fun t => (⟪x,Q t x⟫_ℂ).re) :
    Measurable fun t => ((σ t).val (Q t)).re := by
  refine measure_eq ((Complex.continuous_re.measurable.comp (h.pair (weak_of_real hq))).div_const 2) ?_
  intro t
  rw [Function.comp_apply,map_add,(h.pos t).hermitian,Complex.add_re,Complex.conj_re]
  ring

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {I H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Quadratic (f : H → ℝ) := ∃ B : Op H, ∀ x, f x = (⟪x,B x⟫_ℂ).re

open Classical in
def expect (ρ : Trace H) (f : H → ℝ) : ℝ :=
  if h : Quadratic f then (ρ.val h.choose).re else 0

lemma expect_sum (v : Tensor I H) {f : H → ℝ} (h : Quadratic f) :
    HasSum (fun i => f (v i)) (expect (dyad v v) f) := by
  rw [expect,dite_eq_left h]
  rw [show (fun i => f (v i)) = (fun i => (⟪v i,h.choose (v i)⟫_ℂ).re) from
    funext fun i => h.choose_spec (v i)]
  exact (Tensor.inner_sum h.choose v v).mapL Complex.reCLM

lemma expect_eval {ρ : Trace H} (h : Positive ρ) {f : H → ℝ} {B : Op H}
    (he : ∀ x, f x = (⟪x,B x⟫_ℂ).re) : expect ρ f = (ρ.val B).re := by
  obtain ⟨I,v,rfl⟩ := h
  apply (expect_sum v (show Quadratic f from ⟨B,he⟩)).unique
  simp_rw [he]
  exact (Tensor.inner_sum B v v).mapL Complex.reCLM

lemma expect_bound {ρ : Trace H} (h : Positive ρ) {f : H → ℝ} (hf : Quadratic f)
    {c : ℝ} (hb : ∀ w, |f w| ≤ c*‖w‖^2) :
    |expect ρ f| ≤ c*(tr ρ).re := by
  obtain ⟨I,v,rfl⟩ := h
  rw [tr_dyad,ip_square,Complex.ofReal_re]
  have ht := (Tensor.norm_sum v).mul_left c
  exact abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (hb (v i))).1) ht.neg (expect_sum v hf),
    hasSum_le (fun i => (abs_le.mp (hb (v i))).2) (expect_sum v hf) ht⟩

lemma expect_nonneg {ρ : Trace H} (h : Positive ρ) {f : H → ℝ} (hf : Quadratic f)
    (hb : ∀ w, 0 ≤ f w) : 0 ≤ expect ρ f := by
  obtain ⟨I,v,rfl⟩ := h
  exact hasSum_le (fun i => hb (v i)) hasSum_zero (expect_sum v hf)

lemma expect_sub {ρ : Trace H} (h : Positive ρ) {f g : H → ℝ} (hf : Quadratic f)
    (hg : Quadratic g) : expect ρ (f-g) = expect ρ f - expect ρ g := by
  obtain ⟨I,v,rfl⟩ := h
  have hc : Quadratic (f-g) := by
    obtain ⟨P,hp⟩ := hf
    obtain ⟨Q,hq⟩ := hg
    exact ⟨P-Q,fun x => by simp [hp,hq,inner_sub_right]⟩
  exact (expect_sum v hc).unique ((expect_sum v hf).sub (expect_sum v hg))

lemma expect_scale {ρ : Trace H} (h : Positive ρ) {f : H → ℝ} (hf : Quadratic f)
    (c : ℝ) : expect ρ (c • f) = c * expect ρ f := by
  obtain ⟨I,v,rfl⟩ := h
  have hc : Quadratic (c • f) := by
    obtain ⟨P,hp⟩ := hf
    exact ⟨(c : ℂ) • P,fun x => by simp only [Pi.smul_apply,smul_eq_mul,hp,_root_.smul_apply,inner_smul_right,Complex.re_ofReal_mul]⟩
  exact (expect_sum v hc).unique ((expect_sum v hf).mul_left c)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson OneWay InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {X : System} {H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    {d : ℕ} {U : Regular X H} {v : H}

omit [CompleteSpace H] in
lemma quadratic {F : OneWay.Field d T H} (hf : Observable U F) (i : Fin d) (t : T) :
    Quadratic (F i t) := by
  obtain ⟨P,_,he⟩ := hf.form i t
  exact ⟨P,he⟩

lemma Distributed.observable {σ : T → Trace H} (h : Distributed σ)
    {F : OneWay.Field d T H} (hf : Observable U F) (i : Fin d) :
    Integrable (fun t => expect (σ t) (F i t)) μ := by
  choose Q hQ using fun t => quadratic hf i t
  obtain ⟨c,hc,hb⟩ := hf.bound
  have hm : Measurable (fun t => expect (σ t) (F i t)) := by
    simp_rw [fun t => expect_eval (h.pos t) (hQ t)]
    exact h.real fun x => measure_eq (hf.weak i x) fun t => hQ t x
  refine (integrable_const c).mono' hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs]
  exact (expect_bound (h.pos t) (quadratic hf i t) (hb i t)).trans
    (mul_le_of_le_one_right hc (h.bound t))

structure Ensemble (U : Regular X H) (v : H) (d : ℕ) (μ : Measure T) where
  state : Fin d → T → Trace H
  law : ∀ i, Distributed (state i)
  unchanged : ∀ Q, Commutes U Q →
    ∑ i, ∫ t, ((state i t).val Q).re ∂μ = (⟪v,Q v⟫_ℂ).re

namespace Ensemble
variable (A : Ensemble U v d μ)

def register : Register U v d T where
  expect F := ∑ i, ∫ t, expect (A.state i t) (F i t) ∂μ
  positive hf hp := Finset.sum_nonneg fun i _ => integral_nonneg fun t =>
    expect_nonneg ((A.law i).pos t) (quadratic hf i t) (hp i t)
  sub hf hg := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [Pi.sub_apply,fun t => expect_sub ((A.law i).pos t)
      (quadratic hf i t) (quadratic hg i t)]
    exact integral_sub ((A.law i).observable hf i) ((A.law i).observable hg i)
  scale hf c := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [Pi.smul_apply,fun t => expect_scale ((A.law i).pos t) (quadratic hf i t) c]
    exact integral_const_mul _ _
  unchanged Q hq := by
    rw [← A.unchanged Q hq]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_congr_ae (ae_of_all _ fun t =>
      expect_eval ((A.law i).pos t) (B := Q) fun _ => rfl)

end Ensemble
end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {X : System} {H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    {d : ℕ} {U : Regular X H} {v : H}

theorem ensemble (ρ : Fin d → Set T → Trace H) (hm : ∀ i, TraceMeasure μ (ρ i))
    (hs : ∀ Q, OneWay.Commutes U Q →
      ∑ i, (ρ i Set.univ).val Q = ⟪v,Q v⟫_ℂ) :
    ∃ A : Ensemble U v d μ, ∀ i B, RN μ (fun S => (ρ i S).val B)
      (fun t => (A.state i t).val B) := by
  choose σ hσ using fun i => (hm i).radon_nikodym
  have hd (i) : Distributed (σ i) :=
    ⟨(hσ i).1,(hσ i).2.1,fun B => ((hσ i).2.2.1 B).measurable,(hσ i).2.2.2⟩
  refine ⟨⟨σ,hd,?_⟩,fun i => (hσ i).2.2.1⟩
  intro Q hq
  rw [← hs Q hq,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := (hσ i).2.2.1 Q
  have hl := he.integral _ MeasurableSet.univ
  rw [MeasureTheory.setIntegral_univ] at hl
  exact (Complex.reCLM.integral_comp_comm he.integrable).trans (congrArg Complex.re hl)

omit [CompleteSpace H] in
lemma Positive.effect {σ : Trace H} (hp : Positive σ) (P : Effect H) :
    0 ≤ (σ.val P.val).re ∧ (σ.val P.val).re ≤ (tr σ).re := by
  obtain ⟨I,v,rfl⟩ := hp
  have hh := (Tensor.inner_sum P.val v v).mapL Complex.reCLM
  rw [tr_dyad,ip_square,Complex.ofReal_re]
  refine ⟨hasSum_le (fun i => ((effect_bounds _ |>.mp P.property (v i)).1).1)
    hasSum_zero hh,hasSum_le (fun i => ?_) hh (Tensor.norm_sum v)⟩
  have he := (effect_bounds _ |>.mp P.property (v i)).2
  rw [ip_square] at he
  exact he.1

omit [CompleteSpace H] in
lemma effect_contract (P : Effect H) : Contractive P.val := by
  intro x
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he := (effect_bounds _ |>.mp P.property x).2
  rw [ip_square] at he
  exact (effect_sq P x).trans he.1

lemma binary_max {ρ : Trace H} (h : Hermitian ρ) (r : ℝ) :
    (traceNorm ρ + (tr ρ).re) / 2 ≤ r ↔ ∀ P : Effect H, (ρ.val P.val).re ≤ r := by
  unfold tr
  constructor
  · intro hr P
    have hp := eval_le_traceNorm ρ (reflection_contracts P)
    rw [map_sub,map_add,Complex.sub_re,Complex.add_re] at hp
    linarith
  intro hr
  have hb : traceNorm ρ ≤ r*2 - (ρ.val 1).re := by
    apply traceNorm_le
    intro B hc
    have hr' : (ρ.val (binaryOf B)).re ≤ r := hr ⟨_,is_effect hc⟩
    rw [binaryOf,map_add,map_smul,map_smul,map_add,h,smul_eq_mul,smul_eq_mul,
      Complex.add_re,Complex.mul_re,Complex.mul_re,Complex.add_re,Complex.conj_re] at hr'
    norm_num at hr'
    linarith
  linarith

end GaussianActivation.Oscillator

end
