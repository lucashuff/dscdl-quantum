module

public import GaussianActivationFull.Register

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {d : ℕ}

def bias (f : Fin d → Fin d → ℝ) : ℝ :=
  (∑ i, f i i) - (∑ i, ∑ j, f i j) / (d : ℝ)

def keyDistance (σ : Fin d → Trace H) : ℝ :=
  (∑ i, traceNorm (σ i - average σ)) / 2

omit [CompleteSpace H] in
lemma bias_eq (σ : Fin d → Trace H) (P : Fin d → Effect H) (hd : 0 < d) :
    bias (fun i j => ((σ i).val (P j).val).re) =
      ∑ i, ((σ i - average σ).val (P i).val).re := by
  apply mul_left_cancel₀ (show (d:ℝ) ≠ 0 by positivity)
  rw [average_sum σ hd,bias,mul_sub,mul_div_cancel₀ _ (by positivity)]
  simp_rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => ((σ i).val (P j).val).re)]

lemma keyDistance_iff (σ : Fin d → Trace H) (hd : 0 < d) (hp : ∀ i, Positive (σ i))
    (r : ℝ) :
    keyDistance σ ≤ r ↔ ∀ P : Fin d → Effect H,
      bias (fun i j => ((σ i).val (P j).val).re) ≤ r := by
  let : Nonempty (Effect H) := ⟨zeroEffect _⟩
  have hh (i t) := binary_max (average_hermitian σ hp i) t
  simp_rw [fun P => bias_eq σ P hd]
  rw [← independent_tests _ _ _ hh,← Finset.sum_div,Finset.sum_add_distrib]
  have hz : ∑ i, (tr (σ i - average σ)).re = 0 := by
    unfold tr
    simp only [eval_sub,average,eval_smul,eval_sum,Complex.sub_re,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show ((d:ℂ)⁻¹) = ((↑d : ℝ)⁻¹ : ℝ) by simp,Complex.re_ofReal_mul,Complex.re_sum,
      ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,sub_self]
  rw [hz,add_zero]
  rfl

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {J H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {b : HilbertBasis J ℂ H} {U : Set J} {ρ : Trace H}

lemma Supported.tail (hu : Supported b U ρ) :
    Tendsto (fun s : Finset U => (ρ.val (rest b (restrictSet U s))).re) atTop (𝓝 0) := by
  have he (s : Finset U) :
      ρ.val (rest b (restrictSet U s)) =
      ρ.val 1 - ∑ i ∈ s, ⟪b i,(1 : Op H) (operator ρ (b i))⟫_ℂ := by
    rw [rest,map_sub]
    congr 1
    have hh := partial_trace_eval b (restrictSet U s) ρ 1
    rw [restrictSet,Finset.sum_map] at hh
    exact hh
  simp_rw [he]
  have h : Tendsto (fun s : Finset U =>
      ρ.val 1 - ∑ i ∈ s, ⟪b i,(1 : Op H) (operator ρ (b i))⟫_ℂ) atTop (𝓝 (ρ.val 1 - ρ.val 1)) :=
    tendsto_const_nhds.sub (hu.series b U 1)
  rw [sub_self] at h
  exact (Complex.continuous_re.tendsto _).comp h

omit [CompleteSpace H] in
lemma cutoff_symm (s : Finset J) (x y : H) :
    ⟪cutoff b s x,y⟫_ℂ = ⟪x,cutoff b s y⟫_ℂ := by
  have hh := rest_symm b s x y
  change ⟪x-cutoff b s x,y⟫_ℂ = ⟪x,y-cutoff b s y⟫_ℂ at hh
  rwa [inner_sub_left,inner_sub_right,sub_right_inj] at hh

lemma double_bound (hp : Positive ρ) (P : Effect H) (s : Finset J) :
    dist (ρ.val P.val) (ρ.val ((cutoff b s).comp (P.val.comp (cutoff b s)))) ≤
      2 * (Real.sqrt (ρ.val (rest b s)).re * Real.sqrt (tr ρ).re) := by
  let C := cutoff b s
  have hc := cutoff_contract b s
  have ha : C.adjoint = C := by
    ext x
    apply ext_inner_right ℂ
    intro y
    exact (C.adjoint_inner_left y x).trans (cutoff_symm _ _ _).symm
  have hq : P.val.adjoint = P.val := by
    ext x
    apply ext_inner_right ℂ
    intro y
    exact (P.val.adjoint_inner_left y x).trans
      (P.property.1.inner_left_eq_inner_right _ _).symm
  rw [two_mul]
  apply (dist_triangle _ (ρ.val (C.comp P.val)) _).trans
  refine add_le_add (rest_bound _ _ hp (effect_contract P)) ?_
  have hh := rest_bound b s hp (show Contractive (P.val.comp C) from
    fun x => (effect_contract P _).trans (hc x))
  rw [← Complex.dist_conj_conj,← hp.hermitian,← hp.hermitian]
  simp only [ContinuousLinearMap.adjoint_comp,hq]
  rw [ha]
  exact hh

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {J H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {b : HilbertBasis J ℂ H} {U : Set J} {ρ : Trace H}

lemma Supported.limit (hu : Supported b U ρ) (hp : Positive ρ)
    {P : ℕ → Effect H} {Q : Effect H}
    (hl : ∀ i j : U, Tendsto (fun n => ⟪b i,(P n).val (b j)⟫_ℂ)
      atTop (𝓝 ⟪b i,Q.val (b j)⟫_ℂ)) :
    Tendsto (fun n => ρ.val (P n).val) atTop (𝓝 (ρ.val Q.val)) := by
  let e (s : Finset U) := 2 * (Real.sqrt (ρ.val (rest b (restrictSet U s))).re *
    Real.sqrt (tr ρ).re)
  have he : Tendsto e atTop (𝓝 0) := by
    have h := ((hu.tail.sqrt).mul_const (Real.sqrt (tr ρ).re)).const_mul 2
    simpa only [Real.sqrt_zero,zero_mul,mul_zero] using h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s,hs⟩ := (he.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  let C := cutoff b (restrictSet U s)
  let a (B : Effect H) := ρ.val (C.comp (B.val.comp C))
  have ha (B : Effect H) : a B =
      ∑ i ∈ s, ∑ j ∈ s, ⟪b j,operator ρ (b i)⟫_ℂ * ⟪b i,B.val (b j)⟫_ℂ := by
    unfold a C
    rw [partial_trace_eval,restrictSet,Finset.sum_map]
    simp only [Function.Embedding.subtype_apply,ContinuousLinearMap.comp_apply,cutoff,
      _root_.sum_apply,Finset.sum_map,map_sum,_root_.inner_sum,rankOne_apply,map_smul,
      inner_smul_right]
  have hb : Tendsto (fun n => a (P n)) atTop (𝓝 (a Q)) := by
    simp_rw [ha]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hl i j).const_mul _
  filter_upwards [Metric.tendsto_nhds.mp hb (ε/3) (by positivity)] with n hn
  exact (dist_triangle _ (a (P n)) _).trans_lt ((add_lt_add
    ((double_bound hp (P n) _).trans_lt hs) ((dist_triangle _ (a Q) _).trans_lt
      (add_lt_add hn (by rw [dist_comm]; exact (double_bound hp Q _).trans_lt hs)))).trans_eq
      (by ring))

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Filter TopologicalSpace
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

theorem approximate {W L : Type} [Nonempty W] [TopologicalSpace L] [SecondCountableTopology L]
    [FirstCountableTopology L] (f : W → L) :
    ∃ a : ℕ → W, ∀ w, ∃ n : ℕ → ℕ, Tendsto (fun k => f (a (n k))) atTop (𝓝 (f w)) := by
  let g (w : W) : Set.range f := ⟨f w,w,rfl⟩
  let : Nonempty (Set.range f) := ⟨g (Classical.arbitrary _)⟩
  obtain ⟨b,hb⟩ := exists_dense_seq (Set.range f)
  choose a ha using fun n => (b n).property
  refine ⟨a,fun w => ?_⟩
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (hb (g w))
  choose n hn using hu
  refine ⟨n,?_⟩
  simp_rw [ha,hn]
  exact (continuous_subtype_val.tendsto _).comp hl

variable {H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace T] {d : ℕ}

theorem countable_tests {W : Type} [Nonempty W] (p : W → Fin d → Effect H)
    {σ : Fin d → T → Trace H} (h : ∀ i, Distributed (σ i)) :
    ∃ a : ℕ → W, ∀ w, ∃ n : ℕ → ℕ, ∀ t i j,
      Tendsto (fun k => (σ i t).val (p (a (n k)) j).val)
        atTop (𝓝 ((σ i t).val (p w j).val)) := by
  choose I b U hU hS using fun i => (h i).support
  let : ∀ i, Countable ↥(U i) := fun i => (hU i).to_subtype
  let F (w : W) (j i : Fin d) (k l : U i) := ⟪b i k,(p w j).val (b i l)⟫_ℂ
  obtain ⟨a,ha⟩ := approximate F
  refine ⟨a,fun w => ?_⟩
  obtain ⟨n,hn⟩ := ha w
  refine ⟨n,fun t i j => (hS i t).limit ((h i).pos t) ?_⟩
  exact fun k l => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hn j) i) k) l

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Filter MeasureTheory
open scoped Topology
variable {W T : Type} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]

def improve (f : T → W → ℝ) (a : ℕ → W) : ℕ → T → W
  | 0 => fun _ => a 0
  | n+1 => fun t => if f t (a (n+1)) ≤ f t (improve f a n t) then improve f a n t else a (n+1)

open Classical in
theorem choose_integral {f : T → W → ℝ} {y : T → ℝ}
    (hy : ∀ t r, y t ≤ r ↔ ∀ w, f t w ≤ r)
    (a : ℕ → W) (ha : ∀ w, ∃ n : ℕ → ℕ, ∀ t,
      Tendsto (fun k => f t (a (n k))) atTop (𝓝 (f t w)))
    (good : (T → W) → Prop) (hc : ∀ w, good fun _ => w)
    (hg : ∀ u v, good u → good v → ∀ s : Set T, MeasurableSet s → good (s.piecewise u v))
    (hm : ∀ u, good u → Measurable fun t => f t (u t))
    {M : ℝ} (hb : ∀ t w, |f t w| ≤ M) :
    Integrable y μ ∧ ∀ r, (∫ t, y t ∂μ) ≤ r ↔
        ∀ u, good u → (∫ t, f t (u t) ∂μ) ≤ r := by
  classical
  let u := improve f a
  let q (n : ℕ) (t : T) := f t (u n t)
  have hu (n) : good (u n) := by
    induction n with
    | zero => exact hc _
    | succ n ih =>
      have hs := measurableSet_le (hm _ (hc (a (n+1)))) (hm _ ih)
      have hh := hg _ _ ih (hc (a (n+1))) _ hs
      convert hh using 1
      funext t
      simp [u,improve,Set.piecewise]
  have he (n) (t) : q (n+1) t = max (q n t) (f t (a (n+1))) := by
    simp only [q,u,improve]
    split
    · exact (max_eq_left ‹_›).symm
    · exact (max_eq_right (le_of_not_ge ‹_›)).symm
  have hl (t : T) : Tendsto (fun n => q n t) atTop (𝓝 (y t)) := by
    have hi : Monotone fun n => q n t :=
      monotone_nat_of_le_succ fun n => (le_max_left _ _).trans_eq (he n t).symm
    apply tendsto_atTop_isLUB hi
    constructor
    · rintro _ ⟨n,rfl⟩
      exact (hy t _).mp le_rfl _
    intro r hr
    apply (hy t _).mpr
    intro w
    obtain ⟨n,hn⟩ := ha w
    have hj (m) : f t (a m) ≤ q m t := by
      cases m with
      | zero => exact le_rfl
      | succ m => rw [he]; exact le_max_right _ _
    exact le_of_tendsto (hn t) (Eventually.of_forall fun k =>
      (hj _).trans (hr (Set.mem_range_self _)))
  have hqm (n) : Measurable (q n) := hm _ (hu n)
  have hme := measurable_of_tendsto_metrizable' atTop hqm (tendsto_pi_nhds.mpr hl)
  have hbi (t) : ‖y t‖ ≤ M := le_of_tendsto (hl t).norm
    (Eventually.of_forall fun n => by rw [Real.norm_eq_abs]; exact hb _ _)
  have hiy : Integrable y μ :=
    (integrable_const M).mono' hme.aestronglyMeasurable (ae_of_all _ hbi)
  refine ⟨hiy,fun r => ⟨?_,?_⟩⟩
  · intro hr v hv
    have hv' : Integrable (fun t => f t (v t)) μ :=
      (integrable_const M).mono' (hm _ hv).aestronglyMeasurable
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hb _ _)
    exact (integral_mono hv' hiy (fun t => (hy t _).mp le_rfl _)).trans hr
  intro hr
  have ht := tendsto_integral_of_dominated_convergence (μ := μ) (F := q) (f := y) (fun _ => M)
    (fun n => (hqm n).aestronglyMeasurable) (integrable_const M)
    (fun n => ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hb _ _) (ae_of_all _ hl)
  exact le_of_tendsto ht (Eventually.of_forall fun n => hr (u n) (hu n))

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {H K T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {X Y : System} {R : Regular (X.prod Y) H} {v : H}
    [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ] {d : ℕ}

def localEffect {Z : System} {U : Regular Z H} (P : OneWay.Effect U) : Effect H :=
  ⟨P.op,(effect_bounds _).mpr fun w => ⟨P.nonneg w,P.bounded w⟩⟩

def Accessible (R : Regular (X.prod Y) H) (E : Channel H K) : Prop :=
  (∀ P : OneWay.Effect R, ∃ Q : Effect K, ∀ ρ : Trace H, ρ.val P.op = (E.T ρ).val Q.val) ∧
  (∀ Q : Effect K, ∃ P : OneWay.Effect R, ∀ ρ : Trace H, ρ.val P.op = (E.T ρ).val Q.val)

def Allowed (u : T → Fin d → OneWay.Effect R) :=
  ∀ i x, Measurable fun t => (u t i).eval x

namespace Ensemble
variable (A : Ensemble R.left v d μ)

def score (t : T) (P : Fin d → OneWay.Effect R) :=
  bias fun i j => ((A.state i t).val (P j).op).re

def eve (E : Channel H K) (t : T) (i : Fin d) := E.T (A.state i t)

omit [IsFiniteMeasure μ] in
theorem optimum (hd : 0 < d) {E : Channel H K} (h : Accessible R E) (t : T) (r : ℝ)
    :
    keyDistance (A.eve E t) ≤ r ↔ ∀ P, A.score t P ≤ r := by
  rw [keyDistance_iff (A.eve E t) hd (fun i => E.positive ((A.law i).pos t))]
  constructor
  · intro he P
    choose Q hQ using fun j => h.1 (P j)
    unfold score
    simp_rw [hQ]
    exact he Q
  intro he Q
  choose P hP using fun j => h.2 (Q j)
  have hp := he P
  unfold score at hp
  simp_rw [hP] at hp
  exact hp

omit [IsFiniteMeasure μ] in
lemma entry (t : T) (P : OneWay.Effect R) (i : Fin d) :
    0 ≤ ((A.state i t).val P.op).re ∧ ((A.state i t).val P.op).re ≤ 1 :=
  ⟨(((A.law i).pos t).effect (localEffect P)).1,
    (((A.law i).pos t).effect (localEffect P)).2.trans ((A.law i).bound t)⟩

omit [IsFiniteMeasure μ] in
lemma score_bound (t : T) (P : Fin d → OneWay.Effect R) :
    |A.score t P| ≤ d + ((d:ℝ)*d)/d := by
  unfold score bias
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_nonneg (show 0 ≤ (d:ℝ) from Nat.cast_nonneg d)]
  have he (i j) : |((A.state i t).val (P j).op).re| ≤ 1 := by
    rw [abs_of_nonneg (A.entry _ _ _).1]
    exact (A.entry _ _ _).2
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _))
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i i)
  convert Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => he i j))) using 1
  simp

omit [IsFiniteMeasure μ] in
lemma score_dense [Nonempty (Fin d → OneWay.Effect R)] :
    ∃ a : ℕ → Fin d → OneWay.Effect R, ∀ P, ∃ n : ℕ → ℕ, ∀ t,
      Tendsto (fun k => A.score t (a (n k))) atTop (𝓝 (A.score t P)) := by
  obtain ⟨a,ha⟩ := countable_tests
    (fun (P : Fin d → OneWay.Effect R) j => localEffect (P j)) A.law
  refine ⟨a,fun P => ?_⟩
  obtain ⟨n,hn⟩ := ha P
  refine ⟨n,fun t => ?_⟩
  unfold score bias
  have he (i j) := (Complex.continuous_re.tendsto _).comp (hn t i j)
  exact (tendsto_finsetSum _ fun i _ => he i i).sub
    ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => he i j).div_const _)

end Ensemble
end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Ensemble
open Boson InnerProductSpace MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {H K T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {X Y : System} {R : Regular (X.prod Y) H} {v : H}
    [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ] {d : ℕ}
    (A : Ensemble R.left v d μ)

omit [IsFiniteMeasure μ] in
lemma score_measurable {u : T → Fin d → OneWay.Effect R} (hu : Allowed u) :
    Measurable fun t => A.score t (u t) := by
  have hm (i j : Fin d) : Measurable fun t => ((A.state i t).val (u t j).op).re :=
    (A.law i).real (fun x => hu j x)
  exact (Finset.measurable_sum _ (fun i _ => hm i i)).sub
    ((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ (fun j _ => hm i j)).div_const _)

lemma advantage (P : OneWay.Test R d T) :
    A.register.advantage P = ∫ t, A.score t (fun j => P.ask j t) ∂μ := by
  let F (i j : Fin d) (t : T) := ((A.state i t).val (P.ask j t).op).re
  have hi (i j) : Integrable (F i j) μ := by
    have hm : Measurable (F i j) := (A.law i).real fun x => P.weak j x
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (A.entry _ _ _).1]
    exact (A.entry _ _ _).2
  have ht (i t) : expect (A.state i t) (P.actual i t) = F i i t :=
    expect_eval ((A.law i).pos t) (B := (P.ask i t).op) fun _ => rfl
  have hj (i t) : expect (A.state i t) (P.marginal i t) = ∑ j, F i j t := by
    rw [expect_eval ((A.law i).pos t) (B := ∑ j, (P.ask j t).op) ?_,map_sum,Complex.re_sum]
    intro w
    simp only [OneWay.Test.marginal,OneWay.Effect.eval,_root_.sum_apply,_root_.inner_sum,
      Complex.re_sum]
  change ((∑ i, ∫ t, expect (A.state i t) (P.actual i t) ∂μ) -
    (∑ i, ∫ t, expect (A.state i t) (P.marginal i t) ∂μ) / d) =
      ∫ t, (∑ i, F i i t) - (∑ i, ∑ j, F i j t) / d ∂μ
  have hm (i) : Integrable (fun t => ∑ j, F i j t) μ :=
    integrable_finsetSum _ fun j _ => hi i j
  simp_rw [ht,hj]
  rw [integral_sub (integrable_finsetSum _ fun i _ => hi i i)
    ((integrable_finsetSum _ fun i _ => hm i).div_const _),integral_div,
    integral_finsetSum _ (fun i _ => hi i i),integral_finsetSum _ fun i _ => hm i]

end GaussianActivation.Oscillator.Ensemble

namespace GaussianActivation.Oscillator.Ensemble
open Boson InnerProductSpace MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {H K T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {X Y : System} {R : Regular (X.prod Y) H} {v : H}
    [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ] {d : ℕ}

theorem variational (A : Ensemble R.left v d μ) (hv : ‖v‖ = 1) (hd : 0 < d)
    {E : Channel H K} (hE : Accessible R E) :
    Integrable (fun t => keyDistance (A.eve E t)) μ ∧
    A.register.distance = ∫ t, keyDistance (A.eve E t) ∂μ := by
  classical
  let : Nonempty (Fin d → OneWay.Effect R) := ⟨fun _ => OneWay.Effect.none R⟩
  obtain ⟨a,ha⟩ := A.score_dense
  have hc (P : Fin d → OneWay.Effect R) : Allowed (fun _ : T => P) :=
    fun _ _ => measurable_const
  have hg (u w : T → Fin d → OneWay.Effect R) (hu : Allowed u) (hw : Allowed w)
      (s : Set T) (hs : MeasurableSet s) : Allowed (s.piecewise u w) := by
    intro i x
    have hm : Measurable (s.piecewise (fun t => (u t i).eval x) (fun t => (w t i).eval x)) :=
      Measurable.piecewise hs (hu i x) (hw i x)
    refine measure_eq hm (fun t => ?_)
    by_cases ht : t ∈ s <;> simp [Set.piecewise,ht]
  obtain ⟨hi,he⟩ := choose_integral (μ := μ) (A.optimum hd hE) a ha Allowed hc hg
    (fun _ => A.score_measurable) A.score_bound
  refine ⟨hi,le_antisymm ((A.register.distance_le_iff hv _).mpr ?_)
    ((he _).mpr ?_)⟩
  · intro P
    rw [A.advantage]
    exact (he _).mp le_rfl (fun t i => P.ask i t) P.weak
  intro u hu
  let P : OneWay.Test R d T := ⟨fun i t => u t i,hu⟩
  exact (A.advantage P).symm.trans_le (A.register.advantage_le hv P)

end GaussianActivation.Oscillator.Ensemble

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma compress_equiv (V : H ≃ₗᵢ[ℂ] K) (B : Op K) (x : H) :
    compress V.toLinearIsometry B x = V.symm (B (V x)) := by
  apply ext_inner_left ℂ
  intro y
  rw [compress_inner,← V.inner_map_map y (V.symm _),V.apply_symm_apply]
  rfl

variable {I J : Type} {X : System} {A : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    (C : Chart X A) (U : Regular X H) (V : H ≃ₗᵢ[ℂ] Tensor I C.Space)

def Multiplicity (C : Chart X A) (U : Regular X H) (V : H ≃ₗᵢ[ℂ] Tensor I C.Space) : Prop :=
  ∀ x v, V (U.W x v) = (lifts I C.weyl).W x (V v)

theorem multiplicity :
    ∃ (I : Type) (V : H ≃ₗᵢ[ℂ] Tensor I C.Space), Multiplicity C U V := by
  obtain ⟨I,V,hV⟩ := stone_von_neumann C U
  exact ⟨I,V,fun x v => Tensor.ext (hV x v)⟩

omit [FiniteDimensional ℝ A] in
lemma pull_commutes (hv : Multiplicity C U V) (b : HilbertBasis J ℂ C.Space)
    (B : Op (Tensor I ℂ)) :
    OneWay.Commutes U (compress V.toLinearIsometry (Tensor.act b B)) := by
  intro x w
  apply V.injective
  simp only [compress_equiv,V.apply_symm_apply,hv x]
  exact act_commutes b B (C.weyl.W x).toContinuousLinearMap (V w)

omit [FiniteDimensional ℝ A] in
theorem lift_commutes (hv : Multiplicity C U V) (P : Op H) (hp : OneWay.Commutes U P) :
    ∀ x w, compress V.symm.toLinearIsometry P ((lifts I C.weyl).W x w) =
      (lifts I C.weyl).W x (compress V.symm.toLinearIsometry P w) := by
  intro x w
  obtain ⟨z,rfl⟩ := V.surjective w
  simp only [compress_equiv,← hv x,V.symm_apply_apply,hp x]
  exact hv x (P z)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I J : Type} {X Y : System} {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℝ A] (C : Chart (X.prod Y) A) (R : Regular (X.prod Y) H)
    (V : H ≃ₗᵢ[ℂ] Tensor I C.Space)

theorem accessible (hv : Multiplicity C R V) (b : HilbertBasis J ℂ C.Space) :
    Accessible R (complement b V.toLinearIsometry) := by
  constructor
  · intro P
    let D := Effect.pull V.symm.toLinearIsometry (localEffect P)
    obtain ⟨Q,hQ⟩ := effect_on_ancilla C b D (lift_commutes C R V hv P.op P.local_op)
    refine ⟨Q,fun ρ => ?_⟩
    rw [complement_eval,← hQ]
    change ρ.val P.op = ρ.val (compress V.toLinearIsometry
      (compress V.symm.toLinearIsometry P.op))
    congr 1
    apply ContinuousLinearMap.ext
    intro v
    rw [compress_equiv,compress_equiv,V.symm_apply_apply]
    exact (V.symm_apply_apply _).symm
  intro Q
  have he : (1 - Tensor.act b Q.val).IsPositive := by
    rw [← act_compl]
    exact act_positive _ Q.property.2
  let D : Effect (Tensor I C.Space) := ⟨Tensor.act b Q.val,act_positive _ Q.property.1,he⟩
  have hd := (effect_bounds _).mp (Effect.pull V.toLinearIsometry D).property
  exact ⟨⟨_,pull_commutes C R V hv b Q.val,fun v => (hd v).1,fun v => (hd v).2⟩,
    fun ρ => (complement_eval b _ ρ _).symm⟩

theorem transcript_distance {T : Type} [MeasurableSpace T] {μ : Measure T}
    [IsFiniteMeasure μ] {d : ℕ} {v : H} (hv : Multiplicity C R V)
    (b : HilbertBasis J ℂ C.Space) (P : Ensemble R.left v d μ) (h : ‖v‖ = 1) (hd : 0 < d) :
    P.register.distance =
      ∫ t, keyDistance (P.eve (complement b V.toLinearIsometry) t) ∂μ :=
  (P.variational h hd (accessible C R V hv b)).2

end GaussianActivation.Oscillator

end
