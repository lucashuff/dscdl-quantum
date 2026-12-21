module

public import GaussianActivationFull.NoiseNeighborhood

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator.KeyModel
open Boson Tensor MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate TraceTopology ENNReal

variable {I J H K T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
    {d : ℕ} {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)

omit [CompleteSpace H] in
lemma scale_dyad (x y : Tensor I H) (t : ℝ) (ht : 0 ≤ t) :
    dyad ((Real.sqrt t : ℂ) • x) ((Real.sqrt t : ℂ) • y) = (t:ℂ) • dyad x y := by
  rw [dyad_scale_left,dyad_scale,Complex.conj_ofReal,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt ht]

def coin (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : Operation H H where
  T := (t:ℂ) • LinearMap.id
  cp := by
    rintro D _ ρ ⟨L,v,hv⟩
    refine ⟨L,fun i => (Real.sqrt t : ℂ) • v i,fun i j => ?_⟩
    change (t:ℂ) • ρ i j = dyad _ _
    rw [scale_dyad _ _ _ ht,hv]
  bound := by
    rintro _ ⟨L,v,rfl⟩
    change ((t:ℂ) * tr (dyad v v)).re ≤ _
    rw [tr_dyad,ip_square,Complex.re_ofReal_mul,Complex.ofReal_re]
    exact mul_le_of_le_one_left (sq_nonneg _) hu

def coinBranch (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hd : 0 < d) (s : Set T) :=
  coin H (μ.real s / d) (by positivity) (by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < d),one_mul]
    exact (measureReal_le_one).trans (by exact_mod_cast hd))

omit [CompleteSpace H] in
lemma coin_eval (hd : 0 < d) (s : Set T) (ρ : Trace H) (P : Op H) :
    ((coinBranch μ H hd s).T ρ).val P = ((μ.real s / d : ℝ) : ℂ) * ρ.val P := rfl

end GaussianActivation.Oscillator.KeyModel

namespace GaussianActivation.Oscillator.KeyModel
open Boson Tensor MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate TraceTopology ENNReal

variable {I J H K T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
    {d : ℕ} {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)

def randomKey (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hd : 0 < d) : Instrument H H d T where
  branch _ s := coinBranch μ H hd s
  additive := by
    intro i ρ P
    simp only [coin_eval]
    refine ⟨by simp,?_⟩
    intro f hf hd'
    have hh : HasSum (fun n => μ.real (f n)) (μ.real (⋃ n, f n)) :=
      by
        simp only [Measure.real, measure_iUnion hd' hf]
        rw [ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
        exact ENNReal.hasSum_toReal ((measure_iUnion hd' hf) ▸ measure_ne_top μ _)
    exact ((hh.div_const (d:ℝ)).mapL Complex.ofRealCLM).mul_right _
  tp := by
    intro ρ
    change (∑ _ : Fin d, ((μ.real Set.univ / d : ℝ) : ℂ) * tr ρ) = _
    simp only [probReal_univ,one_div,Complex.ofReal_inv,Complex.ofReal_natCast,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hd.ne' : (d:ℂ) ≠ 0) _

def alwaysGuess (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Type) [MeasurableSpace T] (j : Fin d) : POVM H d T where
  ask _ i := if i = j then ⟨1,ContinuousLinearMap.isPositive_one,
    by rw [sub_self]; exact ContinuousLinearMap.isPositive_zero⟩ else zeroEffect H
  total _ ρ := by
    rw [Finset.sum_eq_single j]
    · simp [tr]
    · intro i _ hi
      simp [hi,zeroEffect]
    simp
  weak _ _ := measurable_const

end GaussianActivation.Oscillator.KeyModel

namespace GaussianActivation.Oscillator.KeyModel
open Boson Tensor MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate TraceTopology ENNReal

variable {I J H K T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
    {d : ℕ} {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)

def fraction (v : H) (d : ℕ) : Trace H :=
  ((1 / d : ℝ) : ℂ) • pure v v

omit [CompleteSpace H] in
lemma fraction_trace (v : H) (h : ‖v‖ = 1) (d : ℕ) :
    tr (fraction v d) = ((1 / d : ℝ) : ℂ) := by
  change ((1 / d : ℝ) : ℂ) * tr (pure v v) = _
  rw [pure_tr,ip_square,h]
  simp

omit [FiniteDimensional ℝ A] in
theorem uniform_outcomes (U : Regular X H) (V : H ≃ₗᵢ[ℂ] Tensor I C.Space)
    (v : H) (h : ‖v‖ = 1) (hd : 0 < d) :
    Outcomes C U V (randomKey μ C.Space hd) v μ (fun _ _ => fraction v d) := by
  constructor
  · intro i
    have hp : Positive (fraction v d) := ⟨Unit,
      (Real.sqrt (1/d) : ℂ) • incl () v,(scale_dyad _ _ _ (by positivity)).symm⟩
    obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ H
    obtain ⟨S,hc,hs⟩ := basis_support b hp
    refine ⟨fun t => hp,fun t => ?_,fun B => measurable_const,J,b,S,hc,fun t => hs⟩
    rw [fraction_trace _ h,Complex.ofReal_re]
    exact div_le_self (by norm_num) (by exact_mod_cast hd)
  intro i Q _
  refine ⟨measurable_const,integrable_const _,fun s _ => ?_⟩
  rw [setIntegral_const,Complex.real_smul]
  change (μ.real s : ℂ) * (((1 / d : ℝ) : ℂ) * (pure v v).val Q) =
    ((μ.real s / d : ℝ) : ℂ) * tr (dyad (V (Q.adjoint v)) (V v))
  rw [pure_eval,tr_dyad,V.inner_map_map,Q.adjoint_inner_left,← mul_assoc,← Complex.ofReal_mul,
    ← mul_div_assoc,mul_one]

end GaussianActivation.Oscillator.KeyModel

end
