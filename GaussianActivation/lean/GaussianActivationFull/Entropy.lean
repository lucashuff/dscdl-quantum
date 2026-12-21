module

public import GaussianActivationFull.Occupation

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator.Thermal
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {X : System} (C : Chart X ℂ)

def ratio (ν : ℝ) := 1 - (scale ν)⁻¹

def weight (ν : ℝ) (n : ℕ) := (1 - ratio ν) * ratio ν ^ n

lemma ratio_mem {ν : ℝ} (h : 1 ≤ ν) : 0 ≤ ratio ν ∧ ratio ν < 1 :=
  ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (scale_ge h)),
    sub_lt_self _ (inv_pos.mpr (scale_pos h))⟩

lemma weight_pos {ν : ℝ} (h : 1 ≤ ν) (n : ℕ) : 0 ≤ weight ν n :=
  mul_nonneg (sub_nonneg.mpr (ratio_mem h).2.le) (pow_nonneg (ratio_mem h).1 n)

lemma weight_sum {ν : ℝ} (h : 1 ≤ ν) : HasSum (weight ν) 1 := by
  have ht := (hasSum_geometric_of_lt_one (ratio_mem h).1 (ratio_mem h).2).mul_left (1-ratio ν)
  rwa [mul_inv_cancel₀ (sub_ne_zero.mpr (ratio_mem h).2.ne')] at ht

lemma weighted_poisson (ν : ℝ) (x : ℂ) :
    HasSum (fun n => (weight ν n:ℂ) *
      (⟪C.ket (C.test x),numbers C n⟫_ℂ * ⟪numbers C n,C.ket (C.test x)⟫_ℂ))
      ((scale ν:ℂ)⁻¹ * Complex.exp (-((‖x‖:ℂ)^2)/(scale ν:ℂ))) := by
  have ht := (exp_sum ((ratio ν:ℂ) * (‖x‖:ℂ)^2)).mul_left
    ((scale ν:ℂ)⁻¹ * Complex.exp (-((‖x‖:ℂ)^2)))
  rw [mul_assoc,← Complex.exp_add,show -((‖x‖:ℂ)^2) + (ratio ν:ℂ)*(‖x‖:ℂ)^2 =
    -((‖x‖:ℂ)^2)/(scale ν:ℂ) by unfold ratio; push_cast; ring] at ht
  convert ht using 1
  funext n
  rw [poisson,weight,show 1-ratio ν = (scale ν)⁻¹ from sub_sub_cancel _ _,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,mul_pow]
  ring

end GaussianActivation.Oscillator.Thermal

namespace GaussianActivation.Oscillator.Thermal
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {X : System} (C : Chart X ℂ)

theorem thermal_spectrum {ν : ℝ} (h : 1 ≤ ν) (ρ : Trace C.Space)
    (hρ : ∀ x, C.symbol ρ (C.test x) = exponent ν x) :
    Diagonal ρ (numbers C) (weight ν) := by
  obtain ⟨σ,hs⟩ : ∃ σ, Diagonal σ (numbers C) (weight ν) :=
    ⟨_,diagonal_operator (numbers C) (weight ν) (weight_pos h) (weight_sum h).summable⟩
  have he : ρ = σ := by
    apply C.tomography
    intro x
    rw [thermal_diag C h ρ hρ]
    exact (weighted_poisson C ν x).unique (hs.pairing _ _)
  rwa [he]

def entropy (ν : ℝ) :=
  scale ν * Real.log (scale ν) - (scale ν-1) * Real.log (scale ν-1)

lemma count_sum {ν : ℝ} (h : 1 ≤ ν) :
    HasSum (fun n : ℕ => (n:ℝ) * weight ν n) (scale ν - 1) := by
  have hn : ‖ratio ν‖ < 1 := by rw [Real.norm_of_nonneg (ratio_mem h).1]; exact (ratio_mem h).2
  have ht := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (1 - ratio ν)
  have hs : scale ν ≠ 0 := (scale_pos h).ne'
  convert ht using 1
  · funext n; unfold weight; ring
  · rw [show 1-ratio ν = (scale ν)⁻¹ from sub_sub_cancel _ _,ratio]
    field_simp

lemma entropy_ratio {ν : ℝ} (h : 1 ≤ ν) :
    entropy ν = -Real.log (1-ratio ν) + (-Real.log (ratio ν)) * (scale ν-1) := by
  have hs : scale ν ≠ 0 := (scale_pos h).ne'
  unfold entropy
  rw [show 1-ratio ν = (scale ν)⁻¹ from sub_sub_cancel _ _,Real.log_inv,
    show ratio ν = (scale ν-1)/scale ν by unfold ratio; rw [sub_div,div_self hs,one_div]]
  by_cases hn : scale ν - 1 = 0
  · rw [hn,mul_zero,zero_mul,sub_zero,add_zero,neg_neg,sub_eq_zero.mp hn,one_mul]
  rw [Real.log_div hn hs]
  ring

theorem entropy_sum {ν : ℝ} (h : 1 ≤ ν) :
    HasSum (fun n => Real.negMulLog (weight ν n)) (entropy ν) := by
  have ht := ((weight_sum h).mul_left (-Real.log (1-ratio ν))).add
    ((count_sum h).mul_left (-Real.log (ratio ν)))
  rw [mul_one,← entropy_ratio h] at ht
  convert ht using 1
  funext n
  rw [Real.negMulLog_eq_neg]
  change -(weight ν n * Real.log (weight ν n)) = _
  by_cases hn : weight ν n = 0
  · simp [hn]
  have hh := (mul_ne_zero_iff.mp (show (1-ratio ν)*ratio ν^n ≠ 0 from hn))
  unfold weight
  rw [Real.log_mul hh.1 hh.2,Real.log_pow]
  ring

end GaussianActivation.Oscillator.Thermal

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {ρ : Trace H} {b : HilbertBasis I ℂ H} {p : I → ℝ} {s t : ℝ}

/-- A finite value of the von Neumann entropy, in nats. An explicit
spectral resolution must exist, and the entropy sum must converge. -/
def HasEntropy (ρ : Trace H) (s : ℝ) : Prop :=
  State ρ ∧ ∃ (I : Type) (b : HilbertBasis I ℂ H) (p : I → ℝ),
    Diagonal ρ b p ∧ HasSum (fun i => Real.negMulLog (p i)) s

lemma hasSum_joint {f : I → J → ℝ} {g : I → ℝ}
    (hn : ∀ i j, 0 ≤ f i j) (hi : ∀ i, HasSum (f i) (g i)) (hg : HasSum g s) :
    HasSum (Function.uncurry f) s := by
  have ht : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun z => hn z.1 z.2)).mpr
      ⟨fun i => (hi i).summable,?_⟩
    change Summable (fun i => ∑' j, f i j)
    simp_rw [(hi _).tsum_eq]
    exact hg.summable
  exact (ht.hasSum.prod_fiberwise hi).unique hg ▸ ht.hasSum

lemma entropy_transfer {q : J → ℝ} {f : I → J → ℝ}
    (hp : ∀ i, p i ≤ 1) (hn : ∀ i j, 0 ≤ f i j)
    (hi : ∀ i, HasSum (f i) (p i)) (hj : ∀ j, HasSum (fun i => f i j) (q j))
    (he : ∀ i j, f i j ≠ 0 → p i = q j)
    (hs : HasSum (fun i => Real.negMulLog (p i)) s) :
    HasSum (fun j => Real.negMulLog (q j)) s := by
  let a (i : I) (j : J) := -Real.log (p i) * f i j
  have hr (i : I) : HasSum (a i) (Real.negMulLog (p i)) := by
    simpa only [a,Real.negMulLog_eq_neg,neg_mul,mul_neg,mul_comm] using (hi i).mul_left (-Real.log (p i))
  have hc (j : J) : HasSum (fun i => a i j) (Real.negMulLog (q j)) := by
    have ha (i : I) : a i j = -Real.log (q j) * f i j := by
      unfold a
      by_cases hz : f i j = 0
      · rw [hz,mul_zero,mul_zero]
      rw [he _ _ hz]
    simp_rw [ha]
    simpa only [Real.negMulLog_eq_neg,neg_mul,mul_neg,mul_comm] using (hj j).mul_left (-Real.log (q j))
  have ha (i j) : 0 ≤ a i j :=
    mul_nonneg (neg_nonneg.mpr (Real.log_nonpos
      (hasSum_le (fun j => hn i j) hasSum_zero (hi i)) (hp i))) (hn i j)
  exact swap_sums (hasSum_joint ha hr hs).summable hr hc hs

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {ρ : Trace H} {b : HilbertBasis I ℂ H} {p : I → ℝ} {s t : ℝ}

lemma Diagonal.hasSum_entropy {d : HilbertBasis J ℂ H} {q : J → ℝ}
    (hb : Diagonal ρ b p) (hd : Diagonal ρ d q) (hρ : State ρ)
    (hs : HasSum (fun i => Real.negMulLog (p i)) s) :
    HasSum (fun j => Real.negMulLog (q j)) s := by
  let f (i : I) (j : J) := p i * ‖⟪b i,d j⟫_ℂ‖^2
  have he (i : I) (j : J) (h : ⟪b i,d j⟫_ℂ ≠ 0) : p i = q j := by
    have hop : (operator ρ).IsPositive := by
      obtain ⟨L,v,hv⟩ := hρ.1
      rw [hv]
      exact operator_positive _
    have ht := hop.isSymmetric (b i) (d j)
    erw [hb i,hd j,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at ht
    exact Complex.ofReal_injective (mul_right_cancel₀ h ht)
  refine entropy_transfer (f := f) (hb.le_one hρ)
    (fun i j => mul_nonneg (hb.nonneg hρ.1 i) (sq_nonneg _)) ?_ ?_ ?_ hs
  · intro i
    have ht := (parseval d (b i)).mul_left (p i)
    simp_rw [norm_inner_symm (𝕜 := ℂ) (d _) (b i),b.orthonormal.norm_eq_one,one_pow,mul_one] at ht
    exact ht
  · intro j
    have ht := (parseval b (d j)).mul_left (q j)
    rw [d.orthonormal.norm_eq_one,one_pow,mul_one] at ht
    convert ht using 1
    funext i
    unfold f
    by_cases h : ⟪b i,d j⟫_ℂ = 0
    · simp [h]
    rw [he i j h]
  intro i j hn
  exact he i j (by intro hz; simp [f,hz] at hn)

theorem HasEntropy.unique (hs : HasEntropy ρ s) (ht : HasEntropy ρ t) : s = t := by
  obtain ⟨hρ,I,b,p,hb,hp⟩ := hs
  obtain ⟨_,J,d,q,hd,hq⟩ := ht
  exact (hb.hasSum_entropy hd hρ hp).unique hq

theorem HasEntropy.nonneg (hs : HasEntropy ρ s) : 0 ≤ s := by
  obtain ⟨hρ,I,b,p,hb,hp⟩ := hs
  exact hasSum_le (fun i => Real.negMulLog_nonneg (hb.nonneg hρ.1 i) (hb.le_one hρ i))
    hasSum_zero hp

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Thermal
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {X : System} (C : Chart X ℂ)

theorem thermal_entropy {ν : ℝ} (h : 1 ≤ ν) (ρ : Trace C.Space) (hp : State ρ)
    (hρ : ∀ x, C.symbol ρ (C.test x) = exponent ν x) :
    HasEntropy ρ (entropy ν) :=
  ⟨hp,ℕ,numbers C,weight ν,thermal_spectrum C h ρ hρ,entropy_sum h⟩

end GaussianActivation.Oscillator.Thermal

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {ρ : Trace H} {b : HilbertBasis I ℂ H} {p : I → ℝ} {s t : ℝ}

lemma entropy_add {q : J → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hi : HasSum p 1) (hj : HasSum q 1)
    (hs : HasSum (fun i => Real.negMulLog (p i)) s)
    (ht : HasSum (fun j => Real.negMulLog (q j)) t) :
    HasSum (fun ij : I × J => Real.negMulLog (p ij.1*q ij.2)) (s+t) := by
  let a (i : I) (j : J) := q j * Real.negMulLog (p i) + p i * Real.negMulLog (q j)
  have ha (i j) : 0 ≤ a i j := by
    rw [show a i j = Real.negMulLog (p i*q j) from (Real.negMulLog_mul _ _).symm]
    exact Real.negMulLog_nonneg (mul_nonneg (hp i) (hq j))
      ((mul_le_of_le_one_left (hq j)
        ((hi.summable.le_tsum i (fun k _ => hp k)).trans_eq hi.tsum_eq)).trans
        ((hj.summable.le_tsum j (fun k _ => hq k)).trans_eq hj.tsum_eq))
  have h (i : I) : HasSum (a i) (Real.negMulLog (p i)+p i*t) := by
    simpa only [one_mul] using (hj.mul_right (Real.negMulLog (p i))).add (ht.mul_left (p i))
  simp_rw [Real.negMulLog_mul]
  have hv := hs.add (hi.mul_right t)
  rw [one_mul] at hv
  exact hasSum_joint ha h hv

end GaussianActivation.Oscillator

end
