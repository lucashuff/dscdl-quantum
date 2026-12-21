module

public import GaussianActivationFull.MomentumReflection

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Chart
variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] (C : Chart X A) (a : Axes C)

include a in
lemma finite_of_frequent_bound {ρ : Trace C.Space} (hρ : Positive ρ)
    {r : ℝ} (h : ∃ᶠ t in 𝓝[>] 0, C.mixedCost ρ t ≤ r) :
    ∃ z, C.Mean ρ z := by
  obtain ⟨I,v,rfl⟩ := hρ
  have hs := C.mixedCost_sum v
  have hh (i : I) : ∃ᶠ t in 𝓝[>] 0, C.cost (v i) t ≤ r :=
    h.mono fun t ht =>
      (((hs t).summable.le_tsum i (fun j _ => C.cost_nonneg _ _)).trans_eq (hs t).tsum_eq).trans ht
  choose b hb using fun i => C.sum_of_bounded a (v i) (hh i)
  have he (i : I) := C.limit_of_sum a (hb i)
  have hu : Summable b := by
    apply summable_of_sum_le (fun i => ge_of_tendsto' (he i) (C.cost_nonneg _))
      (c := r)
    intro F
    apply le_of_tendsto_of_frequently (tendsto_finsetSum F (fun i _ => he i))
    refine h.mono fun t ht => ?_
    exact (((hs t).summable.sum_le_tsum F (fun i _ => C.cost_nonneg _ _)).trans_eq
      (hs t).tsum_eq).trans ht
  let q := (1+(Fintype.card X.Axis:ℝ))*(tr (dyad v v)).re
  refine ⟨((∑' i, b i) - q)/4,(C.weighted_iff ⟨I,v,rfl⟩ _).mp ?_⟩
  rw [show q + 4*(((∑' i, b i) - q)/4) = ∑' i, b i by ring]
  exact (C.mixed_columns _ _).mpr ⟨b,hb,hu.hasSum⟩

include a in
theorem infinite_photons {ρ : Trace C.Space} (hρ : Positive ρ) (h : ¬ ∃ z, C.Mean ρ z) :
    Tendsto (fun t => (photon X (C.symbol ρ) t).re) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  by_contra hn
  apply h
  apply C.finite_of_frequent_bound a hρ (r := ((1+(Fintype.card X.Axis:ℂ))*tr ρ).re + 4*r)
  have hf : ∃ᶠ t in 𝓝[>] 0, (photon X (C.symbol ρ) t).re < r := by
    simpa only [Filter.Frequently,not_lt] using hn
  refine hf.mono fun t ht => ?_
  have hm (z : ℂ) : ((4:ℂ)*z).re = 4*z.re := by norm_num [Complex.mul_re]
  rw [mixedCost,C.photon_trace a,Complex.add_re,hm]
  gcongr

end Chart

end GaussianActivation.Oscillator

end
