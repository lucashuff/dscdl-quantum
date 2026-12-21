module

public import GaussianActivationFull.JointDomain

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

variable (e : Axes C)

lemma step_square (v : H) (t : ℝ) :
    ((‖step C U x v t‖^2:ℝ):ℂ) =
      (2 * ⟪v,v⟫_ℂ - ⟪v,orbit C U x v t⟫_ℂ - ⟪v,orbit C U x v (-t)⟫_ℂ)/(t:ℂ)^2 := by
  have ha := adjoint_orbit C U x v v (-t)
  rw [neg_neg] at ha
  rw [← ip_square,step_inner,ha,orbit,LinearIsometry.inner_map_map,pow_two]
  congr 1
  ring

lemma sum_square (v : Tensor I C.Space) (t : ℝ) :
    C.mixedCost (dyad v v) t =
      ‖v‖^2 + ∑ i, ‖step C (lifts I C.weyl) (e.axis i) v t‖^2 := by
  have he (i : X.Axis) :
      4*((2 * C.symbol (dyad v v) 0 - C.symbol (dyad v v) (X.line i t) -
        C.symbol (dyad v v) (X.line i (-t))) / (t:ℂ)^2 - C.symbol (dyad v v) 0)/4 =
        (↑(‖step C (lifts I C.weyl) (e.axis i) v t‖^2:ℝ):ℂ) - ⟪v,v⟫_ℂ := by
    rw [step_square,e.coord,e.coord,C.symbol_zero,tr_dyad,C.symbol_dyad,C.symbol_dyad]
    unfold orbit Axes.axis
    ring
  rw [Chart.mixedCost,C.photon_trace e,tr_dyad,photon,Finset.mul_sum]
  simp_rw [← mul_div_assoc,he]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Complex.ofReal_sum,ip_square]
  rw [add_mul,one_mul,add_assoc,← add_sub_assoc,add_sub_cancel_left]
  simp only [Complex.add_re,Complex.ofReal_re]

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

variable (e : Axes C)

include e in
lemma directions_of_mean (v : Tensor I C.Space) {r : ℝ} (h : C.Mean (dyad v v) r) :
    ∀ i, e.axis i ∈ directions C (lifts I C.weyl) v := by
  intro i
  have ht := (C.spectral_mean e (ρ:=dyad v v) ⟨I,v,rfl⟩ r).mpr h
  let b := (1+(Fintype.card X.Axis:ℝ))*(tr (dyad v v)).re + 4*r
  have he : ∀ᶠ t in 𝓝[>] 0, C.mixedCost (dyad v v) t < b+1 :=
    ht.eventually (gt_mem_nhds (lt_add_one b))
  apply bounded_steps (r:=Real.sqrt (b+1))
  filter_upwards [he] with t ht
  rw [sum_square C e] at ht
  have hh : ‖step C (lifts I C.weyl) (e.axis i) v t‖^2 ≤
      ∑ j, ‖step C (lifts I C.weyl) (e.axis j) v t‖^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖step C (lifts I C.weyl) (e.axis j) v t‖)
      (Finset.mem_univ i)
  exact Real.le_sqrt_of_sq_le ((hh.trans (le_add_of_nonneg_left (sq_nonneg _))).trans ht.le)

include e in
theorem moments_of_mean {ρ : Trace C.Space} (hρ : State ρ) {z : ℝ} (hz : C.Mean ρ z) :
    ∃ W d, Moments C ρ W d := by
  obtain ⟨I,v,hv⟩ := hρ.1
  have hn := hρ.2
  rw [hv,tr_dyad] at hn
  rw [hv] at hz
  obtain ⟨W,d,h⟩ := joint_moments e (directions_of_mean C e v hz) hn
  refine ⟨W,d,(moments_iff _ _ _ _).mpr ⟨hρ,?_⟩⟩
  rw [hv]
  exact h.diff

theorem mean_of_moments {ρ : Trace C.Space} {W : Cross A} {d : A →ₗ[ℝ] ℝ}
    (h : Moments C ρ W d) : C.Mean ρ (energy C e W d) := by
  obtain ⟨I,v,hv⟩ := h.1.1
  have h' := h.2 v hv.symm
  obtain ⟨hn,r,hr,_⟩ := h'
  have ht (i : X.Axis) :
      Tendsto (fun t => ‖step C (lifts I C.weyl) (e.axis i) v t‖^2) (𝓝[>] 0)
        (𝓝 (W (e.axis i) (e.axis i) + d (e.axis i)^2)) := by
    have hh := (((field_iff _ _ _ _ _).mp (hr (e.axis i))).mono_left
      (nhdsGT_le_nhdsNE _)).norm.pow 2
    rwa [norm_smul,Complex.norm_I,one_mul,field_variance (h.2 v hv.symm) (hr _)] at hh
  have hh := (tendsto_finsetSum Finset.univ (fun i _ => ht i)).const_add (‖v‖^2)
  apply (C.spectral_mean e h.1.1 _).mp
  rw [h.1.2,hv,Complex.one_re,mul_one]
  rw [ip_square,Complex.ofReal_eq_one] at hn
  have he : (1+(Fintype.card X.Axis:ℝ))+4*energy C e W d =
      ‖v‖^2 + ∑ i, (W (e.axis i) (e.axis i) + d (e.axis i)^2) := by
    rw [energy,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,hn]
    ring
  rw [he]
  exact hh.congr fun t => (sum_square C e v t).symm

include e in
theorem finite_energy_iff {ρ : Trace C.Space} (hρ : State ρ) :
    (∃ z, C.Mean ρ z) ↔ ∃ W d, Moments C ρ W d :=
  ⟨fun ⟨_,h⟩ => moments_of_mean C e hρ h, fun ⟨_,_,h⟩ => ⟨_,mean_of_moments C e h⟩⟩

include e in
theorem finite_output [FiniteDimensional ℝ B] (D : Chart Y B) (b : Axes D)
    {N : Gaussian A B} {L : Channel C.Space D.Space} (hl : Acts C D N L)
    {ρ : Trace C.Space} (hρ : State ρ) {z : ℝ} (hz : C.Mean ρ z) :
    ∃ t, D.Mean (L.T ρ) t := by
  obtain ⟨W,d,h⟩ := moments_of_mean C e hρ hz
  exact ⟨_,mean_of_moments _ b (covariance_action C D hl h)⟩

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

/-- A Gaussian characteristic, without specifying its parameters. -/
def GaussianLaw (ρ : Trace C.Space) : Prop :=
  ∃ W d, Short.Symmetric W ∧ HasGaussian C W d ρ

theorem physical_test {ρ : Trace C.Space} {W : Cross A} {d : A →ₗ[ℝ] ℝ}
    (h : Moments C ρ W d) : Short.Covers W (omega A) := by
  obtain ⟨I,v,hv⟩ := h.1.1
  exact physical_uncertainty (h.2 v hv.symm)

theorem gaussian_iff {ρ : Trace C.Space} {W : Cross A} {d : A →ₗ[ℝ] ℝ} :
    GaussianLaw C ρ ∧ Moments C ρ W d ↔ Short.Symmetric W ∧ HasGaussian C W d ρ := by
  constructor
  · rintro ⟨⟨V,r,hs,hg⟩,h⟩
    obtain ⟨rfl,rfl⟩ := moments_unique C h (gaussian_moments C hs hg)
    exact ⟨hs,hg⟩
  exact fun h => ⟨⟨W,d,h⟩,gaussian_moments C h.1 h.2⟩

/-- Determination by the physical mean and covariance, including pure
and singular uncertainty boundaries. -/
theorem realization [FiniteDimensional ℝ A] (W : Cross A) (d : A →ₗ[ℝ] ℝ) :
    Short.Covers W (omega A) ↔ ∃! ρ, GaussianLaw C ρ ∧ Moments C ρ W d := by
  constructor
  · intro h
    obtain ⟨ρ,hρ,hu⟩ := gaussian_exists C h d
    exact ⟨ρ,(gaussian_iff C).mpr ⟨h.1,hρ⟩,
      fun σ hσ => hu σ ((gaussian_iff C).mp hσ).2⟩
  rintro ⟨ρ,hρ,_⟩
  exact physical_test C hρ.2

theorem action_on_gaussians [FiniteDimensional ℝ B] (D : Chart Y B)
    {N : Gaussian A B} {L : Channel C.Space D.Space} (hl : Acts C D N L)
    {ρ : Trace C.Space} {W : Cross A} {d : A →ₗ[ℝ] ℝ}
    (hg : GaussianLaw C ρ) (h : Moments C ρ W d) :
    GaussianLaw D (L.T ρ) ∧ Moments D (L.T ρ)
      (W.compl₁₂ N.M N.M + N.Y.reLin) (d.comp N.M + N.d) := by
  have hs := ((gaussian_iff C).mp ⟨hg,h⟩).2
  have hm := covariance_action C D hl h
  refine (gaussian_iff D).mpr ⟨(physical_test D hm).1,hm.1,fun x => ?_⟩
  rw [hl,hs.2,characteristic,characteristic,← Complex.exp_add,LinearMap.add_apply,
    LinearMap.add_apply,LinearMap.add_apply,LinearMap.comp_apply,Complex.ofReal_add,Complex.ofReal_add,
    show (N.Y.reLin x x:ℂ) = N.Y x x from N.Y.real_self x]
  change Complex.exp _ = Complex.exp (-((W (N.M x) (N.M x):ℂ)+N.Y x x)/2 + _)
  congr 1
  ring

end GaussianActivation.Oscillator.Quadrature

end
