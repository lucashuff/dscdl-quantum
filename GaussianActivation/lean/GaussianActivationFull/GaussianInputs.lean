module

public import GaussianActivationFull.ResponseOrder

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

variable (P : Dilation N E F) {W : Cross A} {t : ℝ}

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

open MeasureTheory Real

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
lemma information_step (h : Good N) (hw : Covers W (omega A)) (r : A →ₗ[ℝ] ℝ) :
    P.info (addDirection_cover hw r) ≤ P.info hw := by
  let h' := addDirection_cover hw r
  have he : (∫ t in interval, log (discriminant (P.rc h') t) + log (discriminant (P.ec hw) t)) ≤
      ∫ t in interval, log (discriminant (P.rc hw) t) + log (discriminant (P.ec h') t) := by
    apply setIntegral_mono_on ((integrable_discriminant _).add (integrable_discriminant _))
      ((integrable_discriminant _).add (integrable_discriminant _)) measurableSet_Ioo
    intro t ht
    simp only [Pi.add_apply]
    rw [← log_mul (discriminant_pos _ ht).ne' (discriminant_pos _ ht).ne',
      ← log_mul (discriminant_pos _ ht).ne' (discriminant_pos _ ht).ne']
    exact log_le_log (mul_pos (discriminant_pos _ ht) (discriminant_pos _ ht))
      (ratio_step P h ht hw r)
  rw [integral_add (integrable_discriminant _) (integrable_discriminant _),
    integral_add (integrable_discriminant _) (integrable_discriminant _)] at he
  change P.info h' ≤ P.info hw
  simp only [Dilation.info,spectral_integral]
  rw [count_eq (P.rc h') (P.rc hw),count_eq (P.ec h') (P.ec hw)]
  linarith only [he]

omit [FiniteDimensional ℝ E] in
theorem monotone_info (h : Good N) (hw : Covers W (omega A)) {V : Cross A}
    (hv : Covers V (omega A)) (hl : ∀ x, W x x ≤ V x x) :
    P.info hv ≤ P.info hw := by
  let goal (X : Cross A) := ∀ hx : Covers X (omega A), P.info hx ≤ P.info hw
  exact increasing goal
    (fun _ hf ih r _ => (information_step P h hf r).trans (ih hf)) hw
    (fun _ => le_rfl) hv hl hv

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

variable {X Y : System} (C : Chart X A) (D : Chart Y B)
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
  {L : Channel C.Space D.Space} {W W' : Cross A}
  {ρ σ : Trace C.Space} {d d' : A →ₗ[ℝ] ℝ}

theorem information_exists (h : N.CP) (hl : Acts C D N L)
    (hw : Short.Symmetric W) (hρ : HasGaussian C W d ρ) : ∃ s, Information L ρ s := by
  obtain ⟨n,⟨P⟩⟩ := dilation h
  exact ⟨_,P.physical C D (quadChart _) (quadChart n) (hρ.uncertainty C hw) hl hρ⟩

/-- Theorem 7, covariance monotonicity of oscillator coherent information, in nats. -/
theorem gaussian_monotonicity (h : Factors N) (hl : Acts C D N L)
    (hw : Short.Symmetric W) (hv : Short.Symmetric W') (hρ : HasGaussian C W d ρ)
    (hσ : HasGaussian C W' d' σ) (hle : ∀ x, W x x ≤ W' x x)
    {s t : ℝ} (hs : Information L ρ s) (ht : Information L σ t) : t ≤ s := by
  obtain ⟨n,⟨P⟩⟩ := dilation h.good.cp
  have hc := hρ.uncertainty C hw
  have hd := hσ.uncertainty C hv
  rw [hs.unique (P.physical C D (quadChart _) (quadChart n) hc hl hρ),
    ht.unique (P.physical C D (quadChart _) (quadChart n) hd hl hσ)]
  exact monotone_info P h.good hc hd hle

/-- No product assumption on the state. The encoders' displacements are unrestricted. -/
theorem gaussian_nonpositive (h : Factors N) (hl : Acts C D N L)
    (hw : Short.Symmetric W) (hρ : HasGaussian C W d ρ) :
    ∃ s, Information L ρ s ∧ s ≤ 0 := by
  obtain ⟨n,⟨P⟩⟩ := dilation h.good.cp
  have hc := hρ.uncertainty C hw
  obtain ⟨R,u,hr,hru,hu⟩ := smaller_pure C hc
  refine ⟨_,P.physical C D (quadChart _) (quadChart n) hc hl hρ,?_⟩
  exact (monotone_info P h.good hr hc hru).trans_eq
    (P.pure_zero C D (quadChart _) (quadChart n) hr hl hu)

end GaussianActivation.GaussianInputs

end
