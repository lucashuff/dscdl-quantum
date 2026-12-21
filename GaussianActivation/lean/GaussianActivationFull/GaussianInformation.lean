module

public import GaussianActivationFull.GaussianIsometry

@[expose] public section
noncomputable section

namespace GaussianActivation.Williamson
open Short Module Boson Oscillator InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    {X Y : System} (C : Chart X A) (D : Chart Y B)

variable {W : Cross A} (h : Covers W (omega A))

def count (h : Covers W (omega A)) := (williamson (omega_canonical A) h).choose

def spec (h : Covers W (omega A)) : Reduction W (omega A) (count h) :=
  (williamson (omega_canonical A) h).choose_spec.choose

lemma spec_ge (h : Covers W (omega A)) (i) : 1 ≤ (spec h).ν i :=
  (williamson (omega_canonical A) h).choose_spec.choose_spec i

lemma count_eq {W' : Cross A} (h' : Covers W' (omega A)) :
    count h = count h' := by
  have := dimension (spec h)
  have := dimension (spec h')
  omega

def spectralEntropy (h : Covers W (omega A)) := ∑ i, Thermal.entropy ((spec h).ν i)
def discriminant (h : Covers W (omega A)) := poly (spec h).ν

theorem spectral {ρ : Trace C.Space} {d : A →ₗ[ℝ] ℝ} (hρ : HasGaussian C W d ρ) :
    HasEntropy ρ (spectralEntropy h) :=
  entropy_of_reduction C (spec h) (spec_ge h) hρ

lemma spectral_integral :
    spectralEntropy h = (count h : ℝ)*(1-Real.log 2) +
      (∫ t in interval, Real.log (discriminant h t))/2 := entropy_integral (spec_ge h)

lemma integrable_discriminant : MeasureTheory.IntegrableOn
    (fun t => Real.log (discriminant h t)) interval := integrable_poly (spec_ge h)

lemma discriminant_pos {t : ℝ} (ht : t ∈ interval) : 0 < discriminant h t :=
  poly_positive (spec_ge h) ht


end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open InnerProductSpace

variable {X Y S T : System}
    (C : Chart X A) (D : Chart Y B) (U : Chart S E) (G : Chart T F)

variable {N : Gaussian A B} (P : Dilation N E F)
    {L : Channel C.Space D.Space} {W : Cross A} {d : A →ₗ[ℝ] ℝ} {ρ : Trace C.Space}

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable (hw : Covers W (omega A))

def Dilation.info (hw : Covers W (omega A)) :=
  spectralEntropy (P.rc hw) - spectralEntropy (P.ec hw)

include U G in
theorem Dilation.physical (hl : Acts C D N L) (h : HasGaussian C W d ρ) :
    Information L ρ (P.info hw) := by
  obtain ⟨V,hy,hx⟩ := P.two_symbols C D U G hl
  obtain ⟨σ,hσ,_⟩ := gaussian_exists G (P.ec hw) (d.comp P.input)
  refine G.joint_information D V h.1 (spectral D (P.rc hw) (P.gaussian_output C D hl h))
    (spectral G (P.ec hw) hσ) hy ?_
  intro x
  obtain ⟨x,rfl⟩ := G.test.surjective x
  rw [hσ.2,hx,P.extra_symbol C h]

include U G in
theorem Dilation.pure_zero (hl : Acts C D N L) {v : C.Space}
    (h : HasGaussian C W d (pure v v)) : P.info hw = 0 := by
  obtain ⟨V,hy,hx⟩ := P.two_symbols C D U G hl
  obtain ⟨σ,hσ,_⟩ := gaussian_exists G (P.ec hw) (d.comp P.input)
  apply sub_eq_zero.mpr
  symm
  refine G.pure_outputs D (V v) ?_ ?_ (spectral G (P.ec hw) hσ)
    (spectral D (P.rc hw) (P.gaussian_output C D hl h))
  · intro x
    obtain ⟨x,rfl⟩ := G.test.surjective x
    have he := hx (pure v v) x
    rw [push_pure] at he
    rw [hσ.2,P.extra_symbol C h]
    exact he.symm
  intro y
  have he := hy (pure v v) y
  rw [push_pure] at he
  exact he


end GaussianActivation.Williamson

end
