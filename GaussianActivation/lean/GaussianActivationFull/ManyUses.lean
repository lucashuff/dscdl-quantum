module

public import GaussianActivationFull.TensorGaussian

@[expose] public section
noncomputable section

namespace GaussianActivation.GaussianInputs
open Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {X Y S T : System} {A B E F : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]
    {N : Gaussian A B} {M : Gaussian E F}

open Parallel

def empty : Gaussian (Ket Empty) (Ket Empty) where
  M := 0
  Y := noiseForm _ 0
  realY x y := by simp [noiseForm]
  d := 0

lemma empty_valid : Factors empty ∧ Acts Modes.unit.chart Modes.unit.chart empty emptyChannel := by
  constructor
  · apply Factors.ppt
    · rw [Gaussian.cp_iff]
      intro x y
      rw [Subsingleton.elim x 0]
      simp [empty,noiseForm]
    rw [Gaussian.ppt_iff]
    intro x y
    rw [Subsingleton.elim x 0]
    simp [empty,noiseForm]
  intro ρ x
  have hx : x = 0 := (Subsingleton.elim (α := Ket Empty) x 0)
  rw [hx]
  change trivial.symbol ρ (trivial.test 0) = Complex.exp (-empty.Y 0 0 / 2 + (empty.d 0:ℂ) * Complex.I) *
    trivial.symbol ρ (trivial.test (empty.M 0))
  rw [map_zero empty.d,map_zero empty.M]
  simp [empty,noiseForm]

variable (C : Modes X) (D : Modes Y)
    {R : Gaussian C.A D.A} {L : Process C D}

theorem power_factors (hr : Factors R) (hl : Acts C.chart D.chart R L) {n : ℕ}
    {J : Process (Parallel.modes C n) (Parallel.modes D n)} (hj : Power C D L n J) :
    ∃ P : Gaussian (Parallel.modes C n).A (Parallel.modes D n).A, Factors P ∧
      Acts (Parallel.modes C n).chart (Parallel.modes D n).chart P J := by
  induction n with
  | zero =>
    rw [Power] at hj
    subst J
    exact ⟨empty,empty_valid⟩
  | succ n ih =>
    rw [Power] at hj
    obtain ⟨K,hK,hJ⟩ := hj
    obtain ⟨P,hP,h⟩ := ih hK
    exact ⟨box P R,hP.parallel hr,box_product _ _ _ _ hP.good.cp hr.good.cp h hl hJ⟩

end GaussianActivation.GaussianInputs

namespace GaussianActivation.GaussianInputs
open Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {X Y S T : System} {A B E F : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]
    {N : Gaussian A B} {M : Gaussian E F}

open Parallel

variable (C : Modes X) (D : Modes Y)

def Ordered (L : Process C D) : Prop :=
  (∀ (W : Cross C.A), Covers W (omega C.A) → ∀ d : C.A →ₗ[ℝ] ℝ,
    ∃! ρ : Trace C.chart.Space, HasGaussian C.chart W d ρ ∧
      C.chart.Mean ρ (energy C.chart C.axes W d) ∧ ∃! s, Information L ρ s ∧ s ≤ 0) ∧
  ∀ (W W' : Cross C.A), Short.Symmetric W → Short.Symmetric W' →
    ∀ (d d' : C.A →ₗ[ℝ] ℝ) (ρ σ : Trace C.chart.Space) (s t : ℝ),
      HasGaussian C.chart W d ρ → HasGaussian C.chart W' d' σ →
      (∀ x, W x x ≤ W' x x) → Information L ρ s → Information L σ t → t ≤ s

variable {R : Gaussian C.A D.A} {L : Process C D}

theorem ordered (h : Factors R) (hl : Acts C.chart D.chart R L) : Ordered C D L := by
  constructor
  · intro W hw d
    obtain ⟨ρ,hρ,hu⟩ := gaussian_exists C.chart hw d
    obtain ⟨s,hs,he⟩ := gaussian_nonpositive C.chart D.chart h hl hw.1 hρ
    exact ⟨ρ,⟨hρ,gaussian_energy _ hρ C.axes,s,⟨hs,he⟩,fun _ ht => ht.1.unique hs⟩,fun _ h => hu _ h.1⟩
  intro W W' hw hw' d d' ρ σ s t
  exact fun hρ hσ hle hs ht => gaussian_monotonicity C.chart D.chart h hl hw hw' hρ hσ hle hs ht

theorem block_obstruction (h : Factors R) (hl : Acts C.chart D.chart R L) (n : ℕ) :
    ∃! J, Power C D L n J ∧ Ordered (Parallel.modes C n) (Parallel.modes D n) J := by
  obtain ⟨J,hJ,_⟩ := power_exists C D L n
  obtain ⟨_,hg,ha⟩ := power_factors C D h hl hJ
  exact ⟨J,⟨hJ,ordered _ _ hg ha⟩,fun _ h => h.1.unique hJ⟩

theorem finite_product (h : Factors R) :
    ∃! L, Acts C.chart D.chart R L ∧ Ordered C D L ∧ ∀ n,
      ∃! J, Power C D L n J ∧ Ordered (Parallel.modes C n) (Parallel.modes D n) J := by
  obtain ⟨J,hJ,hu⟩ := physical_output C.chart D.chart h.good.cp
  exact ⟨J,⟨hJ,ordered _ _ h hJ,block_obstruction _ _ h hJ⟩,fun _ h => hu _ h.1⟩

end GaussianActivation.GaussianInputs

end
