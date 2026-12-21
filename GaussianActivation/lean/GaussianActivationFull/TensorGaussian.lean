module

public import GaussianActivationFull.KeyExamples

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

variable (C : Chart X A) (D : Chart Y B) (U : Chart S E) (G : Chart T F)

include U G in
lemma exists_output (P : Dilation N E F) : ∃ L, Acts C D N L := by
  obtain ⟨V,hv⟩ := vacuum_isometry C (G.prod D) U P.R P.symp (N.d.comp (right F B))
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ G.Space
  refine ⟨marginal (G.stinespringMap D b V),fun ρ y => ?_⟩
  rw [Chart.receiver_symbol]
  have hh := hv ρ (pair 0 y)
  rw [Chart.prod_test,P.gain] at hh
  change (G.prod D).symbol _ (G.test 0,D.test y) =
    Complex.exp ((N.d y:ℂ)*Complex.I) * gaussian (P.Z y) * C.symbol ρ (C.test (N.M y)) at hh
  rw [map_zero,P.gain_noise] at hh
  exact hh

theorem physical_output (h : N.CP) : ∃! L, Acts C D N L := by
  obtain ⟨n,⟨P⟩⟩ := dilation h
  obtain ⟨L,hL⟩ := exists_output C D (quadChart _) (quadChart n) P
  refine ⟨L,hL,fun R hR => ?_⟩
  have ht : R.T = L.T := by
    apply LinearMap.ext
    intro ρ
    apply D.injective
    funext x
    obtain ⟨x,rfl⟩ := D.test.surjective x
    exact (hR ρ x).trans (hL ρ x).symm
  cases L
  cases R
  congr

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

variable (C : Modes X) (D : Modes Y) (G : Modes S) (H : Modes T)
    {R : Gaussian C.A D.A} {P : Gaussian G.A H.A}
    {L : Process C D} {J : Process G H}
    {K : Process (C.prod G) (D.prod H)}

theorem box_product (hr : R.CP) (hp : P.CP) (hl : Acts C.chart D.chart R L)
    (hj : Acts G.chart H.chart P J) (hk : Product C D G H L J K) :
    Acts (C.prod G).chart (D.prod H).chart (box R P) K := by
  obtain ⟨U,hu,_⟩ := physical_output (C.chart.prod G.chart) (D.chart.prod H.chart) (box_cp hr hp)
  suffices hv : Product C D G H L J U from (hk.unique hv).symm ▸ hu
  intro ρ σ
  apply (D.chart.prod H.chart).injective
  funext q
  obtain ⟨x,rfl⟩ := (D.chart.prod H.chart).test.surjective q
  refine (hu (C.chart.product G.chart ρ σ) x).trans ?_
  rw [Chart.prod_test,Chart.prod_test,Chart.product_symbol,Chart.product_symbol]
  change _ * (C.chart.symbol ρ (C.chart.test (R.M x.ofLp.1)) *
    G.chart.symbol σ (G.chart.test (P.M x.ofLp.2))) =
    D.chart.symbol (L.T ρ) (D.chart.test x.ofLp.1) *
    H.chart.symbol (J.T σ) (H.chart.test x.ofLp.2)
  rw [hl,hj,← mul_mul_mul_comm]
  congr 1
  rw [← Complex.exp_add]
  change Complex.exp (-(R.Y x.ofLp.1 x.ofLp.1 + P.Y x.ofLp.2 x.ofLp.2) / 2 +
    ((R.d x.ofLp.1 + P.d x.ofLp.2 : ℝ):ℂ) * Complex.I) = _
  rw [Complex.ofReal_add]
  congr 1
  ring

end GaussianActivation.GaussianInputs

end
