module

public import Variance.Coefficients
public import Variance.SpectralBound
public import Variance.Parameters

@[expose] public section

noncomputable section
namespace Variance.Endpoint

open Channel Windows Operator Response SpectralBound Coefficients Regularity Frequency Limit
  Parameters Scales Matrix
variable {A B I q l p : Type*} [Fintype A] [Fintype B] [Fintype I]
    [Fintype q] [Fintype l] [Fintype p]
    [DecidableEq A] [DecidableEq B] [DecidableEq q] [DecidableEq l] [DecidableEq p]
    {K : I → Matrix B A ℂ} {u : A → ℂ}
    {Q : q → Op A} {L : l → Op B} {P : p → Op B}
    {x : q → ℝ} {y : l → ℝ} {z : p → ℝ}
    {M S η a b c j r d v : ℝ}

lemma zero_at (hK : ∑ i, (K i)ᴴ * K i = 1) (u : A → ℂ)
    (hQ : Resolution Q) (hL : Resolution L) (hP : Resolution P)
    (x : q → ℝ) (y : l → ℝ) (z : p → ℝ) (s : ℝ) :
    physical K u Q L P x y z 0 (tone s) (tone 0) (tone 0) (tone 0) =
      mass u Q x (tone s) := by
  simp only [physical, ordered, mass, tone_zero, hQ.one, hP.one, hL.one,
    pull_one K hK, Matrix.mul_one]

lemma mass_tone (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hQ : Resolution Q) (hL : Resolution L) (hP : Resolution P)
    (ht : tracks S b c j 0 (physical K u Q L P x y z 0)) :
    ∀ s, |s| ≤ S^50 → ‖mass u Q x (tone s) - (Real.exp (-s^2/2) : ℂ)‖ ≤ 1/S^300 := by
  intro s hs
  have hz : |(0:ℝ)| ≤ S^50 := by rw [abs_zero]; positivity
  have hh := ht s hs 0 hz 0 hz 0 hz
  simpa [zero_at hK u hQ hL hP, phase] using hh

lemma test_kernel (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    (hQ : Resolution Q) (hL : Resolution L) (hP : Resolution P)
    (h : Bounds M η a (η+b^2) c j r d v)
    (ht : ∀ k, |k| ≤ (size M)^2 →
      tracks (size M) b c j k (physical K u Q L P x y z k))
    (H : ℝ → ℝ) (hH : Regular (size M) (asComplex H)) :
    Words.conforms M (η+b^2) c j H
      (Output.read η j P L z y (output K (encode Q x H u))) := by
  have hs : 0 ≤ 2*size M := by linarith [size_ge M]
  exact compare_field h.big h.window h.window' h.momentum h.cross hH
    (fun t => physical_four hK hu hQ hL hP x y z t hs) ht
    (physical_inner hQ hP hL K u η j x z y H)

/-- Positivity for the encoded input pair from a single quantitative
ordered characteristic-function estimate, including frequency zero. -/
theorem spectral_gap [DecidableEq I]
    (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    (hQ : Resolution Q) (hL : Resolution L) (hP : Resolution P)
    (h : Bounds M η a (η+b^2) c j r d v)
    (ht : ∀ k, |k| ≤ (size M)^2 →
      tracks (size M) b c j k (physical K u Q L P x y z k)) :
    let X := output K (encode Q x (Words.plus M a) u)
    let Y := output K (encode Q x (Words.minus M a) u)
    ∃ hp : 0 < Entropy.weight X Y, 1/size M < Entropy.coherent X Y hp := by
  dsimp only
  have hm : 0 < M := by linarith [h.big]
  have hη := lt_of_lt_of_le (by positivity : 0 < 1/M) h.window
  have hZ := test_kernel hK hu hQ hL hP h ht (Words.joint M a)
    (regular_joint h.big h.expo h.expo')
  have hc := pair_mass hK hQ x _ _ _ (Words.plus_minus M a) (Words.zero_product M a) u
  have ht₀ := mass_tone hK hQ hL hP (ht 0 (by rw [abs_zero]; exact sq_nonneg _))
  have hw := close_mass h.big h.expo h.expo' (mass_slot hu hQ x _) ht₀ hc
  apply Output.finite_gap h.big hη h.expo h.expo' h.noise h.noise' h.rad h.radial h.cross
    h.ratio h.ratio' h.de h.ve h.dlow h.dhigh h.vlow h.vhigh hP hL z y _ _ hw
  · exact test_kernel hK hu hQ hL hP h ht _ (regular_plus h.big h.expo h.expo')
  · exact test_kernel hK hu hQ hL hP h ht _ (regular_minus h.big h.expo h.expo')
  · rw [← output_add, encode_add _ _ _ _ _ _ (Words.plus_minus M a)]
    exact hZ

end Variance.Endpoint
end
