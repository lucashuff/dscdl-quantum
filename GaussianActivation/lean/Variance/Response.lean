module

public import Variance.Operator
public import Variance.Inversion

@[expose] public section

noncomputable section
namespace Variance.Response

open Matrix Channel Operator Windows Frequency
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {A B I q l p : Type*} [Fintype A] [Fintype B] [Fintype I]
    [Fintype q] [Fintype l] [Fintype p]
    [DecidableEq A] [DecidableEq B] [DecidableEq q] [DecidableEq l] [DecidableEq p]
    {Q : q → Op A} {L : l → Op B} {P : p → Op B}
    {K : I → Matrix B A ℂ} {u : A → ℂ} {C D : ℝ}

/-- Spectral evaluation against any bounded linear functional. -/
theorem spectral_slot (hQ : Resolution Q) (x : q → ℝ)
    (T : Op A →ₗ[ℂ] ℂ) (hd : 0 ≤ D) (ht : ∀ F, ‖T F‖ ≤ D*‖F‖) (C : ℝ) :
    Slot C D (fun f => T (multiplier Q (fun i => f (x i)))) := by
  constructor
  · apply (finite_response x (fun i => T (Q i))).subst
    intro f
    simp only [multiplier,map_sum,map_smul,smul_eq_mul]
  intro f g _ _ δ hδ h
  rw [← map_sub]
  exact (ht _).trans (mul_le_mul_of_nonneg_left
    (multiplier_stable hQ hδ fun i => h (x i)) hd)

lemma word_norm (hQ : Resolution Q) (x : q → ℝ) (hc : 0 ≤ C)
    {f : ℝ → ℂ} (hf : Bounded C f) :
    ‖multiplier Q (fun i => f (x i))‖ ≤ C :=
  multiplier_bound hQ hc fun i => hf.2 (x i)

def mass (u : A → ℂ) (Q : q → Op A) (x : q → ℝ) (f : ℝ → ℂ) :=
  expect u (multiplier Q (fun i => f (x i)))

theorem mass_slot (hu : star u ⬝ᵥ u = 1) (hQ : Resolution Q) (x : q → ℝ) (C : ℝ) :
    Slot C 1 (mass u Q x) := by
  apply spectral_slot hQ x (expect u) zero_le_one _ C
  intro T
  rw [one_mul]
  exact expect_norm hu T

def ordered (K : I → Matrix B A ℂ) (u : A → ℂ) (X : Op A) (Y U Z : Op B) (V : Op A) :=
  expect u (X * pull K (Y*U*Z) * V)

lemma ordered_bound (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    {X V : Op A} {Y U Z : Op B} {a b c d : ℝ}
    (hx : ‖X‖ ≤ a) (hy : ‖Y‖ ≤ b) (hu' : ‖U‖ ≤ 1) (hz : ‖Z‖ ≤ c) (hv : ‖V‖ ≤ d) :
    ‖ordered K u X Y U Z V‖ ≤ a * (b*c) * d := by
  have ha := (norm_nonneg _).trans hx
  have hb := (norm_nonneg _).trans hy
  have hc := (norm_nonneg _).trans hz
  have hm : ‖Y*U‖ ≤ b := by
    exact (norm_mul_le _ _).trans ((mul_le_mul hy hu' (norm_nonneg _) hb).trans_eq (mul_one _))
  have hn := (pull_norm hK (Y*U*Z)).trans ((norm_mul_le _ _).trans
    (mul_le_mul hm hz (norm_nonneg _) hb))
  have hh := (norm_mul_le _ _).trans (mul_le_mul hx hn (norm_nonneg _) ha)
  exact (expect_norm hu _).trans ((norm_mul_le _ _).trans
    (mul_le_mul hh hv (norm_nonneg _) (by positivity)))

/-- The observable on the input, two receiver observables and their scalar
spectra. The central factor is a tone even when the four outer functions
are truncated or smoothed in the comparison proof. -/
def physical (K : I → Matrix B A ℂ) (u : A → ℂ)
    (Q : q → Op A) (L : l → Op B) (P : p → Op B)
    (x : q → ℝ) (y : l → ℝ) (z : p → ℝ) (k : ℝ) : Frequency.Response :=
  fun f g h i => ordered K u
    (multiplier Q (fun r => f (x r))) (multiplier L (fun r => g (y r)))
    (multiplier P (fun r => tone k (z r)))
    (multiplier L (fun r => h (y r))) (multiplier Q (fun r => i (x r)))

theorem physical_four (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    (hQ : Resolution Q) (hL : Resolution L) (hP : Resolution P)
    (x : q → ℝ) (y : l → ℝ) (z : p → ℝ) (k : ℝ) (hc : 0 ≤ C) :
    Four C (C^3) (physical K u Q L P x y z k) := by
  let X := fun f : ℝ → ℂ => multiplier Q (fun i => f (x i))
  let Y := fun f : ℝ → ℂ => multiplier L (fun i => f (y i))
  let U := multiplier P (fun i => tone k (z i))
  have hx : ∀ {f}, Bounded C f → ‖X f‖ ≤ C := fun hf => word_norm hQ x hc hf
  have hy : ∀ {f}, Bounded C f → ‖Y f‖ ≤ C := fun hf => word_norm hL y hc hf
  have hU : ‖U‖ ≤ 1 := multiplier_bound hP zero_le_one fun i => (tone_norm k (z i)).le
  constructor
  · intro g h i hg hh hi
    let T : Op A →ₗ[ℂ] ℂ := (expect u).comp ((LinearMap.mulRight ℂ (X i)).comp
      (LinearMap.mulRight ℂ (pull K (Y g * U * Y h))))
    apply spectral_slot hQ x T (show 0 ≤ C^3 by positivity) _ C
    intro V
    exact (ordered_bound hK hu (le_refl ‖V‖) (hy hg) hU (hy hh) (hx hi)).trans_eq (by ring)
  · intro f h i hf hh hi
    let T : Op B →ₗ[ℂ] ℂ := (expect u).comp ((LinearMap.mulRight ℂ (X i)).comp
      ((LinearMap.mulLeft ℂ (X f)).comp ((pull K).comp ((LinearMap.mulRight ℂ (Y h)).comp
        (LinearMap.mulRight ℂ U)))))
    apply spectral_slot hL y T (show 0 ≤ C^3 by positivity) _ C
    intro V
    exact (ordered_bound hK hu (hx hf) (le_refl ‖V‖) hU (hy hh) (hx hi)).trans_eq (by ring)
  · intro f g i hf hg hi
    let T : Op B →ₗ[ℂ] ℂ := (expect u).comp ((LinearMap.mulRight ℂ (X i)).comp
      ((LinearMap.mulLeft ℂ (X f)).comp ((pull K).comp (LinearMap.mulLeft ℂ (Y g * U)))))
    apply spectral_slot hL y T (show 0 ≤ C^3 by positivity) _ C
    intro V
    exact (ordered_bound hK hu (hx hf) (hy hg) hU (le_refl ‖V‖) (hx hi)).trans_eq (by ring)
  · intro f g h hf hg hh
    let T : Op A →ₗ[ℂ] ℂ := (expect u).comp
      (LinearMap.mulLeft ℂ (X f * pull K (Y g * U * Y h)))
    apply spectral_slot hQ x T (show 0 ≤ C^3 by positivity) _ C
    intro V
    exact (ordered_bound hK hu (hx hf) (hy hg) hU (hy hh) (le_refl ‖V‖)).trans_eq (by ring)

end Variance.Response
end
