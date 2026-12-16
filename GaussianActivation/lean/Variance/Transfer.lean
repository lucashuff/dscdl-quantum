module

public import Variance.Scales
public import Variance.Detection

@[expose] public section

noncomputable section
namespace Variance.Transfer

open Scales Detection Real Set

variable {M d v r : ℝ}

/-- Elementary reduction from the coordinate bounds to the scalar hypotheses. -/
theorem parameters (h : 10000 ≤ M) (hd : 1/M ≤ d) (hd' : d ≤ M)
    (hv : 1/M ≤ v) (hv' : v ≤ M) (hr : 0 < r) (hr' : r ≤ 1) :
    1/M^2 ≤ d/v ∧ 1 ≤ 1/sqrt (sqrt r) ∧ 0 < sqrt v ∧
    1/M ≤ sqrt v ∧ sqrt v ≤ M ∧ d/v*(sqrt v)^2 ≤ M := by
  have hp : 0 < M := by linarith
  have hvp := lt_of_lt_of_le (by positivity : 0 < 1/M) hv
  have hv₀ : 1/M ≤ 1 := (div_le_one hp).mpr (by linarith)
  refine ⟨?_,?_,sqrt_pos_of_pos hvp,?_,?_,?_⟩
  · rw [le_div_iff₀ hvp]
    calc
      _ ≤ 1/M^2*M := mul_le_mul_of_nonneg_left hv' (by positivity)
      _ = 1/M := by field_simp
      _ ≤ d := hd
  · rw [one_le_div (by positivity)]
    exact sqrt_le_one.mpr (sqrt_le_one.mpr hr')
  · apply le_sqrt_of_sq_le
    nlinarith [show 0 < 1/M by positivity]
  · exact sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩
  · rw [sq_sqrt hvp.le, div_mul_cancel₀ _ hvp.ne']
    exact hd'

/-- The analytic and arithmetic part of the entropy-gap argument. All physical
and information-theoretic hypotheses are explicit, including normalization,
the two entropy inequalities, and use of a minimizing discarded-system test. -/
theorem conditional_gap
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {W eB eE HB HE : ℝ}
    (h : 10000 ≤ M) (hd : 1/M ≤ d) (hd' : d ≤ M)
    (hv : 1/M ≤ v) (hv' : v ≤ M) (hr : 0 < r) (hr' : r ≤ 1)
    (Y : Bool → ℝ → E) (hY : ∀ s, Continuous (Y s))
    (hkern : ∀ x ∈ Icc (-(radius M)) (radius M), ∀ y ∈ Icc (-(radius M)) (radius M),
      ‖inner ℂ ((Y true + Y false) x) ((Y true + Y false) y) -
        ideal (1/sqrt (sqrt r)) (d/v) (sqrt v) x y‖ ≤ exp (-(cutoff M)^2/(32*M)))
    (T : Bool → E →ₗ[ℂ] G) (ht : ∀ y, ‖T true y‖^2 + ‖T false y‖^2 = ‖y‖^2)
    (hw : 0 < W) (hw' : W ≤ size M)
    (hB : wrongMass (radius M) Y true + wrongMass (radius M) Y false ≤ eB)
    (hE : retainedLoss (radius M) Y T true + retainedLoss (radius M) Y T false ≤ eE)
    (hb₀ : 0 ≤ eB) (hb : eB ≤ W) (hb' : eB ≤ 4*M) (he : eE < W)
    (hfano : HB ≤ Accounting.binary (eB/W)) (hguess : -log (1-eE/W) ≤ HE) :
    1 / size M < HE - HB := by
  obtain ⟨hc,hq,hk,hk₁,hk₂,hc'⟩ := parameters h hd hd' hv hv' hr hr'
  obtain ⟨hp,hs⟩ := tolerance_bounds h
  have hA : 0 ≤ radius M := (exp_pos _).le
  have he₁ := true_loss (by linarith : 1 ≤ M) (target_ge h) hc hq hk hk₂ hA
    (radius_length h hk₁) hp.le hs Y hY
    (by rw [tolerance_sq]; exact hkern)
    (weighted_tolerance h hk₂ hc') T ht (hB.trans hb') hE
  have he₂ := (mul_le_mul_of_nonneg_left hfano hw.le).trans
    (Accounting.fano_scale hw hw' (size_ge M) hb₀ hb hb' (by linarith))
  exact strict_normalized h hw hw' (Accounting.guessing_scale hw he hguess) he₂ he₁

end Variance.Transfer
end
