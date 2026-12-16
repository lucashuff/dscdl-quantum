module

public import GaussianActivation.KeyDisclosure

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Matrix Filter Seed
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : System} {f : X.V → ℂ}

/-- Remove the mean and the two Gaussian diagonal factors from the
Bochner kernel by a congruence on each finite list. -/
theorem exponential_gram (H : Form V) (d : V →ₗ[ℝ] ℝ)
    (h : PositiveState X f) (g : V → X.V)
    (hd : ∀ x y, f (g y - g x) = characteristic H d (y-x))
    (hp : ∀ x y, X.phase (g x) (g y) = Complex.exp (skew H x y))
    {L : Type} [Fintype L] (a : L → V) :
    (Matrix.of fun i j => Complex.exp (H (a i) (a j))).PosSemidef := by
  let w (i : L) := Complex.exp (H (a i) (a i) / 2 - (d (a i) : ℂ)*Complex.I)
  convert psd_weight (h.pos (fun _ => ()) (g ∘ a)) w using 1
  ext i j
  simp only [Matrix.of_apply,Function.comp_apply,hp,hd,w,characteristic,Complex.star_def,
    ← Complex.exp_conj,map_sub,map_div₀,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,
    H.herm,Complex.ofReal_sub,← Complex.exp_add]
  congr 1
  rw [skew,H.sub,H.sub_right,H.sub_right]
  ring

/-- Necessity of the complexified covariance test from just three
Bochner points, including nonzero means. -/
theorem uncertainty (H : Form V) (d : V →ₗ[ℝ] ℝ)
    (h : PositiveState X f) (g : V → X.V)
    (hd : ∀ x y, f (g y - g x) = characteristic H d (y-x))
    (hp : ∀ x y, X.phase (g x) (g y) = Complex.exp (skew H x y)) :
    H.Positive := by
  have hs (a b : V) : 0 ≤ Seed.score H a b := by
    have hg := exponential_gram H d h g hd hp (shifts a b)
    have hn := (Complex.nonneg_iff.mp (hg.dotProduct_mulVec_nonneg coeff)).1
    suffices he : Seed.value H (shifts a b) 1 =
        star coeff ⬝ᵥ ((Matrix.of fun i j =>
          Complex.exp (H (shifts a b i) (shifts a b j))) *ᵥ coeff) by
      unfold Seed.score
      rwa [he]
    simp only [Seed.value,one_mul,dotProduct,Pi.star_apply,Matrix.mulVec,of_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  intro x y
  have hh := (Seed.slope H x y).tendsto_slope_zero_right
  have hn : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  by_contra! hneg
  have ht : slopeVal H x y < 0 := sub_neg.mpr hneg
  obtain ⟨s,hsp,hv⟩ := (hn.and (hh.eventually (gt_mem_nhds ht))).exists
  change 0 < s at hsp
  simp only [zero_add,Complex.ofReal_zero,value_at_zero,Complex.zero_re,sub_zero,smul_eq_mul] at hv
  have he := hs (Real.sqrt s • x) (Real.sqrt s • y)
  rw [scale_score H x y hsp.le] at he
  exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hsp.le) he)) hv

end GaussianActivation.OneWay
end
