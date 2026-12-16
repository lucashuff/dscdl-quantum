module

public import GaussianActivation.Uniform

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open Matrix
open scoped ComplexOrder MatrixOrder

variable {D : Type} [Fintype D]

lemma re_off_diag {M : Mat D} (h : M.PosSemidef) (i j : D) :
    2*(M i j).re ≤ (M i i).re + (M j j).re := by
  obtain ⟨X,rfl⟩ := factor h
  simp only [Matrix.mul_apply,Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  simp only [conjTranspose_apply,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith only [sq_nonneg ((X k i).re-(X k j).re),sq_nonneg ((X k i).im-(X k j).im)]

theorem compatible_swap {M : Mat (D × D)} (h : Compatible M true) (i j : D) :
    2*(M (j,j) (i,i)).re ≤ (M (j,i) (j,i)).re + (M (i,j) (i,j)).re := by
  obtain ⟨J,hp,_,hr⟩ := h
  simp only [partner,ite_true] at hr
  rw [← hr j i i j,← hr j j i i,← hr i i j j,Complex.re_sum,Complex.re_sum,Complex.re_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun k _ => re_off_diag hp (j,k,i) (i,k,j))

theorem swap_bound [Nonempty D] {M : Mat (D × D)} (h : Compatible M true)
    (ht : ∀ i, ∑ j, M (i,j) (i,j) = 1) :
    fidelity M ≤ 1/(Fintype.card D:ℝ) := by
  let d : ℝ := Fintype.card D
  have hd : 0 < d := by unfold d; positivity
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => compatible_swap h i j))
  have hu : (∑ i, ∑ j, (M (i,j) (i,j)).re) = d := by
    simp only [← Complex.re_sum,ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Complex.one_re,mul_one,d]
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun i j => (M (j,i) (j,i)).re),hu] at hs
  change (∑ i, ∑ j, (M (j,j) (i,i)).re)/d^2 ≤ 1/d
  rw [div_le_div_iff₀ (by positivity) hd]
  nlinarith only [mul_le_mul_of_nonneg_right hs hd.le]

/-- Sharp dimension-dependent PPT converse after arbitrary encoding and
decoding, at every block length, independent of the photon constraint. -/
theorem Twin.ppt_overlap {X Y : System} {N : Wire X Y} (h : Twin N true) (hv : N.Valid)
    [Nonempty D] [DecidableEq D] {f : Family X D} (hf : Normal X f)
    (hu : ∀ i j, f i j 0 = (1 : Mat D) i j) (R : Decoder Y D) :
    fidelity (R.output (N.run f)) ≤ 1/(Fintype.card D:ℝ) := by
  apply swap_bound (h.compatible hf R)
  intro i
  rw [R.trace]
  exact (hv.unital _).trans ((hu i i).trans (Matrix.one_apply_eq _))

end GaussianActivation.Boson
end
