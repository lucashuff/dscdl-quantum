module

public import Variance.Transfer
public import Variance.Measurement

@[expose] public section

noncomputable section
namespace Variance.Experiment

open Matrix Entropy Measurement Scales Detection Real Set
open scoped ComplexOrder ComplexConjugate InnerProductSpace

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

abbrev Vec (m : Type*) := EuclideanSpace ℂ m

def row (X : Matrix n m ℂ) (i : n) : Vec m := WithLp.toLp 2 (X i)

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
lemma diagonal_norm (X : Matrix n m ℂ) (i : n) :
    ((retained X) i i).re = ‖row X i‖^2 := by
  rw [retained, Matrix.mul_apply, Complex.re_sum, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  change (X i j * Xᴴ j i).re = ‖X i j‖^2
  rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

omit [DecidableEq n] in
lemma effect_trace (X : Matrix n m ℂ) (T : Op m) :
    tr (T * discarded X * Tᴴ) = ∑ i, ‖T.toEuclideanLin (row X i)‖^2 := by
  have he : T * discarded X * Tᴴ = retained (T * Xᵀ) := by
    simp only [discarded, transpose_mul, retained, conjTranspose_mul, Matrix.mul_assoc]
    rfl
  rw [he, tr_sum]
  simp only [diagonal_norm, EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  rfl

def amplitudes (T : Bool → Op m) (s : Bool) := (T s).toEuclideanLin

lemma square_pair (T : Bool → Op m)
    (ht : (T true)ᴴ*T true + (T false)ᴴ*T false = 1) (u : Vec m) :
    ‖amplitudes T true u‖^2 + ‖amplitudes T false u‖^2 = ‖u‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow]
  have hi (v : Vec m) : (‖v‖ : ℂ)^2 = star v.ofLp ⬝ᵥ v.ofLp := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact (inner_self_eq_norm_sq_to_K v).symm
  simp only [hi, amplitudes, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← dotProduct_add, ← add_mulVec, ht, one_mulVec]

/-- Sufficient conditions on two actual finite pure output matrices. The
field comparison and the two restricted integral estimates are explicit.
Neither entropy nor coherent information is assumed as a premise. -/
theorem matrix_gap {M d v r : ℝ}
    (h : 10000 ≤ M) (hd : 1/M ≤ d) (hd' : d ≤ M)
    (hv : 1/M ≤ v) (hv' : v ≤ M) (hr : 0 < r) (hr' : r ≤ 1)
    (X Y : Matrix n m ℂ) (s : n → Bool) (hw : 0 < weight X Y) (hw' : weight X Y ≤ size M)
    (he : wrong (retained X) (retained Y) s ≤ 4*M)
    (Z : Bool → ℝ → Vec m) (hZ : ∀ b, Continuous (Z b))
    (hkern : ∀ x ∈ Icc (-(radius M)) (radius M), ∀ y ∈ Icc (-(radius M)) (radius M),
      ‖inner ℂ ((Z true + Z false) x) ((Z true + Z false) y) -
        ideal (1/sqrt (sqrt r)) (d/v) (sqrt v) x y‖ ≤ exp (-(cutoff M)^2/(32*M)))
    (hsign : wrongMass (radius M) Z true + wrongMass (radius M) Z false ≤ 4*M)
    (hint : ∀ T : Bool → Op m,
      retainedLoss (radius M) Z (amplitudes T) true +
      retainedLoss (radius M) Z (amplitudes T) false ≤
        (∑ i, ‖(T true).toEuclideanLin (row X i)‖^2) +
        (∑ i, ‖(T false).toEuclideanLin (row Y i)‖^2)) :
    1 / size M < coherent X Y hw := by
  obtain ⟨hc,hq,hk,hk₁,hk₂,hc'⟩ := Transfer.parameters h hd hd' hv hv' hr hr'
  obtain ⟨hp,hs⟩ := tolerance_bounds h
  have hA : 0 ≤ radius M := (exp_pos _).le
  have hS : 2 ≤ size M := by
    unfold size
    have h₁ : 1 ≤ (cutoff M)^2 := one_le_pow₀ (cutoff_ge M)
    nlinarith [add_one_le_exp (100*M^2*(cutoff M)^2), mul_le_mul_of_nonneg_left h₁ (sq_nonneg M)]
  obtain ⟨T,hT,he'⟩ := coherent_test X Y s hw hS (by linarith : 2 ≤ 4*M) hw' he
  rw [effect_trace, effect_trace] at he'
  have hh := true_loss (by linarith : 1 ≤ M) (target_ge h) hc hq hk hk₂ hA
    (radius_length h hk₁) hp.le hs Z hZ (by rw [tolerance_sq]; exact hkern)
    (weighted_tolerance h hk₂ hc') (amplitudes T) (square_pair T hT) hsign (hint T)
  have hm : 1 < weight X Y * coherent X Y hw := by linarith [entropy_room h]
  exact lt_of_le_of_lt (one_div_le_one_div_of_le hw hw') ((div_lt_iff₀ hw).mpr (by linarith))

/-- Total retained mass in one of the two orthogonal sign summands. -/
def signMass (s : n → Bool) (b : Bool) (X : Matrix n m ℂ) : ℝ :=
  ∑ i, if s i = b then ‖row X i‖^2 else 0

omit [DecidableEq n] [DecidableEq m] in
lemma total_sign (s : n → Bool) (X : Matrix n m ℂ) :
    signMass s true X + signMass s false X = tr (retained X) := by
  rw [tr_sum, signMass, signMass, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [diagonal_norm]; cases s i <;> simp

omit [DecidableEq n] [DecidableEq m] in
lemma wrong_sign (s : n → Bool) (X Y : Matrix n m ℂ) :
    wrong (retained X) (retained Y) s = signMass s false X + signMass s true Y := by
  rw [wrong, signMass, signMass, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [diagonal_norm, diagonal_norm]; cases s i <;> simp

omit [DecidableEq n] [DecidableEq m] in
lemma mass_balance (s : n → Bool) (X Y : Matrix n m ℂ) :
    wrong (retained X) (retained Y) s =
      weight X Y - signMass s true X - signMass s false Y := by
  rw [weight, tr_add, ← total_sign s X, ← total_sign s Y, wrong_sign]
  ring

/-- Sampling each of the two signs on a bounded interval. -/
def sampled (R : ℝ) (b : Bool) (Z : ℝ → Vec m) :=
  ∫ t : ℝ in 0..R, ‖Z (point b t)‖^2

def observed (s : n → Bool) (b : Bool) (L : ℝ) (X : Matrix n m ℂ)
    (Z : ℝ → Vec m) : Prop :=
  ∀ T : Op m, sampled L b (fun t => T.toEuclideanLin (Z t)) ≤
    ∑ i, if s i = b then ‖T.toEuclideanLin (row X i)‖^2 else 0

omit [DecidableEq n] in
lemma observed_mass {s : n → Bool} {b : Bool} {L : ℝ} {X : Matrix n m ℂ} {Z : ℝ → Vec m}
    (hc : observed s b L X Z) : sampled L b Z ≤ signMass s b X := by
  have hi (u : Vec m) : (1 : Op m).toEuclideanLin u = u := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.one_mulVec]
  simpa only [hi, signMass] using hc 1

omit [DecidableEq n] in
lemma observed_loss {s : n → Bool} {b : Bool} {L : ℝ} {X : Matrix n m ℂ} {Z : ℝ → Vec m}
    (hc : observed s b L X Z) (T : Op m) :
    sampled L b (fun t => T.toEuclideanLin (Z t)) ≤
      ∑ i, ‖T.toEuclideanLin (row X i)‖^2 := by
  apply (hc T).trans
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact sq_nonneg _

/-- A finite receiver dominated from below on sign subintervals suffices.
The correct-sign mass bound only involves a bounded integral. -/
theorem finite_experiment {L : ℝ} {M d v r : ℝ}
    (h : 10000 ≤ M) (hd : 1/M ≤ d) (hd' : d ≤ M)
    (hv : 1/M ≤ v) (hv' : v ≤ M) (hr : 0 < r) (hr' : r ≤ 1)
    (X Y : Matrix n m ℂ) (s : n → Bool) (hw : 0 < weight X Y) (hw' : weight X Y ≤ size M)
    (Z : Bool → ℝ → Vec m) (hZ : ∀ b, Continuous (Z b))
    (hkern : ∀ x ∈ Icc (-(radius M)) (radius M), ∀ y ∈ Icc (-(radius M)) (radius M),
      ‖inner ℂ ((Z true + Z false) x) ((Z true + Z false) y) -
        ideal (1/sqrt (sqrt r)) (d/v) (sqrt v) x y‖ ≤ exp (-(cutoff M)^2/(32*M)))
    (hx : ∀ b, observed s b (radius M) X (Z true))
    (hy : ∀ b, observed s b (radius M) Y (Z false))
    (hx' : observed s true L X (Z true))
    (hy' : observed s false L Y (Z false))
    (hcorrect : weight X Y - sampled L true (Z true) - sampled L false (Z false) ≤ 4*M) :
    1 / size M < coherent X Y hw := by
  have he : wrong (retained X) (retained Y) s ≤ 4*M := by
    rw [mass_balance]
    linarith [observed_mass hx', observed_mass hy']
  apply matrix_gap h hd hd' hv hv' hr hr' X Y s hw hw' he Z hZ hkern
  · rw [wrong_sign, add_comm] at he
    exact (add_le_add (observed_mass (hy true)) (observed_mass (hx false))).trans he
  · intro T
    exact add_le_add (observed_loss (hx true) (T true)) (observed_loss (hy false) (T false))

end Variance.Experiment
end
