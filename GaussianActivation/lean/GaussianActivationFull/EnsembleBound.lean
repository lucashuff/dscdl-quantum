module

public import GaussianActivationFull.FiniteParameters

@[expose] public section
noncomputable section

namespace GaussianActivation.Truncation
open Matrix Variance.Entropy Real Filter
open scoped ComplexOrder ComplexConjugate InnerProductSpace Topology

variable {A B D I : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D]
    {M N : Mat A}

lemma cost_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    negMulLog x + x ≤ negMulLog y + y := by
  rcases hx.eq_or_lt with rfl | hp
  · simp only [negMulLog_zero,add_zero]
    exact add_nonneg (negMulLog_nonneg h hy) h
  have hp' := hp.trans_le h
  have ha := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp' hp)) hp.le
  rw [log_div hp'.ne' hp.ne',mul_sub x (y/x),mul_div_cancel₀ _ hp.ne'] at ha
  rw [negMulLog_eq_neg]
  nlinarith only [ha, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (log_nonpos hp'.le hy)]

theorem subadditive (hM : M.PosSemidef) (hN : N.PosSemidef) :
    entropy (hM.add hN).1 ≤ entropy hM.1 + entropy hN.1 := by
  have ha := trace_log_order (hM.add hN) hM (by rwa [add_sub_cancel_left])
  have hb := trace_log_order (hM.add hN) hN (by rwa [add_sub_cancel_right])
  have he := energy (hM.add hN).1
  rw [Matrix.add_mul,tr_add] at he
  linarith only [ha,hb,he]

lemma entropy_diag (a : A → ℝ) (h : (Variance.Entropy.diag a).IsHermitian) :
    entropy h = ∑ i, negMulLog (a i) := by
  rw [entropy_diagonalize h a 1 (by simp) (by simp)]
  simp only [negMulLog_eq_neg,Finset.sum_neg_distrib]

def outer (v : A → ℂ) := vecMulVec v (star v)

omit [DecidableEq A] in
lemma outer_psd (v : A → ℂ) : (outer v).PosSemidef :=
  posSemidef_vecMulVec_self_star _

omit [DecidableEq A] in
lemma tr_outer (v : A → ℂ) : tr (outer v) = ∑ i, ‖v i‖^2 := by
  simp only [tr_sum,outer,vecMulVec_apply,Pi.star_apply,Complex.star_def,
    Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma entropy_outer (v : A → ℂ) :
    entropy (outer_psd v).1 = negMulLog (tr (outer v)) := by
  let X : Matrix A Unit ℂ := .of fun i _ => v i
  have hh : X * Xᴴ = outer v := by ext; simp [X,mul_apply,outer,vecMulVec_apply]
  let a : Unit → ℝ := fun _ => tr (outer v)
  have ha : Xᴴ * X = Variance.Entropy.diag a := by
    ext i j
    simp only [mul_apply,conjTranspose_apply,X,of_apply,Variance.Entropy.diag,
      Subsingleton.elim i j,diagonal_apply_eq,a,tr_outer,Complex.ofReal_sum,
      Complex.ofReal_pow,Complex.star_def,Complex.conj_mul']
  have hd : (Variance.Entropy.diag a).IsHermitian := diag_star _
  refine (Variance.States.entropy_eq _ (posSemidef_self_mul_conjTranspose X).1 hh.symm).trans ?_
  rw [rectangular X Xᴴ _ (posSemidef_conjTranspose_mul_self X).1,
    Variance.States.entropy_eq _ hd ha,entropy_diag]
  simp [a]

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Matrix Variance.Entropy Real Filter
open scoped ComplexOrder ComplexConjugate InnerProductSpace Topology

variable {A B D I : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D]
    {M N : Mat A}

omit [DecidableEq A] in
lemma sum_form {T : I → Mat A} (h : ∀ i j, HasSum (fun k => T k i j) (M i j)) (v : A → ℂ) :
    HasSum (fun k => star v ⬝ᵥ T k *ᵥ v) (star v ⬝ᵥ M *ᵥ v) := by
  simp only [dotProduct,mulVec]
  refine hasSum_sum fun i _ => HasSum.mul_left _ ?_
  exact hasSum_sum fun j _ => (h i j).mul_right _

omit [DecidableEq A] in
lemma sum_trace {T : I → Mat A} (h : ∀ i j, HasSum (fun k => T k i j) (M i j)) :
    HasSum (fun k => tr (T k)) (tr M) := by
  simp only [tr_sum]
  exact hasSum_sum fun i _ => Complex.reCLM.hasSum (h i i)

omit [DecidableEq A] in
lemma sum_energy {T : I → Mat A} (h : ∀ i j, HasSum (fun k => T k i j) (M i j)) (Z : Mat A) :
    HasSum (fun k => tr (T k * Z)) (tr (M * Z)) :=
  sum_trace fun i _ => hasSum_sum fun k _ => (h i k).mul_right _

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Matrix Variance.Entropy Real Filter
open scoped ComplexOrder ComplexConjugate InnerProductSpace Topology

variable {A B D I : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D]
    {M N : Mat A}

omit [DecidableEq A] in
lemma ensemble_order (hM : M.PosSemidef) {v : I → A → ℂ}
    (h : ∀ i j, HasSum (fun k => outer (v k) i j) (M i j)) (k : I) :
    (M - outer (v k)).PosSemidef := by
  classical
  apply PosSemidef.of_dotProduct_mulVec_nonneg (hM.1.sub (outer_psd (v k)).1)
  intro x
  rw [sub_mulVec,dotProduct_sub,sub_nonneg]
  apply hasSum_le _ (hasSum_ite_eq k _) (sum_form h x)
  intro l
  split
  · subst l; exact le_rfl
  · exact (outer_psd _).dotProduct_mulVec_nonneg _

theorem ensemble_budget (hM : M.PosSemidef) {v : I → A → ℂ}
    (h : ∀ i j, HasSum (fun k => outer (v k) i j) (M i j)) {p : I → ℝ}
    (ht : ∀ k, tr (outer (v k)) ≤ p k) (hp : ∀ k, p k ≤ 1)
    {s r : ℝ} (hs : HasSum (fun k => negMulLog (p k)) s) (hr : HasSum p r) :
    entropy hM.1 + tr M ≤ s + r := by
  have he := (sum_energy h (spectral hM.1 Real.log)).neg.add (sum_trace h)
  rw [energy hM.1,neg_neg] at he
  apply hasSum_le _ he (hs.add hr)
  intro k
  have hk := outer_psd (v k)
  have ht' := trace_log_order hM hk (ensemble_order hM h k)
  rw [entropy_outer] at ht'
  linarith only [ht',cost_mono (Variance.Entropy.nonneg hk) (ht k) (hp k)]


open scoped MatrixOrder in
lemma diagonal_upper (hM : M.PosSemidef) (hm : tr M ≤ 1) :
    entropy hM.1 ≤ ∑ i, negMulLog (M i i).re := by
  let X := CFC.sqrt M
  have ha : Xᴴ = X := (CFC.sqrt_nonneg M).posSemidef.isHermitian.eq
  have hX : M = Xᴴ * X := by rw [ha]; exact (CFC.sqrt_mul_sqrt_self _ hM.nonneg).symm
  have hX' : M = X * Xᴴ := by rw [ha]; exact (CFC.sqrt_mul_sqrt_self _ hM.nonneg).symm
  let v (k i : A) := X i k
  have hv (k : A) : tr (outer (v k)) = (M k k).re := by
    simp only [tr_outer,v]
    rw [hX,Matrix.mul_apply,Complex.re_sum]
    simp only [conjTranspose_apply,Complex.star_def,Complex.conj_mul',
      ← Complex.ofReal_pow,Complex.ofReal_re]
  have he (i j : A) : HasSum (fun k => outer (v k) i j) (M i j) := by
    rw [hX',Matrix.mul_apply]
    simpa only [outer,v,vecMulVec_apply,Pi.star_apply,conjTranspose_apply]
      using hasSum_fintype (fun k => X i k*star (X j k))
  have ht (k : A) : (M k k).re ≤ 1 := by
    rw [tr_sum] at hm
    exact (Finset.single_le_sum (fun i _ => (Complex.nonneg_iff.mp (show 0 ≤ M i i from hM.diag_nonneg)).1)
      (Finset.mem_univ k)).trans hm
  have hs := ensemble_budget hM he (fun k => (hv k).le) ht (hasSum_fintype _) (hasSum_fintype _)
  rw [← tr_sum] at hs
  exact le_of_add_le_add_right hs

end GaussianActivation.Truncation

end
