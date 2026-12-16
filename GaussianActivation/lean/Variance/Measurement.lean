module

public import Variance.Entropy

@[expose] public section

noncomputable section
namespace Variance.Measurement

open Matrix Entropy Set
open scoped ComplexOrder ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n] {A C : Op n}

/-- The affine denominator in the integral formula for the logarithm. -/
def line (a c t : ℝ) := (1-t)*a+t*c

def testValue (a c t : ℝ) := a * Real.log (line a c t)

def testRate (a c t : ℝ) := a*(c-a) / line a c t

def predict (p t : ℝ) := p / line p 1 t

def cost (a c p t : ℝ) := a * (Real.log (line p 1 t) + predict p t) +
  (c-a) * t * predict p t

def costRate (a c p t : ℝ) :=
  a * (t*(1-p)^2/(line p 1 t)^2) + (c-a) * (p^2/(line p 1 t)^2)

variable {a c p t : ℝ}

lemma line_pos (ha : 0 < a) (hc : 0 < c) (ht : t ∈ Icc (0:ℝ) 1) : 0 < line a c t := by
  rcases ht.1.eq_or_lt with h | h
  · simp [line, ← h, ha]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos h hc)

lemma line_deriv (a c t : ℝ) : HasDerivAt (line a c) (c-a) t := by
  have h := (((hasDerivAt_id' t).const_sub 1).mul_const a).add
    ((hasDerivAt_id' t).mul_const c)
  rw [show c-a = -1*a+1*c by ring]
  exact h

lemma test_deriv {w : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : c = 0 → a*w = 0)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun x => testValue a c x * w) (testRate a c t * w) t := by
  rcases ha.eq_or_lt with h | ha
  · simpa [testValue, testRate, ← h] using (hasDerivAt_const t (0:ℝ))
  rcases hc.eq_or_lt with h | hc
  · have hw := (mul_eq_zero.mp (hs h.symm)).resolve_left ha.ne'
    simpa [hw] using (hasDerivAt_const t (0:ℝ))
  have hh := ((((line_deriv a c t).log (line_pos ha hc ht).ne').const_mul a).mul_const w)
  rw [testRate, mul_div_assoc]
  exact hh

lemma cost_deriv (a c : ℝ) (hp : 0 < p) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (cost a c p) (costRate a c p t) t := by
  have h := line_deriv p 1 t
  have hd := (line_pos hp one_pos ht).ne'
  have hr := (hasDerivAt_const t p).div h hd
  have hh := (((h.log hd).add hr).const_mul a).add
    (((hasDerivAt_id' t).const_mul (c-a)).mul hr)
  have he : costRate a c p t =
      a * ((1-p) / line p 1 t + (0 * line p 1 t - p*(1-p)) / line p 1 t ^ 2) +
        ((c-a)*1 * (p / line p 1 t) + (c-a)*t * ((0 * line p 1 t - p*(1-p)) / line p 1 t ^ 2)) := by
    unfold costRate
    field_simp
    unfold line
    ring
  rw [he]
  exact hh

lemma cost_difference (a c : ℝ) (hp : 0 < p) :
    cost a c p 1 - cost a c p 0 = -a * Real.log p + c*p - a := by
  simp only [cost, predict, line, sub_self, zero_mul, one_mul, mul_one, zero_add, add_zero,
    sub_zero, Real.log_one, div_one, div_self hp.ne', mul_zero]
  ring

lemma cost_rate_eq (a c : ℝ) (hp : 0 < p) (ht : t ∈ Icc (0:ℝ) 1) :
    t * costRate a c p t = a - 2*a*predict p t +
      (1-t) * a * (predict p t)^2 + t * c * (predict p t)^2 := by
  have hd := (line_pos hp one_pos ht).ne'
  unfold costRate predict
  field_simp
  unfold line
  ring

/-- Variational estimate for a single pair of eigenvalues. -/
lemma test_rate_le (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : t ∈ Ioo (0:ℝ) 1) (z r : ℂ) :
    t * (testRate a c t * ‖z‖^2) ≤
      a * ‖z‖^2 - 2*a * (conj z * r).re + (1-t)*a*‖r‖^2 + t*c*‖r‖^2 := by
  rcases ha.eq_or_lt with hh | ha
  · rw [← hh]
    simp only [testRate, zero_mul, zero_div, mul_zero, sub_zero, zero_add]
    exact mul_nonneg (mul_nonneg ht.1.le hc) (sq_nonneg _)
  have hp : 0 < line a c t :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) ha) (mul_nonneg ht.1.le hc)
  rw [testRate, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hp]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have he := add_nonneg (sq_nonneg (line a c t * r.re - a*z.re))
    (sq_nonneg (line a c t * r.im - a*z.im))
  unfold line at he ⊢
  linarith only [he]

def changeBasis (hC : C.IsHermitian) (hA : A.IsHermitian) (T : Op n) :=
  (U hC)ᴴ * T * U hA

def objective (A C T : Op n) (t : ℝ) :=
  tr A - 2*tr (A*T) + (1-t)*tr (A*(Tᴴ*T)) + t*tr (C*(T*Tᴴ))

lemma diag_eval (hA : A.IsHermitian) (T : Op n) :
    tr (A*T) = tr (diag hA.eigenvalues * ((U hA)ᴴ * T * U hA)) := by
  calc
    _ = tr (spectral hA id * T) := by rw [spectral_id]
    _ = _ := by
      unfold spectral
      simp only [id_eq, Matrix.mul_assoc]
      rw [cycle (U hA)]
      simp only [Matrix.mul_assoc]

lemma diag_pair (d : n → ℝ) (X Y : Op n) :
    tr (diag d * (Xᴴ*Y)) = ∑ i, ∑ j, d j * (conj (X i j) * Y i j).re := by
  rw [diag_tr, Finset.sum_comm (f := fun i j => d j * (conj (X i j) * Y i j).re)]
  simp only [Matrix.mul_apply, Complex.re_sum, conjTranspose_apply, Complex.star_def, Finset.mul_sum]

lemma trace_pair (hC : C.IsHermitian) (hA : A.IsHermitian) (T : Op n) :
    tr (A*T) = ∑ i, ∑ j, hA.eigenvalues j *
       (conj (((U hC)ᴴ * U hA) i j) * changeBasis hC hA T i j).re := by
  rw [diag_eval hA, ← diag_pair _ ((U hC)ᴴ * U hA)]
  simp only [changeBasis, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, cancel_right]

lemma trace_right (hC : C.IsHermitian) (hA : A.IsHermitian) (T : Op n) :
    tr (A*(Tᴴ*T)) = ∑ i, ∑ j, hA.eigenvalues j * ‖changeBasis hC hA T i j‖^2 := by
  have he : (U hA)ᴴ * (Tᴴ*T) * U hA =
      (changeBasis hC hA T)ᴴ * changeBasis hC hA T := by
    simp only [changeBasis, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, cancel_right]
  rw [diag_eval hA, he, diag_pair]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma trace_left (hC : C.IsHermitian) (hA : A.IsHermitian) (T : Op n) :
    tr (C*(T*Tᴴ)) = ∑ i, ∑ j, hC.eigenvalues i * ‖changeBasis hC hA T i j‖^2 := by
  have h := trace_right hA hC Tᴴ
  have he : changeBasis hA hC Tᴴ = (changeBasis hC hA T)ᴴ := by
    simp only [changeBasis, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [he, conjTranspose_conjTranspose, conjTranspose_apply, norm_star] at h
  rw [h, Finset.sum_comm]

def source (hC : C.IsHermitian) (hA : A.IsHermitian) (t : ℝ) :=
  ∑ i, ∑ j, testValue (hA.eigenvalues j) (hC.eigenvalues i) t *
    ‖((U hC)ᴴ * U hA) i j‖^2

def sourceRate (hC : C.IsHermitian) (hA : A.IsHermitian) (t : ℝ) :=
  ∑ i, ∑ j, testRate (hA.eigenvalues j) (hC.eigenvalues i) t *
    ‖((U hC)ᴴ * U hA) i j‖^2

lemma source_deriv (hC : C.PosSemidef) (hA : A.PosSemidef) (hle : (C-A).PosSemidef)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (source hC.1 hA.1) (sourceRate hC.1 hA.1 t) t := by
  unfold source sourceRate
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact test_deriv (hA.eigenvalues_nonneg j) (hC.eigenvalues_nonneg i)
    (support hC.1 hA hle i j) ht

lemma source_diff (hC : C.IsHermitian) (hA : A.IsHermitian) :
    source hC hA 1 - source hC hA 0 =
      tr (A * spectral hC Real.log) + entropy hA := by
  have ht : source hC hA 1 = tr (A * spectral hC Real.log) := by
    rw [tr_cross hC hA]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [testValue, line, sub_self, zero_mul, zero_add, one_mul]
    ring
  have h0 : source hC hA 0 = -entropy hA := by
    rw [energy_cross hC hA]
    simp [source, testValue, line]
  rw [ht,h0,sub_neg_eq_add]

lemma objective_eq (hC : C.IsHermitian) (hA : A.IsHermitian) (T : Op n) (t : ℝ) :
    objective A C T t =
      ∑ i, ∑ j, (hA.eigenvalues j * ‖((U hC)ᴴ * U hA) i j‖^2 -
        2 * hA.eigenvalues j *
          (conj (((U hC)ᴴ * U hA) i j) * changeBasis hC hA T i j).re +
        (1-t) * hA.eigenvalues j * ‖changeBasis hC hA T i j‖^2 +
        t * hC.eigenvalues i * ‖changeBasis hC hA T i j‖^2) := by
  rw [objective, tr_self_cross hC hA, trace_pair hC hA T, trace_right hC hA, trace_left hC hA]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, mul_assoc]

theorem major (hC : C.PosSemidef) (hA : A.PosSemidef) (T : Op n)
    (ht : t ∈ Ioo (0:ℝ) 1) : t * sourceRate hC.1 hA.1 t ≤ objective A C T t := by
  rw [sourceRate, objective_eq hC.1 hA.1]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    test_rate_le (hA.eigenvalues_nonneg j) (hC.eigenvalues_nonneg i) ht _ _

/-- Compare primitives, requiring the slope order only on the open interval. -/
lemma compare {f g df dg : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (df x) x)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt g (dg x) x)
    (hle : ∀ x ∈ Ioo (0:ℝ) 1, x * df x ≤ x * dg x) :
    f 1 - f 0 ≤ g 1 - g 0 := by
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt (g-f) (dg x-df x) x :=
    (hg x hx).sub (hf x hx)
  have h : MonotoneOn (g-f) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    rw [interior_Icc] at hx
    exact sub_nonneg.mpr (le_of_mul_le_mul_left (hle x hx) hx.1)
  have hh := h (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [Pi.sub_apply] at hh
  linarith

lemma diag_prod (d : n → ℝ) : Entropy.diag d * Entropy.diag d =
    Entropy.diag (fun i => d i ^ 2) := by
  simp only [Entropy.diag, diagonal_mul_diagonal, Complex.ofReal_mul, sq]

lemma objective_diag (A C : Op n) (p : n → ℝ) (hp : ∀ i, 0 < p i) (ht : t ∈ Icc (0:ℝ) 1) :
    objective A C (Entropy.diag (fun i => predict (p i) t)) t =
      t * ∑ i, costRate (A i i).re (C i i).re (p i) t := by
  rw [objective, diag_star, diag_prod, cycle A, cycle A, cycle C, tr_sum A,
    diag_tr, diag_tr, diag_tr]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [cost_rate_eq _ _ (hp i) ht]
  ring

/-- An arbitrary positive prediction in a fixed orthonormal measurement basis. -/
theorem measurement_one (hC : C.PosSemidef) (hA : A.PosSemidef) (hle : (C-A).PosSemidef)
    (p : n → ℝ) (hp : ∀ i, 0 < p i) :
    tr (A * spectral hC.1 Real.log) + entropy hA.1 ≤
      ∑ i, (-(A i i).re * Real.log (p i) + (C i i).re * p i - (A i i).re) := by
  let f := fun t => ∑ i, cost (A i i).re (C i i).re (p i) t
  let g := fun t => ∑ i, costRate (A i i).re (C i i).re (p i) t
  have hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t := by
    intro t ht
    exact HasDerivAt.fun_sum fun i _ => cost_deriv _ _ (hp i) ht
  have hs (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : t * sourceRate hC.1 hA.1 t ≤ t * g t := by
    unfold g
    rw [← objective_diag A C p hp (Ioo_subset_Icc_self ht)]
    exact major hC hA _ ht
  have h := compare (fun t ht => source_deriv hC hA hle ht) hg hs
  rw [source_diff] at h
  refine h.trans_eq ?_
  unfold f
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => cost_difference _ _ (hp i)

variable {B : Op n}

theorem measurement_pair (hA : A.PosSemidef) (hB : B.PosSemidef)
    (p q : n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hs : ∀ i, p i + q i = 1) :
    uncertainty hA hB ≤ ∑ i, (-(A i i).re * Real.log (p i) - (B i i).re * Real.log (q i)) := by
  have h₁ := measurement_one (hA.add hB) hA (by rw [add_sub_cancel_left]; exact hB) p hp
  have h₂ := measurement_one (hA.add hB) hB (by rw [add_sub_cancel_right]; exact hA) q hq
  have h := add_le_add h₁ h₂
  have he := energy (hA.add hB).1
  rw [Matrix.add_mul, tr_add] at he
  rw [← Finset.sum_add_distrib] at h
  have eq : ∀ i, (A+B) i i = A i i+B i i := fun _ => rfl
  unfold uncertainty
  refine le_trans (by linarith only [he] :
    _ ≤ (tr (A*spectral (hA.add hB).1 Real.log) + entropy hA.1) +
    (tr (B*spectral (hA.add hB).1 Real.log) + entropy hB.1)) ?_
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  simp only [eq, Complex.add_re]
  linarith only [congrArg (fun x => ((A i i).re + (B i i).re) * x) (hs i)]

def wrong (A B : Op n) (s : n → Bool) : ℝ :=
  ∑ i, if s i then (B i i).re else (A i i).re

/-- Cross entropy for arbitrary dichotomies of the retained basis. -/
theorem sign_test (hA : A.PosSemidef) (hB : B.PosSemidef) (s : n → Bool)
    (hp : 0 < p) (hp' : p < 1) :
    uncertainty hA hB ≤ -(tr (A+B)-wrong A B s)*Real.log (1-p) - wrong A B s * Real.log p := by
  let x := fun i => if s i then 1-p else p
  let y := fun i => if s i then p else 1-p
  have hx (i : n) : 0 < x i := by unfold x; split <;> linarith
  have hy (i : n) : 0 < y i := by unfold y; split <;> linarith
  have hxy (i : n) : x i + y i = 1 := by unfold x y; split <;> ring
  refine (measurement_pair hA hB x y hx hy hxy).trans_eq ?_
  rw [tr_sum, wrong, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.add_apply, Complex.add_re, x, y]
  split <;> ring

omit [DecidableEq n] in
lemma wrong_range (hA : A.PosSemidef) (hB : B.PosSemidef) (s : n → Bool) :
    0 ≤ wrong A B s ∧ wrong A B s ≤ tr (A+B) := by
  have ha (i : n) := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1
  have hb (i : n) := (Complex.nonneg_iff.mp (hB.diag_nonneg (i := i))).1
  rw [tr_sum, wrong]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    split
    · exact hb _
    · exact ha _
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.add_apply, Complex.add_re]
    split <;> linarith [ha i, hb i]

lemma confidence {S : ℝ} (hs : 2 ≤ S) :
    -Real.log (1-S⁻¹) ≤ (S-1)⁻¹ := by
  have hp : 0 < S := by linarith
  have hh : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith : 1 < S)
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr hh))
  rw [Real.log_inv] at h
  refine h.trans_eq ?_
  have hu : S-1 ≠ 0 := by linarith
  have hx : 1-S⁻¹ ≠ 0 := by linarith
  field_simp
  ring

theorem receiver_bound {S H : ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (s : n → Bool)
    (hs : 2 ≤ S) (hh : 2 ≤ H) (hw : tr (A+B) ≤ S) (he : wrong A B s ≤ H) :
    uncertainty hA hB ≤ H*(1 + Real.log S) := by
  have hp : 0 < S := by linarith
  have h := sign_test hA hB s (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ (by linarith))
  rw [Real.log_inv] at h
  obtain ⟨h₁,h₂⟩ := wrong_range hA hB s
  have hu : S*(S-1)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have hb := mul_le_mul (by linarith : tr (A+B) - wrong A B s ≤ S)
    (confidence hs) (by
      apply neg_nonneg.mpr
      exact Real.log_nonpos (by linarith [inv_lt_one_of_one_lt₀ (by linarith : 1 < S)])
        (by linarith [inv_pos.mpr hp])) hp.le
  linarith [mul_le_mul_of_nonneg_right he (Real.log_nonneg (by linarith : 1 ≤ S))]

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The two actual partial traces, including their common normalization.
The returned test is one projective discarded-system measurement. -/
theorem coherent_test {S H : ℝ} (X Y : Matrix n m ℂ) (s : n → Bool) (hw : 0 < weight X Y)
    (hs : 2 ≤ S) (hh : 2 ≤ H) (hw' : weight X Y ≤ S)
    (he : wrong (retained X) (retained Y) s ≤ H) :
    ∃ T : Bool → Op m, (T true)ᴴ * T true + (T false)ᴴ * T false = 1 ∧
      tr (T true * discarded X * (T true)ᴴ) + tr (T false * discarded Y * (T false)ᴴ)
      - H * (1 + Real.log S) ≤ weight X Y * coherent X Y hw := by
  obtain ⟨T,hT,hv⟩ := discarded_test (discarded_psd X) (discarded_psd Y)
  have h := receiver_bound (retained_psd X) (retained_psd Y) s hs hh hw' he
  refine ⟨T,hT,?_⟩
  rw [cancellation]
  exact sub_le_sub hv h

end Variance.Measurement
end
