module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Variance.Entropy

open Matrix
open scoped ComplexOrder ComplexConjugate

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  {A B C K : Matrix n n ℂ}

abbrev Op (n : Type*) := Matrix n n ℂ

/-- Real trace, used for quadratic forms and probability weights. -/
def tr (A : Op n) := A.trace.re

def entropy {A : Op n} (hA : A.IsHermitian) : ℝ :=
  -∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i)

def diag (a : n → ℝ) := Matrix.diagonal (fun i => (a i : ℂ))

abbrev U {A : Op n} (hA : A.IsHermitian) : Op n := hA.eigenvectorUnitary

def spectral {A : Op n} (hA : A.IsHermitian) (f : ℝ → ℝ) : Op n :=
  U hA * diag (fun i => f (hA.eigenvalues i)) * (U hA)ᴴ

section
omit [DecidableEq n] [DecidableEq m]
lemma tr_sum (X : Op n) : tr X = ∑ i, (X i i).re := by
  simp only [tr, trace, Matrix.diag_apply, Complex.re_sum]

lemma tr_add (X Y : Op n) : tr (X + Y) = tr X + tr Y := by
  simp only [tr, trace_add, Complex.add_re]

lemma tr_sub (X Y : Op n) : tr (X - Y) = tr X - tr Y := by
  simp only [tr, trace_sub, Complex.sub_re]

lemma cycle (X : Matrix n m ℂ) (Y : Matrix m n ℂ) : tr (X*Y) = tr (Y*X) := by
  rw [tr, tr, trace_mul_comm]

lemma tr_adj (X : Op n) : tr Xᴴ = tr X := by
  simp [tr]

lemma nonneg (hA : A.PosSemidef) : 0 ≤ tr A :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

end

lemma diagonal_sum (a : n → ℝ) : tr (diag a) = ∑ i, a i := by
  simp [tr_sum, diag]

lemma unit_left (hA : A.IsHermitian) : (U hA)ᴴ * U hA = 1 :=
  hA.eigenvectorUnitary.property.1

lemma unit_right (hA : A.IsHermitian) : U hA * (U hA)ᴴ = 1 :=
  hA.eigenvectorUnitary.property.2

omit [Fintype m] [DecidableEq m] in
lemma cancel_left (hA : A.IsHermitian) (X : Matrix n m ℂ) : (U hA)ᴴ * (U hA * X) = X := by
  rw [← Matrix.mul_assoc, unit_left, Matrix.one_mul]

omit [Fintype m] [DecidableEq m] in
lemma cancel_right (hA : A.IsHermitian) (X : Matrix n m ℂ) : U hA * ((U hA)ᴴ * X) = X := by
  rw [← Matrix.mul_assoc, unit_right, Matrix.one_mul]

lemma spectral_id (hA : A.IsHermitian) : spectral hA id = A := by
  exact hA.spectral_theorem.symm

lemma spectral_mul (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    spectral hA f * spectral hA g = spectral hA (fun x => f x * g x) := by
  unfold spectral
  simp only [Matrix.mul_assoc, cancel_left]
  rw [← Matrix.mul_assoc (diag _) (diag _)]
  simp only [diag, diagonal_mul_diagonal, Complex.ofReal_mul]

lemma spectral_tr (hA : A.IsHermitian) (f : ℝ → ℝ) :
    tr (spectral hA f) = ∑ i, f (hA.eigenvalues i) := by
  unfold spectral
  rw [cycle, ← Matrix.mul_assoc, unit_left, Matrix.one_mul, diagonal_sum]

lemma tr_eig (hA : A.IsHermitian) : tr A = ∑ i, hA.eigenvalues i := by
  exact (congrArg tr (spectral_id hA)).symm.trans (spectral_tr hA id)

lemma diag_tr (a : n → ℝ) (X : Op n) : tr (diag a * X) = ∑ i, a i * (X i i).re := by
  simp only [tr_sum, diag, diagonal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

omit [Fintype m] [DecidableEq m] in
lemma diag_entry (a : n → ℝ) (X : Matrix m n ℂ) (i : m) :
    (X * diag a * Xᴴ) i i = (↑(∑ j, a j * ‖X i j‖^2) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag, mul_diagonal, conjTranspose_apply, Complex.star_def,
    Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  ring

lemma trace_overlap (a : m → ℝ) (b : n → ℝ) (X : Matrix m n ℂ) :
    tr (diag a * X * diag b * Xᴴ) = ∑ i, ∑ j, a i * b j * ‖X i j‖^2 := by
  rw [Matrix.mul_assoc (diag a * X), Matrix.mul_assoc, ← Matrix.mul_assoc X, diag_tr]
  simp only [diag_entry, Complex.ofReal_re, Finset.mul_sum, mul_assoc]

lemma spectral_overlap (hA : A.IsHermitian) (hB : B.IsHermitian) (f g : ℝ → ℝ) :
    tr (spectral hA f * spectral hB g) = ∑ i, ∑ j,
      f (hA.eigenvalues i) * g (hB.eigenvalues j) * ‖((U hA)ᴴ * U hB) i j‖^2 := by
  unfold spectral
  rw [Matrix.mul_assoc (U hA) (diag _), Matrix.mul_assoc (U hA), cycle,
    ← trace_overlap _ _ ((U hA)ᴴ * U hB), conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

omit [Fintype n] in
lemma diag_star (a : n → ℝ) : (diag a)ᴴ = diag a := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [diag]
  · simp [diag, h, Ne.symm h]

lemma spectral_adj (hA : A.IsHermitian) (f : ℝ → ℝ) : (spectral hA f)ᴴ = spectral hA f := by
  simp only [spectral, conjTranspose_mul, diag_star, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma spectral_pos (hA : A.IsHermitian) (f : ℝ → ℝ) (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) :
    (spectral hA f).PosSemidef := by
  refine PosSemidef.mul_mul_conjTranspose_same ?_ _
  rw [diag, posSemidef_diagonal_iff]
  intro i
  exact Complex.nonneg_iff.mpr ⟨hf i,rfl⟩

lemma spectral_one (hA : A.IsHermitian) : spectral hA (fun _ => 1) = 1 := by
  have he : diag (fun _ : n => 1) = 1 := by
    simp [diag, Matrix.diagonal_one]
  rw [spectral, he, Matrix.mul_one, unit_right]

lemma spectral_sub (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    spectral hA f - spectral hA g = spectral hA (fun x => f x - g x) := by
  simp only [spectral, diag, Complex.ofReal_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

lemma spectral_trace_left (hA : A.IsHermitian) (hB : B.IsHermitian) (g : ℝ → ℝ) :
    tr (spectral hB g) =
    ∑ i, ∑ j, g (hB.eigenvalues j) * ‖((U hA)ᴴ * U hB) i j‖^2 := by
  simpa only [spectral_one, Matrix.one_mul, one_mul] using spectral_overlap hA hB (fun _ => 1) g

lemma spectral_trace_right (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    tr (spectral hA f) =
    ∑ i, ∑ j, f (hA.eigenvalues i) * ‖((U hA)ᴴ * U hB) i j‖^2 := by
  simpa only [spectral_one, Matrix.mul_one, mul_one] using spectral_overlap hA hB f (fun _ => 1)

lemma eig_measure (hK : K.IsHermitian) (hA : A.IsHermitian) (i : n) :
    ((U hK)ᴴ * A * U hK) i i =
      (↑(∑ j, hA.eigenvalues j * ‖((U hK)ᴴ * U hA) i j‖^2) : ℂ) := by
  rw [← diag_entry _ ((U hK)ᴴ * U hA), conjTranspose_mul, conjTranspose_conjTranspose]
  have he : (U hK)ᴴ * A * U hK = (U hK)ᴴ * spectral hA id * U hK :=
    congrArg (fun X => (U hK)ᴴ * X * U hK) (spectral_id hA).symm
  rw [he]
  simp only [spectral, id_eq, Matrix.mul_assoc]

lemma eig_rotate (hK : K.IsHermitian) :
    (U hK)ᴴ * K * U hK = diag hK.eigenvalues := by
  calc
    _ = (U hK)ᴴ * spectral hK id * U hK :=
      congrArg (fun X => (U hK)ᴴ * X * U hK) (spectral_id hK).symm
    _ = _ := by simp only [spectral, id_eq, Matrix.mul_assoc, unit_left, cancel_left,
                            Matrix.mul_one]

lemma support (hK : K.IsHermitian) (hA : A.PosSemidef) (hle : (K-A).PosSemidef)
    (i j : n) (hi : hK.eigenvalues i = 0) :
    hA.1.eigenvalues j * ‖((U hK)ᴴ * U hA.1) i j‖^2 = 0 := by
  have h := (Complex.nonneg_iff.mp
    ((hle.conjTranspose_mul_mul_same (U hK)).diag_nonneg (i := i))).1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, eig_rotate hK, eig_measure hK hA.1,
    diag, diagonal_apply_eq, hi, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h
  have hp (j : n) : 0 ≤ hA.1.eigenvalues j * ‖((U hK)ᴴ * U hA.1) i j‖^2 :=
    mul_nonneg (hA.eigenvalues_nonneg j) (sq_nonneg _)
  exact le_antisymm ((Finset.single_le_sum (fun q _ => hp q) (Finset.mem_univ j)).trans
    (by linarith)) (hp j)

open Real in
lemma energy (hA : A.IsHermitian) :
    tr (A * spectral hA log) = - entropy hA := by
  calc
    _ = tr (spectral hA id * spectral hA log) := by rw [spectral_id]
    _ = _ := by rw [spectral_mul, spectral_tr, entropy, neg_neg]; rfl

lemma tr_cross (hK : K.IsHermitian) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    tr (A * spectral hK f) = ∑ i, ∑ j,
      f (hK.eigenvalues i) * hA.eigenvalues j * ‖((U hK)ᴴ * U hA) i j‖^2 := by
  rw [cycle]
  simpa only [spectral_id, id_eq] using spectral_overlap hK hA f id

lemma energy_cross (hK : K.IsHermitian) (hA : A.IsHermitian) :
    -entropy hA = ∑ i, ∑ j, hA.eigenvalues j * Real.log (hA.eigenvalues j) *
      ‖((U hK)ᴴ * U hA) i j‖^2 := by
  rw [← spectral_trace_left hK hA (fun x => x * Real.log x), spectral_tr, entropy, neg_neg]

lemma tr_self_cross (hK : K.IsHermitian) (hA : A.IsHermitian) :
    tr A = ∑ i, ∑ j, hA.eigenvalues j * ‖((U hK)ᴴ * U hA) i j‖^2 := by
  simpa only [spectral_id, id_eq] using spectral_trace_left hK hA id

lemma tr_self_other (hK : K.IsHermitian) (hA : A.IsHermitian) :
    tr K = ∑ i, ∑ j, hK.eigenvalues i * ‖((U hK)ᴴ * U hA) i j‖^2 := by
  simpa only [spectral_id, id_eq] using spectral_trace_right hK hA id

/-- Trace formula for arbitrary real functions of the two spectra. -/
lemma cross_square (hK : K.IsHermitian) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    tr (A * spectral hK f * A) =
      ∑ i, ∑ j, f (hK.eigenvalues i) * (hA.eigenvalues j * hA.eigenvalues j) *
        ‖((U hK)ᴴ * U hA) i j‖^2 := by
  calc
    _ = tr (spectral hK f * (A*A)) := by rw [Matrix.mul_assoc, cycle, Matrix.mul_assoc]
    _ = tr (spectral hK f * (spectral hA id * spectral hA id)) := by rw [spectral_id]
    _ = _ := by rw [spectral_mul, spectral_overlap]; rfl

lemma pinv (hK : K.IsHermitian) :
    spectral hK Inv.inv * K * spectral hK Inv.inv = spectral hK Inv.inv := by
  calc
    _ = spectral hK Inv.inv * spectral hK id * spectral hK Inv.inv := by rw [spectral_id]
    _ = _ := by
      rw [spectral_mul, spectral_mul]
      congr 1
      funext x
      by_cases h : x = 0
      · simp [h]
      · simp [h]

lemma trace_pos_inverse (hK : K.IsHermitian) (hA : A.PosSemidef) (hle : (K-A).PosSemidef) :
    tr (A * spectral hK Inv.inv * A) ≤ tr A := by
  let T := spectral hK Inv.inv * A
  have hp := nonneg ((hA.conjTranspose_mul_mul_same (1-T)).add
    (hle.conjTranspose_mul_mul_same T))
  have he : (1-T)ᴴ * A * (1-T) + Tᴴ * (K-A) * T = A - A * spectral hK Inv.inv * A := by
    rw [conjTranspose_sub, conjTranspose_one]
    have h₁ : Tᴴ * A = A*T := by
      unfold T
      rw [conjTranspose_mul, hA.1.eq, spectral_adj, Matrix.mul_assoc]
    have h₂ : Tᴴ * K * T = A*T := by
      unfold T
      rw [conjTranspose_mul, hA.1.eq, spectral_adj]
      calc
        _ = A * (spectral hK Inv.inv * K * spectral hK Inv.inv) * A :=
          by simp only [Matrix.mul_assoc]
        _ = _ := by rw [pinv, Matrix.mul_assoc]
    have h₃ : (1-Tᴴ) * A * (1-T) + Tᴴ * (K-A) * T =
        A - Tᴴ * A - A*T + Tᴴ*K*T := by noncomm_ring
    rw [h₃, h₁, h₂, sub_add_cancel, Matrix.mul_assoc A]
  rw [he, tr_sub] at hp
  exact sub_nonneg.mp hp

private lemma upper_scalar {a k w : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hw : 0 ≤ w)
    (hs : k = 0 → a*w = 0) :
    a * Real.log a * w - Real.log k * a * w ≤ k⁻¹ * (a*a) * w - a*w := by
  rcases eq_or_lt_of_le ha with h | ha
  · simp [← h]
  rcases eq_or_lt_of_le hk with h | hk
  · have hw₀ := (mul_eq_zero.mp (hs h.symm)).resolve_left ha.ne'
    simp [hw₀]
  have h := Real.log_le_sub_one_of_pos (div_pos ha hk)
  rw [Real.log_div ha.ne' hk.ne', div_eq_mul_inv] at h
  linarith [mul_le_mul_of_nonneg_right h (mul_nonneg ha.le hw)]

private lemma lower_scalar {a k w : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hw : 0 ≤ w)
    (hs : k = 0 → a*w = 0) :
    a*w - k*w ≤ a * Real.log a * w - Real.log k * a * w := by
  rcases eq_or_lt_of_le ha with h | ha
  · rw [← h]
    linarith [mul_nonneg hk hw]
  rcases eq_or_lt_of_le hk with h | hk
  · have hw₀ := (mul_eq_zero.mp (hs h.symm)).resolve_left ha.ne'
    simp [hw₀]
  have h := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos hk ha)) ha.le
  rw [Real.log_div hk.ne' ha.ne', sub_mul, sub_mul, div_mul_cancel₀ _ ha.ne'] at h
  linarith [mul_le_mul_of_nonneg_right h hw]

/-- The logarithm of a dominating matrix, tested against the dominated state.
All zero eigenvalues are treated on their actual supports. -/
theorem trace_log_order (hK : K.PosSemidef) (hA : A.PosSemidef)
    (hle : (K-A).PosSemidef) : -entropy hA.1 ≤ tr (A * spectral hK.1 Real.log) := by
  have hh : -entropy hA.1 - tr (A * spectral hK.1 Real.log) ≤
      tr (A * spectral hK.1 Inv.inv * A) - tr A := by
    rw [energy_cross hK.1, tr_cross hK.1 hA.1, cross_square hK.1 hA.1, tr_self_cross hK.1 hA.1]
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      upper_scalar (hA.eigenvalues_nonneg j) (hK.eigenvalues_nonneg i) (sq_nonneg _)
        (support hK.1 hA hle i j)
  exact sub_nonpos.mp (hh.trans (sub_nonpos.mpr (trace_pos_inverse hK.1 hA hle)))

/-- Klein's trace inequality when the first matrix is supported in the second. -/
theorem klein (hK : K.PosSemidef) (hA : A.PosSemidef)
    (hs : ∀ i j, hK.1.eigenvalues i = 0 →
      hA.1.eigenvalues j * ‖((U hK.1)ᴴ * U hA.1) i j‖^2 = 0) :
    tr A - tr K ≤ -entropy hA.1 - tr (A * spectral hK.1 Real.log) := by
  rw [energy_cross hK.1, tr_cross hK.1 hA.1, tr_self_cross hK.1 hA.1, tr_self_other hK.1 hA.1]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    lower_scalar (hA.eigenvalues_nonneg j) (hK.eigenvalues_nonneg i) (sq_nonneg _) (hs i j)

def uncertainty (hA : A.PosSemidef) (hB : B.PosSemidef) :=
  entropy hA.1 + entropy hB.1 - entropy (hA.add hB).1

/-- A trace lower bound for the unnormalized binary conditional entropy. -/
theorem uncertainty_lower (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hK : K.PosSemidef) (h₁ : (K-A).PosSemidef) (h₂ : (K-B).PosSemidef) :
    tr (A+B) - tr K ≤ uncertainty hA hB := by
  have hs : ∀ i j, hK.1.eigenvalues i = 0 →
      (hA.add hB).1.eigenvalues j * ‖((U hK.1)ᴴ * U (hA.add hB).1) i j‖^2 = 0 := by
    intro i j hi
    have hm := (h₁.add h₂).conjTranspose_mul_mul_same (U hK.1)
    have hc := (Complex.nonneg_iff.mp (hm.diag_nonneg (i := i))).1
    rw [show K-A+(K-B)=K+K-(A+B) by abel, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.sub_apply, Matrix.add_apply, eig_rotate hK.1, eig_measure hK.1 (hA.add hB).1,
      diag, diagonal_apply_eq, hi, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_re] at hc
    have hp (j : n) : 0 ≤ (hA.add hB).1.eigenvalues j *
        ‖((U hK.1)ᴴ * U (hA.add hB).1) i j‖^2 :=
      mul_nonneg ((hA.add hB).eigenvalues_nonneg j) (sq_nonneg _)
    exact le_antisymm ((Finset.single_le_sum (fun q _ => hp q) (Finset.mem_univ j)).trans
      (by linarith)) (hp j)
  have h := klein hK (hA.add hB) hs
  simp only [Matrix.add_mul, tr_add] at h ⊢
  unfold uncertainty
  linarith [trace_log_order hK hA h₁, trace_log_order hK hB h₂]

def indicatorPos (x : ℝ) : ℝ := if 0 < x then 1 else 0

lemma projection_positive (hA : A.IsHermitian) :
    let P := spectral hA indicatorPos
    Pᴴ = P ∧ P*P = P ∧ (P*A).PosSemidef ∧ (P*A-A).PosSemidef := by
  dsimp only
  have he : spectral hA indicatorPos * A = spectral hA (fun x => indicatorPos x * x) := by
    simpa only [spectral_id, id_eq] using spectral_mul hA indicatorPos id
  refine ⟨spectral_adj _ _,?_,?_,?_⟩
  · rw [spectral_mul]
    congr 1
    funext x
    unfold indicatorPos
    split <;> simp
  · rw [he]
    apply spectral_pos
    intro i
    unfold indicatorPos
    split <;> simp_all only [one_mul, zero_mul] <;> linarith
  · have he' : spectral hA (fun x => indicatorPos x * x) - A =
        spectral hA (fun x => indicatorPos x * x - x) := by
      simpa only [spectral_id, id_eq] using spectral_sub hA (fun x => indicatorPos x * x) id
    rw [he, he']
    apply spectral_pos
    intro i
    unfold indicatorPos
    split <;> simp only [one_mul, zero_mul] <;> linarith

omit [DecidableEq n] in
lemma projection_trace {P : Op n} (h₁ : Pᴴ = P) (h₂ : P*P = P) (X : Op n) :
    tr (P * X * Pᴴ) = tr (P * X) := by
  rw [cycle, h₁, ← Matrix.mul_assoc, h₂]

/-- A binary projective measurement witnesses a lower bound on the
conditional entropy even for singular matrices. The two operators
are ordered as wrong-answer amplitudes for A and B. -/
theorem discarded_test (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ T : Bool → Op n, (T true)ᴴ * T true + (T false)ᴴ * T false = 1 ∧
      tr (T true * A * (T true)ᴴ) + tr (T false * B * (T false)ᴴ) ≤ uncertainty hA hB := by
  let hD := hA.1.sub hB.1
  let P := spectral hD indicatorPos
  let Q := 1-P
  have hp : Pᴴ = P ∧ P*P = P ∧ (P*(A-B)).PosSemidef ∧ (P*(A-B)-(A-B)).PosSemidef :=
    projection_positive hD
  obtain ⟨hp₁,hp₂,hplus,hminus⟩ := hp
  have hq₁ : Qᴴ = Q := by rw [show Q = 1-P from rfl, conjTranspose_sub, conjTranspose_one, hp₁]
  have hq₂ : Q*Q = Q := by
    unfold Q
    rw [Matrix.sub_mul, Matrix.mul_sub P, Matrix.one_mul, Matrix.mul_one, hp₂, sub_self, sub_zero]
  let K := B + P*(A-B)
  have hka : (K-A).PosSemidef := by
    rw [show K-A = P*(A-B)-(A-B) by unfold K; abel]
    exact hminus
  have hkb : (K-B).PosSemidef := by
    unfold K
    rw [add_sub_cancel_left]
    exact hplus
  have hl := uncertainty_lower hA hB (hB.add hplus) hka hkb
  refine ⟨fun b => if b then Q else P, ?_, ?_⟩
  · change Qᴴ*Q + Pᴴ*P = 1
    rw [hp₁, hp₂, hq₁, hq₂]
    exact sub_add_cancel _ _
  · change tr (Q*A*Qᴴ) + tr (P*B*Pᴴ) ≤ _
    rw [projection_trace hq₁ hq₂, projection_trace hp₁ hp₂]
    unfold Q
    rw [Matrix.sub_mul, Matrix.one_mul, tr_sub]
    simp only [Matrix.mul_sub, tr_add, tr_sub] at hl
    linarith

private def rootSum (p : Polynomial ℂ) : ℝ :=
  - (p.roots.map (fun z => z.re * Real.log z.re)).sum

private lemma by_roots (hA : A.IsHermitian) : entropy hA = rootSum A.charpoly := by
  rw [rootSum, hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

private lemma pad (X : Op n) (k : ℕ) :
    rootSum (Polynomial.X^k * X.charpoly) = rootSum X.charpoly := by
  have he : Polynomial.X^k * X.charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) X.charpoly_monic.ne_zero
  simp [rootSum, Polynomial.roots_mul he, Multiset.map_nsmul,
    Multiset.sum_nsmul]

theorem rectangular (X : Matrix n m ℂ) (Y : Matrix m n ℂ)
    (h : (X*Y).IsHermitian) (h' : (Y*X).IsHermitian) :
    entropy h = entropy h' := by
  rw [by_roots, by_roots, ← pad (X*Y) (Fintype.card m), charpoly_mul_comm', pad]

theorem transpose_entropy (hA : A.IsHermitian) : entropy hA.transpose = entropy hA := by
  rw [by_roots, by_roots, charpoly_transpose]

theorem pure_compat (X : Matrix n m ℂ) :
    entropy (posSemidef_self_mul_conjTranspose X).1 =
    entropy (posSemidef_conjTranspose_mul_self X).transpose.1 := by
  refine (rectangular X Xᴴ _ (posSemidef_conjTranspose_mul_self X).1).trans ?_
  exact (transpose_entropy _).symm

private lemma root_diag (a : n → ℝ) :
    rootSum (diag a).charpoly = -∑ i, a i * Real.log (a i) := by
  classical
  rw [rootSum, diag, charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

lemma entropy_diagonalize (hA : A.IsHermitian) (a : n → ℝ)
    (V : Op n) (hv : Vᴴ * V = 1) (ha : V * diag a * Vᴴ = A) :
    entropy hA = -∑ i, a i * Real.log (a i) := by
  rw [by_roots, ← ha, charpoly_mul_comm, ← Matrix.mul_assoc, hv, Matrix.one_mul, root_diag]

lemma entropy_scale (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
    entropy (hA.smul hc.le).1 = c * entropy hA.1 - c * tr A * Real.log c := by
  have hscaled : U hA.1 * diag (fun i => c * hA.1.eigenvalues i) * (U hA.1)ᴴ = c • A := by
    have hd : diag (fun i => c * hA.1.eigenvalues i) = c • diag hA.1.eigenvalues := by
      ext i j
      by_cases he : i = j
      · subst j
        simp [diag, Complex.real_smul]
      · simp [diag, he]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (c • ·) (spectral_id hA.1)
  rw [entropy_diagonalize _ _ _ (unit_left hA.1) hscaled, tr_eig hA.1, entropy]
  simp only [mul_neg, ← neg_add', neg_inj, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : hA.1.eigenvalues i = 0
  · simp [h]
  · rw [Real.log_mul hc.ne' h]
    ring

/-- The two marginals of a vector written as a coefficient matrix, with
the retained basis indexing its rows. -/
def retained (X : Matrix n m ℂ) := X * Xᴴ
def discarded (X : Matrix n m ℂ) := (Xᴴ * X)ᵀ

omit [DecidableEq n] [DecidableEq m] in
lemma retained_psd (X : Matrix n m ℂ) : (retained X).PosSemidef :=
  posSemidef_self_mul_conjTranspose X

omit [DecidableEq n] [DecidableEq m] in
lemma discarded_psd (X : Matrix n m ℂ) : (discarded X).PosSemidef :=
  (posSemidef_conjTranspose_mul_self X).transpose

omit [DecidableEq n] [DecidableEq m] in
lemma equal_mass (X : Matrix n m ℂ) : tr (retained X) = tr (discarded X) := by
  rw [retained, discarded, tr, tr, trace_transpose, trace_mul_comm]

def weight (X Y : Matrix n m ℂ) := tr (retained X + retained Y)

def coherent (X Y : Matrix n m ℂ) (h : 0 < weight X Y) : ℝ :=
  entropy (((retained_psd X).add (retained_psd Y)).smul (inv_pos.mpr h).le).1 -
  entropy (((discarded_psd X).add (discarded_psd Y)).smul (inv_pos.mpr h).le).1

/-- Coherent information of the normalized mixture of two pure letters.
There is no assumption of full rank, orthogonality or equal letter weights. -/
theorem cancellation (X Y : Matrix n m ℂ) (h : 0 < weight X Y) :
    weight X Y * coherent X Y h =
    uncertainty (discarded_psd X) (discarded_psd Y) -
    uncertainty (retained_psd X) (retained_psd Y) := by
  have ht : tr (retained X + retained Y) = tr (discarded X + discarded Y) := by
    rw [tr_add, tr_add, equal_mass, equal_mass]
  have hx : entropy (retained_psd X).1 = entropy (discarded_psd X).1 := pure_compat X
  have hy : entropy (retained_psd Y).1 = entropy (discarded_psd Y).1 := pure_compat Y
  rw [coherent, entropy_scale ((retained_psd X).add (retained_psd Y)) (inv_pos.mpr h),
    entropy_scale ((discarded_psd X).add (discarded_psd Y)) (inv_pos.mpr h), ht,
    uncertainty, uncertainty, hx, hy]
  field_simp
  ring

end Variance.Entropy
end
