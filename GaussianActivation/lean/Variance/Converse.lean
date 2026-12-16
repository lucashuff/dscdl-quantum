module

public import Variance.Channel

@[expose] public section

noncomputable section
namespace Variance.Converse
open Matrix Channel
open scoped ComplexOrder ComplexConjugate

variable {D A B I J L : Type*} [Fintype D] [Fintype A] [Fintype B] [Fintype I]
    [Fintype J] [Fintype L] [DecidableEq D] [DecidableEq A] [DecidableEq B]

def pure (x : D → ℂ) := Matrix.vecMulVec x (star x)

/-- Minimum pure-state overlap tested on the adjoint of the effective channel. -/
def reliable (Φ : Heis D D) : Prop :=
  ∀ x : D → ℂ, star x ⬝ᵥ x = 1 → 7/8 ≤ (star x ⬝ᵥ (Φ (pure x) *ᵥ x)).re

def plane (i j : D) : Op D := single i i 1 + single j j 1

def pairState (i j : D) (z : ℂ) : D → ℂ :=
  (↑(Real.sqrt 2) : ℂ)⁻¹ • (Pi.single i 1 + z • Pi.single j 1)

def pairProj (i j : D) (z : ℂ) : Op D :=
  (2 : ℂ)⁻¹ • (plane i j + conj z • single i j 1 + z • single j i 1)

def sample (i j : D) (z : ℂ) (T : Op D) : ℂ :=
  (2 : ℂ)⁻¹ * (T i i + z*T i j + conj z*T j i + T j j)

omit [Fintype D] in
lemma sq_scale : (↑(Real.sqrt 2) : ℂ)⁻¹ * (↑(Real.sqrt 2) : ℂ)⁻¹ = (2:ℂ)⁻¹ := by
  rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma pair_sample (i j : D) {z : ℂ} (hz : conj z*z = 1) (T : Op D) :
    star (pairState i j z) ⬝ᵥ (T *ᵥ pairState i j z) = sample i j z T := by
  rw [pairState, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
    ← mul_assoc, sq_scale]
  simp only [star_add, star_smul, Pi.star_single, star_one, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, single_dotProduct,
    Matrix.mulVec_single_one, Matrix.col_apply, smul_eq_mul, one_mul, sample, Complex.star_def]
  linear_combination ((2:ℂ)⁻¹*T j j) * hz

lemma pair_norm {i j : D} (hij : i ≠ j) {z : ℂ} (hz : conj z*z = 1) :
    star (pairState i j z) ⬝ᵥ pairState i j z = 1 := by
  have h := pair_sample i j hz 1
  rw [Matrix.one_mulVec] at h
  rw [h]
  norm_num [sample, Matrix.one_apply, hij, hij.symm]

omit [Fintype D] in
lemma pair_pure (i j : D) {z : ℂ} (hz : conj z*z = 1) :
    pure (pairState i j z) = pairProj i j z := by
  have hs (k l : D) : vecMulVec (Pi.single k (1:ℂ)) (Pi.single l 1) = single k l 1 := by
    ext u v
    simp [Matrix.vecMulVec_apply, Pi.single_apply, Matrix.single_apply, ite_and]
    split_ifs <;> simp_all
  rw [pure, pairState, star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul,
    Complex.star_def, map_inv₀, Complex.conj_ofReal, sq_scale]
  simp only [star_add, star_smul, Pi.star_single, star_one, Complex.star_def,
    add_vecMulVec, vecMulVec_add, smul_vecMulVec, vecMulVec_smul, hs, pairProj, plane]
  simp only [smul_add, smul_smul, hz, one_smul]
  module

omit [Fintype D] in
lemma sample_sum (Φ : Heis D D) (hstar : ∀ T, Φ Tᴴ = (Φ T)ᴴ) (i j : D) :
    let p := fun z => sample i j z (Φ (pairProj i j z))
    (p 1 + p (-1) + p Complex.I + p (-Complex.I)).re =
    (Φ (plane i j) i i).re + (Φ (plane i j) j j).re + 2*(Φ (single j i 1) j i).re := by
  have he : Φ (single i j 1) = (Φ (single j i 1))ᴴ := by
    simpa only [Matrix.conjTranspose_single, star_one] using hstar (single j i 1)
  simp only [sample, pairProj, map_smul, map_add, map_neg, map_one,
    Complex.conj_I, he, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    conjTranspose_apply, Complex.star_def]
  rw [show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) by norm_num]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  ring

omit [Fintype D] in
lemma plane_le {i j : D} (hij : i ≠ j) : (1 - plane i j).PosSemidef := by
  have he : 1 - plane i j = Matrix.diagonal
      (fun k : D => if k = i ∨ k = j then (0:ℂ) else 1) := by
    ext u v
    by_cases hu : u = v
    · subst v
      by_cases hi : u = i
      · subst u
        simp [Matrix.sub_apply, plane, hij, hij.symm]
      by_cases hj : u = j
      · subst u
        simp [Matrix.sub_apply, plane, hij, hij.symm]
      simp [Matrix.sub_apply, plane, hi, hj, Ne.symm hi, Ne.symm hj]
    · simp [Matrix.sub_apply, plane, single_apply, hu]
      grind
  rw [he]
  exact Matrix.PosSemidef.diagonal fun k => by split <;> simp

theorem obstruction {i j : D} (hij : i ≠ j) (Φ : Heis D D) (hun : Φ 1 = 1)
    (hpos : ∀ T, T.PosSemidef → (Φ T).PosSemidef) (hstar : ∀ T, Φ Tᴴ = (Φ T)ᴴ)
    (hrel : reliable Φ) : ¬ Holds Φ := by
  have hb (k : D) : (Φ (plane i j) k k).re ≤ 1 := by
    have hg := (Complex.nonneg_iff.mp ((hpos _ (plane_le hij)).diag_nonneg (i := k))).1
    simpa only [map_sub, hun, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
      sub_nonneg] using hg
  have hp (z : ℂ) (hz : conj z*z = 1) : 7/8 ≤ (sample i j z (Φ (pairProj i j z))).re := by
    have hi := hrel _ (pair_norm hij hz)
    rw [pair_pure i j hz, pair_sample i j hz] at hi
    exact hi
  have hsum := sample_sum Φ hstar i j
  simp only [Complex.add_re] at hsum
  have hg : 3/4 ≤ (Φ (single j i 1) j i).re := by
    linarith [hb i, hb j, hp 1 (by simp), hp (-1) (by simp),
      hp Complex.I (by simp), hp (-Complex.I) (by simp)]
  intro hold
  have hd := (Complex.nonneg_iff.mp ((hold (single j i 1)).diag_nonneg (i := i))).1
  have hc : symmCost (single j i (1:ℂ)) = (2:ℂ)⁻¹ • plane i j := by
    simp only [symmCost, plane, conjTranspose_single, star_one, single_mul_single_same, one_mul]
  rw [deficit, hc, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
    show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) by norm_num, Complex.re_ofReal_mul, Matrix.mul_apply,
    Complex.re_sum] at hd
  let T := Φ (single j i 1)
  have hl (k : D) : (Tᴴ i k * T k i).re = (T k i).re^2 + (T k i).im^2 := by
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hl' : (T j i).re^2 ≤ ∑ k, (Tᴴ i k * T k i).re := by
    apply le_trans _ (Finset.single_le_sum (f := fun k => (Tᴴ i k * T k i).re)
      (fun k _ => by rw [hl]; positivity) (Finset.mem_univ j))
    rw [hl]
    exact le_add_of_nonneg_right (sq_nonneg _)
  unfold T at hl'
  nlinarith [hb i]

/-- Four equatorial tests on any two-dimensional subspace force failure
of the order for the physical block, with completely general Kraus encoders
and decoders. No independent compression theorem for codes is needed. -/
theorem reliable_block [Nontrivial D] (U : I → Matrix A D ℂ) (K : J → Matrix B A ℂ)
    (V : L → Matrix D B ℂ) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hK : ∑ j, (K j)ᴴ * K j = 1) (hV : ∑ l, (V l)ᴴ * V l = 1)
    (hg : reliable ((pull U).comp ((pull K).comp (pull V)))) : ¬ Holds (pull K) := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne D
  intro h
  have hw := preprocess U hU _ (postprocess K V hV h)
  exact obstruction hij _ (by simp only [LinearMap.comp_apply, pull_one _ hV,
    pull_one _ hK, pull_one _ hU])
    (fun _ ht => pull_positive U (pull_positive K (pull_positive V ht)))
    (fun _ => by simp only [LinearMap.comp_apply, pull_star]) hg hw

end Variance.Converse
end

noncomputable section
namespace Variance.Converse
open Matrix Channel Filter Real

/-- A block code of length n and rate at least r bits per physical use,
with worst pure-state overlap at least 1 − ε. All ancillary dimensions are finite. -/
def sends {A B J : Type*} [DecidableEq B] [Fintype A] [Fintype B] [Fintype J]
    (K : J → Matrix B A ℂ) (n : ℕ) (r ε : ℝ) : Prop :=
  ∃ D E F : ℕ, ∃ (U : Fin E → Matrix A (Fin D) ℂ) (V : Fin F → Matrix (Fin D) B ℂ),
    (∑ i, (U i)ᴴ * U i = 1) ∧ (∑ i, (V i)ᴴ * V i = 1) ∧
    1 ≤ D ∧ r*n*log 2 ≤ log D ∧
    ∀ x : Fin D → ℂ, star x ⬝ᵥ x = 1 →
      1-ε ≤ (star x ⬝ᵥ (pull U (pull K (pull V (pure x))) *ᵥ x)).re

theorem code_failure {A B J : Type*} [Fintype A] [Fintype B] [Fintype J]
    [DecidableEq A] [DecidableEq B]
    {K : J → Matrix B A ℂ} (hK : ∑ j, (K j)ᴴ * K j = 1)
    {n : ℕ} (hn : 0 < n) {r ε : ℝ} (hr : 0 < r) (he : ε ≤ 1/8)
    (hs : sends K n r ε) : ¬ Holds (pull K) := by
  obtain ⟨D,E,F,U,V,hU,hV,hD0,hD,hg⟩ := hs
  have hd : 1 < D := by
    have hp : 0 < log (D:ℝ) := lt_of_lt_of_le
      (mul_pos (by positivity) (log_pos (by norm_num))) hD
    by_contra! h
    have h₁ : D = 1 := le_antisymm h hD0
    simp [h₁] at hp
  have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.mpr hd
  apply reliable_block U K V hU hK hV
  intro x hx
  exact (show (7:ℝ)/8 ≤ 1-ε by linarith).trans (hg x hx)

variable {A B J : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (J n)]

/-- Interior achievable rates for a given sequence of finite channels.
For memoryless capacity this is specialized to the tensor powers. -/
def achievable [∀ n, DecidableEq (B n)] (K : ∀ n, J n → Matrix (B n) (A n) ℂ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, sends (K n) n r ε

theorem eventual_failure [∀ n, DecidableEq (A n)] [∀ n, DecidableEq (B n)]
    (K : ∀ n, J n → Matrix (B n) (A n) ℂ) (hK : ∀ n, ∑ j, (K n j)ᴴ * K n j = 1)
    {r : ℝ} (hr : 0 < r) (hs : achievable K r) :
    ∀ᶠ n in atTop, ¬ Holds (pull (K n)) := by
  filter_upwards [eventually_gt_atTop 0, hs (1/8) (by norm_num)] with n hn hc
  exact code_failure (hK n) hn hr le_rfl hc

theorem positive_rate_witness [∀ n, DecidableEq (A n)] [∀ n, DecidableEq (B n)]
    (K : ∀ n, J n → Matrix (B n) (A n) ℂ) (hK : ∀ n, ∑ j, (K n j)ᴴ * K n j = 1)
    (hs : ∃ r : ℝ, 0 < r ∧ achievable K r) :
    ∃ n : ℕ, 0 < n ∧ ¬ Holds (pull (K n)) := by
  obtain ⟨r,hr,h⟩ := hs
  exact ((eventually_gt_atTop 0).and (eventual_failure K hK hr h)).exists

end Variance.Converse
end
