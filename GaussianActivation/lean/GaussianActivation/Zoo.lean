module

public import GaussianActivation.Applications

@[expose] public section
noncomputable section
namespace GaussianActivation
open Filter
open scoped ENNReal

/-- Standard deviation per quadrature in units with vacuum variance 1/2. -/
def additiveNoise (σ : ℝ) := phase 1 (2*σ^2)

theorem scale_noise (σ : ℝ) : (Real.sqrt 2*σ)^2 = 2*σ^2 := by
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem noise_lower_value : 2*(1/Real.sqrt 2)^2 = 1 := by
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem noise_interval {σ : ℝ} (hs : 0 ≤ σ) :
    1 ≤ 2*σ^2 ∧ 2*σ^2 < 2 ↔ 1/Real.sqrt 2 ≤ σ ∧ σ < 1 := by
  have hl := sq_le_sq₀ (by positivity : 0 ≤ 1/Real.sqrt 2) hs
  have hu := sq_lt_sq₀ hs (by norm_num : (0:ℝ) ≤ 1)
  rw [← hl,← hu]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith [noise_lower_value]

theorem additive_sigma {σ E : ℝ} (hl : 1/Real.sqrt 2 ≤ σ) (hu : σ < 1) (he : 0 < E) :
    Superactivation (additiveNoise σ).alphabet Fixed.alphabet E := by
  obtain ⟨hy,ht⟩ := (noise_interval (le_trans (by positivity) hl)).mpr ⟨hl,hu⟩
  exact additive hy ht he

theorem sigma_lower {E : ℝ} (he : 0 < E) :
    Superactivation (additiveNoise (1/Real.sqrt 2)).alphabet Fixed.alphabet E := by
  rw [additiveNoise,noise_lower_value]
  exact one_one he

theorem sigma_upper {σ : ℝ} (hs : 1 ≤ σ) :
    (additiveNoise σ).PPT ∧ ¬Unrestricted (additiveNoise σ).withHelper ∧
      ∀ E, ¬EntPositive (additiveNoise σ).withHelper E := by
  have hh : 1+1 ≤ 2*σ^2 := by nlinarith
  exact ⟨(Phase.ppt_iff zero_le_one).mpr hh,Phase.past_upper le_rfl hh⟩

def entRate (S : Alphabet) (E r : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∃ D b c, Circuit S D b c ∧ b ≤ n ∧ c ≤ n * E ∧ entSends D n r ε

/-- Entanglement rates with the whole experiment charged against nE. -/
def Q (S : Alphabet) (E : ℝ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r ∧ entRate S E r}, ENNReal.ofReal (r : ℝ)

def Qfin (S : Alphabet) : ℝ≥0∞ := ⨆ E : {E : ℝ // 0 < E}, Q S (E : ℝ)

theorem Q_pos {S : Alphabet} {E : ℝ} : 0 < Q S E ↔ EntPositive S E := by
  rw [Q,lt_iSup_iff]
  constructor
  · rintro ⟨⟨r,h⟩,_⟩
    exact ⟨r,h⟩
  · rintro ⟨r,h,h'⟩
    exact ⟨⟨r,h,h'⟩,ENNReal.ofReal_pos.mpr h⟩

theorem Qfin_pos {S : Alphabet} : 0 < Qfin S ↔ ∃ E : ℝ, 0 < E ∧ EntPositive S E := by
  rw [Qfin,lt_iSup_iff]
  constructor
  · rintro ⟨⟨E,h⟩,hr⟩
    exact ⟨E,h,Q_pos.mp hr⟩
  · rintro ⟨E,h,hr⟩
    exact ⟨⟨E,h⟩,Q_pos.mpr hr⟩

theorem Qfin_zero {S : Alphabet} (h : ∀ E, ¬EntPositive S E) : Qfin S = 0 := by
  by_contra hn
  obtain ⟨E,_,he⟩ := Qfin_pos.mp (pos_iff_ne_zero.mpr hn)
  exact h E he

theorem Fixed.Qfin_zero : Qfin Fixed.alphabet = 0 :=
  GaussianActivation.Qfin_zero Fixed.zero_ent

theorem Phase.Qfin_zero {τ y : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) : Qfin (phase τ y).alphabet = 0 :=
  GaussianActivation.Qfin_zero (Phase.zero_ent ht hy)

theorem universal_fixed_helper {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (N : Gaussian A B) (h : N.CP)
    {E : ℝ} (he : 0 < E) :
    0 < Q (parallel N.alphabet Fixed.alphabet) E ↔ ¬N.PPT :=
  Q_pos.trans (N.universal_ent h he)

end GaussianActivation

namespace GaussianActivation.Zoo
open Matrix Fixed
open scoped InnerProductSpace ComplexOrder

abbrev M₄ := Matrix (Fin 4) (Fin 4) ℝ
def X : M₄ := !![root,0,0,0; 0,0,0,root; 0,0,root,0; 0,-root,0,0]
def Y : M₄ := (mass / kappa) • (1 : M₄)
def Ω : M₄ := !![0,1,0,0; -1,0,0,0; 0,0,0,1; 0,0,-1,0]

def basis : Fin 4 → Modes :=
  ![join (1,0) 0,join 0 (1,0),join (0,1) 0,join 0 (0,1)]

lemma standard (i j : Fin 4) : (⟪basis i,basis j⟫_ℂ).im = Ω i j := by
  rw [mode_im]
  fin_cases i <;> fin_cases j <;> norm_num [Ω,basis,dotR]

lemma standard_re (i j : Fin 4) : (⟪basis i,basis j⟫_ℂ).re = (1 : M₄) i j := by
  rw [mode_re]
  fin_cases i <;> fin_cases j <;> norm_num [basis,dotR,Matrix.one_apply]

lemma Y_symm : Yᵀ = Y := by simp [Y]

lemma Y_realizes (i j : Fin 4) : H.Y (basis i) (basis j) = (Y i j : ℂ) := by
  rw [noise,standard_re,Y,Matrix.smul_apply,smul_eq_mul]

lemma X_realizes (i : Fin 4) : H.M (basis i) = ∑ j, X i j • basis j := by
  have qn (x : Modes) : q (-x) = -q x := by simpa using q_smul (-1) x
  have pn (x : Modes) : p (-x) = -p x := by simpa using p_smul (-1) x
  rw [Fin.sum_univ_four]
  apply eq_of_qp
  · rw [(H_gain _).1]
    fin_cases i <;> simp [X,basis,qn]
  · rw [(H_gain _).2]
    fin_cases i <;> simp [X,basis,rot,pn]

lemma pullback (i j : Fin 4) :
    (H.V (basis i) (basis j)).im = (X * Ω * Xᵀ) i j := by
  change ((Form.vacuum Modes) (H.M (basis i)) (H.M (basis j))).im = _
  rw [X_realizes,X_realizes,Form.sum_right,Matrix.mul_apply]
  simp only [Form.sum_left,Form.smul,Form.smul_right,Complex.im_sum,Complex.im_ofReal_mul,Matrix.mul_apply,
    Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  change X j k * (X i l * (⟪basis l,basis k⟫_ℂ).im) = _
  rw [standard]
  ring

def test (J : M₄) : Mat (Fin 4) :=
  Matrix.of fun i j => (Y i j : ℂ) + Complex.I * (J i j : ℂ)

lemma eq_cp : test (Ω - X*Ω*Xᵀ) = Matrix.of (fun i j => H.G (basis i) (basis j)) := by
  ext i j
  simp only [test,Matrix.of_apply,Matrix.sub_apply,Gaussian.G,Form.minus_apply]
  apply Complex.ext
  · simp [Gaussian.C_re,Y_realizes]
  · simp [Gaussian.C_im,standard,pullback]

lemma eq_ppt : test (Ω + X*Ω*Xᵀ) = Matrix.of (fun i j => H.Gt.flip (basis i) (basis j)) := by
  ext i j
  simp only [test,Matrix.of_apply,Matrix.add_apply,Gaussian.Gt,Form.flip_apply,Form.minus_apply]
  apply Complex.ext
  · simp [Gaussian.C_re,Y_realizes,H.V.re_comm (basis j) (basis i)]
  · rw [Complex.sub_im,H.V.im_swap (basis i) (basis j)]
    simp [Gaussian.C_im,standard,pullback]

theorem tests :
    Yᵀ = Y ∧ (test (Ω-X*Ω*Xᵀ)).PosSemidef ∧ (test (Ω+X*Ω*Xᵀ)).PosSemidef := by
  rw [eq_cp,eq_ppt]
  exact ⟨Y_symm,Form.Positive.gram cp _,Form.Positive.gram (Form.Positive.flip ppt) _⟩

end GaussianActivation.Zoo

namespace GaussianActivation.Zoo
open Matrix Fixed
open scoped InnerProductSpace ComplexOrder

/-- Encoding Eq. (1) in real test coordinates on one mode. -/
theorem one_mode (τ y : ℝ) (x u : ℂ) :
    (phase τ y).M x = Real.sqrt τ • x ∧
      (phase τ y).Y x u = ((y*(⟪x,u⟫_ℂ).re : ℝ) : ℂ) ∧ (phase τ y).d x = 0 :=
  ⟨rfl,(Complex.ofReal_mul _ _).symm,rfl⟩

/-- The full allowed conditions, with explicit tests and finite-energy
suprema. The gain and noise matrices use interleaved q,p coordinates. -/
theorem answer {τ y : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) (hu : y < 1+τ) :
    1 ≤ τ ∧ |1-τ| ≤ y ∧ (1 < τ ∨ (τ = 1 ∧ 0 < y)) ∧ y < 1+τ ∧
    (phase τ y).CP ∧ ¬(phase τ y).PPT ∧
    Yᵀ = Y ∧ (test (Ω-X*Ω*Xᵀ)).PosSemidef ∧ (test (Ω+X*Ω*Xᵀ)).PosSemidef ∧
    Qfin (phase τ y).alphabet = 0 ∧ Qfin Fixed.alphabet = 0 ∧
    0 < Qfin (parallel (phase τ y).alphabet Fixed.alphabet) := by
  have h := Phase.valid ht hy
  have hn := mt (Phase.ppt_iff (y := y) (zero_le_one.trans ht)).mp (not_le.mpr hu)
  refine ⟨ht,(Phase.cp_iff (zero_le_one.trans ht)).mp h,?_,hu,h,hn,tests.1,tests.2.1,
    tests.2.2,Phase.Qfin_zero ht hy,Fixed.Qfin_zero,Qfin_pos.mpr
      ⟨1,one_pos,((phase τ y).activate h hn one_pos).ent⟩⟩
  exact ht.lt_or_eq.imp_right fun e => ⟨e.symm,by linarith⟩

end GaussianActivation.Zoo
end
