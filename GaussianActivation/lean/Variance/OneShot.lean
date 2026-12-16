module

public import Variance.Completion
public import Variance.Expurgation

@[expose] public section

noncomputable section
namespace Variance.OneShot
open Matrix Channel Overlap Converse
open scoped ComplexOrder
variable {D A B I J C : Type*} [Fintype D] [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype C] [DecidableEq D] [DecidableEq A] [DecidableEq B] [DecidableEq C]
  {K : I → Matrix B A ℂ} {V : J → Matrix D B ℂ} {g : J → I} {X : Matrix A D ℂ}
  {c : J → ℝ} {P : Matrix D C ℂ} {t : ℝ}

omit [DecidableEq A] [DecidableEq D] in
lemma scaled (X : Matrix A C ℂ) (ht : 0 ≤ t)
    (h : ∀ v, mass (X *ᵥ v) ≤ (1+t)^2*mass v) :
    let T := (((1+t)⁻¹ : ℝ) : ℂ) • X
    (1 - Tᴴ * T).PosSemidef := by
  intro T
  have hh : (1 - Tᴴ * T).IsHermitian := isHermitian_one.sub
    (isHermitian_conjTranspose_mul_self _)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh,fun u => ?_⟩
  rw [← Channel.real_expectation _ hh u,Complex.zero_le_real,Matrix.sub_mulVec,
    dotProduct_sub,Matrix.one_mulVec,gain,Complex.sub_re,sub_nonneg]
  dsimp only [T]
  rw [Matrix.smul_mulVec,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    Complex.star_def,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    ← mul_assoc,← sq,inv_pow,← div_eq_inv_mul,div_le_iff₀ (by positivity),mul_comm]
  exact h u

lemma compressed (hP : Pᴴ * P = 1) (hV : (1 - ∑ j, (V j)ᴴ * V j).PosSemidef) :
    (1 - ∑ j, (Pᴴ * V j)ᴴ * (Pᴴ * V j)).PosSemidef := by
  have hp := Polar.projection_complement (P := P * Pᴴ) (by simp)
    (by rw [Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ,hP,Matrix.one_mul])
  have hs := hV.add (Matrix.posSemidef_sum Finset.univ fun j _ =>
    hp.conjTranspose_mul_mul_same (V j))
  simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Finset.sum_sub_distrib,
    sub_add_sub_cancel,Matrix.mul_assoc] at hs
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using hs

omit [DecidableEq D] [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype I] in
lemma restricted (c : J → ℝ) (K : I → Matrix B A ℂ) (g : J → I) (V : J → Matrix D B ℂ)
    (X : Matrix A D ℂ) (P : Matrix D C ℂ) (r : ℝ) (u : C → ℂ) :
    mean (combine c (fun j => Pᴴ * V j) K g ((r:ℂ) • (X*P))) u =
      r * mean (combine c V K g X) (P *ᵥ u) := by
  have he : combine c (fun j => Pᴴ * V j) K g ((r:ℂ) • (X*P)) =
      (r:ℂ) • (Pᴴ * combine c V K g X * P) := by
    simp only [combine,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,
      Matrix.mul_smul,Finset.smul_sum,Matrix.mul_assoc]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [he,mean,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul,
    Matrix.mul_assoc,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    dotProduct_mulVec _ Pᴴ,← star_mulVec,mean]

lemma fidelity {t z ε : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (he : 4*t ≤ ε)
    (hz : 1-t ≤ z) : 1-ε ≤ ((1+t)⁻¹*z)^2 := by
  rw [← div_eq_inv_mul,div_pow,le_div_iff₀ (by positivity)]
  have hb := pow_le_pow_left₀ (sub_nonneg.mpr ht') hz 2
  have h1 := mul_le_mul_of_nonneg_right (show 1-ε ≤ 1-4*t by linarith) (sq_nonneg (1+t))
  exact h1.trans (le_trans (by linarith [sq_nonneg t,pow_nonneg ht 3] :
    (1-4*t)*(1+t)^2 ≤ (1-t)^2) hb)

/-- A large trace overlap produces a trace-preserving code of half
the dimension, with a lower bound for every unit input. -/
theorem amplify [Nonempty A] {d n : ℕ} {r ε η : ℝ} (hd : 1 ≤ d)
    (hD : Fintype.card D = 2*d) (hr : r*n*Real.log 2 ≤ Real.log d)
    (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hX : Entropy.tr (Xᴴ * X) = Fintype.card D)
    (hV : (1 - ∑ j, (V j)ᴴ * V j).PosSemidef)
    (hg : Function.Injective g) (hc : ∑ j, c j ^ 2 ≤ 1)
    (hL : (Fintype.card D:ℝ)*(1-η) ≤ Entropy.tr (combine c V K g X))
    (ht : 0 < t) (ht' : t ≤ 1) (he : 4*t ≤ ε) (hη : 4*η ≤ t^2) :
    sends K n r ε := by
  have ho := overlap hK hV hg hc X
  have htr := defect_trace hX hL
  rw [hD,Nat.cast_mul,Nat.cast_ofNat] at htr
  have hs : Entropy.tr (defect X (combine c V K g X)) ≤ d*t^2 := by
    linarith only [htr,mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg (α := ℝ) d)]
  obtain ⟨P,hP,hE⟩ := Expurgation.select (defect_positive ho) (pow_pos ht 2) hD.ge hs
  have hu := subspace ho hP ht.le hE
  refine Completion.sends_of_branches hd hr _
    (scaled (X*P) ht.le (fun u => (hu u).2)) _ (compressed hP hV) g c hc ?_
  intro u h1
  rw [restricted]
  have h2 := (hu u).1
  rw [mass,h1,Complex.one_re,mul_one] at h2
  exact fidelity ht.le ht' he h2

end Variance.OneShot
end
