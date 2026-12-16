module

public import Variance.Entropy

@[expose] public section

noncomputable section
namespace Variance.Polar
open Entropy Matrix
open scoped ComplexOrder MatrixOrder

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  {A B G H F P : Op n}

lemma product_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ tr (A*B) := by
  obtain ⟨a,ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [ha, Matrix.star_eq_conjTranspose,Matrix.mul_assoc,cycle]
  exact nonneg (hB.mul_mul_conjTranspose_same a)

lemma projection_complement (hP : Pᴴ = P) (h2 : P*P = P) : (1-P).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1-P)
  rwa [conjTranspose_sub,conjTranspose_one,hP,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub P,Matrix.mul_one,h2,sub_self,sub_zero] at h

lemma projection_trace_le (hP : Pᴴ = P) (h2 : P*P = P) : tr P ≤ Fintype.card n := by
  have he := nonneg (projection_complement hP h2)
  rwa [tr_sub, show tr (1 : Op n) = (Fintype.card n:ℝ) by simp [tr], sub_nonneg] at he

omit [DecidableEq n] [DecidableEq m] in
lemma frobenius (X : Matrix n m ℂ) :
    tr (Xᴴ * X) = ∑ j, ∑ i, ‖X i j‖^2 := by
  simp only [tr_sum, Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,
    Complex.star_def,Complex.normSq_apply,Complex.sq_norm,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]

omit [DecidableEq n] in
lemma tr_smul (t : ℝ) (X : Op n) : tr (t • X) = t * tr X := by
  simp [tr,trace_smul,Complex.real_smul]

omit [DecidableEq n] in
/-- Scalar Cauchy bound for the real part of a Hilbert-Schmidt product. -/
lemma trace_cs (A B : Op n) :
    tr (Aᴴ * B)^2 ≤ tr (Aᴴ*A)*tr (Bᴴ*B) := by
  have he : tr (Bᴴ*A) = tr (Aᴴ*B) := by rw [← tr_adj (Bᴴ*A)]; simp
  have hn (r s : ℝ) := nonneg (posSemidef_conjTranspose_mul_self (r • A - s • B))
  simp only [conjTranspose_sub,conjTranspose_smul,star_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul,tr_sub,tr_smul,he] at hn
  by_cases h : tr (Aᴴ*A) = 0
  · have hz := hn (tr (Bᴴ*B)+1) (tr (Aᴴ*B))
    rw [h] at hz
    nlinarith [nonneg (posSemidef_conjTranspose_mul_self B),
      mul_nonneg (nonneg (posSemidef_conjTranspose_mul_self B)) (sq_nonneg (tr (Aᴴ*B)))]
  · have hp := lt_of_le_of_ne (nonneg (posSemidef_conjTranspose_mul_self A)) (Ne.symm h)
    apply le_of_mul_le_mul_left _ hp
    linarith only [hn (tr (Aᴴ*B)) (tr (Aᴴ*A))]

lemma projection_bound (hP : Pᴴ = P) (h2 : P*P = P)
    (X : Op n) {δ : ℝ} (hd : 0 ≤ δ)
    (he : (Fintype.card n:ℝ) * tr (Xᴴ*X) ≤ δ^2) : tr (P*X) ≤ δ := by
  have h := trace_cs P X
  rw [hP,h2] at h
  exact le_of_sq_le_sq (h.trans ((mul_le_mul_of_nonneg_right (projection_trace_le hP h2)
    (nonneg (posSemidef_conjTranspose_mul_self X))).trans he)) hd

/-- A matrix square-root overlap estimate using a Frobenius bound
only on G-F. No inverse of H or lower bound on its spectrum is required. -/
theorem alignment (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A*A = H) (hb : B*B = G) (hf : (H-F).PosSemidef)
    {δ : ℝ} (hd : 0 ≤ δ)
    (he : (Fintype.card n:ℝ) * tr ((G-F)ᴴ*(G-F)) ≤ δ^2) :
    tr F - δ ≤ tr (A*B) := by
  let P := spectral (hA.1.sub hB.1) indicatorPos
  have hp : Pᴴ = P ∧ P*P = P ∧ (P*(A-B)).PosSemidef ∧ (P*(A-B)-(A-B)).PosSemidef :=
    projection_positive _
  obtain ⟨hp₁,hp₂,hplus,hminus⟩ := hp
  have hp₃ : (A-B)*P = P*(A-B) := by
    have h := hplus.1.eq
    rwa [conjTranspose_mul,hp₁,(hA.1.sub hB.1).eq] at h
  have hd₁ := product_nonneg hminus hA
  have hd₂ := product_nonneg hplus hB
  have hd₃ := product_nonneg (projection_complement hp₁ hp₂) hf
  have hP := projection_bound hp₁ hp₂ (F-G) hd (by
    rw [← neg_sub G F,conjTranspose_neg,neg_mul_neg]; exact he)
  have h₀ : tr (P*(H-G)) = tr (P*(A-B)*A) + tr (P*(A-B)*B) := by
    rw [← ha,← hb,show A*A-B*B = (A-B)*A+B*(A-B) by noncomm_ring,
      Matrix.mul_add,tr_add,← Matrix.mul_assoc P (A-B),
      ← Matrix.mul_assoc P B,cycle (P*B),← Matrix.mul_assoc,hp₃]
  rw [Matrix.sub_mul,tr_sub,Matrix.sub_mul A B A,ha,tr_sub,cycle B A] at hd₁
  rw [Matrix.sub_mul,Matrix.one_mul,tr_sub,Matrix.mul_sub P,tr_sub,tr_sub] at hd₃
  rw [Matrix.mul_sub,tr_sub] at hP h₀
  linarith only [hd₁,hd₂,hd₃,hP,h₀]

/-- Positive factor and a partial isometry on the receiving space.
Both are obtained by spectral calculus, including on the null space. -/
lemma factor (Z : Matrix n m ℂ) :
    ∃ V : Matrix n m ℂ, (1 - V * Vᴴ).PosSemidef ∧ (Vᴴ * Z).PosSemidef ∧
      (Vᴴ * Z) * (Vᴴ * Z) = Zᴴ * Z := by
  let G := Zᴴ * Z
  have h : G.PosSemidef := posSemidef_conjTranspose_mul_self _
  let f := fun t : ℝ => (Real.sqrt t)⁻¹
  let L := spectral h.1 f
  have ha : Lᴴ = L := spectral_adj _ _
  have hd : L * G = spectral h.1 Real.sqrt := by
    have he : L * G = spectral h.1 (fun t => f t * t) := by
      simpa only [id_eq,spectral_id,L] using spectral_mul h.1 f id
    rw [he]
    unfold spectral
    congr 3
    funext i
    have hi := h.eigenvalues_nonneg i
    dsimp only [f]
    rcases hi.eq_or_lt with hz|hp
    · simp [← hz]
    · rw [← div_eq_inv_mul,div_eq_iff (Real.sqrt_pos.mpr hp).ne',Real.mul_self_sqrt hi]
  have hv : (Z*L)ᴴ * Z = spectral h.1 Real.sqrt := by
    rw [conjTranspose_mul,ha,Matrix.mul_assoc]
    exact hd
  have he : L * G * (L*L) = L := by
    rw [hd]
    unfold L
    rw [spectral_mul,spectral_mul]
    congr 1
    funext x
    simp only [f]
    by_cases h : Real.sqrt x = 0
    · simp [h]
    · field_simp
  refine ⟨Z*L,projection_complement (by simp) ?_,?_,?_⟩
  · rw [conjTranspose_mul,ha]
    calc
      _ = Z * (L * (L * G * (L*L))) * Zᴴ := by simp only [G,Matrix.mul_assoc]
      _ = _ := by rw [he]; simp only [Matrix.mul_assoc]
  · rw [hv]
    exact spectral_pos _ _ (fun _ => Real.sqrt_nonneg _)
  · rw [hv,spectral_mul]
    change _ = G
    have hs : spectral h.1 (fun t => Real.sqrt t * Real.sqrt t) = spectral h.1 id := by
      unfold spectral
      congr 3
      funext i
      exact Real.mul_self_sqrt (h.eigenvalues_nonneg i)
    exact hs.trans (spectral_id _)

end Variance.Polar
end
