module

public import Variance.Measurement

@[expose] public section

noncomputable section
namespace Variance.Processing

open Matrix Entropy Measurement Set
open scoped ComplexOrder ComplexConjugate

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  {A B C : Op n} {Y Z : Op m} {a c t : ℝ}

/-- Value of the variational minimum, including all zero eigenvalues. -/
lemma test_rate_eq (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : t ∈ Ioo (0:ℝ) 1) (z : ℂ) :
    let r := ((a / line a c t : ℝ) : ℂ)*z
    t * (testRate a c t * ‖z‖^2) =
      a * ‖z‖^2 - 2*a * (conj z * r).re + (1-t)*a*‖r‖^2 + t*c*‖r‖^2 := by
  dsimp only
  rcases ha.eq_or_lt with hh | ha
  · simp [← hh, testRate]
  have hp : 0 < line a c t :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) ha) (mul_nonneg ht.1.le hc)
  rw [mul_left_comm (conj z), Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos ha hp).le,
    testRate]
  field_simp
  unfold line
  ring

theorem attainment (hC : C.PosSemidef) (hA : A.PosSemidef) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ T : Op n, t * sourceRate hC.1 hA.1 t = objective A C T t := by
  let R : Op n := Matrix.of fun i j =>
    ((hA.1.eigenvalues j / line (hA.1.eigenvalues j) (hC.1.eigenvalues i) t : ℝ) : ℂ) *
    ((U hC.1)ᴴ * U hA.1) i j
  let T := U hC.1 * R * (U hA.1)ᴴ
  have he : changeBasis hC.1 hA.1 T = R := by
    simp only [changeBasis, T, Matrix.mul_assoc, unit_left, cancel_left, Matrix.mul_one]
  refine ⟨T,?_⟩
  rw [sourceRate, objective_eq hC.1 hA.1, he]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    test_rate_eq (hA.eigenvalues_nonneg j) (hC.eigenvalues_nonneg i) ht _

theorem comparison (hC : C.PosSemidef) (hA : A.PosSemidef) (hac : (C-A).PosSemidef)
    (hZ : Z.PosSemidef) (hY : Y.PosSemidef) (hyz : (Z-Y).PosSemidef)
    (lift : Op m → Op n)
    (hobj : ∀ t ∈ Ioo (0:ℝ) 1, ∀ T, objective A C (lift T) t ≤ objective Y Z T t) :
    tr (A*spectral hC.1 Real.log) + entropy hA.1 ≤
      tr (Y*spectral hZ.1 Real.log) + entropy hY.1 := by
  rw [← source_diff hC.1 hA.1, ← source_diff hZ.1 hY.1]
  apply compare (fun _ ht => source_deriv hC hA hac ht) (fun _ ht => source_deriv hZ hY hyz ht)
  intro t ht
  obtain ⟨T,hT⟩ := attainment hZ hY ht
  rw [hT]
  exact (major hC hA (lift T) ht).trans (hobj t ht T)

lemma product_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ tr (A*B) := by
  have h := spectral_overlap hA.1 hB.1 id id
  rw [spectral_id,spectral_id] at h
  rw [h]
  apply Finset.sum_nonneg
  intro i _
  exact Finset.sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j)) (sq_nonneg _)

lemma product_mono (hA : A.PosSemidef) (h : (C-B).PosSemidef) : tr (A*B) ≤ tr (A*C) := by
  have ht := product_nonneg hA h
  rw [Matrix.mul_sub, tr_sub] at ht
  exact sub_nonneg.mp ht

theorem objective_mono (hA : A.PosSemidef) (hC : C.PosSemidef)
    (Φ : Op m → Op n) (hun : Φ 1 = 1)
    (hs : ∀ T : Op m, (Φ (Tᴴ*T) - (Φ T)ᴴ*Φ T).PosSemidef)
    (had : ∀ T : Op m, Φ Tᴴ = (Φ T)ᴴ)
    (ha : ∀ T, tr (A * Φ T) = tr (Y*T)) (hc : ∀ T, tr (C * Φ T) = tr (Z*T))
    (ht : t ∈ Ioo (0:ℝ) 1) (T : Op m) : objective A C (Φ T) t ≤ objective Y Z T t := by
  have hm := ha 1
  rw [hun, Matrix.mul_one, Matrix.mul_one] at hm
  have h₁ := (product_mono hA (hs T)).trans_eq (ha _)
  have hs' := hs Tᴴ
  rw [conjTranspose_conjTranspose, had, conjTranspose_conjTranspose] at hs'
  have h₂ := (product_mono hC hs').trans_eq (hc _)
  rw [objective, objective, hm, ha]
  exact add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2.le)) _)
    (mul_le_mul_of_nonneg_left h₂ ht.1.le)

/-- Data processing for binary conditional entropy. The displayed duality
relations are tested only on the two subnormalized letters. -/
theorem data_processing (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hY : Y.PosSemidef) (hZ : Z.PosSemidef)
    (Φ : Op m → Op n) (hun : Φ 1 = 1)
    (hs : ∀ T : Op m, (Φ (Tᴴ*T) - (Φ T)ᴴ*Φ T).PosSemidef)
    (had : ∀ T : Op m, Φ Tᴴ = (Φ T)ᴴ)
    (ha : ∀ T, tr (A * Φ T) = tr (Y*T)) (hb : ∀ T, tr (B * Φ T) = tr (Z*T)) :
    uncertainty hA hB ≤ uncertainty hY hZ := by
  have hc (T) : tr ((A+B)*Φ T) = tr ((Y+Z)*T) := by
    rw [Matrix.add_mul, tr_add, ha, hb, Matrix.add_mul, tr_add]
  have h₁ := comparison (hA.add hB) hA (by rw [add_sub_cancel_left]; exact hB)
    (hY.add hZ) hY (by rw [add_sub_cancel_left]; exact hZ) Φ
    (fun _ ht => objective_mono hA (hA.add hB) Φ hun hs had ha hc ht)
  have h₂ := comparison (hA.add hB) hB (by rw [add_sub_cancel_right]; exact hA)
    (hY.add hZ) hZ (by rw [add_sub_cancel_right]; exact hY) Φ
    (fun _ ht => objective_mono hB (hA.add hB) Φ hun hs had hb hc ht)
  have h₃ := energy (hA.add hB).1
  have h₄ := energy (hY.add hZ).1
  rw [Matrix.add_mul, tr_add] at h₃ h₄
  unfold uncertainty
  linarith

end Variance.Processing
end
