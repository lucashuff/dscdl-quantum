module

public import GaussianActivation.Examples

@[expose] public section
noncomputable section

namespace GaussianActivation.Zoo
open Matrix Fixed
open scoped InnerProductSpace ComplexOrder

def gainAt (κ : ℝ) : M₄ := Strength.gainScale κ • SSY.H1
def noiseAt (κ : ℝ) : M₄ := (Strength.mass κ/κ) • (1 : M₄)
def hermitianTest (Y J : M₄) : Mat (Fin 4) :=
  Matrix.of fun i j => (Y i j:ℂ) + Complex.I * (J i j:ℂ)

def Conditions (N : Gaussian Modes Modes) (A B : M₄) :=
  (∀ i, N.M (basis i) = ∑ j, A i j • basis j) ∧
  (∀ i j, N.Y (basis i) (basis j) = (B i j:ℂ)) ∧
  Bᵀ = B ∧ (hermitianTest B (Ω-A*Ω*Aᵀ)).PosSemidef ∧
  (hermitianTest B (Ω+A*Ω*Aᵀ)).PosSemidef

theorem conditions {N : Gaussian Modes Modes} {A B : M₄}
    (h : N.CP) (ht : N.PPT) (hs : Bᵀ = B)
    (ha : ∀ i, N.M (basis i) = ∑ j, A i j • basis j)
    (hb : ∀ i j, N.Y (basis i) (basis j) = (B i j:ℂ)) :
    Conditions N A B := by
  have hp (i j : Fin 4) : (N.V (basis i) (basis j)).im = (A * Ω * Aᵀ) i j := by
    change ((Form.vacuum Modes) (N.M (basis i)) (N.M (basis j))).im = _
    rw [ha,ha,Form.sum_right,Matrix.mul_apply]
    simp only [Form.sum_left,Form.smul,Form.smul_right,Complex.im_sum,Complex.im_ofReal_mul,
      Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    change A j k * (A i l * (⟪basis l,basis k⟫_ℂ).im) = _
    rw [standard]
    ring
  have hc : hermitianTest B (Ω-A*Ω*Aᵀ) = Matrix.of (fun i j => N.G (basis i) (basis j)) := by
    ext i j
    simp only [hermitianTest,Matrix.of_apply,Matrix.sub_apply,Gaussian.G,Form.minus_apply]
    apply Complex.ext
    · simp [Gaussian.C_re,hb]
    · simp [Gaussian.C_im,standard,hp]
  have hd : hermitianTest B (Ω+A*Ω*Aᵀ) = Matrix.of (fun i j => N.Gt.flip (basis i) (basis j)) := by
    ext i j
    simp only [hermitianTest,Matrix.of_apply,Matrix.add_apply,Gaussian.Gt,Form.flip_apply,Form.minus_apply]
    apply Complex.ext
    · simp [Gaussian.C_re,hb,N.V.re_comm (basis j) (basis i)]
    · rw [Complex.sub_im,N.V.im_swap (basis i) (basis j)]
      simp [Gaussian.C_im,standard,hp]
  rw [Conditions,hc,hd]
  exact ⟨ha,hb,hs,Form.Positive.gram h _,Form.Positive.gram (Form.Positive.flip ht) _⟩

theorem conditions_ssy : Conditions SSY.channel SSY.X SSY.Y :=
  conditions SSY.cp SSY.ppt (by simp [SSY.Y]) SSY.x_basis SSY.y_basis

theorem conditions_all {κ : ℝ} (hk : 0 < κ) :
    Conditions (Strength.H κ) (gainAt κ) (noiseAt κ) := by
  apply conditions (Strength.cp hk) (Strength.ppt hk) (by simp [noiseAt])
  · intro i
    simp only [gainAt,Matrix.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,← SSY.h_basis]
    apply eq_of_qp
    · rw [q_smul,(Strength.H_gain _ _).1,(Strength.H_gain _ _).1]
      simp [Strength.gainScale]
    · rw [p_smul,(Strength.H_gain _ _).2,(Strength.H_gain _ _).2]
      simp [Strength.gainScale]
  · intro i j
    rw [Strength.noise hk,standard_re,noiseAt,Matrix.smul_apply,smul_eq_mul]

end GaussianActivation.Zoo
end
