module

public import GaussianActivation.Outcome

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Fixed
open scoped InnerProductSpace ComplexConjugate

def mass (κ : ℝ) := Real.sqrt (1+κ^2)
def gainScale (κ : ℝ) := Real.sqrt κ⁻¹
def envScale (κ : ℝ) := Real.sqrt (mass κ)

theorem mass_sq (κ : ℝ) : mass κ ^2 = 1+κ^2 := Real.sq_sqrt (by positivity)
theorem mass_pos (κ : ℝ) : 0 < mass κ := by unfold mass; positivity
theorem env_sq (κ : ℝ) : envScale κ ^2 = mass κ := Real.sq_sqrt (mass_pos κ).le
theorem env_pos (κ : ℝ) : 0 < envScale κ := Real.sqrt_pos_of_pos (mass_pos κ)

variable {κ : ℝ}

theorem gainScale_sq (hk : 0 < κ) : gainScale κ ^2 = κ⁻¹ :=
  Real.sq_sqrt (by positivity)
theorem gainScale_pos (hk : 0 < κ) : 0 < gainScale κ := by unfold gainScale; positivity

/-- The adjoint action on tests, with one two-mode vacuum input. -/
def gain (κ : ℝ) := axes (gainScale κ,0) (0,-gainScale κ)
def reservoir (κ e : ℝ) := axes (gainScale κ*envScale κ,0)
  (gainScale κ*e/envScale κ,gainScale κ/envScale κ)
def environment (κ : ℝ) := axes (gainScale κ/mass κ,-gainScale κ*κ/mass κ)
  (-gainScale κ*κ/mass κ,-gainScale κ/mass κ)

def H (κ : ℝ) : Gaussian Modes Modes where
  M := gain κ
  Y := ((Form.vacuum Modes).pull (reservoir κ κ)).evenPart
  realY _ _ := Complex.ofReal_im _
  d := 0

lemma H_gain (κ : ℝ) (x : Modes) :
    q ((H κ).M x) = gainScale κ • q x ∧ p ((H κ).M x) = (-gainScale κ) • rot (p x) := by
  change q (gain κ x) = _ ∧ p (gain κ x) = _
  simp [gain,act]

lemma reservoir_re (hk : 0 < κ) (e : ℝ) (he : e^2 = κ^2) (x y : Modes) :
    (⟪reservoir κ e x,reservoir κ e y⟫_ℂ).re = mass κ/κ*(⟪x,y⟫_ℂ).re := by
  rw [mode_re,reservoir,q_axes,q_axes,p_axes,p_axes,dotR_act,dotR_act,mode_re]
  have ha : sq (gainScale κ*envScale κ,0) = mass κ/κ := by
    simp only [sq,mul_pow,gainScale_sq hk,env_sq]; ring
  have hb : sq (gainScale κ*e/envScale κ,gainScale κ/envScale κ) = mass κ/κ := by
    simp only [sq,div_pow,mul_pow,gainScale_sq hk,env_sq,he]
    field_simp [(mass_pos κ).ne']
    linarith only [mass_sq κ]
  rw [ha,hb,mul_add]

theorem noise (hk : 0 < κ) (x y : Modes) :
    (H κ).Y x y = ((mass κ/κ*(⟪x,y⟫_ℂ).re:ℝ):ℂ) :=
  congrArg Complex.ofReal (reservoir_re hk _ rfl x y)

lemma reservoir_im (hk : 0 < κ) (e : ℝ) (x y : Modes) :
    (⟪gain κ x,gain κ y⟫_ℂ).im + (⟪reservoir κ e x,reservoir κ e y⟫_ℂ).im =
      e/κ*(⟪x,y⟫_ℂ).im := by
  have he := env_pos κ
  have h : (⟪gain κ x,gain κ y⟫_ℂ).im + (⟪reservoir κ e x,reservoir κ e y⟫_ℂ).im =
      gainScale κ ^ 2 * e * (⟪x,y⟫_ℂ).im := by
    simp only [mode_im,reservoir,gain,q_axes,p_axes,dotR,act_fst,act_snd]
    field_simp
    ring
  rw [h,gainScale_sq hk]
  ring

theorem receiver_ccr (hk : 0 < κ) (x y : Modes) :
    (⟪gain κ x,gain κ y⟫_ℂ).im + (⟪reservoir κ κ x,reservoir κ κ y⟫_ℂ).im =
      (⟪x,y⟫_ℂ).im := by rw [reservoir_im hk,div_self hk.ne',one_mul]

theorem environment_ccr (hk : 0 < κ) (x y : Modes) :
    (⟪reservoir κ κ x,reservoir κ κ y⟫_ℂ).im + (⟪environment κ x,environment κ y⟫_ℂ).im =
      (⟪x,y⟫_ℂ).im := by
  have h := receiver_ccr hk x y
  suffices (⟪environment κ x,environment κ y⟫_ℂ).im = (⟪gain κ x,gain κ y⟫_ℂ).im by linarith
  simp only [mode_im,environment,gain,q_axes,p_axes,dotR,act_fst,act_snd]
  field_simp [(mass_pos κ).ne']
  ring_nf
  simp only [mass_sq]
  ring

theorem cross_ccr (κ : ℝ) (x y : Modes) :
    (⟪gain κ x,reservoir κ κ y⟫_ℂ).im +
    (⟪reservoir κ κ x,environment κ y⟫_ℂ).im = 0 := by
  simp only [mode_im,environment,reservoir,gain,q_axes,p_axes,dotR,act_fst,act_snd]
  field_simp [(env_pos κ).ne',(mass_pos κ).ne']
  ring_nf
  simp only [env_sq]
  ring_nf
  simp only [mass_sq]
  ring

theorem cp (hk : 0 < κ) : (H κ).CP := by
  rw [Gaussian.cp_iff]
  intro x y
  have ht := Form.vacuum_positive Modes (reservoir κ κ x) (reservoir κ κ y)
  have he := receiver_ccr hk x y
  change 2*((⟪x,y⟫_ℂ).im - (⟪gain κ x,gain κ y⟫_ℂ).im) ≤
    (((⟪reservoir κ κ x,reservoir κ κ x⟫_ℂ).re : ℂ)).re +
    (((⟪reservoir κ κ y,reservoir κ κ y⟫_ℂ).re : ℂ)).re
  rw [show (⟪x,y⟫_ℂ).im - (⟪gain κ x,gain κ y⟫_ℂ).im =
    (⟪reservoir κ κ x,reservoir κ κ y⟫_ℂ).im by linarith]
  exact ht

theorem ppt (hk : 0 < κ) : (H κ).PPT := by
  rw [Gaussian.ppt_iff]
  intro x y
  have ht := Form.vacuum_positive Modes (reservoir κ (-κ) x) (reservoir κ (-κ) y)
  have he := reservoir_im hk (-κ) x y
  rw [neg_div,div_self hk.ne',neg_one_mul] at he
  rw [noise hk,noise hk,Complex.ofReal_re,Complex.ofReal_re]
  change 2*(-(⟪x,y⟫_ℂ).im - (⟪gain κ x,gain κ y⟫_ℂ).im) ≤ _
  rw [show -(⟪x,y⟫_ℂ).im - (⟪gain κ x,gain κ y⟫_ℂ).im =
    (⟪reservoir κ (-κ) x,reservoir κ (-κ) y⟫_ℂ).im by linarith]
  change 2*(⟪reservoir κ (-κ) x,reservoir κ (-κ) y⟫_ℂ).im ≤
    (⟪reservoir κ (-κ) x,reservoir κ (-κ) x⟫_ℂ).re +
    (⟪reservoir κ (-κ) y,reservoir κ (-κ) y⟫_ℂ).re at ht
  rwa [reservoir_re hk _ (neg_sq κ),reservoir_re hk _ (neg_sq κ)] at ht

end GaussianActivation.Strength
end
