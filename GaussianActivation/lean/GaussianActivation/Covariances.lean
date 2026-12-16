module

public import GaussianActivation.Thermal

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Fixed
variable {κ w : ℝ}

lemma cross_scale (hk : 0 < κ) (hw : 0 < w) :
    squeeze κ w ^ 2 * ((1+mass κ*w)*(D κ w).1-κ*(D κ w).2)/mass κ =
      gamma (z κ w) := by
  have hm := mass_pos κ
  have h := shift_relation κ hw
  obtain ⟨hz,ht⟩ := z_range hk hw
  have ha : (D κ w).1 ≠ 0 := by
    change alpha (z κ w) ≠ 0
    unfold alpha
    positivity
  have hj : ((1+mass κ*w)*(D κ w).1-κ*(D κ w).2) * (D κ w).1 =
      (1+mass κ*w)*sq (D κ w) := by
    unfold sq
    linear_combination -(D κ w).2 * h
  apply mul_right_cancel₀ ha
  rw [div_mul_eq_mul_div,mul_assoc,hj,shift_scale hk hw,squeeze_sq hk hw,
    show (D κ w).1 = alpha (z κ w) from rfl,alpha_eq hz]
  field_simp

def environmentRotation (κ w : ℝ) := (Real.sqrt (sq (D κ w)))⁻¹ • D κ w

lemma orthogonal_rotation (hk : 0 < κ) (hw : 0 < w) :
    sq (environmentRotation κ w) = 1 ∧
    0 < (environmentRotation κ w).1 ∧
    (1+mass κ*w)*(environmentRotation κ w).2 = -κ*(environmentRotation κ w).1 := by
  have hm := mass_pos κ
  have hs : 0 < sq (D κ w) := by rw [shift_norm hk hw]; positivity
  have hz := (z_range hk hw).1
  unfold environmentRotation
  refine ⟨?_,?_,?_⟩
  · rw [sq_smul,inv_pow,Real.sq_sqrt hs.le,inv_mul_cancel₀ hs.ne']
  · change 0 < (Real.sqrt (sq (D κ w)))⁻¹ * alpha (z κ w)
    unfold alpha
    positivity
  · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (Real.sqrt (sq (D κ w)))⁻¹ * shift_relation κ hw

def localB (κ w : ℝ) (x : Point) := join ((squeeze κ w/gainScale κ) • x) 0
def localE (κ w : ℝ) (x : Point) :=
  join ((squeeze κ w/(gainScale κ*envScale κ)) • act (dual (D κ w)) x) 0

lemma local_positions (hk : 0 < κ) (w : ℝ) (x : Point) :
    q (gain κ (localB κ w x)) = squeeze κ w • x ∧
    q (reservoir κ κ (localB κ w x)) = (squeeze κ w * envScale κ) • x ∧
    q (reservoir κ κ (localE κ w x)) = squeeze κ w • act (dual (D κ w)) x ∧
    q (environment κ (localE κ w x)) =
      (squeeze κ w/(mass κ*envScale κ)) • act (1,-κ) (act (dual (D κ w)) x) := by
  have hr : 0 < gainScale κ := gainScale_pos hk
  have he := env_pos κ
  have hm := mass_pos κ
  simp only [localB,localE,environment,gain,reservoir,q_axes,q_join]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    ext <;> simp only [act_fst,act_snd,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      field_simp <;> ring

lemma covariance_B (hk : 0 < κ) (hw : 0 < w) (x y : Point) :
    position w (q (gain κ (localB κ w x))) (q (gain κ (localB κ w y)))
      (q (reservoir κ κ (localB κ w x))) (q (reservoir κ κ (localB κ w y))) =
      nu (z κ w)*dotR x y := by
  have hx := local_positions hk w x
  have hy := local_positions hk w y
  rw [hx.1,hy.1,hx.2.1,hy.2.1]
  have hm := mass_pos κ
  calc
    _ = squeeze κ w^2 * (w + envScale κ^2) * dotR x y := by simp [position,dotR]; ring
    _ = _ := by rw [squeeze_sq hk hw,env_sq,div_mul_cancel₀ _ (by positivity)]

lemma covariance_E (hk : 0 < κ) (hw : 0 < w) (x y : Point) :
    position w (q (reservoir κ κ (localE κ w x))) (q (reservoir κ κ (localE κ w y)))
      (q (environment κ (localE κ w x))) (q (environment κ (localE κ w y))) =
      nu (z κ w)*dotR x y := by
  have hx := (local_positions hk w x).2.2
  have hy := (local_positions hk w y).2.2
  have hm := mass_pos κ
  have he := env_pos κ
  have hf : sq (1,-κ) = mass κ^2 := by simp [sq,mass_sq]
  rw [hx.1,hy.1,hx.2,hy.2,position,dot_scaled,dot_scaled,dotR_act,dotR_act,dotR_act,hf,dual_sq]
  rw [← pow_two,← pow_two,div_pow,mul_pow,squeeze_sq hk hw,env_sq,shift_scale hk hw]
  field_simp
  ring

lemma cross_vector (hk : 0 < κ) (hw : 0 < w) (x : Point) :
    (w*squeeze κ w^2) • act (dual (D κ w)) x +
    (squeeze κ w^2/mass κ) • act (1,-κ) (act (dual (D κ w)) x) =
    gamma (z κ w) • x := by
  have hm := mass_pos κ
  have hz := shift_relation κ hw
  rw [← cross_scale hk hw]
  ext <;> simp only [act_fst,act_snd,dual,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
  · linear_combination -squeeze κ w^2 * x.2 * hz
  · linear_combination squeeze κ w^2 * x.1 * hz

lemma covariance_BE (hk : 0 < κ) (hw : 0 < w) (x y : Point) :
    position w (q (gain κ (localB κ w x))) (q (reservoir κ κ (localE κ w y)))
      (q (reservoir κ κ (localB κ w x))) (q (environment κ (localE κ w y))) =
      gamma (z κ w)*dotR x y := by
  have hx := local_positions hk w x
  have hy := (local_positions hk w y).2.2
  have hm := mass_pos κ
  have he := env_pos κ
  rw [hx.1,hy.1,hx.2.1,hy.2,position,dot_scaled,dot_scaled]
  have hg := congrArg (dotR x) (cross_vector hk hw y)
  have hp : squeeze κ w * envScale κ * (squeeze κ w/(mass κ*envScale κ)) = squeeze κ w^2/mass κ := by
    field_simp
  rw [hp]
  simp only [dotR,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hg ⊢
  linear_combination hg

/-- The same real position translation is measured by both outputs. -/
lemma displacement (hk : 0 < κ) (hw : 0 < w) (x r : Point) :
    dotR (q (gain κ (localB κ w x))) ((squeeze κ w)⁻¹ • r) = dotR x r ∧
    dotR (q (reservoir κ κ (localE κ w x))) ((squeeze κ w)⁻¹ • r) = dotR x (act (D κ w) r) := by
  have hx := local_positions hk w x
  rw [hx.1,hx.2.2.1,dot_scaled,dot_scaled,mul_inv_cancel₀ (squeeze_pos hk hw).ne',dual_dot]
  simp

end GaussianActivation.Strength
end
