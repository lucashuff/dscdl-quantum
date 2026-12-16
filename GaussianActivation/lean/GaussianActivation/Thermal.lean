module

public import GaussianActivation.Dilation

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Fixed Filter Topology

def thermal (κ w : ℝ) := Real.sqrt (κ^2*w / ((w+mass κ)*(1+mass κ*w)))
def z (κ w : ℝ) := Real.sqrt ((1-thermal κ w)/(1+thermal κ w))
def D (κ w : ℝ) : Point :=
  (alpha (z κ w), -κ*alpha (z κ w)/(1+mass κ*w))
def setting (κ w : ℝ) := (z κ w, D κ w)
def edge (κ : ℝ) : ℝ × Point := (1,1,-κ)

variable {κ w : ℝ}

theorem thermal_range (hk : 0 < κ) (hw : 0 < w) :
    0 < thermal κ w ∧ thermal κ w < 1 := by
  have hm := mass_pos κ
  have hl : κ^2*w / ((w+mass κ)*(1+mass κ*w)) < 1 := by
    rw [div_lt_iff₀ (by positivity), one_mul]
    nlinarith only [hm,hw,show 0 < mass κ * w^2 by positivity,
      congrArg (fun t : ℝ => t*w) (mass_sq κ)]
  unfold thermal
  exact ⟨by positivity, by simpa using Real.sqrt_lt_sqrt (by positivity) hl⟩

theorem z_range (hk : 0 < κ) (hw : 0 < w) :
    0 < z κ w ∧ z κ w < 1 := by
  obtain ⟨ht,hu⟩ := thermal_range hk hw
  have hb := sub_pos.mpr hu
  have hl : (1-thermal κ w)/(1+thermal κ w) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  unfold z
  exact ⟨by positivity, by simpa using Real.sqrt_lt_sqrt (by positivity) hl⟩

@[simp] theorem thermal_zero (κ : ℝ) : thermal κ 0 = 0 := by simp [thermal]
@[simp] theorem z_zero (κ : ℝ) : z κ 0 = 1 := by simp [z]
@[simp] theorem setting_zero (κ : ℝ) : setting κ 0 = edge κ := by
  norm_num [setting, D, alpha, edge]

theorem squeezing_limit (κ : ℝ) : Tendsto (setting κ) (𝓝[>] 0) (𝓝 (edge κ)) := by
  have hm := mass_pos κ
  have ht : ContinuousAt (thermal κ) 0 := by
    unfold thermal
    fun_prop (disch := simp; positivity)
  have hr : ContinuousAt (z κ) 0 := by
    unfold z
    fun_prop (disch := simp)
  have hc : ContinuousAt (setting κ) 0 := by
    unfold setting D alpha
    fun_prop (disch := simp)
  rw [← setting_zero]
  exact tendsto_nhdsWithin_of_tendsto_nhds hc

lemma z_sq (hk : 0 < κ) (hw : 0 < w) :
    z κ w^2 = (1-thermal κ w)/(1+thermal κ w) := by
  obtain ⟨hp,ht⟩ := thermal_range hk hw
  exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ht.le) (by positivity))

lemma nu_inv (hk : 0 < κ) (hw : 0 < w) : nu (z κ w) * thermal κ w = 1 := by
  obtain ⟨hz,ht⟩ := z_range hk hw
  have hp := (thermal_range hk hw).1
  unfold nu
  rw [div_mul_eq_mul_div,div_eq_iff (sq_gap hz ht).ne',one_mul,z_sq hk hw]
  field_simp
  ring

lemma nu_sq (hk : 0 < κ) (hw : 0 < w) :
    nu (z κ w)^2 = (w+mass κ)*(1+mass κ*w)/(κ^2*w) := by
  have hm := mass_pos κ
  have ht : thermal κ w^2 = κ^2*w/((w+mass κ)*(1+mass κ*w)) :=
    Real.sq_sqrt (by positivity)
  have he := congrArg (fun t : ℝ => t^2) (nu_inv hk hw)
  simp only [mul_pow,ht,one_pow] at he
  field_simp at he ⊢
  exact he

lemma local_variance (hk : 0 < κ) (hw : 0 < w) :
    nu (z κ w)^2 = (w+mass κ)*(1/w+mass κ)/κ^2 ∧
    nu (z κ w)^2 = mass κ^2*(w+1/mass κ)*(1/w+1/mass κ)/κ^2 := by
  have hm := mass_pos κ
  rw [nu_sq hk hw]
  constructor <;> field_simp
  ring

lemma shift_relation (κ : ℝ) (hw : 0 < w) :
    (1+mass κ*w)*(D κ w).2 = -κ*(D κ w).1 :=
  mul_div_cancel₀ _ (by have := mass_pos κ; positivity)

private lemma shift_aux {a b c : ℝ} (hk : 0 < κ) (hb : 0 < b) (hc : 0 < c) (g : ℝ)
    (h : g^2 = c-1) (ha : g^2*a^2 = c) (he : b/κ^2 + c/b = c-1) :
    a^2 + (-κ*a/b)^2 = 1 + κ^2/b := by
  have hg : 0 < g^2 := by rw [h,← he]; positivity
  apply mul_left_cancel₀ hg.ne'
  rw [mul_add,ha,div_pow,mul_pow,neg_sq,← mul_div_assoc,mul_left_comm (g^2),ha,h]
  field_simp at he ⊢
  linear_combination he

theorem shift_norm (hk : 0 < κ) (hw : 0 < w) :
    sq (D κ w) = 1+κ^2/(1+mass κ*w) := by
  obtain ⟨hz,ht⟩ := z_range hk hw
  have hm := mass_pos κ
  have hν := nu_pos hz ht
  apply shift_aux (c := nu (z κ w)^2) hk (by positivity) (by positivity) (gamma (z κ w))
  · linarith only [Fixed.pure hz ht]
  · rw [← mul_pow,show (D κ w).1 = alpha (z κ w) from rfl,alpha_eq hz]
  · rw [nu_sq hk hw]
    field_simp
    linear_combination -w * mass_sq κ

theorem shift_scale (hk : 0 < κ) (hw : 0 < w) :
    sq (D κ w) = mass κ * (w+mass κ) / (1+mass κ*w) := by
  have hm := mass_pos κ
  rw [shift_norm hk hw]
  field_simp
  linarith only [mass_sq κ]

def overlap (κ w : ℝ) := (w+mass κ)/(w*nu (z κ w))

theorem overlap_scale (hk : 0 < κ) (hw : 0 < w) :
    nu (z κ w) * (1 + sq (D κ w)) - 2 * gamma (z κ w) * (D κ w).1 =
      overlap κ w := by
  obtain ⟨hz,ht⟩ := z_range hk hw
  have hm := mass_pos κ
  have hν := nu_pos hz ht
  rw [shift_norm hk hw,mul_assoc 2,show (D κ w).1 = alpha (z κ w) from rfl,alpha_eq hz,
    overlap]
  have h := nu_sq hk hw
  field_simp at h ⊢
  linarith only [h]

def squeeze (κ w : ℝ) := Real.sqrt (nu (z κ w)/(w+mass κ))
lemma squeeze_pos (hk : 0 < κ) (hw : 0 < w) : 0 < squeeze κ w := by
  obtain ⟨hz,ht⟩ := z_range hk hw
  exact Real.sqrt_pos_of_pos (div_pos (nu_pos hz ht) (add_pos hw (mass_pos κ)))
lemma squeeze_sq (hk : 0 < κ) (hw : 0 < w) :
    squeeze κ w^2 = nu (z κ w)/(w+mass κ) := by
  obtain ⟨hz,ht⟩ := z_range hk hw
  exact Real.sq_sqrt (div_pos (nu_pos hz ht) (add_pos hw (mass_pos κ))).le

lemma squeeze_overlap (hk : 0 < κ) (hw : 0 < w) :
    1/(w*squeeze κ w^2) = overlap κ w := by
  obtain ⟨hz,ht⟩ := z_range hk hw
  have hm := mass_pos κ
  have hn := nu_pos hz ht
  rw [squeeze_sq hk hw,overlap]
  field_simp

end GaussianActivation.Strength
end
