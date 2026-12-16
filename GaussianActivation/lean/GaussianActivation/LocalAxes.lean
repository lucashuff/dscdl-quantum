module

public import GaussianActivation.Covariances

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Fixed Boson Boson.Receiver
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {κ w : ℝ}

def wire (κ : ℝ) := channel (H κ) Boson.axes Boson.axes
theorem wire_valid (hk : 0 < κ) : (wire κ).Valid := valid _ _ _ (cp hk)

def viewScale (κ w : ℝ) := squeeze κ w/gainScale κ
lemma viewScale_pos (hk : 0 < κ) (hw : 0 < w) :
    0 < viewScale κ w := div_pos (squeeze_pos hk hw) (gainScale_pos hk)

def view (κ w : ℝ) := Lab.device (viewScale κ w)

lemma view_gain (hk : 0 < κ) (hw : 0 < w) (x : Receiver.Phase) :
    q ((H κ).M (view κ w x)) = squeeze κ w • x.1 ∧
    p ((H κ).M (view κ w x)) = (-1/(κ*squeeze κ w)) • rot x.2 := by
  rw [(H_gain κ _).1,(H_gain κ _).2]
  change gainScale κ • (viewScale κ w • x.1) = _ ∧
    (-gainScale κ) • rot ((viewScale κ w)⁻¹ • x.2) = _
  have hr := gainScale_pos hk
  have ht := squeeze_pos hk hw
  have hrot (r : ℝ) (v : Point) : rot (r • v) = r • rot v := by simp [rot]
  rw [hrot,smul_smul,smul_smul,viewScale]
  constructor
  · rw [mul_div_cancel₀ _ hr.ne']
  · congr 1
    rw [inv_div,← mul_div_assoc,neg_mul,← pow_two,gainScale_sq hk]
    ring

lemma view_noise (hk : 0 < κ) (hw : 0 < w) (x : Receiver.Phase) :
    (H κ).Y (view κ w x) (view κ w x) =
      ((mass κ * (squeeze κ w ^ 2 * sq x.1 + 1/(κ^2*squeeze κ w^2)*sq x.2):ℝ):ℂ) := by
  rw [noise hk,mode_re,dotR_self,dotR_self]
  change ((mass κ/κ * (sq (viewScale κ w • x.1) + sq ((viewScale κ w)⁻¹ • x.2)):ℝ):ℂ) = _
  have hs := squeeze_pos hk hw
  rw [sq_smul,sq_smul,inv_pow,viewScale,div_pow,gainScale_sq hk]
  congr 1
  field_simp

def coeff (κ w : ℝ) (r : Point) := (-overlap κ w/κ) • rot r

lemma shift_snd (hk : 0 < κ) (hw : 0 < w) :
    gamma (z κ w) * (D κ w).2 = -overlap κ w/κ := by
  obtain ⟨hz,ht⟩ := z_range hk hw
  have hn := nu_pos hz ht
  have hm := mass_pos κ
  have hh : (1+mass κ*w) * (gamma (z κ w) * (D κ w).2) = -κ * nu (z κ w) := by
    rw [mul_left_comm,shift_relation κ hw,mul_left_comm]
    exact congrArg _ (alpha_eq hz)
  apply mul_left_cancel₀ (show 1+mass κ*w ≠ 0 by positivity)
  rw [hh,overlap]
  have h := nu_sq hk hw
  field_simp at h ⊢
  linarith only [h]

lemma coeff_eq (hk : 0 < κ) (hw : 0 < w) (r : Point) :
    coeff κ w r = gamma (z κ w) • act (D κ w) r - nu (z κ w) • r := by
  rw [coeff,← shift_snd hk hw,act,smul_add,smul_smul,smul_smul]
  have hz : gamma (z κ w) * (D κ w).1 = nu (z κ w) := alpha_eq (z_range hk hw).1
  rw [hz,add_sub_cancel_left]

lemma normal_variance (hk : 0 < κ) (hw : 0 < w) :
    squeeze κ w ^ 2 * (w+mass κ) = nu (z κ w) ∧
      (1/(κ^2*squeeze κ w^2))*(1/w+mass κ) = nu (z κ w) := by
  obtain ⟨hz,ht⟩ := z_range hk hw
  have hn := nu_pos hz ht
  have hm := mass_pos κ
  rw [squeeze_sq hk hw,div_mul_cancel₀ _ (by positivity)]
  refine ⟨rfl,?_⟩
  have h := nu_sq hk hw
  field_simp at h ⊢
  linarith only [h]

lemma quad_view (hk : 0 < κ) (hw : 0 < w) (x : Receiver.Phase) :
    mass κ*(squeeze κ w^2 * sq x.1 + 1/(κ^2*squeeze κ w^2)*sq x.2) +
      (w*sq (squeeze κ w • x.1)+sq ((-1/(κ*squeeze κ w)) • rot x.2)/w) =
        nu (z κ w) * size x := by
  obtain ⟨h1,h2⟩ := normal_variance hk hw
  rw [sq_smul,sq_smul,div_pow,neg_sq,one_pow,mul_pow,
    show sq (rot x.2) = sq x.2 by simp [rot,sq,add_comm],size]
  linear_combination sq x.1 * h1 + sq x.2 * h2

def label (κ w : ℝ) (r : Point) := (Fixed.squeeze w/squeeze κ w) • r

lemma linear_view (hk : 0 < κ) (hw : 0 < w) (r s : Point) (x : Receiver.Phase) :
    -dotR (label κ w r-label κ w s) ((-1/(κ*squeeze κ w)) • rot x.2)/(Fixed.squeeze w*w)
      = dotR (coeff κ w (r-s)) x.2 ∧
    dotR (label κ w r+label κ w s) (squeeze κ w • x.1)/Fixed.squeeze w = dotR (r+s) x.1 := by
  have ht := squeeze_pos hk hw
  have ht' := Fixed.squeeze_pos hw
  rw [coeff,← squeeze_overlap hk hw,label,label,← smul_sub,← smul_add]
  generalize r-s = r'
  generalize r+s = s'
  simp [rot,dotR]
  constructor <;> field_simp

def inputOverlap (κ w : ℝ) (r s : Point) := Real.exp (-overlap κ w * sq (r-s)/2)
lemma scaled_overlap (hk : 0 < κ) (hw : 0 < w) (r s : Point) :
    Fixed.inputOverlap w (label κ w r) (label κ w s) = inputOverlap κ w r s := by
  have ht := squeeze_pos hk hw
  have ht' := Fixed.squeeze_pos hw
  change Real.exp (-Lab.lambda w * sq (_-_)/2) = _
  rw [label,label,← smul_sub,sq_smul,inputOverlap,← Lab.squeeze_lambda hw,← squeeze_overlap hk hw]
  congr 1
  field_simp

def outgoing (κ w : ℝ) (r s : Point) (x : Receiver.Phase) :=
  (inputOverlap κ w r s:ℂ) * osc
    (dotR (coeff κ w (r-s)) x.2 - nu (z κ w)*size x/2) (dotR (r+s) x.1)

theorem physical (hk : 0 < κ) (hw : 0 < w) (r s : Point) (x : Receiver.Phase) :
    (wire κ).act (Lab.letter w (label κ w r) (label κ w s)) (view κ w x)
      = outgoing κ w r s x := by
  rw [wire,action,view_noise hk hw,Lab.letter_value hw,(view_gain hk hw x).1,
    (view_gain hk hw x).2,(linear_view hk hw _ _ _).1,(linear_view hk hw _ _ _).2,
    scaled_overlap hk hw,outgoing]
  have hd : (H κ).d (view κ w x) = 0 := rfl
  rw [hd,mul_left_comm,osc,osc,← Complex.exp_add,← quad_view hk hw x]
  congr 2
  push_cast
  ring

end GaussianActivation.Strength
end
