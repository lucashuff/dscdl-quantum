module

public import GaussianActivation.Seed

@[expose] public section
noncomputable section
namespace GaussianActivation
open Matrix
open scoped ComplexOrder InnerProductSpace

/- Real position and momentum coordinates for the fixed two-mode dilation. -/
def dotR (p q : Point) := p.1*q.1 + p.2*q.2

lemma dotR_self (p : Point) : dotR p p = sq p := by simp [sq,dotR,pow_two]
lemma dotR_comm (p q : Point) : dotR p q = dotR q p := by unfold dotR; ring

lemma act_fst (D p : Point) : (act D p).1 = D.1*p.1 + D.2*p.2 := rfl
lemma act_snd (D p : Point) : (act D p).2 = D.1*p.2 - D.2*p.1 := by
  simp [act,rot,sub_eq_add_neg]

@[simp] lemma act_zero (D : Point) : act D 0 = 0 := by simp [act,rot]
lemma act_add (D p q : Point) : act D (p+q) = act D p + act D q := by
  ext <;> simp [act_fst,act_snd] <;> ring
lemma act_sub (D p q : Point) : act D (p-q) = act D p - act D q := by
  ext <;> simp [act_fst,act_snd] <;> ring
lemma act_smul (D : Point) (t : ℝ) (p : Point) : act D (t • p) = t • act D p := by
  ext <;> simp [act_fst,act_snd] <;> ring
lemma dotR_act (D p q : Point) : dotR (act D p) (act D q) = sq D * dotR p q := by
  simp only [sq,dotR,act_fst,act_snd]
  ring
lemma sq_act (D p : Point) : sq (act D p) = sq D * sq p := by
  rw [← dotR_self,dotR_act,dotR_self]
lemma sq_smul (t : ℝ) (p : Point) : sq (t • p) = t^2 * sq p := by
  simp [sq]; ring
lemma sq_nn (p : Point) : 0 ≤ sq p := by unfold sq; positivity
@[simp] lemma sq_zero : sq 0 = 0 := by simp [sq]
lemma sq_dist (p q : Point) : sq (p-q) = sq p + sq q - 2 * dotR p q := by
  simp [sq,dotR]; ring
lemma sq_dist_comm (p q : Point) : sq (p-q) = sq (q-p) := by
  rw [sq_dist,sq_dist,dotR_comm,add_comm (sq p)]
lemma dotR_act_self (D p : Point) : dotR p (act D p) = D.1 * sq p := by
  simp only [dotR,sq,act_fst,act_snd]
  ring
lemma act_comp (D E p : Point) : act D (act E p) =
    act (D.1*E.1 - D.2*E.2,D.1*E.2 + D.2*E.1) p := by
  ext <;> simp only [act_fst,act_snd] <;> ring

namespace Fixed

abbrev Modes := Ket (Fin 2)
def q (z : Modes) : Point := ((z 0).re,(z 1).re)
def p (z : Modes) : Point := ((z 0).im,(z 1).im)
def join (x y : Point) : Modes :=
  WithLp.toLp 2 ![Complex.mk x.1 y.1,Complex.mk x.2 y.2]

@[simp] lemma q_join (x y : Point) : q (join x y) = x := rfl
@[simp] lemma p_join (x y : Point) : p (join x y) = y := rfl
@[ext] lemma eq_of_qp {x y : Modes} (h : q x = q y) (k : p x = p y) : x = y := by
  ext i
  fin_cases i
  · exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.fst k)
  · exact Complex.ext (congrArg Prod.snd h) (congrArg Prod.snd k)

@[simp] lemma q_add (x y : Modes) : q (x+y) = q x + q y := rfl
@[simp] lemma p_add (x y : Modes) : p (x+y) = p x + p y := rfl
@[simp] lemma q_smul (t : ℝ) (x : Modes) : q (t • x) = t • q x := by ext <;> simp [q]
@[simp] lemma p_smul (t : ℝ) (x : Modes) : p (t • x) = t • p x := by ext <;> simp [p]

lemma mode_re (x y : Modes) : (⟪x,y⟫_ℂ).re = dotR (q x) (q y) + dotR (p x) (p y) := by
  simp [ip_eq,dotProduct,Fin.sum_univ_two,q,p,dotR,Complex.mul_re]
  ring
lemma mode_im (x y : Modes) : (⟪x,y⟫_ℂ).im = dotR (q x) (p y) - dotR (p x) (q y) := by
  simp [ip_eq,dotProduct,Fin.sum_univ_two,q,p,dotR,Complex.mul_im]
  ring

def axes (a b : Point) : Modes →ₗ[ℝ] Modes where
  toFun z := join (act a (q z)) (act b (p z))
  map_add' x y := by apply eq_of_qp <;> simp [act_add]
  map_smul' t x := by apply eq_of_qp <;> simp [act_smul]

@[simp] lemma q_axes (a b : Point) (z : Modes) : q (axes a b z) = act a (q z) := rfl
@[simp] lemma p_axes (a b : Point) (z : Modes) : p (axes a b z) = act b (p z) := rfl

def kappa : ℝ := 1/2
def root := Real.sqrt 2
def envScale := Real.sqrt mass
lemma root_sq : root^2 = 2 := Real.sq_sqrt (by norm_num)
lemma envScale_sq : envScale^2 = mass := Real.sq_sqrt mass_pos.le
lemma envScale_pos : 0 < envScale := Real.sqrt_pos_of_pos mass_pos

/-- The adjoint gain on test vectors is sqrt(2) diag(I,-R).
The reservoir momentum coefficient is (R + I/2) sqrt(2/m). -/
def gain := axes (root,0) (0,-root)
def reservoir (e : ℝ) := axes (root*envScale,0) (root*e/envScale,root/envScale)
def envGain := axes (root*envScale,0)
  (root*kappa/envScale,root/envScale)
def envReservoir := axes (root/mass,-root*kappa/mass) (-root*kappa/mass,-root/mass)

def H : Gaussian Modes Modes where
  M := gain
  Y := ((Form.vacuum Modes).pull (reservoir kappa)).evenPart
  realY _ _ := Complex.ofReal_im _
  d := 0

lemma H_gain (x : Modes) : q (H.M x) = root • q x ∧ p (H.M x) = (-root) • rot (p x) := by
  change q (gain x) = _ ∧ p (gain x) = _
  simp [gain,act]

lemma reservoir_re (e : ℝ) (he : e^2 = 1/4) (x y : Modes) :
    (⟪reservoir e x,reservoir e y⟫_ℂ).re = 2*mass*(⟪x,y⟫_ℂ).re := by
  rw [mode_re,reservoir,q_axes,q_axes,p_axes,p_axes,dotR_act,dotR_act,mode_re]
  have ha : sq (root*envScale,0) = 2*mass := by
    simp only [sq,mul_pow,root_sq,envScale_sq]; ring
  have hb : sq (root*e/envScale,root/envScale) = 2*mass := by
    simp only [sq,div_pow,mul_pow,root_sq,envScale_sq,he]
    field_simp [mass_pos.ne']
    linarith only [mass_sq]
  rw [ha,hb,mul_add]

theorem noise (x y : Modes) : H.Y x y = ((mass/kappa * (⟪x,y⟫_ℂ).re : ℝ) : ℂ) := by
  change ((⟪reservoir kappa x,reservoir kappa y⟫_ℂ).re : ℂ) = _
  rw [reservoir_re _ (by norm_num [kappa]),kappa]
  push_cast
  ring

lemma reservoir_im (e : ℝ) (x y : Modes) :
    (⟪gain x,gain y⟫_ℂ).im + (⟪reservoir e x,reservoir e y⟫_ℂ).im =
      2*e*(⟪x,y⟫_ℂ).im := by
  simp only [mode_im,reservoir,gain,q_axes,p_axes,dotR,act_fst,act_snd]
  field_simp [envScale_pos.ne']
  ring_nf
  simp only [root_sq]
  ring

theorem receiver_ccr (x y : Modes) :
    (⟪gain x,gain y⟫_ℂ).im + (⟪reservoir kappa x,reservoir kappa y⟫_ℂ).im =
      (⟪x,y⟫_ℂ).im := by rw [reservoir_im]; unfold kappa; ring

theorem environment_ccr (x y : Modes) :
    (⟪envGain x,envGain y⟫_ℂ).im + (⟪envReservoir x,envReservoir y⟫_ℂ).im =
      (⟪x,y⟫_ℂ).im := by
  rw [show envGain = reservoir kappa from rfl]
  have h := receiver_ccr x y
  suffices (⟪envReservoir x,envReservoir y⟫_ℂ).im = (⟪gain x,gain y⟫_ℂ).im by linarith
  simp only [mode_im,envReservoir,gain,q_axes,p_axes,dotR,act_fst,act_snd,kappa]
  field_simp [mass_pos.ne']
  ring_nf
  simp only [mass_sq]
  ring

theorem cross_ccr (x y : Modes) :
    (⟪gain x,envGain y⟫_ℂ).im + (⟪reservoir kappa x,envReservoir y⟫_ℂ).im = 0 := by
  simp only [mode_im,envReservoir,envGain,reservoir,gain,q_axes,p_axes,
    dotR,act_fst,act_snd,kappa]
  field_simp [envScale_pos.ne',mass_pos.ne']
  ring_nf
  simp only [envScale_sq]
  ring_nf
  simp only [mass_sq]
  ring

theorem cp : H.CP := by
  rw [Gaussian.cp_iff]
  intro x y
  have ht := Form.vacuum_positive Modes (reservoir kappa x) (reservoir kappa y)
  have he := receiver_ccr x y
  change 2*((⟪x,y⟫_ℂ).im - (⟪gain x,gain y⟫_ℂ).im) ≤
    (((⟪reservoir kappa x,reservoir kappa x⟫_ℂ).re : ℂ)).re +
    (((⟪reservoir kappa y,reservoir kappa y⟫_ℂ).re : ℂ)).re
  rw [show (⟪x,y⟫_ℂ).im - (⟪gain x,gain y⟫_ℂ).im =
    (⟪reservoir kappa x,reservoir kappa y⟫_ℂ).im by linarith]
  exact ht

theorem ppt : H.PPT := by
  rw [Gaussian.ppt_iff]
  intro x y
  have ht := Form.vacuum_positive Modes (reservoir (-kappa) x) (reservoir (-kappa) y)
  have he := reservoir_im (-kappa) x y
  have hu : 2*(-kappa) = -1 := by norm_num [kappa]
  rw [hu,neg_one_mul] at he
  rw [noise,noise,Complex.ofReal_re,Complex.ofReal_re]
  change 2*(-(⟪x,y⟫_ℂ).im - (⟪gain x,gain y⟫_ℂ).im) ≤ _
  rw [show -(⟪x,y⟫_ℂ).im - (⟪gain x,gain y⟫_ℂ).im =
    (⟪reservoir (-kappa) x,reservoir (-kappa) y⟫_ℂ).im by linarith]
  change 2*(⟪reservoir (-kappa) x,reservoir (-kappa) y⟫_ℂ).im ≤
    (⟪reservoir (-kappa) x,reservoir (-kappa) x⟫_ℂ).re +
    (⟪reservoir (-kappa) y,reservoir (-kappa) y⟫_ℂ).re at ht
  rw [reservoir_re _ (by norm_num [kappa]),reservoir_re _ (by norm_num [kappa])] at ht
  rwa [show mass/kappa = 2*mass by unfold kappa; ring]

end Fixed
end GaussianActivation

namespace GaussianActivation.Fixed
open Real

def nu (z : ℝ) := (1+z^2)/(1-z^2)
def gamma (z : ℝ) := 2*z/(1-z^2)

lemma nu_pos {z : ℝ} (hz : 0 < z) (ht : z < 1) :
    0 < nu z := div_pos (by positivity) (sq_gap hz ht)
lemma gamma_pos {z : ℝ} (hz : 0 < z) (ht : z < 1) :
    0 < gamma z := div_pos (by positivity) (sq_gap hz ht)

lemma pure {z : ℝ} (hz : 0 < z) (ht : z < 1) : nu z ^2 - gamma z ^2 = 1 := by
  have h := sq_gap hz ht
  unfold nu gamma
  field_simp
  ring

lemma alpha_eq {z : ℝ} (hz : 0 < z) : gamma z * alpha z = nu z := by
  unfold gamma alpha nu
  rw [div_mul_div_comm,mul_comm (1-z^2),mul_div_mul_left _ _ (by positivity : 2*z ≠ 0)]

lemma az {z : ℝ} (hz : 0 < z) : 2*z * alpha z = 1+z^2 :=
  mul_div_cancel₀ _ (by positivity)

lemma ratio_sq {w : ℝ} (hw : 0 < w) :
    ratio w^2 = (1-thermal w)/(1+thermal w) := by
  obtain ⟨hp,ht⟩ := thermal_range hw
  exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ht.le) (by positivity))

lemma nu_inv {w : ℝ} (hw : 0 < w) : nu (ratio w) * thermal w = 1 := by
  obtain ⟨hz,ht⟩ := ratio_range hw
  have hp := (thermal_range hw).1
  unfold nu
  rw [div_mul_eq_mul_div,div_eq_iff (sq_gap hz ht).ne',one_mul,ratio_sq hw]
  field_simp
  ring

lemma nu_sq {w : ℝ} (hw : 0 < w) :
    nu (ratio w)^2 = 4*(w+mass)*(1+mass*w)/w := by
  have hm := mass_pos
  have ht : thermal w^2 = w/(4*(w+mass)*(1+mass*w)) := Real.sq_sqrt (by positivity)
  have he := congrArg (fun t : ℝ => t^2) (nu_inv hw)
  simp only [mul_pow,ht,one_pow] at he
  field_simp at he ⊢
  exact he

lemma local_variance {w : ℝ} (hw : 0 < w) :
    nu (ratio w)^2 = (w+mass)*(1/w+mass)/kappa^2 ∧
    nu (ratio w)^2 = mass^2*(w+1/mass)*(1/w+1/mass)/kappa^2 := by
  have hm := mass_pos
  rw [nu_sq hw,kappa]
  constructor <;> field_simp <;> ring

lemma shift_relation {w : ℝ} (hw : 0 < w) :
    (1+mass*w) * (shiftD w).2 = -kappa * (shiftD w).1 := by
  have hm := mass_pos
  simp only [kappa,shiftD]
  field_simp

private lemma shift_aux {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (g : ℝ)
    (h : g^2 = c-1) (ha : g^2*a^2 = c) (he : 4*b + c/b = c-1) :
    a^2 + (-a/(2*b))^2 = 1 + 1/(4*b) := by
  have hg : 0 < g^2 := by rw [h,← he]; positivity
  apply mul_left_cancel₀ hg.ne'
  rw [mul_add,ha,div_pow,← mul_div_assoc,neg_sq,ha,h]
  field_simp at he ⊢
  linarith only [he]

theorem shift_norm {w : ℝ} (hw : 0 < w) :
    sq (shiftD w) = 1+1/(4*(1+mass*w)) := by
  obtain ⟨hz,ht⟩ := ratio_range hw
  have hm := mass_pos
  have hν := nu_pos hz ht
  apply shift_aux (c := nu (ratio w)^2) (by positivity) (by positivity) (gamma (ratio w))
  · linarith only [pure hz ht]
  · rw [← mul_pow,show (shiftD w).1 = alpha (ratio w) from rfl,alpha_eq hz]
  · rw [nu_sq hw]
    field_simp
    linear_combination -4 * w * mass_sq

theorem shift_scale {w : ℝ} (hw : 0 < w) :
    sq (shiftD w) = mass * (w+mass) / (1+mass*w) := by
  have hm := mass_pos
  rw [shift_norm hw]
  field_simp
  linarith only [mass_sq]

/-- Position-overlap coefficient before and after the dilation. -/
theorem overlap_scale {w : ℝ} (hw : 0 < w) :
    nu (ratio w) * (1 + sq (shiftD w)) - 2 * gamma (ratio w) * (shiftD w).1 =
      (w+mass)/(w*nu (ratio w)) := by
  obtain ⟨hz,ht⟩ := ratio_range hw
  have hm := mass_pos
  have hν := nu_pos hz ht
  rw [shift_norm hw,mul_assoc 2,show (shiftD w).1 = alpha (ratio w) from rfl,alpha_eq hz]
  have h := nu_sq hw
  field_simp at h ⊢
  linarith only [h]

def squeeze (w : ℝ) := Real.sqrt (nu (ratio w)/(w+mass))
lemma squeeze_pos {w : ℝ} (hw : 0 < w) : 0 < squeeze w := by
  obtain ⟨hz,ht⟩ := ratio_range hw
  exact Real.sqrt_pos_of_pos (div_pos (nu_pos hz ht) (add_pos hw mass_pos))
lemma squeeze_sq {w : ℝ} (hw : 0 < w) :
    squeeze w^2 = nu (ratio w)/(w+mass) := by
  obtain ⟨hz,ht⟩ := ratio_range hw
  exact Real.sq_sqrt (div_pos (nu_pos hz ht) (add_pos hw mass_pos)).le

lemma cross_scale {w : ℝ} (hw : 0 < w) :
    squeeze w ^ 2 * ((1+mass*w)*(shiftD w).1-kappa*(shiftD w).2)/mass =
      gamma (ratio w) := by
  have hm := mass_pos
  have h := shift_relation hw
  obtain ⟨hz,ht⟩ := ratio_range hw
  have ha : (shiftD w).1 ≠ 0 := by
    change alpha (ratio w) ≠ 0
    unfold alpha
    positivity
  have hj : ((1+mass*w)*(shiftD w).1-kappa*(shiftD w).2) * (shiftD w).1 =
      (1+mass*w)*sq (shiftD w) := by
    unfold sq
    linear_combination -(shiftD w).2 * h
  apply mul_right_cancel₀ ha
  rw [div_mul_eq_mul_div,mul_assoc,hj,shift_scale hw,squeeze_sq hw,
    show (shiftD w).1 = alpha (ratio w) from rfl,alpha_eq hz]
  field_simp

def environmentRotation (w : ℝ) := (Real.sqrt (sq (shiftD w)))⁻¹ • shiftD w

lemma orthogonal_rotation {w : ℝ} (hw : 0 < w) :
    sq (environmentRotation w) = 1 ∧
    0 < (environmentRotation w).1 ∧
    (1+mass*w)*(environmentRotation w).2 = -kappa*(environmentRotation w).1 := by
  have hm := mass_pos
  have hs : 0 < sq (shiftD w) := by rw [shift_norm hw]; positivity
  have hz := (ratio_range hw).1
  unfold environmentRotation
  refine ⟨?_,?_,?_⟩
  · rw [sq_smul,inv_pow,Real.sq_sqrt hs.le,inv_mul_cancel₀ hs.ne']
  · change 0 < (Real.sqrt (sq (shiftD w)))⁻¹ * alpha (ratio w)
    unfold alpha
    positivity
  · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (Real.sqrt (sq (shiftD w)))⁻¹ * shift_relation hw

end GaussianActivation.Fixed

namespace GaussianActivation
namespace Fixed

def dual (D : Point) : Point := (D.1,-D.2)

@[simp] lemma dual_sq (D : Point) : sq (dual D) = sq D := by simp [dual,sq]
lemma dual_dot (D x y : Point) : dotR (act (dual D) x) y = dotR x (act D y) := by
  simp only [dotR,act_fst,act_snd,dual]
  ring

def localB (w : ℝ) (x : Point) := join ((squeeze w/root) • x) 0
def localE (w : ℝ) (x : Point) :=
  join ((squeeze w/(root*envScale)) • act (dual (shiftD w)) x) 0

lemma local_positions (w : ℝ) (x : Point) :
    q (gain (localB w x)) = squeeze w • x ∧
    q (reservoir kappa (localB w x)) = (squeeze w * envScale) • x ∧
    q (envGain (localE w x)) = squeeze w • act (dual (shiftD w)) x ∧
    q (envReservoir (localE w x)) =
      (squeeze w/(mass*envScale)) • act (1,-kappa) (act (dual (shiftD w)) x) := by
  have hr : 0 < root := by unfold root; positivity
  have he := envScale_pos
  have hm := mass_pos
  simp only [localB,localE,envGain,envReservoir,gain,reservoir,q_axes,q_join]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    ext <;> simp only [act_fst,act_snd,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      field_simp <;> ring

def position (w : ℝ) (u v r s : Point) : ℝ := w*dotR u v + dotR r s

lemma covariance_B {w : ℝ} (hw : 0 < w) (x y : Point) :
    position w (q (gain (localB w x))) (q (gain (localB w y)))
      (q (reservoir kappa (localB w x))) (q (reservoir kappa (localB w y))) =
      nu (ratio w)*dotR x y := by
  have hx := local_positions w x
  have hy := local_positions w y
  rw [hx.1,hy.1,hx.2.1,hy.2.1]
  have hm := mass_pos
  calc
    _ = squeeze w^2 * (w + envScale^2) * dotR x y := by simp [position,dotR]; ring
    _ = _ := by rw [squeeze_sq hw,envScale_sq,div_mul_cancel₀ _ (by positivity)]

lemma dot_scaled (a b : ℝ) (x y : Point) :
    dotR (a • x) (b • y) = a*b*dotR x y := by simp [dotR]; ring

lemma covariance_E {w : ℝ} (hw : 0 < w) (x y : Point) :
    position w (q (envGain (localE w x))) (q (envGain (localE w y)))
      (q (envReservoir (localE w x))) (q (envReservoir (localE w y))) =
      nu (ratio w)*dotR x y := by
  have hx := (local_positions w x).2.2
  have hy := (local_positions w y).2.2
  have hm := mass_pos
  have he := envScale_pos
  have hf : sq (1,-kappa) = mass^2 := by norm_num [sq,kappa,mass_sq]
  rw [hx.1,hy.1,hx.2,hy.2,position,dot_scaled,dot_scaled,dotR_act,dotR_act,dotR_act,hf,dual_sq]
  rw [← pow_two,← pow_two,div_pow,mul_pow,squeeze_sq hw,envScale_sq,shift_scale hw]
  field_simp
  ring

lemma cross_vector {w : ℝ} (hw : 0 < w) (x : Point) :
    (w*squeeze w^2) • act (dual (shiftD w)) x +
    (squeeze w^2/mass) • act (1,-kappa) (act (dual (shiftD w)) x) =
    gamma (ratio w) • x := by
  have hm := mass_pos
  have hz := shift_relation hw
  rw [← cross_scale hw]
  ext <;> simp only [act_fst,act_snd,dual,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
  · linear_combination -squeeze w^2 * x.2 * hz
  · linear_combination squeeze w^2 * x.1 * hz

lemma covariance_BE {w : ℝ} (hw : 0 < w) (x y : Point) :
    position w (q (gain (localB w x))) (q (envGain (localE w y)))
      (q (reservoir kappa (localB w x))) (q (envReservoir (localE w y))) =
      gamma (ratio w)*dotR x y := by
  have hx := local_positions w x
  have hy := (local_positions w y).2.2
  have hm := mass_pos
  have he := envScale_pos
  rw [hx.1,hy.1,hx.2.1,hy.2,position,dot_scaled,dot_scaled]
  have hg := congrArg (dotR x) (cross_vector hw y)
  have hp : squeeze w * envScale * (squeeze w/(mass*envScale)) = squeeze w^2/mass := by
    field_simp
  rw [hp]
  simp only [dotR,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hg ⊢
  linear_combination hg

/-- The same real position translation is measured by both outputs. -/
lemma displacement {w : ℝ} (hw : 0 < w) (x r : Point) :
    dotR (q (gain (localB w x))) ((squeeze w)⁻¹ • r) = dotR x r ∧
    dotR (q (envGain (localE w x))) ((squeeze w)⁻¹ • r) = dotR x (act (shiftD w) r) := by
  have hx := local_positions w x
  rw [hx.1,hx.2.2.1,dot_scaled,dot_scaled,mul_inv_cancel₀ (squeeze_pos hw).ne',dual_dot]
  simp

end Fixed
end GaussianActivation

namespace GaussianActivation.Fixed
open Real MeasureTheory Matrix Variance
open scoped ComplexOrder ComplexConjugate

/- Real position waves. Orthogonal sum/difference axes are rescaled by
sqrt 2, so the reference factor on each real axis is 1 / sqrt π. -/
def wave (a u x : ℝ) : ℂ := (Real.exp (-a*(x-u)^2/2) : ℂ)
def axis (a u b v : ℝ) :=
  Real.sqrt (2/(a+b)) * Real.exp (-(a*b)*(u-v)^2/(2*(a+b)))

lemma complete_square {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v x : ℝ) :
    conj (wave a u x) * wave b v x =
      ((Real.exp (-(a*b)*(u-v)^2/(2*(a+b))) *
        Real.exp (-((a+b)/2)*(x + (-(a*u+b*v)/(a+b)))^2) : ℝ) : ℂ) := by
  unfold wave
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,← Real.exp_add,← Real.exp_add]
  congr 2
  field_simp
  ring

lemma wave_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    Integrable (fun x => conj (wave a u x) * wave b v x) := by
  simp_rw [complete_square ha hb]
  exact ((integrable_exp_neg_mul_sq (show 0 < (a+b)/2 by positivity)).comp_add_right
    (-(a*u+b*v)/(a+b)) |>.const_mul _).ofReal

lemma wave_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    (∫ x, conj (wave a u x) * wave b v x) =
      ((Real.sqrt π * axis a u b v : ℝ) : ℂ) := by
  simp_rw [complete_square ha hb]
  rw [integral_complex_ofReal,integral_const_mul,
    integral_add_right_eq_self (fun x : ℝ => Real.exp (-((a+b)/2)*x^2)),integral_gaussian,axis]
  rw [show π / ((a+b)/2) = π*(2/(a+b)) by field_simp,Real.sqrt_mul Real.pi_pos.le]
  rw [mul_comm (Real.exp _),mul_assoc]

section
variable {L : Type} [Fintype L]

theorem axis_psd (a u : L → ℝ) (ha : ∀ i, 0 < a i) :
    (Matrix.of fun i j => (axis (a i) (u i) (a j) (u j) : ℂ)).PosSemidef := by
  let f := fun i => wave (a i) (u i)
  have hi : Compression.squareIntegrable volume f :=
    fun i j => wave_integrable (ha i) (ha j) _ _
  have hp := (Compression.positive hi).smul
    (show 0 ≤ (Real.sqrt π : ℂ)⁻¹ by positivity)
  convert hp using 1
  ext i j
  simp only [Matrix.of_apply,Matrix.smul_apply,Compression.overlap,f,
    wave_integral (ha i) (ha j),Complex.ofReal_mul,smul_eq_mul]
  rw [inv_mul_cancel_left₀ (by exact_mod_cast (by positivity : Real.sqrt π ≠ 0))]

def planeWave (a : ℝ) (u : Point) (b : ℝ) (v : Point) :=
  2/(a+b) * Real.exp (-(a*b)*sq (u-v)/(2*(a+b)))

theorem plane_psd (a : L → ℝ) (u : L → Point) (ha : ∀ i, 0 < a i) :
    (Matrix.of fun i j => (planeWave (a i) (u i) (a j) (u j) : ℂ)).PosSemidef := by
  convert psd_prod (axis_psd a (fun i => (u i).1) ha) (axis_psd a (fun i => (u i).2) ha)
    using 1
  ext i j
  simp only [Matrix.of_apply,← Complex.ofReal_mul,axis,planeWave,sq,Prod.fst_sub,Prod.snd_sub]
  rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),← pow_two,Real.sq_sqrt
    (div_nonneg (by norm_num) (add_pos (ha i) (ha j)).le),← Real.exp_add]
  congr 3
  ring

def width (z : ℝ) := (1-z)/(1+z)

/-- Packet z=0 gives the product of real coherent probes. The joint
output is a packet with z=ratio w and the two physical centers r and Dr. -/
structure Packet where
  z : ℝ
  r : Point
  e : Point
  lo : -1 < z
  hi : z < 1

def packetGram (s t : Packet) :=
  planeWave (width s.z) (s.r+s.e) (width t.z) (t.r+t.e) *
  planeWave (width (-s.z)) (s.r-s.e) (width (-t.z)) (t.r-t.e)

theorem packet_psd (u : L → Packet) :
    (Matrix.of fun i j => (packetGram (u i) (u j) : ℂ)).PosSemidef := by
  unfold packetGram
  simp only [Complex.ofReal_mul]
  apply psd_prod
  · apply plane_psd
    intro i
    unfold width
    exact div_pos (by linarith only [(u i).hi]) (by linarith only [(u i).lo])
  · apply plane_psd
    intro i
    unfold width
    exact div_pos (by linarith only [(u i).lo]) (by linarith only [(u i).hi])

end

def dyadPacket (x y : Point) : Packet := ⟨0,x,y,by norm_num,by norm_num⟩
def outputPacket (w : ℝ) (hw : 0 < w) (r : Point) : Packet :=
  ⟨ratio w,r,act (shiftD w) r,by linarith only [(ratio_range hw).1],(ratio_range hw).2⟩

def coherent (x y : Point) : ℝ := Real.exp (-sq (x-y)/2)

@[simp] lemma coherent_self (x : Point) : coherent x x = 1 := by simp [coherent]
lemma coherent_pos (x y : Point) : 0 < coherent x y := Real.exp_pos _
lemma coherent_comm (x y : Point) : coherent x y = coherent y x := by
  rw [coherent,coherent,sq_dist_comm]

lemma dyad_gram (x y r s : Point) : packetGram (dyadPacket x y) (dyadPacket r s) =
    coherent x r * coherent y s := by
  simp only [packetGram,dyadPacket,width,planeWave,coherent,neg_zero]
  norm_num
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  simp [sq]
  ring

lemma width_form {z : ℝ} (hz : 0 < z) (hu : z < 1) :
    width z = nu z - gamma z ∧ width (-z) = nu z + gamma z := by
  unfold width nu gamma
  have h := sq_gap hz hu
  have hh := sub_pos.mpr hu
  simp only [sub_neg_eq_add,← sub_eq_add_neg]
  constructor <;> field_simp <;> ring

lemma same_plane {a : ℝ} (ha : 0 < a) (x y : Point) :
    planeWave a x a y = 1/a * Real.exp (-a*sq (x-y)/4) := by
  unfold planeWave
  congr 1
  · field_simp; ring
  · congr 1; field_simp; ring

lemma mixed_plane {z : ℝ} (hz : -1 < z) (hu : z < 1) (x y : Point) :
    planeWave (width 0) x (width z) y =
      (1+z) * Real.exp (-(1-z)*sq (x-y)/4) := by
  have h : 0 < 1+z := by linarith
  have hh : 0 < width z := div_pos (by linarith) h
  have ht : width 0 = 1 := by norm_num [width]
  have hs : 1+width z = 2/(1+z) := by unfold width; field_simp; ring
  rw [planeWave,ht,hs,width]
  congr 1
  · field_simp
  · congr 1; field_simp; ring

def q0 (z : ℝ) := 1-z^2
def amp (z : ℝ) (r x : Point) := q0 z * Real.exp (-q0 z * sq (x-r)/2)
def env (z : ℝ) (D r x : Point) := act D r + z • (x-r)

/-- Exact coherent contraction, evaluated against an arbitrary real
environment probe. -/
lemma contracted {w : ℝ} (hw : 0 < w) (x y r : Point) :
    packetGram (dyadPacket x y) (outputPacket w hw r) =
      amp (ratio w) r x * coherent y (env (ratio w) (shiftD w) r x) := by
  obtain ⟨hz,hu⟩ := ratio_range hw
  simp only [packetGram,dyadPacket,outputPacket,neg_zero]
  rw [mixed_plane (by linarith) hu,
    mixed_plane (show -1 < -ratio w by linarith) (by linarith),amp,coherent,
    mul_mul_mul_comm,← Real.exp_add,mul_assoc (q0 _),← Real.exp_add]
  congr 1
  · unfold q0; ring
  · congr 1
    simp [env,q0,sq]
    ring

def inputOverlap (w : ℝ) (r s : Point) :=
  Real.exp (-((w+mass)/(w*nu (ratio w))) * sq (r-s)/2)

lemma output_gram {w : ℝ} (hw : 0 < w) (r s : Point) :
    packetGram (outputPacket w hw r) (outputPacket w hw s) = inputOverlap w r s := by
  obtain ⟨hz,hu⟩ := ratio_range hw
  have hp : 0 < width (ratio w) := div_pos (by linarith) (by linarith)
  have hq : 0 < width (-ratio w) := div_pos (by linarith) (by linarith)
  simp only [packetGram,outputPacket]
  rw [same_plane hp,same_plane hq,mul_mul_mul_comm,← Real.exp_add,← mul_div_mul_comm]
  have ht : width (ratio w)*width (-ratio w) = 1 := by
    rw [(width_form hz hu).1,(width_form hz hu).2,mul_comm,← sq_sub_sq,pure hz hu]
  rw [ht,mul_one,div_one,one_mul,inputOverlap,← overlap_scale hw,
    (width_form hz hu).1,(width_form hz hu).2]
  congr 1
  generalize ratio w = z
  generalize shiftD w = D
  simp [sq,act_fst,act_snd]
  ring

end GaussianActivation.Fixed

namespace GaussianActivation.Fixed
open Matrix Real
open scoped ComplexOrder InnerProductSpace ComplexConjugate Kronecker

/-- The photon quadratic form of position-translated, identically squeezed
two-mode inputs. The half-position centers are r / squeeze w. -/
def photonEntry (w : ℝ) (r s : Point) :=
  ((w+1/w-2)/2 + ((w+mass)/nu (ratio w))*(sq (r+s) - sq (r-s)/w^2)/4) *
    inputOverlap w r s

@[simp] lemma inputOverlap_self (w : ℝ) (r : Point) : inputOverlap w r r = 1 := by
  simp [inputOverlap]

lemma photon_diag (w : ℝ) (r : Point) :
    photonEntry w r r = (w+1/w-2)/2 + (w+mass)*sq r/nu (ratio w) := by
  rw [photonEntry,inputOverlap_self,sub_self,sq_zero,zero_div,sub_zero,mul_one,← two_smul ℝ,sq_smul]
  ring

def input {L : Type} (w : ℝ) (r : L → Point) : Mat L :=
  Matrix.of fun i j => (inputOverlap w (r i) (r j) : ℂ)
def energy {L : Type} (w : ℝ) (r : L → Point) : Mat L :=
  Matrix.of fun i j => (photonEntry w (r i) (r j) : ℂ)
def probes {L : Type} (x : L → Point) : Mat L :=
  Matrix.of fun i j => (coherent (x i) (x j) : ℂ)

lemma input_pos {L : Type} [Fintype L] {w : ℝ} (hw : 0 < w) (r : L → Point) :
    (input w r).PosSemidef := by
  simpa only [output_gram,input] using packet_psd (fun i => outputPacket w hw (r i))

lemma probes_pos {L : Type} [Fintype L] (x : L → Point) : (probes x).PosSemidef := by
  simpa only [dyad_gram,coherent_self,mul_one,probes] using
    packet_psd (fun i => dyadPacket (x i) 0)

section
variable {A B E X L : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype X] [Fintype L]

/-- Projection onto finitely many probes uses an isometry U into the
ambient Gram space. The complementary map is kept on the discard flag. -/
def residual (U : Matrix X B ℂ) (V : Matrix X A ℂ) := V - U * (Uᴴ * V)

omit [Fintype A] in
lemma residual_identity [DecidableEq B] {U : Matrix X B ℂ} (h : Uᴴ * U = 1)
    (V : Matrix X A ℂ) :
    (Uᴴ * V)ᴴ * (Uᴴ * V) + (residual U V)ᴴ * residual U V = Vᴴ * V := by
  have hz : Uᴴ * residual U V = 0 := by
    rw [residual,Matrix.mul_sub,← Matrix.mul_assoc,h,Matrix.one_mul,sub_self]
  calc
    _ = (Uᴴ * V)ᴴ * (Uᴴ * V) + Vᴴ * residual U V := by
      conv_lhs => rhs; lhs; unfold residual; rw [conjTranspose_sub,conjTranspose_mul]
      rw [Matrix.sub_mul,Matrix.mul_assoc _ Uᴴ,hz,Matrix.mul_zero,sub_zero]
    _ = _ := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose,residual,Matrix.mul_sub,
        ← Matrix.mul_assoc Vᴴ U]
      abel

/-- The isometric extension of a finite list of vectors with a prescribed
Gram matrix. -/
lemma lift_gram [DecidableEq B] {Z : Matrix B L ℂ} {R : Matrix L B ℂ}
    (hr : Z * R = 1) {F : Matrix X L ℂ} (h : Fᴴ * F = Zᴴ * Z) :
    (F*R)ᴴ * (F*R) = 1 ∧ F*R*Z = F := by
  constructor
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ,h,Matrix.mul_assoc,
      hr,Matrix.mul_one,← conjTranspose_mul,hr,conjTranspose_one]
  · rw [Matrix.mul_assoc]
    exact gram_relations h (by rw [← Matrix.mul_assoc,hr,Matrix.one_mul])

end

end GaussianActivation.Fixed
end
