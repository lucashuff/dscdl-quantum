module

public import GaussianActivation.WaveIntegrals

@[expose] public section
noncomputable section
namespace GaussianActivation.Schmidt
open Real MeasureTheory Fixed
open scoped InnerProductSpace

def slope (z : ℝ) := gamma z / nu z
def noise (z : ℝ) (D : Point) := nu z * (1-slope z^2/sq D)
def share (z : ℝ) (D : Point) := nu z - 1/(noise z D * sq D)
def adjust (z : ℝ) (D : Point) := (D.1-slope z,D.2)
def center (z : ℝ) (D r x : Point) :=
  r + (slope z/sq D) • act (dual D) (x-r)
def tail (z : ℝ) (D r x y : Point) :=
  let B := adjust z D
  Real.sqrt (share z D / sq B) •
    (sq B • r + slope z • act (dual B) x + slope z • act B y)
def joint (z : ℝ) (D r x y : Point) :=
  wave (nu z) r x * wave (noise z D) (center z D r x) y

@[simp] lemma dual_dual (D : Point) : dual (dual D) = D := by simp [dual]
@[simp] lemma noise_flip (z : ℝ) (D : Point) : noise z (dual D) = noise z D :=
  by simp [noise]
@[simp] lemma share_flip (z : ℝ) (D : Point) : share z (dual D) = share z D :=
  by simp [share]
@[simp] lemma adjust_flip (z : ℝ) (D : Point) : adjust z (dual D) = dual (adjust z D) := rfl

theorem large {w : ℝ} (hw : 0 < w) : 1 < sq (shiftD w) := by
  rw [shift_norm hw]
  have hm := mass_pos
  exact lt_add_of_pos_right _ (by positivity)

variable {z : ℝ} {D : Point}

lemma slope_id (hz : 0 < z) (hu : z < 1) :
    nu z^2 * (1-slope z^2) = 1 := by
  have hn := nu_pos hz hu
  rw [slope,div_pow,mul_sub,mul_one,mul_div_cancel₀ _ (by positivity : nu z^2 ≠ 0)]
  exact Fixed.pure hz hu

lemma slope_lt (hz : 0 < z) (hu : z < 1) : slope z^2 < 1 := by
  by_contra! h
  have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (nu z)) (sub_nonpos.mpr h)
  linarith only [slope_id hz hu,hh]

lemma noise_pos (hz : 0 < z) (hu : z < 1) (hD : 1 < sq D) : 0 < noise z D :=
  mul_pos (nu_pos hz hu) (sub_pos.mpr ((div_lt_one (by linarith : 0 < sq D)).mpr
    ((slope_lt hz hu).trans hD)))

lemma share_pos (hz : 0 < z) (hu : z < 1) (hD : 1 < sq D) : 0 < share z D := by
  have hW := noise_pos hz hu hD
  have hd : 0 < sq D := by linarith
  have hn := nu_pos hz hu
  have hv := mul_lt_mul_of_pos_left hD (by positivity : 0 < (nu z)^2)
  rw [share,sub_pos,div_lt_iff₀ (by positivity)]
  rw [noise]
  rw [mul_assoc (nu z),sub_mul,one_mul,div_mul_cancel₀ _ hd.ne']
  linarith only [hv,slope_id hz hu]

lemma adjust_pos (hz : 0 < z) (hu : z < 1) (hD : 1 < sq D) : 0 < sq (adjust z D) := by
  have hs := slope_lt hz hu
  have hh : 0 < 2*sq (adjust z D) := by
    unfold adjust sq at *
    by_contra! hn
    have he : D.1 = slope z := by nlinarith [sq_nonneg D.2]
    rw [he] at hn hD
    nlinarith
  linarith

lemma tail_flip (z : ℝ) (D r x y : Point) : tail z (dual D) r y x = tail z D r x y := by
  simp only [tail,adjust_flip,share_flip,dual_sq,dual_dual]
  congr 1
  abel

lemma centered_delta (hd : 0 < sq D) (z : ℝ) (r s x u : Point) :
    center z D r x - center z D s u =
      (sq D)⁻¹ • act (dual D) (h z D r x - h z D s u) := by
  ext <;> simp only [center,h,env,slope,dual,act_fst,act_snd,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp <;> unfold sq <;> ring

lemma tail_delta (z : ℝ) (D r s x u y : Point) :
    tail z D r x y - tail z D s u y =
      Real.sqrt (share z D / sq (adjust z D)) •
        act (dual (adjust z D)) (h z D r x - h z D s u) := by
  unfold tail
  dsimp only
  rw [← smul_sub]
  congr 1
  ext <;> simp only [sq,adjust,dual,act_fst,act_snd,h,env,slope,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

lemma center_sq (hd : 0 < sq D) (z : ℝ) (r x y : Point) :
    sq (y - center z D r x) = sq (y-r) + slope z ^ 2 / sq D * sq (x-r)
      - 2*(slope z/sq D)*dotR (act (dual D) (x-r)) (y-r) := by
  have he (u v : Point) (b : ℝ) :
      sq (u - b • v) = sq u + b^2*sq v - 2*b*dotR v u := by
    simp only [sq,dotR,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [center,sub_add_eq_sub_sub,he,sq_act,dual_sq]
  field_simp

lemma swap_exponent {v W t A B l : ℝ} (hv : 0 < v) (hw : 0 < W)
    (he : W = v*(1-t)) :
    -v⁻¹*A + -W⁻¹*(B+t*A-l) = -v⁻¹*B + -W⁻¹*(A+t*B-l) := by
  field_simp
  rw [he]
  ring

lemma joint_flip (hz : 0 < z) (hu : z < 1) (hD : 1 < sq D) (r x y : Point) :
    joint z (dual D) r y x = joint z D r x y := by
  have hd : 0 < sq D := by linarith
  have hd' : 0 < sq (dual D) := by rwa [dual_sq]
  rw [joint,joint,noise_flip]
  simp only [wave,bell2]
  rw [mul_mul_mul_comm,mul_mul_mul_comm _ (Real.exp _),← Real.exp_add,← Real.exp_add,
    center_sq hd,center_sq hd',dual_sq,dual_dual,dual_dot,dotR_comm (x-r) (act D (y-r))]
  congr 2
  exact swap_exponent (nu_pos hz hu) (noise_pos hz hu hD) rfl

theorem marginal (hz : 0 < z) (hu : z < 1) (hD : 1 < sq D) (r s x u : Point) :
    (∫ y, joint z D r x y * joint z D s u y *
      coherent (tail z D r x y) (tail z D s u y)) = kernel z D r s x u := by
  have hd : 0 < sq D := by linarith
  have hw := noise_pos hz hu hD
  have he := share_pos hz hu hD
  have ha := adjust_pos hz hu hD
  have ht (y : Point) : coherent (tail z D r x y) (tail z D s u y) =
      Real.exp (-share z D*sq (h z D r x-h z D s u)/2) := by
    rw [coherent,tail_delta,sq_smul,sq_act,dual_sq,Real.sq_sqrt (by positivity),
      ← mul_assoc,div_mul_cancel₀ _ ha.ne',neg_mul]
  simp_rw [ht,joint,mul_mul_mul_comm (wave (nu z) r x) _ (wave (nu z) s u)]
  rw [integral_mul_const,integral_const_mul,overlap hw,centered_delta hd,sq_smul,sq_act,
    dual_sq,mul_assoc,← Real.exp_add,kernel]
  congr 2
  unfold share
  field_simp
  ring

end GaussianActivation.Schmidt
end
