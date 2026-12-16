module

public import Variance.Reduction
public import Variance.Parameters
public import Variance.Frame
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

noncomputable section
namespace Variance.Reduction

open Matrix Operator Channel Variance.Frame
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    {K : I → Matrix B A ℂ} {u w : A → ℂ} {L P : Op B}
    {h x y r s t v : ℝ}

def mix (x y : ℝ) (L P : Op B) : Op B := (x:ℂ) • L + (y:ℂ) • P

omit [Fintype B] in
lemma mix_star (hL : L.IsHermitian) (hP : P.IsHermitian) (x y : ℝ) :
    (mix x y L P).IsHermitian := by
  simp only [IsHermitian,mix,conjTranspose_add,conjTranspose_smul,hL.eq,hP.eq,
    Complex.star_def, Complex.conj_ofReal]

lemma mix_center (hc : mean K u L = 0) (hc' : mean K u P = 0) (x y : ℝ) :
    mean K u (mix x y L P) = 0 := by simp [mix,hc,hc']

lemma mix_pair (K : I → Matrix B A ℂ) (u : A → ℂ)
    (hL : L.IsHermitian) (hP : P.IsHermitian) (x y r s : ℝ) :
    (mean K u (mix x y L P * mix r s L P)).re =
      form (mean K u (L*L)).re (mean K u (L*P)).re (mean K u (P*P)).re x y r s := by
  simp only [mix,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    map_add,map_smul,smul_eq_mul,mean_reverse K u hL hP,Complex.add_re,Complex.re_ofReal_mul,
    Complex.conj_re,form]
  ring

lemma mix_gain (K : I → Matrix B A ℂ) (u w : A → ℂ)
    (L P : Op B) (x y : ℝ) :
    let f := element K u w L
    let g := element K u w P
    element K u w (mix x y L P) =
      ((x*f.re+y*g.re:ℝ):ℂ)+((x*f.im+y*g.im:ℝ):ℂ)*Complex.I := by
  apply Complex.ext <;> simp [mix,Complex.real_smul]

lemma mix_norm [DecidableEq B] (nL : ‖L‖ ≤ 1) (nP : ‖P‖ ≤ 1)
    (hp : 0 < h) (hh : h ≤ 1) (hx : x^2+y^2 ≤ 4/h^2) :
    ‖mix x y L P‖ ≤ Parameters.scale h := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  apply (add_le_add (mul_le_of_le_one_right (abs_nonneg x) nL)
    (mul_le_of_le_one_right (abs_nonneg y) nP)).trans
  apply le_trans _ (Parameters.large hp hh).2.1
  rw [← sq_le_sq₀ (by positivity) (by positivity), div_pow]
  have h₁ : (|x|+|y|)^2 ≤ 2*(x^2+y^2) := by
    nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  nlinarith [show 0 < 1/h^2 by positivity,show (4:ℝ)^2 / h^2 = 4*(4/h^2) by ring]

lemma mixed_pos (K : I → Matrix B A ℂ) (u : A → ℂ)
    (hL : L.IsHermitian) (hP : P.IsHermitian)
    (hs : (mean K u (L*L)).re+(mean K u (P*P)).re ≤ 1) (r s : ℝ) :
    (mean K u (mix r s L P * mix r s L P)).re ≤ r^2+s^2 := by
  have hu := mean_nonneg K u (mix s (-r) L P)
  rw [(mix_star hL hP _ _).eq, mix_pair K u hL hP] at hu
  rw [mix_pair K u hL hP]
  unfold form at hu ⊢
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ r^2+s^2 by positivity),hu]

def phaseUnit (t v : ℝ) : ℂ := (t:ℂ) + (v:ℂ)*Complex.I

lemma phase_norm (ht : t^2+v^2 = 1) : conj (phaseUnit t v)*phaseUnit t v = 1 := by
  rw [Complex.conj_mul', ← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_apply]
  simp [phaseUnit, ← sq,ht]

lemma phase_rotate (K : I → Matrix B A ℂ) (u w : A → ℂ) (T : Op B) (z : ℂ) :
    element K u (z • w) T = conj z * element K u w T := by
  change star (z • w) ⬝ᵥ _ = _
  rw [star_smul, smul_dotProduct]
  rfl

lemma normalize_pair (K : I → Matrix B A ℂ) (u w : A → ℂ)
    (L P : Op B) (hw : star w ⬝ᵥ w = 1) (huw : star u ⬝ᵥ w = 0)
    (ax : Axes (element K u w L).re (element K u w L).im
      (element K u w P).re (element K u w P).im (mean K u (L*L)).re
      (mean K u (L*P)).re (mean K u (P*P)).re x y r s t v) :
    ∃ w' : A → ℂ, star w' ⬝ᵥ w' = 1 ∧ star u ⬝ᵥ w' = 0 ∧
      element K u w' (mix x y L P) = 1 ∧ element K u w' (mix r s L P) = Complex.I := by
  have hh := phase_norm ax.unit
  refine ⟨phaseUnit t v • w,?_,?_,?_,?_⟩
  · rw [star_smul,smul_dotProduct,dotProduct_smul,hw,smul_eq_mul,smul_eq_mul,mul_one]
    exact hh
  · rw [dotProduct_smul,huw,smul_zero]
  · rw [phase_rotate,mix_gain,ax.fstRe,ax.fstIm]
    exact hh
  · rw [phase_rotate,mix_gain,ax.sndRe,ax.sndIm,
      show ((-v:ℝ):ℂ)+(t:ℂ)*Complex.I = phaseUnit t v * Complex.I by
        rw [phaseUnit,add_mul,mul_assoc, ← sq, Complex.I_sq]; push_cast; ring,
      ← mul_assoc,hh,one_mul]

/-- The residual uncertainty bound, including a degenerate second axis,
obtained by testing every real coefficient in a complex combination. -/
lemma residual [DecidableEq A] (hK : ∑ i, (K i)ᴴ * K i = 1) (hw : star w ⬝ᵥ w = 1)
    (hL : L.IsHermitian) (hP : P.IsHermitian)
    (hf : element K u w L = 1) (hg : element K u w P = Complex.I) :
    (1-(mean K u (L*P)).im)^2 ≤
      ((mean K u (L*L)).re-1)*((mean K u (P*P)).re-1) := by
  let j := (mean K u (L*P)).im
  let a := (mean K u (P*P)).re-1
  let c := (mean K u (L*L)).re-1
  have h (t : ℝ) : 0 ≤ a*(t*t) + 2*(1-j)*t + c := by
    have hh := schwarz_element hK hw u (L + ((t:ℂ)*Complex.I) • P)
    rw [map_add,map_smul,hf,hg,smul_eq_mul,mul_assoc,← sq, Complex.I_sq,mul_neg_one,
      Complex.sq_norm,Complex.normSq_apply] at hh
    simp only [conjTranspose_add, conjTranspose_smul,hL.eq,hP.eq,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,map_add,map_smul,smul_eq_mul,
      Complex.star_def,map_mul,Complex.conj_ofReal,Complex.conj_I, mean_reverse K u hL hP,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,Complex.mul_im,
      Complex.one_re,Complex.one_im, Complex.ofReal_re,Complex.ofReal_im, Complex.I_re,
      Complex.I_im,Complex.conj_re,Complex.conj_im] at hh
    unfold a j c
    linarith only [hh]
  have hd := discrim_le_zero h
  unfold discrim a j c at hd
  linarith only [hd]

end Variance.Reduction
end
