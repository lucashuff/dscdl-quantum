module

public import GaussianActivation.LabEnergy

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson.Lab
open Fixed Receiver Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

lemma root_pos : 0 < Fixed.root := by unfold Fixed.root; positivity

def testScale (w : ℝ) := squeeze w/Fixed.root
lemma testScale_pos {w : ℝ} (hw : 0 < w) : 0 < testScale w :=
  div_pos (squeeze_pos hw) root_pos

def view (w : ℝ) := device (testScale w)

lemma view_gain {w : ℝ} (hw : 0 < w) (x : Receiver.Phase) :
    q (H.M (view w x)) = squeeze w • x.1 ∧
    p (H.M (view w x)) = (-2/squeeze w) • rot x.2 := by
  rw [(H_gain _).1,(H_gain _).2]
  change Fixed.root • (testScale w • x.1) = _ ∧
    (-Fixed.root) • rot ((testScale w)⁻¹ • x.2) = _
  have hr := root_pos
  have ht := squeeze_pos hw
  have hrot (r : ℝ) (v : Point) : rot (r • v) = r • rot v := by simp [rot]
  rw [hrot,smul_smul,smul_smul,testScale]
  constructor
  · rw [mul_div_cancel₀ _ hr.ne']
  · congr 1
    rw [inv_div]
    field_simp
    nlinarith only [root_sq]

lemma view_noise (w : ℝ) (x : Receiver.Phase) :
    H.Y (view w x) (view w x) =
      ((mass * (squeeze w ^ 2 * sq x.1 + (4/squeeze w ^ 2)*sq x.2):ℝ):ℂ) := by
  rw [noise,mode_re,dotR_self,dotR_self]
  change ((mass / kappa * (sq (testScale w • x.1) + sq ((testScale w)⁻¹ • x.2)):ℝ):ℂ) = _
  rw [sq_smul,sq_smul,inv_pow,testScale,div_pow,root_sq,kappa]
  congr 1
  ring

def coeff (w : ℝ) (r : Point) := (-2*lambda w) • rot r

lemma shift_snd {w : ℝ} (hw : 0 < w) :
    gamma (ratio w) * (shiftD w).2 = -2*lambda w := by
  obtain ⟨hz,ht⟩ := ratio_range hw
  have hn := nu_pos hz ht
  have hm := mass_pos
  have hh : (1+mass*w) * (gamma (ratio w) * (shiftD w).2) =
      -(1/2) * nu (ratio w) := by
    rw [mul_left_comm,shift_relation hw,kappa,mul_left_comm]
    exact congrArg _ (alpha_eq hz)
  apply mul_left_cancel₀ (show 1+mass*w ≠ 0 by positivity)
  rw [hh,lambda]
  have h := nu_sq hw
  field_simp at h ⊢
  linarith only [h]

lemma coeff_eq {w : ℝ} (hw : 0 < w) (r : Point) :
    coeff w r = gamma (ratio w) • act (shiftD w) r - nu (ratio w) • r := by
  rw [coeff,← shift_snd hw,act,smul_add,smul_smul,smul_smul]
  have hz : gamma (ratio w) * (shiftD w).1 = nu (ratio w) := alpha_eq (ratio_range hw).1
  rw [hz,add_sub_cancel_left]

lemma normal_variance {w : ℝ} (hw : 0 < w) :
    squeeze w ^ 2 * (w+mass) = nu (ratio w) ∧
      (4/squeeze w^2)*(1/w+mass) = nu (ratio w) := by
  obtain ⟨hz,ht⟩ := ratio_range hw
  have hn := nu_pos hz ht
  have hm := mass_pos
  rw [squeeze_sq hw,div_mul_cancel₀ _ (by positivity)]
  refine ⟨rfl,?_⟩
  have h := nu_sq hw
  field_simp at h ⊢
  linarith only [h]

end GaussianActivation.Boson.Lab

namespace GaussianActivation.Boson.Lab
open Fixed Receiver Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

lemma linear_view {w : ℝ} (hw : 0 < w) (r x : Point) :
    -dotR r ((-2/squeeze w) • rot x)/(squeeze w*w) = dotR (coeff w r) x ∧
    dotR r (squeeze w • x)/squeeze w = dotR r x := by
  have ht := squeeze_pos hw
  rw [coeff,← squeeze_lambda hw]
  simp [rot,dotR]
  constructor <;> field_simp

lemma quad_view {w : ℝ} (hw : 0 < w) (x : Receiver.Phase) :
    mass*(squeeze w^2 * sq x.1 + (4/squeeze w^2)*sq x.2) +
      (w*sq (squeeze w • x.1)+sq ((-2/squeeze w) • rot x.2)/w) =
        nu (ratio w) * size x := by
  obtain ⟨h1,h2⟩ := normal_variance hw
  rw [sq_smul,sq_smul,div_pow,neg_sq,show sq (rot x.2) = sq x.2 by simp [rot,sq,add_comm],size]
  linear_combination sq x.1 * h1 + sq x.2 * h2

def outgoing (w : ℝ) (r s : Point) (x : Receiver.Phase) :=
  (inputOverlap w r s:ℂ) * osc
    (dotR (coeff w (r-s)) x.2 - nu (ratio w)*size x/2) (dotR (r+s) x.1)

theorem physical {w : ℝ} (hw : 0 < w) (r s : Point) (x : Receiver.Phase) :
    helper.act (letter w r s) (view w x) = outgoing w r s x := by
  rw [helper,action,view_noise w,letter_value hw,(view_gain hw x).1,(view_gain hw x).2,
    (linear_view hw _ _).1,(linear_view hw _ _).2,outgoing]
  have hd : H.d (view w x) = 0 := rfl
  rw [hd,mul_left_comm,osc,osc,← Complex.exp_add,← quad_view hw x]
  congr 2
  push_cast
  ring

end GaussianActivation.Boson.Lab
end
