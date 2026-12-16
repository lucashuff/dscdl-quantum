module

public import GaussianActivation.Separation

@[expose] public section
noncomputable section

namespace GaussianActivation
open Short Module
open scoped InnerProductSpace ComplexConjugate

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]

lemma mode_simple [FiniteDimensional ℂ A] (h : finrank ℂ A ≤ 1) (u v x y : A) :
    (⟪u,v⟫_ℂ).im * (⟪x,y⟫_ℂ).im =
      (⟪u,x⟫_ℂ).im * (⟪v,y⟫_ℂ).im - (⟪u,y⟫_ℂ).im * (⟪v,x⟫_ℂ).im := by
  obtain ⟨e,he⟩ := finrank_le_one_iff.mp h
  obtain ⟨a,rfl⟩ := he u
  obtain ⟨b,rfl⟩ := he v
  obtain ⟨c,rfl⟩ := he x
  obtain ⟨d,rfl⟩ := he y
  simp only [inner_smul_left,inner_smul_right,ip_square,Complex.mul_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_im]
  ring

namespace Gaussian
variable (N : Gaussian A B)

/-- Gaussian entanglement-breaking criterion in the covariance convention
of the paper (Holevo's noise splitting test, after scaling α to Y/2).
The operational separability interpretation is given in the manuscript. -/
def EB : Prop := ∃ R S : Cross B, N.Y.reLin = R + S ∧
  Covers R N.C.imLin ∧ Covers S N.V.imLin

theorem eb_ppt (h : N.EB) : N.PPT := by
  obtain ⟨R,S,he,hr,hs⟩ := h
  intro x y
  rw [N.Gt_re,N.Gt_re,N.Gt_im,← N.C_im]
  change 2*(-(N.C x y).im - (N.V x y).im) ≤ N.Y.reLin x x + N.Y.reLin y y
  rw [he,LinearMap.add_apply,LinearMap.add_apply,LinearMap.add_apply,LinearMap.add_apply]
  have hi : 2*(N.C y x).im ≤ R y y + R x x := hr.2 y x
  have hj : 2*(N.V y x).im ≤ S y y + S x x := hs.2 y x
  rw [N.C.im_swap x y] at hi
  rw [N.V.im_swap x y] at hj
  linarith only [hi,hj]

theorem ppt_both (hc : N.CP) (ht : N.PPT) (x y : B) :
    2*|(N.C x y).im| + 2*|(N.V x y).im| ≤ (N.Y x x).re + (N.Y y y).re := by
  have a := hc x y
  have b := ht x y
  have c := hc y x
  have d := ht y x
  simp only [N.G_re,N.Gt_re,N.G_im,N.Gt_im,← N.C_im,N.C.im_swap x y,
    N.V.im_swap x y] at a b c d
  rcases le_total 0 (N.C x y).im with hx|hx <;> rcases le_total 0 (N.V x y).im with hy|hy <;>
    simp only [abs_of_nonneg,abs_of_nonpos,hx,hy] <;> linarith only [a,b,c,d]

theorem one_mode [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (hc : N.CP)
    (hm : finrank ℂ A ≤ 1 ∨ finrank ℂ B ≤ 1) : N.EB ↔ N.PPT := by
  let : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  refine ⟨N.eb_ppt,fun ht => ?_⟩
  have ha : Alternating N.C.imLin := fun x y => N.C.im_swap y x
  have hb : Alternating N.V.imLin := fun x y => N.V.im_swap y x
  have hy : Symmetric N.Y.reLin := fun x y => N.Y.re_comm x y
  rcases hm with hm|hm
  · have hu : Simple N.V.imLin := fun u v x y => mode_simple hm (N.M u) (N.M v) (N.M x) (N.M y)
    apply Short.split hy ha hb hu
    intro x y
    exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (le_abs_self (N.C x y).im) (by norm_num)) _) (N.ppt_both hc ht x y)
  · have hu : Simple N.C.imLin := by
      intro u v x y
      change (N.C u v).im * (N.C x y).im = (N.C u x).im * (N.C v y).im -
        (N.C u y).im * (N.C v x).im
      simp only [C_im]
      exact mode_simple hm _ _ _ _
    have he : Both N.Y.reLin N.V.imLin N.C.imLin := by
      intro x y
      change 2*(N.V x y).im + 2*|(N.C x y).im| ≤ (N.Y x x).re + (N.Y y y).re
      linarith only [N.ppt_both hc ht x y,le_abs_self (N.V x y).im]
    obtain ⟨R,S,h,hR,hS⟩ := Short.split hy hb ha hu he
    exact ⟨S,R,h.trans (add_comm ..),hS,hR⟩

end Gaussian
end GaussianActivation
end
