module

public import GaussianActivation.Zoo

@[expose] public section
noncomputable section
namespace GaussianActivation
open scoped InnerProductSpace

lemma Form.Positive.null_im {V : Type} [AddCommGroup V] [Module ℝ V] {F : Form V}
    (h : F.Positive) {x : V} (hx : (F x x).re = 0) (y : V) : (F x y).im = 0 := by
  by_contra hn
  let t := ((F y y).re+1)/(2*(F x y).im)
  have ht : 2*(t*(F x y).im) = (F y y).re+1 := by
    unfold t
    field_simp
  have hp := h (t • x) y
  rw [F.smul,F.smul,F.smul_right,Complex.im_ofReal_mul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,hx] at hp
  linarith only [ht,hp]

namespace Gaussian
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] (N : Gaussian A B)

lemma G_re (x y : B) : (N.G x y).re = (N.Y x y).re := by
  rw [G,Form.minus_apply,Complex.sub_re,N.C_re,add_sub_cancel_right]

lemma Gt_re (x y : B) : (N.Gt x y).re = (N.Y x y).re := by
  rw [Gt,Form.minus_apply,Complex.sub_re,Form.flip_apply,N.C.re_comm,N.C_re,add_sub_cancel_right]

lemma G_im (x y : B) : (N.G x y).im = (⟪x,y⟫_ℂ).im - (N.V x y).im := by
  rw [G,Form.minus_apply,Complex.sub_im,N.C_im]

lemma Gt_im (x y : B) : (N.Gt x y).im = -(⟪x,y⟫_ℂ).im - (N.V x y).im := by
  rw [Gt,Form.minus_apply,Complex.sub_im,Form.flip_apply,N.C.im_swap x y,N.C_im]

lemma noise_nn (h : N.CP) (x : B) : 0 ≤ (N.Y x x).re :=
  (N.G_re x x) ▸ (Form.Positive.diag h x)

/-- Simultaneous Gaussian positivity removes the putative kernel of Y.
No such property is used for the non-PPT seed. -/
lemma noise_null (h : N.CP) (ht : N.PPT) {x : B} (hx : (N.Y x x).re = 0) : x = 0 := by
  have a := Form.Positive.null_im h ((N.G_re x x).trans hx) (Complex.I • x)
  have b := Form.Positive.null_im ht ((N.Gt_re x x).trans hx) (Complex.I • x)
  rw [N.G_im,inner_smul_right,Complex.I_mul_im,ip_square,Complex.ofReal_re] at a
  rw [N.Gt_im,inner_smul_right,Complex.I_mul_im,ip_square,Complex.ofReal_re] at b
  exact norm_eq_zero.mp (by nlinarith only [a,b])

theorem noise_injective (h : N.CP) (ht : N.PPT) : Function.Injective N.Y.reLin := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  exact N.noise_null h ht (congrArg (fun f : B →ₗ[ℝ] ℝ => f x) hx)

theorem represent [FiniteDimensional ℝ B] (h : N.CP) (ht : N.PPT) (G : Form B) :
    ∃ T : B →ₗ[ℝ] B, ∀ x y, (N.Y (T x) y).re = (G x y).im := by
  have hi := N.noise_injective h ht
  have hs : Function.Surjective N.Y.reLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := B)).symm).mp hi
  let e := LinearEquiv.ofBijective N.Y.reLin ⟨hi,hs⟩
  refine ⟨e.symm.toLinearMap.comp G.imLin,?_⟩
  intro x y
  exact congrArg (fun f : B →ₗ[ℝ] ℝ => f y) (e.apply_symm_apply (G.imLin x))

/-- The cross block of the joint second moment. Its real noise part is
half the sum of the original metric and the mixed pullback. -/
def transCross (T U : B →ₗ[ℝ] B) : Cross B :=
  N.V.reLin + (1/2 : ℝ) • (N.Y.reLin + ((N.Y.reLin.comp T).flip.comp U).flip)

lemma transCross_apply (T U : B →ₗ[ℝ] B) (x y : B) :
    N.transCross T U x y = (N.V x y).re + 1/2*((N.Y x y).re + (N.Y (T x) (U y)).re) :=
  rfl

end Gaussian
end GaussianActivation

namespace GaussianActivation.Gaussian
open scoped InnerProductSpace
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] (N : Gaussian A B)
  {T U : B →ₗ[ℝ] B}
  (hT : ∀ x y, (N.Y (T x) y).re = (N.G x y).im)
  (hU : ∀ x y, (N.Y (U x) y).re = (N.Gt x y).im)

include hT hU

lemma cross_lower (h : N.CP) (ht : N.PPT) (x u : B) :
    (N.Y (x+u) (x+u)).re + (N.Y (T x+U u) (T x+U u)).re ≤
      2*(N.jointNoise (N.transCross T U) true (x,u) (x,u)).re := by
  have hp := h x (T x)
  have hq := ht u (U u)
  rw [N.G_re,N.G_re,← hT] at hp
  rw [N.Gt_re,N.Gt_re,← hU] at hq
  rw [joint_diag,transCross_apply]
  simp only [N.Y.add,N.Y.add_right,Complex.add_re,N.Y.re_comm u x,N.Y.re_comm (U u) (T x)]
  linarith only [hp,hq]

lemma cross_imaginary (x u y v : B) :
    2*(N.jointNoise (N.transCross T U) true (x,u) (y,v)).im =
      (N.Y (T x+U u) (y+v)).re - (N.Y (T y+U v) (x+u)).re := by
  simp only [joint_im,ite_true]
  simp only [N.Y.add,N.Y.add_right,Complex.add_re,hT,hU,
    N.G.im_swap x y,N.G.im_swap u y,N.Gt.im_swap x v,N.Gt.im_swap u v]
  simp only [N.G_im,N.Gt_im,N.C_im,N.V.add,N.V.add_right,Complex.add_im]
  ring

/-- Positivity of the joint block by two real squares and contractions.
This realizes both Gaussian marginals at every control. -/
theorem cross_positive (h : N.CP) (ht : N.PPT) :
    Coupled N.M N.C (N.transCross T U) true := by
  change (N.jointNoise (N.transCross T U) true).Positive
  rintro ⟨x,u⟩ ⟨y,v⟩
  rw [N.cross_imaginary hT hU]
  have h1 := N.cross_lower hT hU h ht x u
  have h2 := N.cross_lower hT hU h ht y v
  have hm (r s : B) : 2*(N.Y r s).re ≤ (N.Y r r).re + (N.Y s s).re := by
    have hh := N.noise_nn h (r-s)
    rw [N.Y.sub,N.Y.sub_right,N.Y.sub_right,Complex.sub_re,Complex.sub_re,Complex.sub_re,
      N.Y.re_comm s r] at hh
    linarith only [hh]
  have hp := hm (-(T y+U v)) (x+u)
  rw [N.Y.neg_left,N.Y.neg_left,N.Y.neg_right,neg_neg,Complex.neg_re] at hp
  linarith only [h1,h2,hp,hm (T x+U u) (y+v)]

omit hT hU in
theorem transpose_coupling [FiniteDimensional ℝ B] (h : N.CP) (ht : N.PPT) :
    ∃ Z, Coupled N.M N.C Z true := by
  obtain ⟨T,hT⟩ := N.represent h ht N.G
  obtain ⟨U,hU⟩ := N.represent h ht N.Gt
  exact ⟨N.transCross T U,N.cross_positive hT hU h ht⟩

omit hT hU in
theorem transpose_extension [FiniteDimensional ℝ B] (h : N.CP) (ht : N.PPT) :
    ∀ D c, N.alphabet D c → D.Extend true := by
  obtain ⟨Z,hZ⟩ := N.transpose_coupling h ht
  exact N.extend_all hZ

end GaussianActivation.Gaussian
end
