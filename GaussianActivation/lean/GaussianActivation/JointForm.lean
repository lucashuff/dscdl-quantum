module

public import GaussianActivation.Universal

@[expose] public section
noncomputable section
namespace GaussianActivation
open Matrix
open scoped InnerProductSpace ComplexConjugate

abbrev Cross (V : Type) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

namespace Form
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def reLin (F : Form V) : Cross V where
  toFun x := Complex.reLm.comp (F.formLin x)
  map_add' x y := by
    ext z
    change (F (x+y) z).re = (F x z).re + (F y z).re
    rw [F.add,Complex.add_re]
  map_smul' r x := by
    ext z
    change (F (r • x) z).re = r * (F x z).re
    rw [F.smul,Complex.re_ofReal_mul]

def imLin (F : Form V) : Cross V where
  toFun x := Complex.imLm.comp (F.formLin x)
  map_add' x y := by
    ext z
    change (F (x+y) z).im = (F x z).im + (F y z).im
    rw [F.add,Complex.add_im]
  map_smul' r x := by
    ext z
    change (F (r • x) z).im = r * (F x z).im
    rw [F.smul,Complex.im_ofReal_mul]

/-- Combine two output second moments, with commuting outputs.
The real off-diagonal map need not be symmetric. -/
def block (F H : Form V) (R : Cross V) : Form (V × V) where
  val x y := F x.1 y.1 + H x.2 y.2 + (R x.1 y.2 : ℂ) + (R y.1 x.2 : ℂ)
  herm x y := by
    simp only [map_add,F.herm,H.herm,Complex.conj_ofReal]
    ring
  add x y z := by
    simp only [Prod.fst_add,Prod.snd_add,F.add,H.add,map_add,LinearMap.add_apply,Complex.ofReal_add]
    ring
  smul r x y := by
    simp only [Prod.smul_fst,Prod.smul_snd,F.smul,H.smul,map_smul,LinearMap.smul_apply,
      smul_eq_mul,Complex.ofReal_mul]
    ring

lemma block_apply (F H : Form V) (R : Cross V) (x y : V × V) :
    F.block H R x y = F x.1 y.1 + H x.2 y.2 + (R x.1 y.2 : ℂ) + (R y.1 x.2 : ℂ) := rfl
lemma block_fst (F H : Form V) (R : Cross V) (x y v : V) :
    (F.block H R).delta (x,v) (y,v) = F.delta x y := by
  simp only [delta,block_apply]
  ring
lemma block_snd (F H : Form V) (R : Cross V) (x y v : V) :
    (F.block H R).delta (v,x) (v,y) = H.delta x y := by
  simp only [delta,block_apply]
  ring

end Form

section JointControl
variable {A V : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [AddCommGroup V] [Module ℝ V]
    {L R : Type} [Fintype L] [Fintype R]
    (M : V →ₗ[ℝ] A) (C H : Form V) (Z : Cross V)

/-- Both gain blocks are M. Reversing the Weyl variable and control
amplitude on the second register implements full output transpose. -/
def jointGain : (V × V) →ₗ[ℝ] A := M.coprod M

lemma jointGain_apply (x y : V) : jointGain M (x,y) = M x + M y := rfl

lemma joint_left (a b : A) (x y v : V) :
    ctrl (jointGain M) (C.block H Z) a b (x,v) (y,v) = ctrl M C a b x y := by
  simp only [ctrl,Form.block_fst,map_sub,jointGain_apply,add_sub_add_right_eq_sub]

lemma joint_right (a b : A) (x y v : V) :
    ctrl (jointGain M) (C.block H Z) a b (v,x) (v,y) = ctrl M H a b x y := by
  simp only [ctrl,Form.block_snd,map_sub,jointGain_apply,add_sub_add_left_eq_sub]

lemma joint_right_transpose (a b : A) (x y v : V) :
    ctrl (jointGain M) (C.block C.flip Z) a b (v,-x) (v,-y) = ctrl M C a b y x := by
  rw [joint_right,ctrl_swap M C]
  simp only [ctrl,Form.delta,Form.neg_left,Form.neg_right,neg_neg,LinearMap.neg_apply,
    map_sub,neg_sub_neg]

def Coupled (t : Bool) : Prop :=
  ((C.block (if t then C.flip else C) Z).minus
    ((Form.vacuum A).pull (jointGain M))).Positive

theorem compatible_controls {t : Bool} (h : Coupled M C Z t)
    (a : L → A) (x : R → V) (c : R → ℂ) (hc : ∑ i, star (c i)*c i = 1) :
    Compatible (control M C a x c) t := by
  let y : R → V := if t then -x else x
  let d : R → ℂ := if t then star c else c
  have hd : ∑ i, star (d i)*d i = 1 := by
    cases t
    · exact hc
    · simp only [d,ite_true,Pi.star_apply,star_star]
      simpa only [mul_comm] using hc
  refine ⟨_,ctrl_pos (jointGain M) (C.block (if t then C.flip else C) Z) a
    (fun i : R × R => (x i.1,y i.2)) (fun i => c i.1*d i.2) h,?_,?_⟩
  · intro l m i j
    simp only [control,of_apply,star_mul,joint_left]
    conv_rhs => rw [← one_mul (star (c i) * c j * _),← hd,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro l m i j
    cases t
    · simp only [control,of_apply,partner,y,d,Bool.false_eq_true,ite_false,star_mul,joint_right]
      conv_rhs => rw [← one_mul (star (c i) * c j * _),← hc,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    · simp only [control,of_apply,partner,y,d,ite_true,Pi.neg_apply,Pi.star_apply,
        star_mul,star_star,joint_right_transpose]
      conv_rhs => rw [← one_mul (star (c j) * c i * _),← hc,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring

end JointControl

namespace Gaussian
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] (N : Gaussian A B)

theorem extend_all {Z : Cross B} {t : Bool} (h : Coupled N.M N.C Z t) :
    ∀ D c, N.alphabet D c → D.Extend t := by
  rintro _ _ ⟨a,x,c,hc,F,W⟩
  exact W.extend (compatible_controls _ _ _ h a x c hc)

end Gaussian
end GaussianActivation

namespace GaussianActivation
open Matrix
open scoped InnerProductSpace ComplexConjugate

namespace Gaussian
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] (N : Gaussian A B)
  (Z : Cross B) (t : Bool)

def jointNoise : Form (B × B) :=
  (N.C.block (if t then N.C.flip else N.C) Z).minus
    ((Form.vacuum A).pull (jointGain N.M))

lemma joint_entry (x u y v : B) :
    N.jointNoise Z t (x,u) (y,v) =
      N.C x y + (if t then N.C v u else N.C u v) + (Z x v : ℂ) + (Z y u : ℂ)
        - N.V (x+u) (y+v) := by
  cases t <;> simp only [jointNoise,Form.minus_apply,Form.block_apply,Form.pull_apply,
    jointGain_apply,ite_true,Bool.false_eq_true,ite_false,Form.flip_apply,V,map_add]

lemma joint_diag (x u : B) :
    (N.jointNoise Z t (x,u) (x,u)).re =
      (N.Y x x).re + (N.Y u u).re + 2*(Z x u - (N.V x u).re) := by
  rw [joint_entry,ite_self,N.V.add,N.V.add_right,N.V.add_right]
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,N.C_re,N.V.re_comm x u]
  ring

lemma joint_im (x u y v : B) :
    (N.jointNoise Z t (x,u) (y,v)).im =
      (N.C x y).im + (if t then -(N.C u v).im else (N.C u v).im) -
        (N.V (x+u) (y+v)).im := by
  rw [joint_entry]
  cases t <;> simp [N.C.im_swap u v]

end Gaussian

def noiseForm (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] (y : ℝ) : Form A where
  val x z := (y : ℂ) * (Form.vacuum A).evenPart x z
  herm x z := by rw [map_mul,Complex.conj_ofReal,Form.herm]
  add x u z := by rw [Form.add,mul_add]
  smul r x z := by rw [Form.smul]; ring

/-- One-mode phase-insensitive channel in vacuum-I coordinates. -/
def phase (τ y : ℝ) : Gaussian ℂ ℂ where
  M := Real.sqrt τ • LinearMap.id
  Y := noiseForm ℂ y
  realY x z := by
    change ((y : ℂ) * ((⟪x,z⟫_ℂ).re : ℂ)).im = 0
    rw [← Complex.ofReal_mul,Complex.ofReal_im]
  d := 0

namespace Phase
abbrev v := Form.vacuum ℂ

lemma moment {τ : ℝ} (ht : 0 ≤ τ) (y : ℝ) (x u : ℂ) :
    (phase τ y).V x u = (τ : ℂ) * v x u := by
  change v (Real.sqrt τ • x) (Real.sqrt τ • u) = _
  rw [Form.smul,Form.smul_right,← mul_assoc,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt ht]

lemma noise (τ y : ℝ) (x u : ℂ) : ((phase τ y).Y x u).re = y * (v x u).re := by
  change ((y:ℂ)*((v x u).re:ℂ)).re = _
  rw [← Complex.ofReal_mul,Complex.ofReal_re]

lemma vacuum (x u : ℂ) : 2 * (v x u).im ≤ (v x x).re + (v u u).re :=
  Form.vacuum_positive ℂ x u
lemma conjugate (x u : ℂ) : -2 * (v x u).im ≤ (v x x).re + (v u u).re := by
  linarith only [vacuum u x,v.im_swap x u]
lemma nn (x : ℂ) : 0 ≤ (v x x).re := (Form.vacuum_positive ℂ).diag x

theorem cp_iff {τ y : ℝ} (ht : 0 ≤ τ) : (phase τ y).CP ↔ |1-τ| ≤ y := by
  rw [Gaussian.cp_iff]
  simp only [← Gaussian.V_apply,moment ht,Complex.im_ofReal_mul,noise]
  change (∀ x u, 2*((v x u).im - τ * (v x u).im) ≤ y*(v x x).re + y*(v u u).re) ↔ _
  constructor
  · intro h
    have hm := h 1 (-Complex.I)
    have hp := h 1 Complex.I
    simp [v,Form.vacuum,RCLike.inner_apply] at hm hp
    rw [abs_le]
    constructor <;> linarith
  intro h x u
  obtain ⟨hm,hp⟩ := abs_le.mp h
  rcases le_total 1 τ with ht'|ht'
  · linarith only [mul_le_mul_of_nonneg_left (conjugate x u) (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_right hm (add_nonneg (nn x) (nn u))]
  · linarith only [mul_le_mul_of_nonneg_left (vacuum x u) (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_right hp (add_nonneg (nn x) (nn u))]

theorem ppt_iff {τ y : ℝ} (ht : 0 ≤ τ) : (phase τ y).PPT ↔ 1+τ ≤ y := by
  rw [Gaussian.ppt_iff]
  simp only [← Gaussian.V_apply,moment ht,Complex.im_ofReal_mul,noise]
  change (∀ x u, 2*(-(v x u).im - τ * (v x u).im) ≤ y*(v x x).re + y*(v u u).re) ↔ _
  constructor
  · intro h
    have hm := h 1 (-Complex.I)
    simp [v,Form.vacuum,RCLike.inner_apply] at hm
    linarith
  intro h x u
  linarith only [mul_le_mul_of_nonneg_left (conjugate x u) (add_nonneg zero_le_one ht),
    mul_le_mul_of_nonneg_right h (add_nonneg (nn x) (nn u))]

end Phase
end GaussianActivation
end
