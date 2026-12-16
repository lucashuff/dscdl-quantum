module

public import GaussianActivation.Forms

@[expose] public section
noncomputable section
namespace GaussianActivation
open Matrix
open scoped ComplexOrder InnerProductSpace ComplexConjugate

/-- Gaussian parameters in vacuum-I units. A complex coordinate represents
a pair of real test coordinates q + i p. M is the real transpose of the
physical gain, and Y is the real symmetric added covariance. -/
structure Gaussian (A B : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] where
  M : B →ₗ[ℝ] A
  Y : Form B
  realY : ∀ x y, (Y x y).im = 0
  d : B →ₗ[ℝ] ℝ

namespace Gaussian
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
variable (N : Gaussian A B)

def V := (Form.vacuum A).pull N.M
def C := (N.Y.plus N.V.evenPart).plus (Form.vacuum B).oddPart
def G := N.C.minus N.V
def Gt := N.C.flip.minus N.V
def CP : Prop := N.G.Positive
def PPT : Prop := N.Gt.Positive

lemma V_apply (x y : B) : N.V x y = ⟪N.M x,N.M y⟫_ℂ := rfl
lemma C_re (x y : B) : (N.C x y).re = (N.Y x y).re + (N.V x y).re := by
  simp [C,Form.plus_apply,Form.even_apply,Form.odd_apply]
lemma C_im (x y : B) : (N.C x y).im = (⟪x,y⟫_ℂ).im := by
  simp [C,Form.plus_apply,Form.even_apply,Form.odd_apply,N.realY]; rfl

lemma C_diag (x : B) : N.C x x = N.Y x x + N.V x x := by
  apply Complex.ext
  · rw [N.C_re,Complex.add_re]
  · simp

lemma cp_iff : N.CP ↔ ∀ x y, 2*((⟪x,y⟫_ℂ).im - (⟪N.M x,N.M y⟫_ℂ).im) ≤
    (N.Y x x).re + (N.Y y y).re := by
  simp only [CP,Form.Positive,G,Form.minus_apply,Complex.sub_im,Complex.sub_re,
    C_re,C_im,add_sub_cancel_right,V_apply]

lemma ppt_iff : N.PPT ↔ ∀ x y, 2*(-(⟪x,y⟫_ℂ).im - (⟪N.M x,N.M y⟫_ℂ).im) ≤
    (N.Y x x).re + (N.Y y y).re := by
  simp only [PPT,Form.Positive,Gt,Form.minus_apply,Form.flip_apply,Complex.sub_im,
    Complex.sub_re,C_re,add_sub_cancel_right,V_apply]
  have he (x y : B) : (N.C y x).im = -(⟪x,y⟫_ℂ).im := by rw [N.C.im_swap x y,C_im]
  simp only [he]

lemma trans_noise (h : N.PPT) : (N.C.flip.minus ((Form.vacuum A).pull (-N.M))).Positive := by
  intro x y
  simpa only [Gt,Form.minus_apply,Form.pull_apply,LinearMap.neg_apply,
    Form.neg_left,Form.neg_right,neg_neg,V] using h x y

/-- The reversed vacuum second moment is the conjugate of Gt. -/
lemma npt_direction (h : ¬N.PPT) :
    ∃ x y, (N.C x x).re + (N.C y y).re - 2*(N.C x y).im <
      (N.V x x).re + (N.V y y).re - 2*(N.V y x).im := by
  unfold PPT Form.Positive at h
  push Not at h
  obtain ⟨y,x,h⟩ := h
  refine ⟨x,y,?_⟩
  simp only [Gt,Form.minus_apply,Form.flip_apply,Complex.sub_im,Complex.sub_re] at h
  linarith

/-- A Weyl atom is a scalar times a Weyl unitary. Multiplication uses
the vacuum-I multiplier exp(-i J), and the vacuum characteristic function
is exp(-|x|²/2). -/
def weylMul {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : ℂ × H) : ℂ × H :=
  (x.1 * y.1 * Complex.exp (-((⟪x.2,y.2⟫_ℂ).im : ℂ)*Complex.I),x.2+y.2)

def weylVac (z : ℂ × A) := z.1 * Complex.exp (-(Form.vacuum A) z.2 z.2 / 2)

def adjointAtom (z : ℂ × B) : ℂ × A :=
  (z.1 * Complex.exp (-N.Y z.2 z.2 / 2 + (N.d z.2 : ℂ)*Complex.I),N.M z.2)

def readAtom (x : B) : ℂ × B :=
  (Complex.exp (-(N.d x : ℂ)*Complex.I),x)

/-- Concrete calculation including the correction of an arbitrary mean
offset by a receiver phase. -/
theorem weyl_kernel (a b : A) (x y : B) :
    weylVac (weylMul (weylMul (1,-a)
      (N.adjointAtom (weylMul (N.readAtom (-x)) (N.readAtom y)))) (1,b)) =
      ctrl N.M N.C a b x y := by
  let v := Form.vacuum A
  have hi (u w : A) : ((⟪u,w⟫_ℂ).im : ℂ)*Complex.I = (v u w - v w u)/2 := by
    rw [← v.herm u w]
    have hh (z : ℂ) : (z.im : ℂ)*Complex.I = (z - conj z)/2 := by
      apply Complex.ext <;> simp
    exact hh _
  have hj (u w : B) : ((⟪u,w⟫_ℂ).im : ℂ)*Complex.I = (N.C u w - N.C w u)/2 := by
    rw [← N.C_im,← N.C.herm u w]
    apply Complex.ext <;> simp
  simp only [weylVac,weylMul,adjointAtom,readAtom,ctrl,Form.delta,neg_add_eq_sub,
    inner_neg_left,Complex.neg_im,Complex.ofReal_neg,neg_neg,map_neg,
    map_sub,Complex.ofReal_sub,one_mul,mul_one,← Complex.exp_add,
    neg_mul,hi,hj]
  congr 1
  have hm : N.Y (y-x) (y-x) =
      N.C (y-x) (y-x) - v (N.M (y-x)) (N.M (y-x)) := by
    rw [N.C_diag]
    exact (add_sub_cancel_right _ _).symm
  rw [hm]
  simp only [v,Form.sub,Form.sub_right,Form.add,Form.add_right,map_sub]
  ring

end Gaussian

section Controls
variable {A V L R : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [AddCommGroup V] [Module ℝ V]

/-- Finite pure control, with arbitrary amplitudes (distinct labels can
carry the same displacement). -/
def control (M : V →ₗ[ℝ] A) (C : Form V) (a : L → A) (x : R → V) (c : R → ℂ) :
    Mat (L × R) := Matrix.of fun i j =>
  star (c i.2) * c j.2 * ctrl M C (a i.1) (a j.1) (x i.2) (x j.2)

def inputGram (a : L → A) := Matrix.of fun i j => coh (a i) (a j)
def inputEnergy (a : L → A) := Matrix.of fun i j => photons (a i) (a j)

variable (M : V →ₗ[ℝ] A) (C : Form V) (a : L → A) (x : R → V) (c : R → ℂ)
  [Fintype L] [Fintype R]

theorem ctrl_pos (h : (C.minus ((Form.vacuum A).pull M)).Positive) :
    (control M C a x c).PosSemidef :=
  psd_weight (ctrl_psd M C h (fun i : L × R => a i.1) (fun i => x i.2)) (fun i => c i.2)

omit [Fintype L] in
lemma ctrl_trace (hc : ∑ i, star (c i)*c i = 1) (l m : L) :
    ∑ i, control M C a x c (l,i) (m,i) = inputGram a l m := by
  simp only [control,of_apply,ctrl_same,← Finset.sum_mul,hc,one_mul,inputGram]

end Controls

namespace Gaussian
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
variable (N : Gaussian A B) {L R : Type} [Fintype L] [Fintype R]

theorem ctrl_ppt (h : N.PPT) (a : L → A) (x : R → B) (c : R → ℂ) :
    (Matrix.of fun i j : L × R =>
      control N.M N.C a x c (i.1,j.2) (j.1,i.2)).PosSemidef := by
  convert ctrl_pos (-N.M) N.C.flip a x (star c) (N.trans_noise h) using 1
  ext i j
  simp only [control,of_apply,Pi.star_apply,star_star,ctrl_swap N.M N.C]
  ring

theorem realization (h : N.CP) (a : L → A) (x : R → B) (c : R → ℂ)
    (hc : ∑ i, star (c i)*c i = 1) (F : Frame (inputGram a)) :
    Nonempty (Readout F (control N.M N.C a x c)) :=
  Readout.exists_of_kernel _ (ctrl_pos N.M N.C a x c h) (ctrl_trace _ _ a x c hc)

/-- Single uses are actual finite coherent input spaces and local controlled
Weyl readouts with the old receiver discarded. -/
inductive alphabet : Alphabet where
  | letter {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
      (a : L → A) (x : R → B) (c : R → ℂ) (hc : ∑ i, star (c i)*c i = 1)
      (F : Frame (inputGram a)) [Nonempty F.Idx]
      (W : Readout F (control N.M N.C a x c)) :
      alphabet W.device (F.cost (inputEnergy a))

theorem ppt_all (h : N.PPT) : ∀ D d, N.alphabet D d → D.PPT := by
  rintro _ _ ⟨a,x,c,_,F,W⟩
  exact W.ppt (N.ctrl_ppt h a x c)

theorem zero (h : N.PPT) : ¬ Unrestricted N.alphabet := ppt_zero (N.ppt_all h)

end Gaussian
end GaussianActivation
end
