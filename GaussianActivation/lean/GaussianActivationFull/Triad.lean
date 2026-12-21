module

public import GaussianActivationFull.LossPorts

@[expose] public section
noncomputable section

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

abbrev Vec := Point × ℝ
def vec (x y z : ℝ) : Vec := ((x,y),z)
def dot (x y : Vec) := dotR x.1 y.1 + x.2*y.2
def Q (x : Three) : Vec := (Fixed.q x.ofLp.1,x.ofLp.2.re)
def P (x : Three) : Vec := (Fixed.p x.ofLp.1,x.ofLp.2.im)
def join (x y : Vec) : Three := pair (Fixed.join x.1 y.1) (Complex.mk x.2 y.2)

@[simp] lemma Q_join (x y : Vec) : Q (join x y) = x := rfl
@[simp] lemma P_join (x y : Vec) : P (join x y) = y := rfl

lemma dot_comm (x y : Vec) : dot x y = dot y x := by simp [dot,dotR_comm,mul_comm]

lemma omega_three (x y : Three) :
    omega Three x y = dot (Q x) (P y) - dot (P x) (Q y) := by
  rw [omega_pair,omega_eq,omega_eq,Fixed.mode_im]
  simp only [Q,P,dot,RCLike.inner_apply,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

lemma metric_three (x y : Three) :
    metric Three x y = dot (Q x) (Q y) + dot (P x) (P y) := by
  rw [metric_eq,WithLp.prod_inner_apply,Complex.add_re,Fixed.mode_re]
  simp only [Q,P,dot,RCLike.inner_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def pos (v : Vec) : Three →ₗ[ℝ] ℝ := metric Three (join v 0)

def mom (v : Vec) : Three →ₗ[ℝ] ℝ := metric Three (join 0 v)

lemma pos_val (v : Vec) (x : Three) : pos v x = dot v (Q x) := by
  simp [pos,metric_three,dot,dotR]

lemma mom_val (v : Vec) (x : Three) : mom v x = dot v (P x) := by
  simp [mom,metric_three,dot,dotR]

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

variable {l r s h d : ℝ}

structure Triad where
  u : Vec
  v : Vec
  w : Vec
  uu : dot u u = 1
  vv : dot v v = 1
  ww : dot w w = 1
  uv : dot u v = 0
  uw : dot u w = 0
  vw : dot v w = 0

/-- The two passive columns and their cross product. -/
def triad (hs : s^2 = 1-l^2) (hh : h^2 = l) (hd : d^2*(1+l) = 1) : Triad where
  u := vec (d*l) (-(d*s)) (d*h)
  v := vec (-d) 0 (d*h)
  w := vec (-(d^2*s*h)) (-(d^2*(1+l)*h)) (-(d^2*s))
  uu := by
    simp only [dot,dotR,vec]
    linear_combination d^2*hs + d^2*hh + hd
  vv := by
    simp only [dot,dotR,vec]
    linear_combination d^2*hh + hd
  ww := by
    simp only [dot,dotR,vec]
    linear_combination d^4*(1+h^2)*hs + d^4*((1-l^2)+(1+l)^2)*hh +
      (d^2*(1+l)+1)*hd
  uv := by
    simp only [dot,dotR,vec]
    linear_combination d^2*hh
  uw := by
    simp only [dot,dotR,vec]
    ring
  vw := by
    simp only [dot,dotR,vec]
    ring

def basisAt (hl : 0 < l) (hu : l < 1) :=
  triad (s := Real.sqrt (1-l^2)) (h := Real.sqrt l) (d := (Real.sqrt (1+l))⁻¹)
    (Real.sq_sqrt (by nlinarith)) (Real.sq_sqrt hl.le) (by
      rw [inv_pow,Real.sq_sqrt (by linarith),inv_mul_cancel₀ (by linarith)])

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

variable {l r s h d : ℝ}

variable (T : Triad)

def express (x : Vec) := vec (dot T.u x) (dot T.v x) (dot T.w x)

def synth : Vec →ₗ[ℝ] Vec where
  toFun x := x.1.1 • T.u + x.1.2 • T.v + x.2 • T.w
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' r x := by simp [smul_add,smul_smul]

lemma synth_val (x : Vec) :
    synth T x = x.1.1 • T.u + x.1.2 • T.v + x.2 • T.w := rfl

lemma dot_add (x y z : Vec) : dot x (y+z) = dot x y + dot x z := by
  simp [dot,dotR]
  ring

lemma dot_smul (x y : Vec) (r : ℝ) : dot x (r • y) = r * dot x y := by
  simp [dot,dotR]
  ring

lemma express_synth (x : Vec) : express T (synth T x) = x := by
  have hvu := (dot_comm T.v T.u).trans T.uv
  have hwu := (dot_comm T.w T.u).trans T.uw
  have hwv := (dot_comm T.w T.v).trans T.vw
  simp [express,synth_val,dot_add,dot_smul,T.uu,T.uv,T.uw,T.vv,T.vw,T.ww,hvu,hwu,hwv,vec]

lemma synth_express (x : Vec) : synth T (express T x) = x := by
  have hi := Function.LeftInverse.injective (show Function.LeftInverse (express T) (synth T)
    from express_synth T)
  obtain ⟨y,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi x
  rw [express_synth]

lemma dot_express (x y : Vec) :
    dot x y = dot T.u x * dot T.u y + dot T.v x * dot T.v y + dot T.w x * dot T.w y := by
  nth_rw 1 [← synth_express T y]
  simp only [synth_val,dot_add,dot_smul,express,vec,dot_comm x T.u,dot_comm x T.v,dot_comm x T.w]
  ring

end GaussianActivation.Loss

end
