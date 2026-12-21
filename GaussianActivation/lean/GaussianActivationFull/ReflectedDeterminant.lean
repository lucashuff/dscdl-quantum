module

public import GaussianActivationFull.RealPencil

@[expose] public section
noncomputable section

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma split_det (Q P L S : Matrix ι ι ℝ) (hs : S*S = 1)
    (hp : P*S = S*Q) (hl : Lᵀ = S*L*S) (t : ℝ) :
    sextic Q P L t = det (Q + t • (L*S)) * det (Q + (-t) • (L*S)) := by
  let U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 1 S (-S)
  have hn : det S ≠ 0 := by
    have h := congrArg Matrix.det hs
    rw [det_mul,det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hu : det U ≠ 0 := by
    unfold U
    rw [det_fromBlocks_one₁₁,Matrix.mul_one,show -S-S = (-2:ℝ) • S by module,det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hn
  let F := fromBlocks Q (t • L) (t • Lᵀ) P
  have he : F * U = U * fromBlocks (Q + t • (L*S)) 0 0 (Q + (-t) • (L*S)) := by
    have e : Lᵀ = S*(L*S) := by rw [hl,Matrix.mul_assoc]
    simp only [F,U,fromBlocks_multiply,Matrix.mul_one,Matrix.one_mul,Matrix.mul_zero,
      smul_neg,neg_neg,Matrix.neg_mul,Matrix.mul_neg,Matrix.smul_mul,Matrix.mul_smul,neg_smul,
      add_zero,zero_add,mul_add,hp,e]
    congr 1 <;> abel
  change det F = _
  apply mul_left_cancel₀ hu
  rw [← det_mul,det_mul_comm,he,det_mul,det_fromBlocks_zero₂₁]

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

variable {l s h d : ℝ}

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

def reflection (l s : ℝ) : M3 := !![-l,s,0;s,l,0;0,0,1]
def base : Fin 3 → Vec := ![vec 1 0 0,vec 0 1 0,vec 0 0 1]

def twist (D : Data) : M3 := !![D.a,D.b,0;-D.b,D.a,0;0,0,D.k]

def rankQ (l s h c x z : ℝ) : M3 :=
  !![x+c*l^2,-c*l*s,c*l*h; -c*l*s,x+c*s^2,-c*s*h; c*l*h,-c*s*h,z+c*h^2]

def rankP (h c x z : ℝ) : M3 :=
  !![x+c,0,-c*h;0,x,0;-c*h,0,z+c*h^2]

lemma base_L (D : Data) : LR D base = twist D := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LR,base,Data.L,dotR,rot,vec,twist]

lemma twist_det (D : Data) : det (twist D) = (D.a^2+D.b^2)*D.k := by
  rw [twist,det_fin_three]
  simp
  ring

lemma refl_square (hs : s^2 = 1-l^2) : reflection l s * reflection l s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [reflection,mul_apply,Fin.sum_univ_succ,
    Matrix.one_apply] <;> linarith only [hs]

lemma refl_twist (D : Data) (hs : s^2 = 1-l^2) :
    (twist D)ᵀ = reflection l s * twist D * reflection l s := by
  have he : (twist D)ᵀ * reflection l s = reflection l s * twist D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reflection,twist,mul_apply,Fin.sum_univ_succ] <;> ring
  rw [← he,Matrix.mul_assoc,refl_square hs,Matrix.mul_one]

lemma refl_P (h c x z : ℝ) (hs : s^2 = 1-l^2) :
    rankP h c x z * reflection l s = reflection l s * rankQ l s h c x z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection,rankP,rankQ,mul_apply,Fin.sum_univ_succ] <;>
    linarith only [congrArg (c*l*·) hs,congrArg (c*s*·) hs,congrArg (c*h*·) hs]

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

def minor (D : Data) (l s c x z t : ℝ) :=
  (x^2-t^2*(D.a^2+D.b^2))*(z+t*D.k+c*l) +
    c*(z+t*D.k)*(x+t*(D.a*l+D.b*s))

def symmat (A B K : ℝ) : M3 := !![A,B,0; B,-A,0;0,0,K]

lemma sym_twist (D : Data) (l s : ℝ) :
    twist D * reflection l s =
      symmat (-D.a*l+D.b*s) (D.a*s+D.b*l) D.k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflection,twist,symmat,mul_apply,Fin.sum_univ_succ]; ring

set_option maxHeartbeats 700000 in
lemma det_aux (l s h A B K c x z t : ℝ) :
    det (rankQ l s h c x z + t • symmat A B K) =
      (x^2-t^2*(A^2+B^2))*(z+t*K+c*h^2) +
      c*(z+t*K)*(x*(l^2+s^2)+t*(A*(s^2-l^2)+2*B*l*s)) := by
  rw [det_fin_three]
  simp [rankQ,symmat]
  ring

lemma det_plus (D : Data) {l s h : ℝ} (hs : s^2 = 1-l^2) (hh : h^2 = l)
    (c x z t : ℝ) :
    det (rankQ l s h c x z + t • (twist D * reflection l s)) =
      minor D l s c x z t := by
  have he : l^2+s^2 = 1 := by linarith
  have ha : (-D.a*l+D.b*s)^2+(D.a*s+D.b*l)^2 = D.a^2+D.b^2 := by
    linear_combination (D.a^2+D.b^2)*he
  have hb : (-D.a*l+D.b*s)*(s^2-l^2)+2*(D.a*s+D.b*l)*l*s = D.a*l+D.b*s := by
    linear_combination (D.a*l+D.b*s)*he
  rw [sym_twist,det_aux,ha,hb,he,hh,mul_one]
  rfl

lemma symmetric_det (D : Data) {l s h : ℝ} (hs : s^2 = 1-l^2) (hh : h^2 = l)
    (c x z t : ℝ) :
    sextic (rankQ l s h c x z) (rankP h c x z) (twist D) t =
      minor D l s c x z t * minor D l s c x z (-t) := by
  rw [split_det _ _ _ _ (refl_square hs) (refl_P _ _ _ _ hs) (refl_twist D hs),
    det_plus D hs hh,det_plus D hs hh]

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

variable {l s h d : ℝ}

lemma base_Q (D : Data) (hs : s^2 = 1-l^2) (hh : h^2 = l) (hd : d^2*(1+l) = 1)
    (r : ℝ) :
    QQ D base (exampleInput (triad hs hh hd) r) =
      rankQ l s h ((r⁻¹-r)*d^2) (r+D.m) (r+D.f) := by
  have he : r⁻¹+(r-r⁻¹)-r = 0 := by ring
  ext i j
  rw [QQ,of_apply,exampleInput,position,he]
  fin_cases i <;> fin_cases j <;>
    simp [base,rankQ,triad,Data.Y,dot,dotR,vec] <;> ring

lemma base_P (D : Data) (hs : s^2 = 1-l^2) (hh : h^2 = l) (hd : d^2*(1+l) = 1)
    (r : ℝ) :
    PP D base (exampleInput (triad hs hh hd) r) =
      rankP h ((r⁻¹-r)*d^2) (r+D.m) (r+D.f) := by
  ext i j
  rw [PP,of_apply,exampleInput,momentum]
  fin_cases i <;> fin_cases j <;>
    simp [base,rankP,triad,Data.Y,dot,dotR,vec] <;> ring

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

variable {l s h d : ℝ}

def side (D : Data) (l s r t : ℝ) :=
  minor D l s ((r⁻¹-r)/(1+l)) (r+D.m) (r+D.f) t

def even (D : Data) (l s r t : ℝ) := side D l s r t * side D l s r (-t)

lemma three_count {W : Cross Three} (hw : Covers W (omega Three)) : count hw = 3 := by
  have he := dimension (spec hw)
  rw [three_finrank] at he
  omega

lemma example_det {D : Data} {M Z : Three →ₗ[ℝ] Three} (g : UnitGain D M Z)
    (hr : 1 ≤ r) (hs : s^2 = 1-l^2) (hh : h^2 = l) (hd : d^2*(1+l) = 1)
    (hp : Covers (output M Z (exampleInput (triad hs hh hd) r)) (omega Three)) (t : ℝ) :
    even D l s r t = ((D.a^2+D.b^2)*D.k)^2 * discriminant hp t := by
  have H := input_physical (triad hs hh hd) (zero_lt_one.trans_le hr) (thermal_parameter hr)
  have he := reduced_determinant g base H.1 (crossed _ _ _) hp t
  change sextic (QQ D base (exampleInput _ r)) (PP D base (exampleInput _ r)) _ t = _ at he
  rw [base_Q,base_P,base_L,twist_det,symmetric_det D hs hh] at he
  have hc : (r⁻¹-r)*d^2 = (r⁻¹-r)/(1+l) := by
    have hl : 0 < 1+l := by nlinarith [sq_nonneg h]
    rw [eq_div_iff hl.ne',mul_assoc,hd,mul_one]
  rw [hc] at he
  exact he

end GaussianActivation.Loss

end
