module

public import Variance.SpectralExpansion

@[expose] public section

noncomputable section
namespace Variance.Phase

open Matrix Operator Channel SpectralExpansion
open scoped ComplexConjugate
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    {K : I → Matrix B A ℂ} {u : A → ℂ}
    {Q : Op A} {L P : Op B} {a z j : ℝ}

/-- The nine distinct ordered second moments and three means. The
receiver products are taken before applying the adjoint. -/
structure Moments (K : I → Matrix B A ℂ) (u : A → ℂ) (Q : Op A) (L P : Op B)
    (a z j : ℝ) : Prop where
  q : expect u Q = 0
  l : expect u (pull K L) = 0
  p : expect u (pull K P) = 0
  qq : expect u (Q*Q) = 1
  ll : expect u (pull K (L*L)) = ((1+a^2:ℝ) : ℂ)
  pp : expect u (pull K (P*P)) = ((1+z:ℝ) : ℂ)
  ql : expect u (Q*pull K L) = 1
  qp : expect u (Q*pull K P) = Complex.I
  lp : expect u (pull K (L*P)) = (j:ℂ)*Complex.I
  lq : expect u (pull K L*Q) = 1
  pq : expect u (pull K P*Q) = -Complex.I
  pl : expect u (pull K (P*L)) = -((j:ℂ)*Complex.I)

def coefficient (a z j k b' s' s b : ℝ) : ℂ :=
  ((-((b'+s'+s+b)^2 + a^2*(s'+s)^2 + (1+z)*k^2)/2:ℝ) : ℂ)
    + ((-k*(b'+j*s'-j*s-b):ℝ):ℂ)*Complex.I

lemma real_part (a j k b' s' s b : ℝ) (hz : 0 ≤ z) :
    (coefficient a z j k b' s' s b).re ≤ 0 := by
  simp only [coefficient,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
    Complex.ofReal_im,neg_zero,add_zero]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)

lemma cancel (hm : Moments K u Q L P a z j) (t k b' s' s b : ℝ) :
    expect u (linear (t*b') Q + pull K (linear (t*s') L + linear (t*k) P +
      linear (t*s) L) + linear (t*b) Q) = 0 := by
  simp only [linear,map_add,map_smul,hm.q,hm.l,hm.p,smul_zero,add_zero]

/- Evaluate the quadratic coefficient of the ordered product
Q, L, P, L, Q without commuting any two adjacent factors. -/
set_option maxHeartbeats 800000 in
lemma evaluate (hm : Moments K u Q L P a z j) (t k b' s' s b : ℝ) :
    let X := linear (t*b') Q
    let Y := linear (t*s') L
    let U := linear (t*k) P
    let Z := linear (t*s) L
    let V := linear (t*b) Q
    let A₁ := Y+U+Z
    let A₂ := quadratic (t*s') L + Y*U + quadratic (t*k) P + (Y+U)*Z + quadratic (t*s) L
    expect u (quadratic (t*b') Q + X*pull K A₁ + pull K A₂ +
      (X+pull K A₁)*V + quadratic (t*b) Q) =
      ((t^2 : ℝ) : ℂ) * coefficient a z j k b' s' s b := by
  dsimp only
  simp only [linear,quadratic,map_add,map_smul,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_smul,hm.qq,hm.ll,hm.pp,hm.ql,hm.qp,hm.lp,hm.lq,hm.pq,hm.pl,smul_eq_mul]
  unfold coefficient
  push_cast
  ring_nf
  simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by
    rw [pow_succ, Complex.I_sq, neg_one_mul]]
  ring

end Variance.Phase
end
