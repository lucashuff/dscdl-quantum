module

public import UnitaryCapacity.Effects
public import UnitaryCapacity.ScalarMoment

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A uniform bound for the exponential remainder as an operator.
The averaging state is the reference. The operator estimate then
holds before any encoded signal is chosen. -/
namespace UnitaryCapacity.UniformMoment
open Operators Channel Spectral Effects Moments UniformTail
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq A] in
theorem at_reference {K : E → Matrix B A ℂ} {U : Matrix B B ℂ} {θ : Matrix A A ℂ}
    (hθ : θ.PosSemidef) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {p : B → ℝ} {q : E → ℝ} (hp : ∀ b,0 < p b) (hq : ∀ e,0 < q e)
    (hp' : ∀ b,p b ≤ 1) (hq' : ∀ e,q e ≤ 1)
    (hy : recv K θ=U*diagR p*Uᴴ) (hz : env K θ=diagR q)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    (θ*effect K U (fun e b => loss (s*(Real.log (q e)-Real.log (p b))))).trace.re ≤
      16*((Fintype.card B:ℝ)+Fintype.card E)*s^2 := by
  have hb (b) : ∑ e,(entry K U θ e b).re=p b := by
    rw [← Complex.re_sum,rows,hy,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,
      Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
    simp [diagR]
  have he (e) : ∑ b,(entry K U θ e b).re=q e := by
    rw [← Complex.re_sum,cols K hu',hz]
    simp [diagR]
  rw [pairing,moment_apply]
  simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] using
    ScalarMoment.estimate hp hq hp' hq' (observed_nonneg K U hθ) hb he hs hs'

theorem dominated {d s : ℝ} (hd : 0 < d) (hB : (Fintype.card B:ℝ) ≤ d)
    (hE : (Fintype.card E:ℝ) ≤ d^2)
    {K : E → Matrix B A ℂ} {U : Matrix B B ℂ} {θ : Matrix A A ℂ}
    (hf : (((2*d)⁻¹:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ θ)
    (hθ : θ.PosSemidef) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {p : B → ℝ} {q : E → ℝ} (hp : ∀ b,0 < p b) (hq : ∀ e,0 < q e)
    (hp' : ∀ b,p b ≤ 1) (hq' : ∀ e,q e ≤ 1)
    (hy : recv K θ=U*diagR p*Uᴴ) (hz : env K θ=diagR q)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    effect K U (fun e b => loss (s*(Real.log (q e)-Real.log (p b)))) ≤
      ((cost d*s^2:ℝ):ℂ) • (1 : Matrix A A ℂ) := by
  let J := effect K U (fun e b => loss (s*(Real.log (q e)-Real.log (p b))))
  have hj : J.PosSemidef := positive K U (fun _ _ => nonnegative _)
  have ht := trace_order hf hj
  rw [Matrix.mul_smul,Matrix.mul_one,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
    Matrix.trace_mul_comm J] at ht
  exact Spectral.upper hj.1 ((norm_le_trace hj).trans (ScalarMoment.physical hd hB hE
    (ht.trans (at_reference hθ hu hu' hp hq hp' hq' hy hz hs hs'))))

end UnitaryCapacity.UniformMoment
