module

public import UnitaryCapacity.Exchange
public import UnitaryCapacity.Optimization

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A rank-one spectral subspace, including the singular eigenvalue
case. The entropy calculation needs no differentiability. -/
namespace UnitaryCapacity.ProjectionEntropy
open Spectral Exchange Optimization
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

theorem log_action {X P : Matrix A A ℂ} (hx : X.IsHermitian)
    {r : ℝ} (h : P*X=(r:ℂ) • P) : P*cfc Real.log X=(Real.log r:ℂ) • P := by
  have he : diagR (fun _ : A => r)*P=P*X := by
    rw [← scalar_const,Matrix.smul_mul,Matrix.one_mul,h]
  have hh := (intertwined (diagR_self _) hx he Real.log).symm
  rw [fc_diagonal] at hh
  have hd : diagR (Real.log ∘ fun _ : A => r)=(Real.log r:ℂ) • (1 : Matrix A A ℂ) :=
    (scalar_const _).symm
  rwa [hd,Matrix.smul_mul,Matrix.one_mul] at hh

theorem entropy_two {X P : Matrix A A ℂ} (hx : X.IsHermitian)
    (hp : P*P=P) (ht : P.trace=1) {r s : ℝ}
    (h : X=(r:ℂ) • P + (s:ℂ) • (1-P)) :
    entropy X= -(r*Real.log r+((Fintype.card A:ℝ)-1)*(s*Real.log s)) := by
  have h₁ : P*X=(r:ℂ) • P := by
    rw [h,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_sub,
      Matrix.mul_one,hp,sub_self,smul_zero,add_zero]
  have h₂ : (1-P)*X=(s:ℂ) • (1-P) := by
    rw [Matrix.sub_mul,Matrix.one_mul,h₁,h,add_sub_cancel_left]
  have hs : X*cfc Real.log X=
      ((r*Real.log r:ℝ):ℂ) • P + ((s*Real.log s:ℝ):ℂ) • (1-P) := by
    calc
      _ = ((r:ℂ) • P+(s:ℂ) • (1-P))*cfc Real.log X :=
        congrArg (fun Y => Y*cfc Real.log X) h
      _ = _ := by
        rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,log_action hx h₁,
          log_action hx h₂,smul_smul,smul_smul,Complex.ofReal_mul,Complex.ofReal_mul]
  rw [entropy,hs,trace_add,trace_smul,trace_smul,trace_sub,trace_one,ht,
    smul_eq_mul,smul_eq_mul,mul_one]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.sub_re,Complex.one_re,Complex.natCast_re,zero_mul,sub_zero]
  ring

theorem uniform_entropy [Nonempty A] :
    entropy (uniform A)=Real.log (Fintype.card A) := by
  rw [uniform,scalar_const,entropy_diagonal]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.log_inv,
    ← mul_assoc,mul_inv_cancel₀ (by positivity : (Fintype.card A:ℝ) ≠ 0),one_mul,neg_neg]

end UnitaryCapacity.ProjectionEntropy

