module

public import UnitaryCapacity.UniformMoment

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The stationarity identity and the averaged remainder make
a subunital tilted effect with a common step across the whole list. -/
namespace UnitaryCapacity.CenteredMoment
open Operators Channel Spectral Stationary Effects Moments UniformTail
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]

theorem expansion {K : E → Matrix B A ℂ} {U : Matrix B B ℂ} {θ : Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {p : B → ℝ} {q : E → ℝ}
    (hy : recv K θ=U*diagR p*Uᴴ) (hz : env K θ=diagR q)
    {H : ℝ} (hc : ∀ X,tangent K θ X=X.trace*(H:ℂ)) (s : ℝ) :
    let x := fun e b => Real.log (q e)-Real.log (p b)
    effect K U (fun e b => Real.exp (s*x e b)) =
      ((1+s*H:ℝ):ℂ) • (1 : Matrix A A ℂ)+effect K U (fun e b => loss (s*x e b)) := by
  intro x
  apply determine
  intro X
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,trace_add,trace_smul,smul_eq_mul,
    pairing,pairing]
  have he : moment K U (fun e b => Real.exp (s*x e b)) X =
      moment K U (fun e b => 1+s*(x e b-H)) X +
      (s:ℂ)*(H:ℂ)*moment K U (fun e b => 1+0*(x e b-H)) X+
      moment K U (fun e b => loss (s*x e b)) X := by
    simp only [moment_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
    unfold loss
    push_cast
    ring
  rw [he,show moment K U (fun e b => 1+s*(x e b-H)) X=X.trace from
    neutral ht hu hu' hy hz hc s X,
    show moment K U (fun e b => 1+0*(x e b-H)) X=X.trace from
    neutral ht hu hu' hy hz hc 0 X]
  push_cast
  ring

omit [DecidableEq E] in
theorem shift {K : E → Matrix B A ℂ} {U : Matrix B B ℂ}
    {x : E → B → ℝ} {s H ε : ℝ}
    (h : effect K U (fun e b => Real.exp (s*x e b)) ≤
      (Real.exp (s*(H+ε/2)):ℂ) • (1 : Matrix A A ℂ)) :
    effect K U (fun e b => Real.exp (s*(x e b-H-ε/2))) ≤ 1 := by
  let v := s*(H+ε/2)
  have he : (fun e b => Real.exp (s*(x e b-H-ε/2))) =
      fun e b => Real.exp (-v)*Real.exp (s*x e b) := by
    funext e b
    rw [← Real.exp_add]
    congr 1
    unfold v
    ring
  rw [he,scaled]
  have hh := (Matrix.le_iff.mp h).smul
    (Complex.nonneg_iff.mpr ⟨(Real.exp_pos (-v)).le,rfl⟩ : 0 ≤ (Real.exp (-v):ℂ))
  rw [smul_sub,smul_smul,← Complex.ofReal_mul,← Real.exp_add,show -v+s*(H+ε/2)=0 by
    unfold v;ring,Real.exp_zero,Complex.ofReal_one,one_smul] at hh
  exact Matrix.le_iff.mpr hh

theorem bounded {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (hB : (Fintype.card B:ℝ) ≤ d)
    (hE : (Fintype.card E:ℝ) ≤ d^2)
    {K : E → Matrix B A ℂ} {U : Matrix B B ℂ} {θ : Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1)
    (hf : (((2*d)⁻¹:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ θ)
    (hθ : θ.PosSemidef) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {p : B → ℝ} {q : E → ℝ} (hp : ∀ b,0 < p b) (hq : ∀ e,0 < q e)
    (hp' : ∀ b,p b ≤ 1) (hq' : ∀ e,q e ≤ 1)
    (hy : recv K θ=U*diagR p*Uᴴ) (hz : env K θ=diagR q)
    {H : ℝ} (hc : ∀ X,tangent K θ X=X.trace*(H:ℂ)) :
    effect K U (fun e b => Real.exp (step d ε*
      (Real.log (q e)-Real.log (p b)-H-ε/2))) ≤ 1 := by
  let s := step d ε
  have hs : 0 < s := step_pos hd hε
  have hj := UniformMoment.dominated hd hB hE hf hθ hu hu' hp hq hp' hq' hy hz hs.le
    (step_half d ε)
  refine shift (x := fun e b => Real.log (q e)-Real.log (p b)) ?_
  rw [expansion ht hu hu' hy hz hc]
  refine (add_le_add le_rfl hj).trans ?_
  rw [← add_smul,← Complex.ofReal_add]
  apply scalar_mono
  have h : cost d*s^2 ≤ s*ε/2 := spend hd hε
  change 1+s*H+cost d*s^2 ≤ Real.exp (s*(H+ε/2))
  linarith [Real.add_one_le_exp (s*(H+ε/2))]

end UnitaryCapacity.CenteredMoment
