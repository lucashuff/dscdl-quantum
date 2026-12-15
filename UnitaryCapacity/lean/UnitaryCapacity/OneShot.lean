module

public import UnitaryCapacity.Selection
public import UnitaryCapacity.Postselect
public import UnitaryCapacity.Completion

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A finite-block, fully trace-preserving code, with quantitative
control by the jointly selected output or two marginal losses. -/
namespace UnitaryCapacity.OneShot
open Operators Spectral Channel Arrays Blocks Polar Mass Coding Coupling
open Postselect Selection Completion
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E] [Nonempty A]

theorem payoff {k z x y : ℝ} (hk : 0 < k) (hz : 0 ≤ z) (hx : k*x ≤ z) (hy : z^2 ≤ y) :
    (max 0 x)^2 ≤ y/k^2 := by
  rw [le_div_iff₀ (by positivity),← mul_pow,mul_comm]
  have h : k*max 0 x ≤ z := by
    rw [mul_max_of_nonneg _ _ hk.le,mul_zero]
    exact max_le hz hx
  exact (pow_le_pow_left₀ (by positivity) h _).trans hy

set_option maxHeartbeats 1200000 in
theorem selected (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    {K : E → Matrix B A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1)
    {F : Matrix A A ℂ} (ht' : hsSq F=1)
    {P : Matrix B B ℂ} (hp : Pᴴ*P ≤ 1) {J : Finset E}
    {b m : ℝ} (hb : 0 ≤ b)
    (hout : output (fun e : J => P*K e.val*F) ≤ (b:ℂ) • (1 : Matrix B B ℂ))
    (hm : m ≤ (output (fun e : J => P*K e.val*F)).trace.re) :
    ∃ (C : Unit ⊕ M → Matrix A M ℂ) (D : J ⊕ B → Matrix M B ℂ),
      (∑ i,(C i)ᴴ*C i=1) ∧ (∑ j,(D j)ᴴ*D j=1) ∧
      (max 0 (2*m-1-Real.sqrt (2*(Fintype.card M:ℝ)*J.card*b)))^2 ≤ fidelity K C D := by
  let W := fun e : J => P*K e.val
  have hi : Function.Injective (fun e : J => e.val) := Subtype.val_injective
  have hw : ∑ e,(W e)ᴴ*W e ≤ 1 := contract_selected ht hp hi
  rw [output_trace] at hm
  obtain ⟨Y,D,hy,hd,hz⟩ := encoder_exists M hw ht' hb hout
  let C := encoder W Y D
  have hc : Cᴴ*C ≤ 1 := encoder_le hw hy hd
  have hd' := decoder_project hp (partial_trace hd)
  obtain ⟨C',D',hc',hd'',h⟩ := branches (K := K) hc hd' hi
  refine ⟨C',D',hc',hd'',le_trans ?_ h⟩
  have h₀ := fidelity_lower W hy D
  apply payoff (by positivity) (hsSq_nonneg C)
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hz
    rw [Fintype.card_coe]
    linarith
  · simpa only [Matrix.mul_assoc,W] using h₀

set_option maxHeartbeats 1200000 in
theorem code (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    {K : E → Matrix B A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1)
    {θ : Matrix A A ℂ} (hθ : θ.PosSemidef) (htr : θ.trace=1)
    {P : Matrix B B ℂ} (hp : Pᴴ*P ≤ 1) {J : Finset E}
    {b m : ℝ} (hb : 0 ≤ b)
    (hout : P*recv K θ*Pᴴ ≤ (b:ℂ) • (1 : Matrix B B ℂ))
    (hm : m ≤ (P*recv K θ*Pᴴ).trace.re - (∑ e,if e ∈ J then 0 else (env K θ e e).re)) :
    ∃ (C : Unit ⊕ M → Matrix A M ℂ) (D : J ⊕ B → Matrix M B ℂ),
      (∑ i,(C i)ᴴ*C i=1) ∧ (∑ j,(D j)ᴴ*D j=1) ∧
      (max 0 (2*m-1-Real.sqrt (2*(Fintype.card M:ℝ)*J.card*b)))^2 ≤ fidelity K C D := by
  let F := cfc Real.sqrt θ
  have hf : F*Fᴴ=θ := by rw [show F=cfc Real.sqrt θ from rfl,(root_props hθ).1.1.eq,(root_props hθ).2]
  have ht' : hsSq F=1 := by rw [show F=cfc Real.sqrt θ from rfl,root_cost hθ,htr,Complex.one_re]
  have hi : Function.Injective (fun e : J => e.val) := Subtype.val_injective
  rw [← hf] at hout hm
  exact selected M ht ht' hp hb (output_le hout hi)
    (by rw [output_trace]; exact hm.trans (loss K hp F J))

end UnitaryCapacity.OneShot

