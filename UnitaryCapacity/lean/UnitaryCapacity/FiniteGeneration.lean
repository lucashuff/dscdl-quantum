module

public import UnitaryCapacity.Strong
public import UnitaryCapacity.Generation

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Quantitative converse for arbitrary preparations, preserving
the finite bound on Bell overlap under convex mixing. -/
namespace UnitaryCapacity.FiniteGeneration
open Operators Spectral Channel Stationary Additivity Coding Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]

set_option maxHeartbeats 1200000 in
theorem bound {K : E → Matrix A A ℂ} {U : Matrix A A ℂ}
    {θ : Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1) (hθ : θ.trace=1)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {p : A → ℝ} {r : E → ℝ} (hp : ∀ i,0 < p i) (hr : ∀ e,0 < r e)
    (hy : recv K θ=U*diagR p*Uᴴ) (hz : env K θ=spec r)
    {H : ℝ} (hs : ∀ X,tangent K θ X=X.trace * (H:ℂ))
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (htail : ∀ e b, |Real.log (r e^4)-Real.log (p b)-H| ≤ a)
    {n : ℕ} (hn : 0 < n)
    (hf : ∀ X : Matrix (Fin n → A) (Fin n → A) ℂ,X.PosSemidef → X.trace=1 →
      ∃ W : Matrix (Fin n → A) (Fin n → A) ℂ, W.PosDef ∧
        hsSq (weighted (power K n) (fun e => ∏ i,r (e i)) X W) ≤ 1 ∧
        ∀ L : Matrix (Fin n → A) (Fin n → A) ℂ,L.IsHermitian →
          L*L=tensor (S := Fin n) (A := fun _ => A) (B := fun _ => A)
            (fun _ => recv K θ) → (L*W⁻¹*L*W⁻¹).trace.re ≤ 1)
    {M G : Type} [Fintype M] [Nonempty M] [DecidableEq M] [Fintype G]
    {D : G → Matrix M (Fin n → A) ℂ}
    (hd : ∑ j,(D j)ᴴ*D j=1)
    (hage : (n:ℝ)*(H+4*ε) ≤ Real.log (Fintype.card M))
    {X : Matrix ((Fin n → A) × M) ((Fin n → A) × M) ℂ}
    (hx : X.PosSemidef) (htr : X.trace=1) :
    let s := min ((1/2)/a) (ε/(4*a^2))
    (bell M*recv (amp D M) (recv (amp (power K n) M) X)).trace.re ≤
      2*((Levels.count (fun e => r e^4) ε:ℝ)*Real.exp (-((n:ℝ)*ε)) +
        Real.exp (-((n:ℝ)*(s*ε/2)))) := by
  intro s
  have hs' : 0 < s := lt_min (by positivity) (by positivity)
  have h₁ : s*a ≤ 1/2 := (le_div_iff₀ ha).mp (min_le_left _ _)
  have h₂ : 4*s*a^2 ≤ ε := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*a^2)).mp (show s ≤ ε/(4*a^2) from
      min_le_right _ _)
    linarith
  exact Generation.from_branch (Strong.branch ht hθ hu hu' hp hr hy hz hs hε hs'
    (fun e b => Tilt.scalar (htail e b) hs' h₁ h₂) hn hf hd hage) hx htr

theorem cutoff {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    let c := min a b/2
    0 < c ∧ (Real.log (2*C+2)/c ≤ n →
      2*(C*Real.exp (-((n:ℝ)*a))+Real.exp (-((n:ℝ)*b))) ≤ Real.exp (-((n:ℝ)*c))) := by
  intro c
  have hc : 0 < c := half_pos (lt_min ha hb)
  refine ⟨hc,fun hn => ?_⟩
  have he : (2*C+2)*Real.exp (-((n:ℝ)*c)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (by positivity),
      ← Real.log_le_iff_le_exp (by positivity)]
    exact (div_le_iff₀ hc).mp hn
  have h (x : ℝ) (hx : min a b ≤ x) :
      Real.exp (-((n:ℝ)*x)) ≤ Real.exp (-((n:ℝ)*c))*Real.exp (-((n:ℝ)*c)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold c
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) n)]
  have h1 := mul_le_mul_of_nonneg_left (h a (min_le_left a b)) hC
  have h2 := mul_le_mul_of_nonneg_right he (Real.exp_pos (-((n:ℝ)*c))).le
  linarith [h b (min_le_right a b)]

end UnitaryCapacity.FiniteGeneration

