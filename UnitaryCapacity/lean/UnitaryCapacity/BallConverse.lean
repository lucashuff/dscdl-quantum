module

public import UnitaryCapacity.Strong

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The exponential converse in the explicit diamond ball. This argument
derives the rate threshold from a faithful stationary reference and
finite filters, without any coding or regularization hypothesis. -/
namespace UnitaryCapacity.BallConverse
open Operators Spectral Channel Stationary Additivity Coding Operational
open Distance Frames Resolution Transport Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]

set_option maxHeartbeats 1400000 in
theorem exponential {K : E → Matrix A A ℂ} {U : Matrix A A ℂ} {δ : ℝ}
    (hd : 2 ≤ Fintype.card A) (htp : ∑ i,(K i)ᴴ*K i=1)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hδ : 0 ≤ δ)
    (hb : δ ≤ 1/(10^10*(Fintype.card A:ℝ)^14)) (hn : diamondAtMost K U δ)
    (g : ℝ) (hg : 0 < g) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, 0 < k → (n:ℝ)*(Q₁ K+g) ≤ Real.log k →
      ∀ u : ℝ, feasible (power K n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
  classical
  obtain ⟨p,L,r,D,R,V,hL,ht,hθ,htr,htau,hr,he,hst,hval,hdu,hD,hR,hd₀,hv₀,hDP,hVP,hmatch,hf⟩ :=
    resolve hd htp hu hu' hδ hb hn
  rw [hval]
  have h := Strong.exponential ht htr htau hr he hst
  suffices hupp : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, 0 < k → (n:ℝ)*(coherent L (R none)+g) ≤ Real.log k →
      ∀ u : ℝ, feasible (power L n) k u → u ≤ Real.exp (-((n:ℝ)*c)) by
    obtain ⟨c,hc,hupp'⟩ := hupp
    refine ⟨c,hc,hupp'.mono fun n hbound k hk hk' u hx => hbound k hk hk' u ?_⟩
    exact (powers_aligned hu hu' hL n hk u).mp hx
  refine h ?_ g hg
  intro n _ X hx h₁
  obtain ⟨w,_,_,hw,hw',hcost⟩ :=
    finite_criterion (S := Fin n) (A := fun _ => A) (B := fun _ => A)
      (E := fun _ => {i // 0 < p i}) (T := fun _ => Fin (Fintype.card A^2-1))
      (K := fun _ => L) (r := fun _ => r) (D := fun _ => D)
      (R := fun _ => R) (V := fun _ => V)
      (fun _ => hr) (fun _ => he) (fun _ => (dims hd).1)
      (fun _ => hdu) (fun _ => hD) (fun _ => hR) (fun _ => hd₀) (fun _ => hv₀)
      (fun _ x => (hDP x).posSemidef) (fun _ y => (hVP y).posSemidef)
      (fun _ => hmatch) (fun _ => hf) hx h₁
  exact ⟨_,hw',hw,hcost⟩

end UnitaryCapacity.BallConverse

