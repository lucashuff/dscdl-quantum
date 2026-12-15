module

public import UnitaryCapacity.Strip
public import UnitaryCapacity.Resolution

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Unconditional coherent-information additivity. Inputs are arbitrary
density matrices on the entire product, including entangled inputs. -/
namespace UnitaryCapacity.Additivity
open Operators Channel Stationary Transport Resolution Distance Frames
open scoped ComplexOrder Matrix.Norms.L2Operator

section Heterogeneous
variable {S : Type} [Fintype S] [DecidableEq S] {A E : S → Type}
    [∀ t,Fintype (A t)] [∀ t,DecidableEq (A t)]
    [∀ t,Fintype (E t)] [∀ t,DecidableEq (E t)]
    [DecidableEq (∀ t,A t)] [DecidableEq (∀ t,E t)]

set_option maxHeartbeats 1600000 in
theorem heterogeneous {K : ∀ t,E t → Matrix (A t) (A t) ℂ}
    {U : ∀ t,Matrix (A t) (A t) ℂ} {δ : S → ℝ}
    (hd : ∀ t,2 ≤ Fintype.card (A t)) (htp : ∀ t,∑ i,(K t i)ᴴ*K t i=1)
    (hu : ∀ t,(U t)ᴴ*U t=1) (hu' : ∀ t,U t*(U t)ᴴ=1)
    (hδ : ∀ t,0 ≤ δ t) (hb : ∀ t,δ t ≤ 1/(10^10*(Fintype.card (A t):ℝ)^14))
    (hn : ∀ t, diamondAtMost (K t) (U t) (δ t)) :
    Q₁ (prodK K)=∑ t,Q₁ (K t) ∧
    (∀ ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ, ρ.PosSemidef → ρ.trace=1 →
      coherent (prodK K) ρ ≤ ∑ t,Q₁ (K t)) ∧
    ∃ θ : ∀ t,Matrix (A t) (A t) ℂ,
      (∀ t,(θ t).PosDef) ∧ (∀ t,(θ t).trace=1) ∧
      (∀ t,coherent (K t) (θ t)=Q₁ (K t)) ∧
      coherent (prodK K) (tensor θ)=∑ t,Q₁ (K t) := by
  classical
  choose p L r D R V hL ht hp htr htau hr he hst hval hdu hD hR hd₀ hv₀ hDP hVP hmatch hf
    using fun t => resolve (hd t) (htp t) (hu t) (hu' t) (hδ t) (hb t) (hn t)
  have hE (t) : (env (L t) (R t none)).PosDef := by
    rw [he]
    exact faithful (hr t)
  have hc (ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ) (hρ : ρ.PosSemidef) (h1 : ρ.trace=1) :=
    Strip.product_comparison ht htau hr he (fun t => (dims (hd t)).1)
      hdu hD hR hd₀ hv₀ (fun t x => (hDP t x).posSemidef)
      (fun t y => (hVP t y).posSemidef) hmatch hf hρ h1
  obtain ⟨hprod,hmax⟩ := Products.maximize ht (fun t => (hp t).posSemidef)
    htr htau hE hst hc
  have hsum := Finset.sum_congr (s₁ := univ) rfl (fun t _ => hval t)
  refine ⟨?_,?_,fun t => R t none,hp,htr,?_,?_⟩
  · exact (optimized_eq (K := prodK K) (L := prodK L)
      (fun _ h => prod_aligned hu hu' hL h)).trans (hmax.csSup_eq.trans hsum.symm)
  · intro ρ hρ h1
    rw [prod_aligned hu hu' hL hρ,hsum]
    exact hmax.2 ⟨ρ,⟨hρ,h1⟩,rfl⟩
  · intro t
    rw [aligned (hu t) (hu' t) (hL t) (hp t).posSemidef,hval]
  · rw [prod_aligned hu hu' hL (tensor_psd fun t => (hp t).posSemidef)]
    exact hprod.trans hsum.symm

end Heterogeneous

variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]

/-- The individual Kraus operators of the ordinary memoryless tensor power. -/
def power (K : E → Matrix A A ℂ) (n : ℕ) :=
  prodK (S := Fin n) (A := fun _ => A) (B := fun _ => A) (E := fun _ => E) (fun _ => K)

theorem tensor_powers {K : E → Matrix A A ℂ} {U : Matrix A A ℂ} {δ : ℝ}
    (hd : 2 ≤ Fintype.card A) (htp : ∑ i, (K i)ᴴ*K i=1)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hδ : 0 ≤ δ)
    (hb : δ ≤ 1/(10^10*(Fintype.card A:ℝ)^14)) (hn : diamondAtMost K U δ) (n : ℕ) :
    Q₁ (power K n)=n*Q₁ K ∧
      ∀ ρ : Matrix (Fin n → A) (Fin n → A) ℂ,
        ρ.PosSemidef → ρ.trace=1 → coherent (power K n) ρ ≤ n*Q₁ K := by
  have h := heterogeneous (S := Fin n) (A := fun _ => A) (E := fun _ => E)
    (K := fun _ => K) (U := fun _ => U) (δ := fun _ => δ)
    (fun _ => hd) (fun _ => htp) (fun _ => hu) (fun _ => hu') (fun _ => hδ)
    (fun _ => hb) (fun _ => hn)
  simpa only [power,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    And.intro h.1 h.2.1

end UnitaryCapacity.Additivity

