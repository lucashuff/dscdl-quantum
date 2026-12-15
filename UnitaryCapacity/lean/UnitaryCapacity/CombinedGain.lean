module

public import UnitaryCapacity.Gain
public import UnitaryCapacity.BinaryPadding

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Quantitative estimates with the original Kraus representation.
The conclusions involve the optimizing density and actual output,
so auxiliary outcome alphabets do not enter the bounds. -/
namespace UnitaryCapacity.CombinedGain
open Operators Channel Context Expect Site Stationary Spectral Transport
open Coding Exchange Operational Additivity Distance TraceNorm
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {S : Type} [Fintype S] [DecidableEq S] {A E : S → Type}
    [∀ s,Fintype (A s)] [∀ s,DecidableEq (A s)]
    [∀ s,Fintype (E s)] [∀ s,DecidableEq (E s)] {K : Family E A} {h : S → ℝ}

theorem weaker {I : Type} [Fintype I] [DecidableEq I] {V : Matrix I I ℂ}
    {b a : ℝ} (h : (V-(b:ℂ) • (1 : Matrix I I ℂ)).PosDef) (ha : a ≤ b) :
    (V-(a:ℂ) • (1 : Matrix I I ℂ)).PosDef := by
  have hv := h.posSemidef_add (Matrix.le_iff.mp (Spectral.scalar_mono (A := I) ha))
  rwa [add_comm,sub_add_sub_cancel] at hv

theorem estimates [∀ s,Nonempty (A s)]
    {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hd : ∀ s,∃ W : Witness (K s) (h s),
      ∀ y,(W.V y-(a:ℂ) • (1 : Matrix (A s) (A s) ℂ)).PosDef)
    {U : ∀ s,Matrix (A s) (A s) ℂ} {δ : S → ℝ}
    (hu : ∀ s,(U s)ᴴ*U s=1) (hv : ∀ s,U s*(U s)ᴴ=1)
    (hδ : ∀ s,0 ≤ δ s) (hb : ∀ s,δ s ≤ 1/2) (hn : ∀ s,diamondAtMost (K s) (U s) (δ s)) :
    let L := prodK K
    ∃ θ : Matrix (Tuple A) (Tuple A) ℂ,θ.PosDef ∧ θ.trace=1 ∧ coherent L θ=Q₁ L ∧
      Q₁ L=∑ s,h s ∧
      ∀ ρ : Matrix (Tuple A) (Tuple A) ℂ,ρ.PosSemidef → ρ.trace=1 →
        a*(traceNorm (recv L ρ-recv L θ)^2/4) ≤ Q₁ L-coherent L ρ ∧
        a/4*(∏ s : S,(1-2*δ s))^2*traceNorm (ρ-θ)^2 ≤ Q₁ L-coherent L ρ := by
  intro L
  choose W hw using hd
  obtain ⟨hp,ht,hθ,_⟩ := LocalProducts.optimal W
  have he := (LocalProducts.optimized W).1
  refine ⟨_,hp,ht,hθ.trans he.symm,he,fun ρ hρ htr => ?_⟩
  unfold L
  rw [he]
  exact ⟨Gain.receiver W ha ha' hw hρ htr,Gain.input W ha ha' hw hu hv hδ hb hn hρ htr⟩

theorem small {d δ : ℝ} (hd : 2 ≤ d) (hb : δ ≤ 1/(10^10*d^14)) : δ ≤ 1/2 :=
  hb.trans (one_div_le_one_div_of_le (by norm_num)
    (by linarith [one_le_pow₀ (by linarith : 1 ≤ d) (n := 14)]))

theorem ball {U : ∀ s,Matrix (A s) (A s) ℂ} {δ : S → ℝ}
    (hd : ∀ s,2 ≤ Fintype.card (A s)) (ht : ∀ s,∑ i,(K s i)ᴴ*K s i=1)
    (hu : ∀ s,(U s)ᴴ*U s=1) (hv : ∀ s,U s*(U s)ᴴ=1)
    (hδ : ∀ s,0 ≤ δ s) (hb : ∀ s,δ s ≤ 1/(10^10*(Fintype.card (A s):ℝ)^14))
    (hn : ∀ s,diamondAtMost (K s) (U s) (δ s)) :
    let L := prodK K
    ∃ θ : Matrix (Tuple A) (Tuple A) ℂ,θ.PosDef ∧ θ.trace=1 ∧ coherent L θ=Q₁ L ∧
      Q₁ L=∑ s,Q₁ (K s) ∧
      ∀ ρ : Matrix (Tuple A) (Tuple A) ℂ,ρ.PosSemidef → ρ.trace=1 →
        2/5*(traceNorm (recv L ρ-recv L θ)^2/4) ≤ Q₁ L-coherent L ρ ∧
        2/5/4*(∏ s : S,(1-2*δ s))^2*traceNorm (ρ-θ)^2 ≤ Q₁ L-coherent L ρ := by
  let : ∀ s,Nonempty (A s) := fun s => Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by decide) (hd s))
  exact estimates (h := fun s => Q₁ (K s)) (a := 2/5) (by norm_num) (by norm_num)
    (fun s => BinaryPadding.supply (hd s) (ht s) (hu s) (hv s) (hδ s) (hb s) (hn s))
    hu hv hδ (fun s => small (by exact_mod_cast hd s) (hb s)) hn

end UnitaryCapacity.CombinedGain
