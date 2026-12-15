module

public import UnitaryCapacity.Reversible
public import UnitaryCapacity.InsertChannel
public import UnitaryCapacity.Primal

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Quantitative injectivity for arbitrary counts and alphabets.
The estimate is in the trace norm, with no dimension prefactor. -/
namespace UnitaryCapacity.TraceProduct
open Operators Channel Distance Transport TraceNorm InsertChannel
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {S : Type} [Fintype S] [DecidableEq S] {E A : S → Type}
    [∀ s,Fintype (A s)] [∀ s,DecidableEq (A s)] [∀ s,Fintype (E s)]
    {K : ∀ s,E s → Matrix (A s) (A s) ℂ}

theorem first (K : ∀ s,E s → Matrix (A s) (A s) ℂ) :
    recv (prodK (part K ∅))=id := by
  let I : ∀ s,Unit → Matrix (A s) (A s) ℂ := fun _ _ => 1
  have h (s) : recv (part K ∅ s)=recv (I s) := by
    funext X
    rw [InsertChannel.single]
    simp [recv,I]
  rw [prod_recv_eq h]
  funext X
  simp [recv,I,prodK,tensor_one]

theorem last (K : ∀ s,E s → Matrix (A s) (A s) ℂ) :
    recv (prodK (part K univ))=recv (prodK K) := by
  exact prod_recv_eq (fun s => funext fun X => by simp [InsertChannel.single])

theorem lower {U : ∀ s,Matrix (A s) (A s) ℂ} {δ : S → ℝ}
    (hu : ∀ s,(U s)ᴴ*U s=1) (hv : ∀ s,U s*(U s)ᴴ=1)
    (hδ : ∀ s,0 ≤ δ s) (hb : ∀ s,δ s ≤ 1/2) (hn : ∀ s,diamondAtMost (K s) (U s) (δ s))
    (X : Matrix (∀ s,A s) (∀ s,A s) ℂ) :
    (∏ s : S,(1-2*δ s))*traceNorm X ≤ traceNorm (recv (prodK K) X) := by
  have h (T : Finset S) :
      (∏ s ∈ T,(1-2*δ s))*traceNorm X ≤ traceNorm (recv (prodK (part K T)) X) := by
    induction T using Finset.induction_on with
    | empty => simp [first]
    | @insert i T hi ih =>
      let e := Equiv.piSplitAt i A
      have h₀ := Reversible.amplify (hu i) (hv i) (hδ i) (hn i)
        ((recv (prodK (part K T)) X).submatrix e.symm e.symm)
      rw [← InsertChannel.order K T i hi,Primal.norm_invariant,Primal.norm_invariant] at h₀
      rw [Finset.prod_insert hi,mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith [hb i])).trans h₀
  simpa only [last] using h univ

end UnitaryCapacity.TraceProduct
