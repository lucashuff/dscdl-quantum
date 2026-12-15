module

public import UnitaryCapacity.Pairing

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Replacement of all sites for an arbitrary correlated input.
Each local hypothesis refers only to arrays at a single site, in an
arbitrary finite context with two stated positivity tests. -/
namespace UnitaryCapacity.Hybrid
open Operators Local Context Expect
open scoped ComplexOrder

abbrev Transition {I Y A : Type} [Fintype I] [Fintype Y] [Fintype A] [DecidableEq Y]
    (D : I → Matrix A A ℂ) (G : Matrix (I × Y) (I × Y) ℝ) (a q : Y → I → ℝ) :=
  ∀ (J : Type) [Fintype J] (C : Matrix (J × I) (J × I) ℝ),
    C.PosSemidef →
    (∀ j k Z,(pair D Z).PosSemidef → 0 ≤ integrate C j k Z) →
    ∀ r : J → I → ℝ,(∀ j w,(avg D w).PosDef → 0 < ∑ i,r j i*w i) →
      cost C G (test r a) (test r a) ≤
        cost C (terminal q) (test r q) (test r q)

variable {S : Type} [Fintype S] [DecidableEq S] {I Y A : S → Type}
  [∀ s,Fintype (I s)] [∀ s,DecidableEq (I s)] [∀ s,Fintype (Y s)]
  [∀ s,DecidableEq (Y s)] [∀ s,Nonempty (Y s)] [∀ s,Fintype (A s)]
  [∀ s,DecidableEq (A s)] [∀ s,Nonempty (A s)]

def hybrid {F : S → Type} (a b : ∀ s,F s) (u : Finset S) (s : S) :=
  if s ∈ u then b s else a s

omit [Fintype S] in
theorem diff {F : S → Type} (a b : ∀ s,F s) (u : Finset S) (t s : S) (h : s ≠ t) :
    hybrid a b (insert t u) s = hybrid a b u s := by simp [hybrid,h]

omit [Fintype S] in
theorem at_empty {F : S → Type} (a b : ∀ s,F s) : hybrid a b ∅=a := by
  funext s; simp [hybrid]

theorem at_univ {F : S → Type} (a b : ∀ s,F s) : hybrid a b univ=b := by
  funext s; simp [hybrid]

theorem step {D : Family I A} (hd : ∀ s i,(D s i).IsHermitian)
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace=1)
    {G H : Kernel I Y} (hg : ∀ s,(G s).PosSemidef)
    (hz : ∀ s y z,(pair (D s) (slice (G s) y z)).PosSemidef)
    {a b : Test I Y} (ha : ∀ s y,(avg (D s) (a s y)).PosDef) (t : S)
    (hdg : ∀ s,s ≠ t → H s=G s) (hda : ∀ s,s ≠ t → b s=a s)
    (he : H t=terminal (b t)) (h : Transition (D t) (G t) (a t) (b t)) :
    globalCost (coefficient D ρ) G a ≤ globalCost (coefficient D ρ) H b := by
  let c := coefficient D ρ
  have hlocal := h (Tuple Y) (reduce c G t) (reduce_psd c hg t)
    (Pairing.at_site hd hp hz t) (marginal c a t) (Expect.at_site hp ht ha t)
  have h₁ := Insertion.cost_eq c (G := G) (H := G) (a := a) (b := a)
    (t := t) (fun _ _ => rfl) (fun _ _ => rfl)
  have h₂ := Insertion.cost_eq c hdg hda
  rw [he] at h₂
  rw [h₁,h₂] at hlocal
  exact le_of_mul_le_mul_left hlocal (by positivity)

theorem bound {D : Family I A} (hd : ∀ s i,(D s i).IsHermitian)
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace=1)
    {G : Kernel I Y} (hg : ∀ s,(G s).PosSemidef)
    (hz : ∀ s y z,(pair (D s) (slice (G s) y z)).PosSemidef)
    {a q : Test I Y} (ha : ∀ s y,(avg (D s) (a s y)).PosDef)
    (hq : ∀ s y,(avg (D s) (q s y)).PosDef)
    (hn : ∀ s,∑ y,avg (D s) (q s y)=(Fintype.card (Y s):ℂ) • (1 : Matrix (A s) (A s) ℂ))
    (h : ∀ s,Transition (D s) (G s) (a s) (q s)) :
    globalCost (coefficient D ρ) G a ≤ (Fintype.card (Tuple Y):ℝ)^2 := by
  let H : Kernel I Y := fun s => terminal (q s)
  let c := coefficient D ρ
  have hs (u : Finset S) :
      globalCost c G a ≤ globalCost c (hybrid G H u) (hybrid a q u) := by
    induction u using Finset.induction_on with
    | empty => rw [at_empty,at_empty]
    | @insert t u hu ih =>
      refine ih.trans (step hd hp ht ?_ ?_ ?_ t (diff G H u t) (diff a q u t) ?_ ?_)
      · intro s
        by_cases hh : s ∈ u
        · simpa only [hybrid,ite_eq_left hh,H] using terminal_psd (q s)
        simpa only [hybrid,ite_eq_right hh] using hg s
      · intro s y z
        by_cases hh : s ∈ u
        · simp only [hybrid,ite_eq_left hh,H]
          exact terminal_pair (fun y => (hq s y).posSemidef) y z
        simpa only [hybrid,ite_eq_right hh] using hz s y z
      · intro s y
        by_cases hh : s ∈ u
        · simpa only [hybrid,ite_eq_left hh] using hq s y
        simpa only [hybrid,ite_eq_right hh] using ha s y
      · simp [hybrid,H]
      · simpa [hybrid,hu] using h t
  have h₀ : globalCost c G a ≤ globalCost c H q := by simpa only [at_univ] using hs univ
  exact h₀.trans_eq (Insertion.endpoint c q (Expect.positive hp ht hq) (normalized ht hn))

end UnitaryCapacity.Hybrid

