module

public import UnitaryCapacity.Replacement
public import UnitaryCapacity.Context

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Erasure of selected coordinates in a product alphabet.
Replace by independent uniform outcomes, including on unequal alphabets. -/
namespace UnitaryCapacity.Censor
open Replacement Context

variable {S : Type} [DecidableEq S] {Y : S → Type}

def change (T : Finset S) (y z : Tuple Y) : Tuple Y :=
  fun s => if s ∈ T then z s else y s

def exchange (T : Finset S) : Tuple Y × Tuple Y ≃ Tuple Y × Tuple Y :=
  let f : Tuple Y × Tuple Y → Tuple Y × Tuple Y := fun p =>
    (change T p.1 p.2,change T p.2 p.1)
  have h : Function.Involutive f := by
    intro p
    apply Prod.ext <;> funext s <;> by_cases hs : s ∈ T <;> simp [f,change,hs]
  ⟨f,f,h,h⟩

variable [Fintype S] [∀ s,Fintype (Y s)] [∀ s,Nonempty (Y s)]
    {r : Finset S → Tuple Y → ℝ}

theorem integral (hc : ∀ (T U : Finset S) y,
    ∑ z : Tuple Y,r T (change U y z) = (Fintype.card (Tuple Y):ℝ)*r (T ∪ U) y)
    {g : Tuple Y → ℝ} (T U : Finset S) (hg : ∀ y z,g (change U y z)=g y) :
    ∑ y,r T y*g y = ∑ y,r (T ∪ U) y*g y := by
  have h := Equiv.sum_comp (exchange U) (fun p : Tuple Y × Tuple Y => r T p.1*g p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  change (∑ y,∑ z,r T (change U y z)*g (change U y z))=
    ∑ y,∑ _ : Tuple Y,r T y*g y at h
  simp_rw [hg,← Finset.sum_mul,hc] at h
  have hh : 0 < (Fintype.card (Tuple Y):ℝ) := by positivity
  apply mul_left_cancel₀ hh.ne'
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum,
    mul_assoc] using h.symm

theorem comparison (hp : ∀ T y,0 < r T y)
    (hc : ∀ (T U : Finset S) y,
      ∑ z : Tuple Y,r T (change U y z) = (Fintype.card (Tuple Y):ℝ)*r (T ∪ U) y)
    (he : ∀ (T U : Finset S) y z,U ⊆ T → r T (change U y z)=r T y)
    (W T : Finset S) (i : S) :
    energy (r (W ∪ T))+energy (r (insert i W)) ≤ energy (r W)+energy (r (insert i (W ∪ T))) := by
  have h (U : Finset S) : (∑ y,r W y*Real.log (r (W ∪ U) y))=energy (r (W ∪ U)) :=
    integral hc W U fun y z => by rw [he _ _ y z Finset.subset_union_right]
  refine lattice (hp _) (hp _) (hp _) (hp _) ?_ (h T) ?_ ?_
  · let g := fun y => r (W ∪ T) y/r (insert i (W ∪ T)) y
    have hg (y z) : g (change T y z)=g y := by
      dsimp [g]
      rw [he _ _ y z Finset.subset_union_right,
        he _ _ y z (Finset.subset_union_right.trans (Finset.subset_insert _ _))]
    have h₁ := integral hc (insert i W) T hg
    rw [Finset.insert_union] at h₁
    calc
      _ = ∑ y,r (W ∪ T) y := by
        simpa using integral (g := fun _ => 1) hc W T (by simp)
      _ = ∑ y,r (insert i (W ∪ T)) y*g y := Finset.sum_congr rfl fun y _ => by
        dsimp [g]
        rw [mul_div_cancel₀ _ (hp _ _).ne']
      _ = ∑ y,r (insert i W) y*g y := h₁.symm
      _ = _ := Finset.sum_congr rfl fun y _ => by dsimp [g];ring
  · simpa only [show W ∪ {i} = insert i W by ext k; simp] using h {i}
  simpa only [Finset.union_insert] using h (insert i T)

end UnitaryCapacity.Censor
