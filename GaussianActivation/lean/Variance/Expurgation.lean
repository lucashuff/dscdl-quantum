module

public import Variance.Entropy

@[expose] public section

noncomputable section
namespace Variance.Expurgation

open Entropy Matrix
open scoped ComplexOrder
variable {D : Type*} [Fintype D] [DecidableEq D] {d : ℕ} {t : ℝ}

omit [DecidableEq D] in
lemma small_entries {f : D → ℝ} (hf : ∀ i, 0 ≤ f i) (ht : 0 < t)
    (hd : 2*d ≤ Fintype.card D) (h : ∑ i, f i ≤ d*t) :
    ∃ g : Fin d ↪ D, ∀ i, f (g i) ≤ t := by
  let S (i : D) := f i ≤ t
  let : DecidablePred S := fun i => inferInstanceAs (Decidable (f i ≤ t))
  have hc : (Fintype.card {i // ¬S i}:ℝ)*t ≤ d*t := by
    calc
      _ = ∑ _ : {i // ¬S i}, t := by simp
      _ ≤ ∑ i : {i // ¬S i}, f i := Finset.sum_le_sum
        (fun i _ => le_of_lt (lt_of_not_ge i.property))
      _ ≤ ∑ i, f i := by
        rw [← Fintype.sum_subtype_add_sum_subtype S f]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hf _)
      _ ≤ _ := h
  have hc' : Fintype.card {i // ¬S i} ≤ d := by exact_mod_cast le_of_mul_le_mul_right hc ht
  rw [Fintype.card_subtype_compl] at hc'
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card {i // S i} by rw [Fintype.card_fin]; omega)
  exact ⟨g.trans (Function.Embedding.subtype S), fun i => (g i).property⟩

/-- Simultaneous control on a subspace of prescribed dimension
when the total defect is small. -/
theorem select {E : Op D} (hp : E.PosSemidef) (ht : 0 < t)
    (hd : 2*d ≤ Fintype.card D) (h : tr E ≤ d*t) :
    ∃ P : Matrix D (Fin d) ℂ, Pᴴ * P = 1 ∧ (t • (1 : Op (Fin d)) - Pᴴ*E*P).PosSemidef := by
  rw [tr_eig hp.1] at h
  obtain ⟨g,hg⟩ := small_entries hp.eigenvalues_nonneg ht hd h
  let V := U hp.1
  let P := V.submatrix id g
  refine ⟨P,?_,?_⟩
  · have he : Pᴴ * P = (Vᴴ * V).submatrix g g := by rfl
    rw [he,unit_left,submatrix_one g g.injective]
  · have he : Pᴴ * E * P = (Vᴴ * E * V).submatrix g g := by rfl
    rw [he,eig_rotate,Entropy.diag,submatrix_diagonal _ g g.injective]
    have hs : t • (1 : Op (Fin d)) = diagonal (fun _ => (t:ℂ)) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [hs,Matrix.diagonal_sub,posSemidef_diagonal_iff]
    exact fun i => sub_nonneg.mpr (Complex.real_le_real.mpr (hg i))

end Variance.Expurgation
end
