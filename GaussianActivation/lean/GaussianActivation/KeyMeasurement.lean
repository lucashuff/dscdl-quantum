module

public import GaussianActivation.KeyEffects

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Matrix
variable {X Y : System}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {R : Regular X H} {D : Type} [Fintype D]

/-- Statistics of a finite-outcome measurement on the simulated system. -/
def readKernel (M : Simulator R Y) (B : Decoder Y D) (j : D) (a b : H) :=
  B.read (fun y => ⟪a,M.obs y b⟫_ℂ) j j

lemma readKernel_pos (M : Simulator R Y) (B : Decoder Y D) (j : D) :
    PositiveKernel (readKernel M B j) := by
  intro I _ a
  exact (B.pos (M.cp a)).submatrix (fun i => (i,j))

lemma readKernel_nn (M : Simulator R Y) (B : Decoder Y D) (j : D) (a : H) :
    0 ≤ readKernel M B j a a :=
  ((readKernel_pos M B j) (fun _ : Unit => a)).diag_nonneg (i := ())

lemma readKernel_sum (M : Simulator R Y) (B : Decoder Y D) (a b : H) :
    ∑ j, readKernel M B j a b = ⟪a,b⟫_ℂ := by
  refine (B.tp (fun y => ⟪a,M.obs y b⟫_ℂ)).trans ?_
  rw [M.unital]

lemma readKernel_le (M : Simulator R Y) (B : Decoder Y D) (j : D) (a : H) :
    readKernel M B j a a ≤ ⟪a,a⟫_ℂ :=
  (Finset.single_le_sum (f := fun j => readKernel M B j a a)
    (fun i _ => readKernel_nn M B i a) (Finset.mem_univ j)).trans_eq (readKernel_sum M B a a)

theorem realize_povm [CompleteSpace H] (hx : Law X)
    (M : Simulator R Y) (B : Decoder Y D) :
    ∃ P : POVM R D, ∀ j a b, ⟪a,(P.test j).op b⟫_ℂ = readKernel M B j a b := by
  have hr (j) : ∃ P : H →L[ℂ] H, ∀ a b, ⟪a,P b⟫_ℂ = readKernel M B j a b := by
    refine represent_effect _ (readKernel_pos M B j) ?_ ?_ (readKernel_le M B j)
    · intro u v w
      have he : (fun y => ⟪u,M.obs y (v+w)⟫_ℂ) =
          (fun y => ⟪u,M.obs y v⟫_ℂ) + (fun y => ⟪u,M.obs y w⟫_ℂ) := by
        funext y
        rw [map_add,inner_add_right]
        rfl
      unfold readKernel
      rw [he,map_add]
      rfl
    intro c u v
    have he : (fun y => ⟪u,M.obs y (c • v)⟫_ℂ) = c • (fun y => ⟪u,M.obs y v⟫_ℂ) := by
      funext y
      rw [map_smul,inner_smul_right]
      rfl
    unfold readKernel
    rw [he,map_smul]
    rfl
  choose P hp using hr
  have hc (j) : Commutes R (P j) := by
    intro x v
    apply ip_ext
    intro a
    have he (b : H) : ⟪R.W x b,P j (R.W x v)⟫_ℂ = ⟪R.W x b,R.W x (P j v)⟫_ℂ := by
      rw [hp,LinearIsometry.inner_map_map,hp]
      simp only [readKernel,M.commutes,LinearIsometry.inner_map_map]
    simpa only [R.inverse hx] using he (R.W (-x) a)
  let E (j : D) : Effect R := ⟨P j,hc j,fun w => (hp j w w).symm ▸ readKernel_nn M B j w,
    fun w => (hp j w w).symm ▸ readKernel_le M B j w⟩
  have ht (a b : H) : ∑ j, ⟪a,(E j).op b⟫_ℂ = ⟪a,b⟫_ℂ :=
    (Finset.sum_congr rfl (fun j _ => hp j a b)).trans (readKernel_sum M B a b)
  exact ⟨⟨E,ht⟩,hp⟩

end GaussianActivation.OneWay
end
