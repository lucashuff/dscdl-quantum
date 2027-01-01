module
public import FTQCParallel.Instruments.Real
public import FTQCParallel.Instruments.Arity
public import FTQCParallel.Instruments.Edge
public import FTQCParallel.Entropy.Realized

/-! Corollary H. Both families are obtained from the circuit constructions
for G. The order of quantification in Guarantee fixes the distribution
first, the interface next, and permits a new program for every target. -/
@[expose] public section
noncomputable section
namespace FTQC.Instruments
open FTQCParallel.Entropy

/-- There is one accuracy choice and one comparison constant for all
widths beyond the threshold and all positive depths. -/
theorem corollaryH {ε : ℝ} (eps : ε < 1) :
    ∃ p C L₀ : ℕ, 0 < C ∧ Capacity.tol p ≤ 1-ε ∧
    ∀ L d : ℕ, L₀ ≤ L → 1 ≤ d →
      (∃ E, InFamily E (States L (d+1)) ∧ Budget E.F p E.k ∧
        stateRate L d ≤ baseC p * E.k ∧ Guarantee L d (2^L) C ε E) ∧
      (∃ E, InFamily E (Permutations L d) ∧ Budget E.F p E.k ∧
        permRate L d ≤ permC p * E.k ∧ Guarantee L d (L*2^L) C ε E) := by
  obtain ⟨p,eta⟩ := dyadic eps
  let C := baseC p + permC p + 1
  have hc : 0 < C := Nat.succ_pos _
  refine ⟨p,C,max (FTQCParallel.Entropy.threshold p) (2*C),hc,eta,?_⟩
  intro L d hl hd
  have h : 2*C ≤ L := (le_max_right _ _).trans hl
  have large : 2 ≤ L := by omega
  obtain ⟨⟨U,memberU,bu,ru⟩, ⟨V,memberV,bv,rv⟩⟩ :=
    realized (p:=p) (L:=L) (d:=d) ((le_max_left _ _).trans hl) hd
  have u : baseC p ≤ C := by unfold C; omega
  have v : permC p ≤ C := by unfold C; omega
  exact ⟨⟨U,memberU,bu,ru,guarantee U bu eta large hc h hd le_rfl
      (ru.trans (Nat.mul_le_mul_right _ u))⟩,
    ⟨V,memberV,bv,rv,guarantee V bv eta large hc h hd
      (Nat.le_mul_of_pos_left _ (by omega))
      (rv.trans (Nat.mul_le_mul_right _ v))⟩⟩

end FTQC.Instruments
end

