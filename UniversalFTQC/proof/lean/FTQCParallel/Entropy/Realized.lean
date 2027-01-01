module
public import FTQCParallel.Entropy.Families
public import FTQCParallel.Lowering.Lookup

@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open FTQC FTQC.Lowering
open scoped Classical BigOperators
variable {p L d n : ℕ}

theorem elementary_lookup : LookupGate := by
  intro L n w d hn hw room pay
  obtain ⟨e,S,z,_,fast⟩ := FTQC.Lowering.lookup room
  exact ⟨e,S,z,(fast hn hw).2 pay⟩

theorem elementary_update : SingleGate := by
  intro L n d hn room pay
  exact singleTarget hn room pay

/-- The two distributions are chosen before any competing interface or program. -/
theorem realized (hl : threshold p ≤ L) (pos : 1 ≤ d) :
    Achieves (States L (d+1)) p (stateRate L d) (baseC p) ∧
    Achieves (Permutations L d) p (permRate L d) (permC p) :=
  targets elementary_lookup elementary_update hl pos

end FTQCParallel.Entropy
end
