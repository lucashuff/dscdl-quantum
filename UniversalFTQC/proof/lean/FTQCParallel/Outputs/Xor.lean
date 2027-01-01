module
public import FTQCParallel.Outputs.Circuits
public import FTQCParallel.Lowering.Wires

@[expose] public section
noncomputable section
namespace FTQC.Outputs
open Flagship.Converse Flagship.Converse.Online Lowering
open scoped Classical BigOperators

variable {X Y V J : Type} [Fintype X] [Fintype Y] [Fintype V] [AddZeroClass Y] [Zero V]
  {L d : ℕ}

/-- A single legal XOR list serves both experiments. -/
theorem xor_tests (e : Bits L ≃ X × Y × V) (S : Finset (Fin L)) (h : ZeroSlice e S)
    (E : J → X → Y) (j : J) (cost : Precision.Cost d (xorMap e (E j))) :
    ∃ (us : List (Request L)) (u : Request L), Good .cliffordT us ∧ us.length ≤ d ∧
      target us = wire (xorMap e (E j)) ∧ choi (target us) = graph (choiEmbed e) (Capacity.extend V E j) ∧
      Good .cliffordT (u::us) ∧ (u::us).length ≤ d+1 ∧
      (fun w => target (u::us) w 0) = graph (stateEmbed e) (E j) := by
  obtain ⟨us,hg,hd,ht⟩ := xorMap_gateList _ _ cost
  obtain ⟨u,hu,he⟩ := uniform_layer S
  refine ⟨us,u,hg,hd,ht,?_,?_,by simp [hd],?_⟩
  · rw [ht]
    exact choi_extend e E j
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hu
    exact hg _ ha
  simp only [target,ht,he]
  exact apply_update e S h (E j) (xorMap e (E j)) (fun x => by simp [xorMap])

end FTQC.Outputs
end
