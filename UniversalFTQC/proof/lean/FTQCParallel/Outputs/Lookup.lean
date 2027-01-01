module
public import FTQCParallel.Outputs.Bank
public import FTQCParallel.Lowering.Lookup

@[expose] public section
noncomputable section
namespace FTQC.Outputs
open Flagship.Converse Flagship.Converse.Online Lowering FTQCParallel.Entropy
open scoped Classical BigOperators
variable {n L p : ℕ}

/-- The full table family, with all unused wires retained in the Choi input. -/
theorem lookup_tests (hn : 1024 ≤ n) (room : n+Capacity.factor p+5 ≤ L) :
    ∃ (e : Bits L ≃ Bits n × Bits (Capacity.factor p) × Bits (L-(n+Capacity.factor p))) (d : ℕ),
      d * Capacity.Lookup.weight n ≤ Capacity.Lookup.tariff (Capacity.factor p) * 2^n ∧
      Budget (fun t : Bits n → Bits (Capacity.factor p) => t) p (2^n) ∧
      Budget (Capacity.extend (Bits (L-(n+Capacity.factor p)))
        (fun t : Bits n → Bits (Capacity.factor p) => t)) p (2^n) ∧
      ∀ t : Bits n → Bits (Capacity.factor p),
        ∃ (us : List (Request L)) (u : Request L), Good .cliffordT us ∧ us.length ≤ d ∧
        target us = wire (xorMap e t) ∧
        choi (target us) = graph (choiEmbed e) (fun x => x.2.1 + t x.1) ∧
        Good .cliffordT (u::us) ∧ (u::us).length ≤ d+1 ∧
        (fun w => target (u::us) w 0) = graph (stateEmbed e) t := by
  obtain ⟨e,S,hz,_,fast⟩ := Lowering.lookup room
  have hw : 0 < Capacity.factor p := by unfold Capacity.factor; positivity
  obtain ⟨d,price,hc⟩ := (fast hn hw).1
  exact ⟨e,d,price,lutBudget n p,(lutBudget n p).xor,
    fun t => xor_tests e S hz (fun t : Bits n → Bits (Capacity.factor p) => t) t (hc t)⟩

end FTQC.Outputs
end
