module
public import FTQCParallel.Outputs.Xor
public import FTQCParallel.Lowering.Bank
public import FTQCParallel.Entropy.Targets

@[expose] public section
noncomputable section
namespace FTQC.Outputs
open Flagship.Converse Flagship.Converse.Online Lowering FTQCParallel.Entropy
open Capacity (Grid store Addr Inputs width)
open scoped Classical BigOperators
variable {L m s h d p k : ℕ} {T : Type} [Fintype T]

/-- One placement for every table. The entropy budget survives inclusion
of all the original output, work, and unused labels. -/
theorem bank_tests (fit : width m s h ≤ L) (F : T → BankIn m s h → Grid s h)
    (budget : Budget F p k)
    (c : ∀ t, Capacity.Cost m s h d (store (fun a x => F t (a,x)))) :
    ∃ e : Bits L ≃ BankIn m s h × Grid s h × BankAux s h (L-width m s h),
      Budget (Capacity.extend (BankAux s h (L-width m s h)) F) p k ∧
      ∀ t, ∃ (us : List (Request L)) (u : Request L), Good .cliffordT us ∧ us.length ≤ d ∧
        target us = wire (xorMap e (F t)) ∧
        choi (target us) = graph (choiEmbed e) (Capacity.extend (BankAux s h (L-width m s h)) F t) ∧
        Good .cliffordT (u::us) ∧ (u::us).length ≤ d+1 ∧
        (fun w => target (u::us) w 0) = graph (stateEmbed e) (F t) := by
  obtain ⟨e,S,hz,hc⟩ := bank fit
  exact ⟨e,budget.xor,fun t => xor_tests e S hz F t (hc _ (c t))⟩

end FTQC.Outputs
end
