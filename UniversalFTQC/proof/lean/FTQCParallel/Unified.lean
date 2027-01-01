module

public import FTQCParallel.Precision

/-! # One installation for online and terminal computation

The programs quantified by the terminal converses may be chosen afresh
for each complete list. Only the installation, including its interfaces,
is held fixed. The independent converses still apply to arbitrary hardware.
-/

public section
namespace FTQC.Flagship.Unified

open Converse Converse.Online

/-- The width, fault denominator, graph and online strategy are fixed before
the depth is chosen. Both terminal upper bounds include startup at depth zero.
The factorial count needs only positive depth. The two numerical converses
use their own width and horizon hypotheses. Precision uses the 1/16 effect test. -/
theorem installed :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ l r : ℕ, 1 ≤ l → 1 ≤ r →
      ∃ n, 1 ≤ n ∧ l*r ≤ C*n ∧ n ≤ C*l*r ∧
        ∃ m : Installation l n, m.Simulates .cliffordT C (stages l r) ∧
          Joint.Extra m .cliffordT C ∧
          (∃ p, Peak m .cliffordT p ∧ 1 ≤ p ∧
            stages l r ≤ 10 * price C * C * p ∧ p ≤ C * 2 * stages l r) ∧
          ∀ d : ℕ,
            (∃ us : List (Request l), Good .cliffordT us ∧ (circuit us).depth = d ∧
              Paid l n C d (m.strategy.compile m.strategy.start (circuit us)).depth ∧
              (m.strategy.compile m.strategy.start (circuit us)).depth ≤ C * (1+d) * stages l r) ∧
            Offline.Covers m d (C * (1+d) * stages l r) ∧
            Precision.Covers m d (C * (1+d) * stages l r) ∧
            (1 ≤ d → ∀ t, Offline.Covers m d t → ∀ h : ℕ, 2*h ≤ l →
              (Nat.factorial h)^(max 1 (d/3)) ≤ 2^(price C * n * t)) ∧
            (32 ≤ l → 1 ≤ d → ∀ t, Offline.Covers m d t →
              d * (l * digits l) ≤ 50 * price C * n * t) ∧
            (1024 ≤ l → 1 ≤ d → d ≤ 2^(l/8) → ∀ t, Precision.Covers m d t →
              d * (l * digits l) ≤ 32768 * (price C * n * t)) := by
  obtain ⟨C, pos, install⟩ := Online.optimal_online
  refine ⟨C, pos, fun l r hl hr => ?_⟩
  obtain ⟨n, hn, lo, hi, m, sim, joint, peak, online⟩ := install l r hl hr
  refine ⟨n, hn, lo, hi, m, sim, joint, peak, fun d => ?_⟩
  have terminal := Offline.covers_of_simulates sim d
  refine ⟨?_, terminal, Precision.covers_of_exact terminal,
    fun hd _ cov _ room => Offline.terminal_count hl sim.1 room hd cov,
    fun wide hd _ cov => Offline.all_depths wide sim.1 hd cov,
    fun wide hd lim _ cov => Precision.exponential wide sim.1 hd lim cov⟩
  obtain ⟨us, good, depth, paid⟩ := online d
  refine ⟨us, good, depth, paid, ?_⟩
  have legal : (circuit us).Every (Layer.logical .cliffordT) := by
    clear paid depth
    induction us with
    | nil => trivial
    | cons u us ih =>
      exact ⟨good u (by simp), fun _ => ih (fun v hv => good v (List.mem_cons_of_mem _ hv))⟩
  rw [← depth]
  exact (sim.2 _ legal).2.1

end FTQC.Flagship.Unified
end
