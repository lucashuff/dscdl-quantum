module
public import FTQCParallel.Instruments.Channel

@[expose] public section
noncomputable section
namespace FTQC.Instruments
open scoped Classical BigOperators
open Finset FTQC.Outputs

variable {W H R X Y : Type} [Fintype W] [Fintype R] [Fintype X] [Fintype Y]
  {q n r : ℕ} {ε : ℝ}

/-- Arbitrary control and coins with no operations on the successful paths
cannot improve the graph score over the fixed source and readout. -/
theorem zero_operations [Nonempty X] {v : Ket n q H} {D : Readout n q H W R}
    {P : Plan n q r} {e : X × Y ↪ W} {f : X → Y} (zero : operations v D P = 0)
    (pass : accurate v D P (graph e f) ε) :
    1 - ε ≤ Capacity.prob f (Outputs.project e (D v)) := by
  have h := success_weight e f (output v D P) pass.1 (accurate_close (graph_unit e f) pass)
  obtain ⟨i,hi,hp⟩ := good_leaf v (projected e D) P f (weights v D P) _
    (fun _ => weight_nonneg _) pass.1 h
  have a : (P.path i).length ≤ operations v D P :=
    le_sup (f:=fun j => (P.path j).length) (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have b : P.path i = [] := by rw [zero] at a; simpa using a
  rw [b] at hp
  exact hp

theorem no_success {v : Ket n q H} {D : Readout n q H W R}
    {P : Plan n q r} (goal : W → ℂ) (zero : ∀ i, weights v D P i = 0) :
    ¬accurate v D P goal ε := by
  intro h
  have a := h.1
  simp [zero] at a

/-- An independent Bernoulli choice of any desired success probability. -/
def toss (p : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then Real.sqrt p else Real.sqrt (1-p)

theorem toss_complete {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    ∑ i, (toss p i)^2 = 1 := by
  simp [Fin.sum_univ_two, toss, Real.sq_sqrt lo, Real.sq_sqrt (sub_nonneg.mpr hi)]

def thin (p : ℝ) (P : Plan n q r) : Plan n q r :=
  .coin 2 (toss p) (fun i => if i = 0 then P else .reject)

theorem thin_process {p : ℝ} (lo : 0 ≤ p) (P : Plan n q r) (ρ : Mat (Board n q)) :
    process (thin p P) ρ = (p:ℂ) • process P ρ := by
  simp [thin, process, Fin.sum_univ_two, toss, ← Complex.ofReal_pow, Real.sq_sqrt lo]

theorem thin_success {p : ℝ} (lo : 0 < p) (D : Channel (Board n q) W)
    (P : Plan n q r) (ρ : Mat (Board n q)) :
    (accepted D (thin p P) ρ).trace = (p:ℂ) * (accepted D P ρ).trace ∧
    conditioned (accepted D (thin p P) ρ) = conditioned (accepted D P ρ) := by
  have h : accepted D (thin p P) ρ = (p:ℂ) • accepted D P ρ := by
    rw [accepted, thin_process lo.le, map_smul]
    rfl
  have a : (p:ℂ) ≠ 0 := by exact_mod_cast lo.ne'
  rw [h, conditioned, Matrix.trace_smul, smul_eq_mul,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ a, mul_one]
  exact ⟨rfl,rfl⟩

end FTQC.Instruments
end

