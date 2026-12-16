module

public import GaussianActivation.ZooConditions

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open scoped ENNReal

variable {X Y Z W : System} (N : Wire X Y) (H : Wire Z W)

/-- Suprema over strictly positive finite budgets. The separate
unrestricted converse does not use a finiteness hypothesis. -/
def Qsup := ⨆ E : {E : ℝ // 0 < E}, Q N E
def Psup := ⨆ E : {E : ℝ // 0 < E}, P N E

def FiniteBudgetResult :=
    Qsup N = 0 ∧ Qsup H = 0 ∧ 0 < Qsup (N.prod H) ∧
    Psup N = 0 ∧ Psup H = 0 ∧ 0 < Psup (N.prod H)

theorem ZeroRates.suprema {N : Wire X Y} (h : ZeroRates N) : Qsup N = 0 ∧ Psup N = 0 := by
  simp [Qsup,Psup,h.1.2,h.2.2]

theorem Superactivates.suprema {N : Wire X Y} {H : Wire Z W} {E : ℝ} (he : 0 < E)
    (h : Superactivates N H E) : FiniteBudgetResult N H := by
  obtain ⟨h₁,h₂⟩ := h.1.suprema
  obtain ⟨h₃,h₄⟩ := h.2.1.suprema
  exact ⟨h₁,h₃,h.2.2.1.trans_le (le_iSup (fun E : {E : ℝ // 0 < E} => Q (N.prod H) E)
    ⟨E,he⟩),h₂,h₄,h.2.2.2.trans_le (le_iSup (fun E : {E : ℝ // 0 < E} => P (N.prod H) E)
    ⟨E,he⟩)⟩

end GaussianActivation.Boson

namespace GaussianActivation.Zoo
open Boson

def Partner (τ y : ℝ) := 1 ≤ τ ∧ |1-τ| ≤ y ∧ (1 < τ ∨ (τ = 1 ∧ 0 < y)) ∧ y < 1+τ ∧
  (phase τ y).CP ∧ ¬(phase τ y).PPT

theorem partner {τ y : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) (hu : y < 1+τ) : Partner τ y := by
  have hv := Phase.valid ht hy
  refine ⟨ht,(Phase.cp_iff (zero_le_one.trans ht)).mp hv,?_,hu,hv,?_⟩
  · exact ht.lt_or_eq.imp_right fun e => ⟨e.symm,by linarith⟩
  · rwa [Phase.ppt_iff (zero_le_one.trans ht),not_le]

theorem operational_all {κ τ y : ℝ} (hk : 0 < κ) (ht : 1 ≤ τ) (hy : τ ≤ y) (hu : y < 1+τ) :
    Partner τ y ∧ Conditions (Strength.H κ) (gainAt κ) (noiseAt κ) ∧
    FiniteBudgetResult (process (phase τ y)) (Hκ κ) ∧
    ∀ E : ℝ, 0 < E → Superactivates (process (phase τ y)) (Hκ κ) E := by
  have h := fun E (he : 0 < E) => superactivation_strip hk (one_pos.trans_le ht)
    (max_le hy (by linarith)) hu he
  exact ⟨partner ht hy hu,conditions_all hk,(h 1 one_pos).suprema one_pos,h⟩

theorem operational_ssy {τ y : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) (hu : y < 1+τ) :
    Partner τ y ∧ Conditions SSY.channel SSY.X SSY.Y ∧
    FiniteBudgetResult (process (phase τ y)) smithSmolinYard ∧
    ∀ E : ℝ, 0 < E → Superactivates (process (phase τ y)) smithSmolinYard E := by
  have h := fun E (he : 0 < E) => ssy_strip (one_pos.trans_le ht) (max_le hy (by linarith)) hu he
  exact ⟨partner ht hy hu,conditions_ssy,(h 1 one_pos).suprema one_pos,h⟩

end GaussianActivation.Zoo
end
