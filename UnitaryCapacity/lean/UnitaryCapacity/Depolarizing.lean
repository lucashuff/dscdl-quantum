module

public import UnitaryCapacity.PauliOperational
public import UnitaryCapacity.Isotropic

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Isotropic noise in the total error and replacement conventions. -/
namespace UnitaryCapacity.Depolarizing
open Channel Stationary Transport Operational PauliData Pauli
open PauliChannel PauliReference Isotropic
open scoped ComplexOrder

theorem capacity_total {e : ℝ} (he : 0 ≤ e) (hb : e ≤ 1/200) :
    capacity (K (prob e))=Q₁ (K (prob e)) ∧
    capacity (K (prob e))=Real.log 2+(1-e)*Real.log (1-e)+e*Real.log (e/3) ∧
    capacity (K (prob e))/Real.log 2=1-PauliOperational.bits (prob e) := by
  obtain ⟨hp,hm,hb',_⟩ := valid he hb
  obtain ⟨hc,hq,hbit,_⟩ := PauliOperational.exact_capacity hp hm hb'
  refine ⟨hq.symm,?_,hbit⟩
  rw [hc,Physical.four]
  norm_num [prob]
  ring

theorem replacement {p : ℝ} (hp : 0 ≤ p) (hb : p ≤ 1/150) :
    (∀ X : One,recv (K (prob (3*p/4))) X =
      ((1-p:ℝ):ℂ) • X + (p:ℂ) • ((X.trace/2) • (1 : One))) ∧
    capacity (K (prob (3*p/4)))=Q₁ (K (prob (3*p/4))) ∧
    capacity (K (prob (3*p/4)))/Real.log 2=1-PauliOperational.bits (prob (3*p/4)) := by
  have hl : 0 ≤ 3*p/4 := by positivity
  have hr : 3*p/4 ≤ 1/200 := by linarith
  obtain ⟨he,_,hh⟩ := capacity_total hl hr
  refine ⟨fun X => ?_,he,hh⟩
  rw [channel hl hr,show 4*(3*p/4)/3=p by ring]

end UnitaryCapacity.Depolarizing
