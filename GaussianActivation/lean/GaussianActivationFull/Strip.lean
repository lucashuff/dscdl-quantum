module

public import GaussianActivationFull.ExchangeFactors

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

variable (C : Modes X) (D : Modes Y) (F : Modes Z) (G : Modes W)
    {T : Process C D} {S : Process F G}
    {E κ τ η y : ℝ}

theorem strip (hk : 0 < κ) (ht : 0 < τ) (hy : max τ (1-τ) ≤ y) (hu : y < 1+τ) (he : 0 < E) :
    let T := optical (GaussianActivation.phase τ y) (Phase.physical ht.le hy)
    Activates (finiteModes ℂ) (finiteModes ℂ) pairModes pairModes T (helper κ hk) E ∧
    Activates (finiteModes ℂ) (finiteModes ℂ) pairModes pairModes T ssy E := by
  have h := process_valid (Phase.physical ht.le hy)
  have ha := optical_action _ (Phase.physical ht.le hy)
  exact ⟨(activates_iff _ _ _ _ h (Strength.wire_valid hk) ha (helper_action hk)).mpr
    ((Oscillator.activates_iff (finiteModes ℂ) (finiteModes ℂ) pairModes pairModes h
      (Strength.wire_valid hk) E).mpr (superactivation_strip hk ht hy hu he)),
    (activates_iff _ _ _ _ h smithSmolinYard_valid ha ssy_action).mpr
    ((Oscillator.activates_iff (finiteModes ℂ) (finiteModes ℂ) pairModes pairModes h
      smithSmolinYard_valid E).mpr (ssy_strip ht hy hu he))⟩

theorem upper (hk : 0 < κ) (ht : 0 ≤ τ) (hu : 1+τ ≤ y) :
    let T := optical (GaussianActivation.phase τ y)
      (Phase.physical ht (max_le (by linarith) (by linarith)))
    let A := (finiteModes ℂ).prod pairModes
    Zero A A (tensor (finiteModes ℂ) (finiteModes ℂ) pairModes pairModes T (helper κ hk)) ∧
    Zero A A (tensor (finiteModes ℂ) (finiteModes ℂ) pairModes pairModes T ssy) := by
  have hyp : max τ (1-τ) ≤ y := max_le (by linarith) (by linarith)
  have hv := process_valid (Phase.physical ht hyp)
  have ha := optical_action _ (Phase.physical ht hyp)
  have hn := hv.prod (Strength.wire_valid hk)
  have hm := hv.prod smithSmolinYard_valid
  let A := (finiteModes ℂ).prod pairModes
  constructor
  · intro p b
    exact (tensor_capacity _ _ _ _ p hv (Strength.wire_valid hk) ha (helper_action hk) b).trans
      (((Oscillator.zero_iff A A hn).mpr (above_strip hk ht hu)) p b)
  intro p b
  exact (tensor_capacity _ _ _ _ p hv smithSmolinYard_valid ha ssy_action b).trans
    (((Oscillator.zero_iff A A hm).mpr (ssy_above_strip ht hu)) p b)

end Parallel

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel
open Module
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {E κ : ℝ} (G : Gaussian A B)

theorem breaking (h : G.CP) (hm : finrank ℂ A ≤ 1 ∨ finrank ℂ B ≤ 1)
    (hk : 0 < κ) (he : 0 < E) (p : Purpose) :
    (0 < jointCapacity p (finiteModes A) (finiteModes B) pairModes pairModes
      (optical G h) (helper κ hk) (some E) ↔ ¬ EntanglementBreaking (optical G h)) ∧
    (0 < jointCapacity p (finiteModes A) (finiteModes B) pairModes pairModes
      (optical G h) ssy (some E) ↔ ¬ EntanglementBreaking (optical G h)) := by
  unfold jointCapacity
  rw [tensor_capacity _ _ _ _ _ (process_valid h) smithSmolinYard_valid
    (optical_action G h) ssy_action,
    tensor_capacity _ _ _ _ _ (process_valid h) (Strength.wire_valid hk)
      (optical_action G h) (helper_action hk)]
  exact breaking_criterion G _ (optical_action G h) hm hk he p

theorem least_modes (h : G.CP) (ht : G.PPT) (p : Purpose)
    (hp : 0 < jointCapacity p (finiteModes ℂ) (finiteModes ℂ) (finiteModes A) (finiteModes B)
      (optical (GaussianActivation.phase 1 1) (Phase.valid le_rfl le_rfl))
      (optical G h) (some E)) :
    2 ≤ finrank ℂ A ∧ 2 ≤ finrank ℂ B := by
  have hx := Phase.valid (le_rfl : (1:ℝ) ≤ 1) le_rfl
  rw [jointCapacity,tensor_capacity _ _ _ _ _ (process_valid hx) (process_valid h)
    (optical_action _ hx) (optical_action G h)] at hp
  exact minimum G h ht p hp

end Parallel

end GaussianActivation.Oscillator

end
