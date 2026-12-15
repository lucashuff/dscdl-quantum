module

public import UnitaryCapacity.PauliCore

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Degree-eight Bernstein tests on interval 2. -/
namespace UnitaryCapacity.Pauli
open Exact Bernstein PauliData
open scoped ComplexOrder

set_option maxHeartbeats 1200000 in
theorem leaf_2_0_0 : valid (poly 2 0) 3540 3776 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_2_1_0 : valid (poly 2 1) 3540 3776 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_2_2_0 : valid (poly 2 2) 3540 3776 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_2_3_0 : valid (poly 2 3) 3540 3776 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_2_4_0 : valid (poly 2 4) 3540 3776 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_2_5_0 : valid (poly 2 5) 3540 3776 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_2_6_0 : valid (poly 2 6) 3540 3776 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_2_7_0 : valid (poly 2 7) 3540 3776 = true := by decide +kernel

theorem range2 (u : Mask) (z : ℝ) (hl : (3540 : ℤ) ≤ z) (hr : z ≤ (3776 : ℤ)) :
    (polynomial (poly 2 u) z).PosSemidef := by
  revert z
  fin_cases u
  · exact (fun z hz₀ hz₁ => cover leaf_2_0_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_2_1_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_2_2_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_2_3_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_2_4_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_2_5_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_2_6_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_2_7_0 (by norm_num) hz₀ hz₁)

end UnitaryCapacity.Pauli
