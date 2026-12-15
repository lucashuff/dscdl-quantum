module

public import UnitaryCapacity.PauliCore

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Degree-eight Bernstein tests on interval 3. -/
namespace UnitaryCapacity.Pauli
open Exact Bernstein PauliData
open scoped ComplexOrder

set_option maxHeartbeats 1200000 in
theorem leaf_3_0_0 : valid (poly 3 0) 3776 4000 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_3_1_0 : valid (poly 3 1) 3776 4000 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_3_2_0 : valid (poly 3 2) 3776 4000 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_3_3_0 : valid (poly 3 3) 3776 4000 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_3_4_0 : valid (poly 3 4) 3776 4000 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_3_5_0 : valid (poly 3 5) 3776 4000 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_3_6_0 : valid (poly 3 6) 3776 4000 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_3_7_0 : valid (poly 3 7) 3776 4000 = true := by decide +kernel

theorem range3 (u : Mask) (z : ℝ) (hl : (3776 : ℤ) ≤ z) (hr : z ≤ (4000 : ℤ)) :
    (polynomial (poly 3 u) z).PosSemidef := by
  revert z
  fin_cases u
  · exact (fun z hz₀ hz₁ => cover leaf_3_0_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_3_1_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_3_2_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_3_3_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_3_4_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_3_5_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_3_6_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_3_7_0 (by norm_num) hz₀ hz₁)

end UnitaryCapacity.Pauli
