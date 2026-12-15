module

public import UnitaryCapacity.PauliCore

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Degree-eight Bernstein tests on interval 0. -/
namespace UnitaryCapacity.Pauli
open Exact Bernstein PauliData
open scoped ComplexOrder

set_option maxHeartbeats 1200000 in
theorem first_leaf : valid (poly 0 0) 3000 3280 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_0_1_0 : valid (poly 0 1) 3000 3140 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_0_1_1 : valid (poly 0 1) 3140 3280 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_0_2_0 : valid (poly 0 2) 3000 3140 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_0_2_1 : valid (poly 0 2) 3140 3280 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_0_3_0 : valid (poly 0 3) 3000 3280 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_0_4_0 : valid (poly 0 4) 3000 3140 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_0_4_1 : valid (poly 0 4) 3140 3280 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_0_5_0 : valid (poly 0 5) 3000 3280 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_0_6_0 : valid (poly 0 6) 3000 3280 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_0_7_0 : valid (poly 0 7) 3000 3280 = true := by decide +kernel

theorem range0 (u : Mask) (z : ℝ) (hl : (3000 : ℤ) ≤ z) (hr : z ≤ (3280 : ℤ)) :
    (polynomial (poly 0 u) z).PosSemidef := by
  revert z
  fin_cases u
  · exact (fun z hz₀ hz₁ => cover first_leaf (by norm_num) hz₀ hz₁)
  · exact (Bernstein.join (fun z hz₀ hz₁ => cover leaf_0_1_0 (by norm_num) hz₀ hz₁)
         (fun z hz₀ hz₁ => cover leaf_0_1_1 (by norm_num) hz₀ hz₁))
  · exact (Bernstein.join (fun z hz₀ hz₁ => cover leaf_0_2_0 (by norm_num) hz₀ hz₁)
         (fun z hz₀ hz₁ => cover leaf_0_2_1 (by norm_num) hz₀ hz₁))
  · exact (fun z hz₀ hz₁ => cover leaf_0_3_0 (by norm_num) hz₀ hz₁)
  · exact (Bernstein.join (fun z hz₀ hz₁ => cover leaf_0_4_0 (by norm_num) hz₀ hz₁)
         (fun z hz₀ hz₁ => cover leaf_0_4_1 (by norm_num) hz₀ hz₁))
  · exact (fun z hz₀ hz₁ => cover leaf_0_5_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_0_6_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_0_7_0 (by norm_num) hz₀ hz₁)

end UnitaryCapacity.Pauli
