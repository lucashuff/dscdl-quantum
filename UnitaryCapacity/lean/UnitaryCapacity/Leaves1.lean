module

public import UnitaryCapacity.PauliCore

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Degree-eight Bernstein tests on interval 1. -/
namespace UnitaryCapacity.Pauli
open Exact Bernstein PauliData
open scoped ComplexOrder

set_option maxHeartbeats 1200000 in
theorem leaf_1_0_0 : valid (poly 1 0) 3280 3540 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_1_1_0 : valid (poly 1 1) 3280 3345 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_1_1_1 : valid (poly 1 1) 3345 3410 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_1_1_2 : valid (poly 1 1) 3410 3540 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_1_2_0 : valid (poly 1 2) 3280 3345 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_1_2_1 : valid (poly 1 2) 3345 3410 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_1_2_2 : valid (poly 1 2) 3410 3540 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_1_3_0 : valid (poly 1 3) 3280 3540 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_1_4_0 : valid (poly 1 4) 3280 3345 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_1_4_1 : valid (poly 1 4) 3345 3410 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_1_4_2 : valid (poly 1 4) 3410 3540 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_1_5_0 : valid (poly 1 5) 3280 3540 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_1_6_0 : valid (poly 1 6) 3280 3540 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem leaf_1_7_0 : valid (poly 1 7) 3280 3540 = true := by decide +kernel

theorem range1 (u : Mask) (z : ℝ) (hl : (3280 : ℤ) ≤ z) (hr : z ≤ (3540 : ℤ)) :
    (polynomial (poly 1 u) z).PosSemidef := by
  revert z
  fin_cases u
  · exact (fun z hz₀ hz₁ => cover leaf_1_0_0 (by norm_num) hz₀ hz₁)
  · exact (Bernstein.join (fun z hz₀ hz₁ => cover leaf_1_1_0 (by norm_num) hz₀ hz₁)
         (Bernstein.join (fun z hz₀ hz₁ => cover leaf_1_1_1 (by norm_num) hz₀ hz₁)
         (fun z hz₀ hz₁ => cover leaf_1_1_2 (by norm_num) hz₀ hz₁)))
  · exact (Bernstein.join (fun z hz₀ hz₁ => cover leaf_1_2_0 (by norm_num) hz₀ hz₁)
         (Bernstein.join (fun z hz₀ hz₁ => cover leaf_1_2_1 (by norm_num) hz₀ hz₁)
         (fun z hz₀ hz₁ => cover leaf_1_2_2 (by norm_num) hz₀ hz₁)))
  · exact (fun z hz₀ hz₁ => cover leaf_1_3_0 (by norm_num) hz₀ hz₁)
  · exact (Bernstein.join (fun z hz₀ hz₁ => cover leaf_1_4_0 (by norm_num) hz₀ hz₁)
         (Bernstein.join (fun z hz₀ hz₁ => cover leaf_1_4_1 (by norm_num) hz₀ hz₁)
         (fun z hz₀ hz₁ => cover leaf_1_4_2 (by norm_num) hz₀ hz₁)))
  · exact (fun z hz₀ hz₁ => cover leaf_1_5_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_1_6_0 (by norm_num) hz₀ hz₁)
  · exact (fun z hz₀ hz₁ => cover leaf_1_7_0 (by norm_num) hz₀ hz₁)

end UnitaryCapacity.Pauli
