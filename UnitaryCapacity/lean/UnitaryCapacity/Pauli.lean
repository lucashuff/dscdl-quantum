module

public import UnitaryCapacity.Leaves0
public import UnitaryCapacity.Leaves1
public import UnitaryCapacity.Leaves2
public import UnitaryCapacity.Leaves3

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Positivity of the two-copy operator for all sign pairs on each
closed interval. The four computational modules are separated so that
each interval can also be checked independently. -/
namespace UnitaryCapacity.Pauli
open Exact Bernstein PauliData
open scoped ComplexOrder

theorem theta_psd (l : Interval) {b : ℝ}
    (hl : (beta (initial l):ℝ) / 4000 ≤ b)
    (hr : b ≤ (beta (terminal l):ℝ) / 4000) (y w : Mask) :
    (theta (G l b) y w).PosSemidef := by
  refine cover_theta l ?_ hl hr y w
  fin_cases l
  · exact range0
  · exact range1
  · exact range2
  · exact range3

end UnitaryCapacity.Pauli
