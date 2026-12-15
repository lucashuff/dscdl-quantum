module

public import UnitaryCapacity.ReferenceBounds
public import UnitaryCapacity.PauliReference

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The optimizing state and output supply the same lower bounds
for every Pauli center. -/
namespace UnitaryCapacity.BoundedPauli
open Operators Spectral Channel Site Stationary Transport Distance
open PauliData Pauli PauliChannel PauliReference
open scoped ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Witness.finF Witness.decF

theorem floors {p : Weights} (W : Witness (K p) (hashing p)) (hp : ∀ i,0 ≤ p i)
    (hm : ∑ i,p i=1) {d : ℝ} (hd : 1 ≤ d) :
    (((2*d)⁻¹:ℝ):ℂ) • (1 : One) ≤ W.θ ∧
      (((2*d)⁻¹:ℝ):ℂ) • (1 : One) ≤ recv W.L W.θ := by
  have h := (SingleSite.optimized W).2.2 (R 0) faithful.posSemidef tr_ref
    (by rw [coherent_eq_recv (same_output p) faithful.posSemidef,PauliReference.value hp hm])
  have hf : (((2*d)⁻¹:ℝ):ℂ) • (1 : One) ≤ R 0 := by
    have he : (2*d)⁻¹ ≤ (2:ℝ)⁻¹ := by
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [PauliChannel.theta]
    simpa using (scalar_mono (A := Qubit) he)
  refine ⟨h ▸ hf,ReferenceBounds.aligned W ?_⟩
  rwa [← h,same_output,fixed_ref hp hm]

end UnitaryCapacity.BoundedPauli
