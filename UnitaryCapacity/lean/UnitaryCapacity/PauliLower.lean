module

public import UnitaryCapacity.PauliReference

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Uniform positive padding of the qubit Pauli receiver. The
margin follows from the same sum of squares as strict positivity. -/
namespace UnitaryCapacity.PauliLower
open Operators Spectral Channel Stationary PauliData Pauli Walsh Bloch
open PauliChannel PauliReference Phases Physical
open scoped ComplexOrder

theorem floor {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ Corners.pMax) (y : Mask) : (V p y-((1/6000:ℝ):ℂ) • (1 : One)).PosDef := by
  let t := fun i : Slot => tilt p i.succ*χ (oneBit i) y
  have he : V p y = avg P (coordinates t) := by
    unfold V
    congr 1
    funext i
    cases i using Fin.cases
    · simp [coordinates,gate,show axis 0=0 from rfl,Walsh.zero]
    · simp [coordinates,gate,t,oneBit]
  have hh' : ∑ i,t i^2 ≤ ∑ _ : Slot,Corners.upper^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp [t]
    rw [mul_pow,pow_two (χ _ _),Walsh.square,mul_one]
    have hh := tilt_box hp hm hb i.succ
    exact pow_le_pow_left₀ (le_trans (by norm_num [Corners.z]) hh.1) hh.2 _
  have hr : 0 < (1:ℝ)/2*(1-∑ i,t i^2)-1/6000 := by
    have hm' : ∑ _ : Slot,Corners.upper^2 < 1-2/6000 := by
      norm_num [Corners.upper,Corners.z,Corners.pMax,Slot]
    linarith
  rw [he,coord,shifted,smul_add,smul_smul,add_sub_assoc,← sub_smul,← Complex.ofReal_mul,
    ← Complex.ofReal_sub]
  exact Matrix.PosDef.posSemidef_add ((Matrix.posSemidef_conjTranspose_mul_self _).smul
    (lift_pos (by norm_num)).le) (Matrix.PosDef.one.smul (lift_pos hr))

end UnitaryCapacity.PauliLower
