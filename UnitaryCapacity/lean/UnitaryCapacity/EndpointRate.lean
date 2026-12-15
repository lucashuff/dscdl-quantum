module

public import UnitaryCapacity.Isotropic

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Explicit rational bounds on the binary-unit rate at the
closed depolarizing endpoint. Only integer powers, monotonicity
and the scalar tangent inequality for log are used. -/
namespace UnitaryCapacity.EndpointRate
open PauliReference Isotropic

theorem base : (2:ℝ)/3 < Real.log 2 ∧ Real.log 2 < 71/100 := by
  have ha := Real.log_lt_log (by norm_num : (0:ℝ) < (15/14:ℝ)^10)
    (show (15/14:ℝ)^10 < 2 by norm_num)
  have hb := Real.log_lt_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) < (2071/2000:ℝ)^20 by norm_num)
  have hx := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (15/14:ℝ)⁻¹)
  have hy := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2071/2000)
  rw [Real.log_inv] at hx
  rw [Real.log_pow] at ha hb
  norm_num at ha hb
  constructor <;> linarith

theorem interval :
    473/500 < hashing (prob (1/200))/Real.log 2 ∧
      hashing (prob (1/200))/Real.log 2 < 947/1000 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : hashing (prob (1/200)) = Real.log 2 -
      (199*Real.log (200/199)+9*Real.log 2+Real.log (75/64))/200 := by
    have ha : Real.log (1-1/200)= -Real.log (200/199) := by
      rw [← Real.log_inv]; norm_num
    have hb : Real.log (1/200/3)= -(9*Real.log 2+Real.log (75/64)) := by
      rw [show (1/200/3:ℝ)=((2:ℝ)^9*(75/64))⁻¹ by norm_num,Real.log_inv,
        Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
      norm_num
    rw [hashing,Physical.four]
    have hp : prob (1/200) 0=1-1/200 := by simp [prob]
    have hq (i : PauliData.Label) (hi : i ≠ 0) : prob (1/200) i=1/200/3 := by simp [prob,hi]
    rw [hp,hq 1 (by decide),hq 2 (by decide),hq 3 (by decide),ha,hb]
    ring
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (200/199:ℝ)⁻¹)
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (75/64:ℝ)⁻¹)
  have h₃ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 200/199)
  have h₄ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 75/64)
  rw [Real.log_inv] at h₁ h₂
  rw [he,lt_div_iff₀ hlog,div_lt_iff₀ hlog]
  constructor <;> linarith [base.1,base.2]

end UnitaryCapacity.EndpointRate
