module

public import GaussianActivation.SumSquare

@[expose] public section
noncomputable section

namespace GaussianActivation.Excitation
open Matrix Layer
open scoped InnerProductSpace ComplexConjugate ComplexOrder Kronecker
variable {D : Device} (P : Transition D) (L : D.Obs)

def invRoot (r : ℝ) := (Real.sqrt r)⁻¹

lemma invRoot_pos {r : ℝ} (hr : 0 < r) : 0 < invRoot r := by unfold invRoot; positivity
lemma invRoot_sq {r : ℝ} (hr : 0 < r) : invRoot r ^ 2 = r⁻¹ := by
  rw [invRoot,inv_pow,Real.sq_sqrt hr.le]

def vector (m i : ℕ) := (invRoot (count m i):ℂ) • (layer P m).Z i

def test (m : ℕ) := (invRoot m:ℂ) • (layer P m).total L

lemma adjoint_test (m : ℕ) : (test P L m)ᴴ = test P Lᴴ m := by
  simp [test,conjTranspose_smul,adjoint]

lemma image (m i : ℕ) : (layer P m).E.ev 1 (vector P m i) =
    (invRoot (count m i):ℂ) • (layer P m).X i := by
  rw [vector,Device.ev_vsmul]; rfl

lemma acted (m i : ℕ) : (layer P m).E.ev (test P L m) (vector P m i) =
    (invRoot m:ℂ) • (invRoot (count m i):ℂ) • (layer P m).Y L i := by
  rw [vector,test,Device.ev_smul,Device.ev_vsmul]; rfl

lemma real_smul_sq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (a : ℝ) (v : H) :
    ‖(a:ℂ) • v‖^2 = a^2*‖v‖^2 := by
  rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem unit (m i : ℕ) (h : i ≤ m) : ‖vector P m i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Device.ev_unit (layer P m).E,image,real_smul_sq,invRoot_sq (count_pos h),X_sq,
    inv_mul_cancel₀ (count_pos h).ne',one_pow]

theorem distinct (m i j : ℕ) (h : i ≠ j) : ⟪vector P m i,vector P m j⟫_ℂ = 0 := by
  rw [← Device.ev_id (layer P m).E,image,image,inner_smul_left,inner_smul_right,
    io P m i j h,mul_zero,mul_zero]

def sqAt (i : ℕ) (x : ℝ) :=
  (1-i*x)*g P L + (i*x)*j P L + i*(1-i*x)*h2 P L + i*((i:ℝ)-1)*x*q2 P L

lemma normalized_sq (hc : center P L) (m i : ℕ) (hm : 0 < m) (hi : i ≤ m) :
    ‖(layer P m).E.ev (test P L m) (vector P m i)‖^2 = sqAt P L i (m:ℝ)⁻¹ := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [acted,real_smul_sq,real_smul_sq,invRoot_sq hp,invRoot_sq (count_pos hi),sum_sq P L hc,
    exactSq,inv_mul_cancel_left₀ (count_pos hi).ne',sqAt]
  field_simp

def link (i : ℕ) (x : ℝ) := Real.sqrt (((i:ℝ)+1)*(1-i*x))

lemma link_eq (m i : ℕ) (hi : i+1 ≤ m) :
    invRoot (count m i) * (invRoot m * (invRoot (count m (i+1)) *
      (((m:ℝ)-i)*count m i))) = link i (m:ℝ)⁻¹ := by
  have hm : (i:ℝ) < m := by exact_mod_cast (show i < m from hi)
  have hm' : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hc := count_pos (Nat.le_of_lt (show i < m from hi))
  have hd := count_pos hi
  have hu : 0 ≤ 1-i*(m:ℝ)⁻¹ := sub_nonneg.mpr (by
    rw [← div_eq_mul_inv,div_le_one hm']; exact hm.le)
  have hmi := sub_pos.mpr hm
  apply (sq_eq_sq₀ (by unfold invRoot; positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow,mul_pow,mul_pow,invRoot_sq hc,invRoot_sq hm',invRoot_sq hd,
    Real.sq_sqrt (by positivity)]
  rw [pow_two (((m:ℝ)-i)*count m i)]
  conv_lhs =>
    enter [2,2,2,2]
    rw [balance m i]
  field_simp

lemma normalized_link (m i : ℕ) (hi : i+1 ≤ m) :
    ⟪(layer P m).E.ev 1 (vector P m i),
      (layer P m).E.ev (test P L m) (vector P m (i+1))⟫_ℂ =
      (link i (m:ℝ)⁻¹:ℂ)*aa P L := by
  rw [image,acted,inner_smul_left,inner_smul_right,inner_smul_right,
    Complex.conj_ofReal,lower,← link_eq m i hi]
  push_cast
  ring

/-- The desired lowering action including the ground level. -/
def lead (E : Device) (Z : ℕ → E.In) : ℕ → E.Out
  | 0 => 0
  | i+1 => (Real.sqrt ((i:ℝ)+1):ℂ) • E.ev 1 (Z i)

def errAt : ℕ → ℝ → ℝ
  | 0, x => sqAt P P.F 0 x
  | i+1, x => sqAt P P.F (i+1) x -
      2*Real.sqrt ((i:ℝ)+1)*link i x + ((i:ℝ)+1)

theorem normalized_err (m i : ℕ) (hm : 0 < m) (hi : i ≤ m) :
    ‖(layer P m).E.ev (test P P.F m) (vector P m i) -
      lead (layer P m).E (vector P m) i‖^2 = errAt P i (m:ℝ)⁻¹ := by
  cases i with
  | zero =>
    rw [lead,sub_zero,errAt,normalized_sq P _ P.center _ _ hm hi]
  | succ i =>
    rw [lead,errAt,← norm_neg,neg_sub,@norm_sub_sq ℂ,inner_smul_left,Complex.conj_ofReal,
      normalized_link P P.F m i hi,show aa P P.F = 1 from P.jump,mul_one,real_smul_sq,
      Device.ev_unit,unit P m i (by omega),Real.sq_sqrt (by positivity),
      normalized_sq P _ P.center _ _ hm hi,← Complex.ofReal_mul]
    change _ - 2 * (Real.sqrt ((i:ℝ)+1)*link i (m:ℝ)⁻¹) + _ = _
    ring

end GaussianActivation.Excitation
end
