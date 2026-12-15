module

public import UnitaryCapacity.Binary
public import UnitaryCapacity.FourierBlocks

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The pointwise comparison uses both evaluations of the flipped
test with the same parameter k. The output signs enter before the
Fourier projection, so they must also be present in the square bound. -/
namespace UnitaryCapacity.Polarized
open PauliData Pauli UnitaryCapacity.Path Walsh FourierBlocks
open scoped ComplexOrder

def error (s : Slot) (h : Mask → ℝ) (y : Mask) :=
  Binary.rem (h y) (h (turn s y))

def total (h : Mask → ℝ) (y : Mask) := ∑ s,error s h y

theorem square_bound (s : Slot) {h : Mask → ℝ} (y : Mask) {r : ℝ}
    (hp : 0 < h (turn s y)) (hr : 0 ≤ r) (hle : r*h (turn s y) ≤ h y) :
    (r^2+2*r)*(delete s h y)^2 ≤ h y*error s h y := by
  rw [delete,mul_pow,show χ (oneBit s) y^2=1 by rw [sq,Walsh.square],one_mul]
  exact Binary.rem_bound hp hr hle

theorem pointwise (s : Slot) {h g : Mask → ℝ} (y z : Mask) {r : ℝ}
    (hp : ∀ u,0 < h u) (gp : ∀ u,0 < g u) (hr : 0 ≤ r)
    (hh : r*h (turn s y) ≤ h y) (hg : r*g (turn s z) ≤ g z) :
    2*(r^2+2*r)*(delete s h y*delete s g z) ≤ error s h y*g z+h y*error s g z := by
  apply le_of_mul_le_mul_left _ (mul_pos (hp y) (gp z))
  have ha := mul_nonneg (show 0 ≤ r^2+2*r by positivity)
    (sq_nonneg (delete s h y*g z-delete s g z*h y))
  linear_combination (g z)^2 * square_bound s y (hp _) hr hh +
    (h y)^2 * square_bound s z (gp _) hr hg + ha

variable {J : Type} [Fintype J]

theorem total_bound (l : Interval) (X : Family) (C : Matrix (J × Label) (J × Label) ℝ)
    (hw : ∀ j k y z,0 ≤ Local.integrate C j k (Local.slice (pack X) y z))
    (f : J → Mask → ℝ) (hp : ∀ j y,0 < f j y)
    (hh : ∀ j s y,k l*f j (turn s y) ≤ f j y) :
    2*c l * (∑ s,energy C X (fun j => delete s (f j)) (fun j => delete s (f j))) ≤
      energy C X (fun j => total (f j)) f+energy C X f (fun j => total (f j)) := by
  simp_rw [outcome]
  unfold Local.cost
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_add,total,total,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (pointwise s y z (hp j) (hp m) (margins l).1.le (hh j s y) (hh m s z)) (hw j m y z)

def divide (b : ℝ) (X : Family) : Family :=
  fun d i j => X d i j/b^(degree d i j)

def lowered (s : Slot) (X : Family) : Family :=
  fun d i j => if hit (mode d i) s ∧ hit (mode d j) s then X (turn s d) i j else 0

theorem lower_eq (X : Family) (d : Mask) (i j : Label) :
    lower X d i j=∑ s, lowered s X d i j := by
  have he (s : Slot) :
      (if meet (meet (mode d i) (mode d j)) (oneBit s)=0 then 0
        else X (turn s d) i j)=lowered s X d i j := by
    rw [lowered]
    split
    · rename_i he
      exact (ite_eq_right (mt (hit_both _ _ s).mpr (not_not.mpr he))).symm
    · rename_i he
      exact (ite_eq_left ((hit_both _ _ s).mp he)).symm
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← he]
  unfold lower
  exact (add_assoc _ _ _)

theorem moved (s : Slot) (d : Mask) (i : Label) :
    mode (turn s d) i = turn s (mode d i) := interchange d (oneBit s) (axis i)

theorem shift_divide (s : Slot) {b : ℝ} (hb : 0 < b) (X : Family) (i j : Label) (d : Mask)
    (f g : Mask → ℝ) :
    divide b X (turn s d) i j *
        (fourier (delete s f) (mode (turn s d) i)*fourier (delete s g) (mode (turn s d) j)) =
      b^2 * divide b (lowered s X) d i j *
        (fourier f (mode d i)*fourier g (mode d j)) := by
  rw [moved,moved,removed,removed,divide,divide,lowered]
  by_cases hi : hit (mode d i) s
  · by_cases hj : hit (mode d j) s
    · have he : degree d i j = degree (turn s d) i j+2 := by
        change bits (mode d i)+bits (mode d j)=bits (mode (turn s d) i)+bits (mode (turn s d) j)+2
        rw [moved,moved,loss _ _ hi,loss _ _ hj]
        omega
      rw [ite_eq_left hi,ite_eq_left hj,ite_eq_left (And.intro hi hj),he,pow_add]
      field_simp
    · simp [hj]
  · simp [hi]

theorem shift_energy (C : Matrix (J × Label) (J × Label) ℝ)
    {b : ℝ} (hb : 0 < b) (X : Family) (f : J → Mask → ℝ) :
    (∑ s,energy C (divide b X) (fun j => delete s (f j)) (fun j => delete s (f j))) =
      b^2*energy C (divide b (lower X)) f f := by
  unfold energy
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [divide,lower_eq,Finset.sum_div,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset Mask)) (t := (univ : Finset Slot))]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_lhs => rw [← turn_sum s]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h := shift_divide s hb X i m d (f j) (f k)
  unfold divide at h
  linear_combination C (j,i) (k,m) * h

theorem raise_energy (C : Matrix (J × Label) (J × Label) ℝ) (l : Interval)
    (b : ℝ) (f : J → Mask → ℝ) :
    energy C (divide b (raised l (H l b))) f f =
      energy C (divide b (speed l)) f f + c l*energy C (divide b (lower (H l b))) f f := by
  simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
  unfold divide raised
  ring

theorem path_lower {C : Matrix (J × Label) (J × Label) ℝ} (hc : C.PosSemidef)
    (l : Interval) {b : ℝ} (hl : edge (initial l) ≤ b)
    (hr : b ≤ edge (PauliData.terminal l))
    (hw : ∀ j k y z,0 ≤ Local.integrate C j k (Local.slice (pack (G l b)) y z))
    (f : J → Mask → ℝ) (hp : ∀ j y,0 < f j y)
    (hh : ∀ j s y,k l*f j (turn s y) ≤ f j y) :
    0 ≤ 2*b*energy C (divide b (speed l)) f f +
      (energy C (G l b) (fun j => total (f j)) f+
        energy C (G l b) f (fun j => total (f j)))/b := by
  have hb : 0 < b := lt_of_lt_of_le (by unfold edge; have := (increasing l).1; positivity) hl
  have h' := total_bound l (divide b (H l b)) C hw f hp hh
  rw [shift_energy C hb] at h'
  have h := FourierBlocks.nonneg hc (divide b (raised l (H l b)))
    (fun d => scale_block _ _ _ (raised_psd l hl hr d)) f
  rw [raise_energy] at h
  apply (mul_nonneg_iff_of_pos_left hb).mp
  change 0 ≤ b*(2*b*energy C (divide b (speed l)) f f+
    (energy C (divide b (H l b)) (fun j => total (f j)) f+
    energy C (divide b (H l b)) f (fun j => total (f j)))/b)
  rw [mul_add,mul_div_cancel₀ _ hb.ne']
  linear_combination 2*b^2*h+h'

end UnitaryCapacity.Polarized

