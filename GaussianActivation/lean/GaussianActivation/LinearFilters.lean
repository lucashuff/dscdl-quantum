module

public import GaussianActivation.Collection

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength.Collection
open Matrix Face Filter
open scoped InnerProductSpace ComplexConjugate

variable {I : Type} [Fintype I] {H : Device} {κ w θ p d : ℝ} {n J : ℕ} {o : I → Offset}
  (B : Collection H κ w θ p d n J o)

def packet (c : I → ℝ) : Excitation.Packet H J where
  U := B.U
  aim := B.ref
  unit := B.unit
  L := ∑ j, (c j:ℂ) • (B.filters j).L
  M := ∑ j, (c j:ℂ) • (B.filters j).M
  shift i hi := by
    rw [conjTranspose_sum,conjTranspose_sum,Device.ev_sum,Device.ev_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [conjTranspose_smul,conjTranspose_smul,Device.ev_smul,Device.ev_smul,smul_comm,
      (B.filters j).shift i hi]

lemma leading (c : I → ℝ) : ⟪H.ev 1 (B.packet c).aim,H.ev (B.packet c).L ((B.packet c).U 0)⟫_ℂ =
    (amplitude (z κ w) (angle κ θ) p n o c : ℂ) := by
  simp only [packet,Device.ev_sum,inner_sum,Device.ev_smul,inner_smul_right,B.hit,amplitude,
    Complex.ofReal_sum,Complex.ofReal_mul]

lemma leading_sq (c : I → ℝ) : ‖H.ev (B.packet c).L ((B.packet c).U 0)‖^2 = square o c := by
  apply Complex.ofReal_injective
  rw [← ip_square]
  simp only [packet,Device.ev_sum,sum_inner,inner_sum,Device.ev_smul,
    inner_smul_right,inner_smul_left,Complex.conj_ofReal,B.gram,square,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma selected (c : I → ℝ) (t : Face) :
    select (H := H) (B.packet c).L (B.packet c).M t =
      ∑ j, (c j:ℂ) • select (H := H) (B.filters j).L (B.filters j).M t := by
  cases t <;> simp only [packet,select,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal]

def expand (c : I → ℝ) := B.packet (weights (z κ w) (angle κ θ) p n c)

omit [Fintype I] in
lemma part_bound (c : I → ℝ) (j : I) {i : ℕ} (hi : i ≤ J) (t : Face) :
    ‖(weights (z κ w) (angle κ θ) p n c j:ℂ) •
      H.ev (select (H := H) (B.filters j).L (B.filters j).M t) (B.U i)‖ ≤
        |c j| * growth n (cost κ θ p d (setting κ w) (smallOffset (z κ w) (o j) n) i t) := by
  rw [norm_rc,(B.filters j).exactNorm i hi t,weights,abs_mul,abs_of_pos (growth_pos _ _),
    cost,growth_add]
  change |c j| * _ * (factor i * _) ≤ |c j| * (growth n (normal (z κ w) (angle κ θ) p) * _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (growth_pos _ _).le (factor_le i))
      (growth_pos _ _).le) (abs_nonneg _)

lemma bound (c : I → ℝ) {ε : ℝ} {i : ℕ} (hi : i ≤ J) (t : Face)
    (hc : ∀ j, cost κ θ p d (setting κ w) (smallOffset (z κ w) (o j) n) i t <
      table κ θ p d i t + ε)
    (hm : Excitation.room J * ∑ j, |c j| ≤ growth n ε) :
    Excitation.room J * ‖H.ev (select (H := H) (B.expand c).L (B.expand c).M t)
       ((B.expand c).U i)‖ ≤ growth n (table κ θ p d i t + 2*ε) := by
  have hu : (B.expand c).U i = B.U i := rfl
  rw [hu,expand,selected,Device.ev_sum]
  have hr := (Excitation.slots_pos J).le.trans (Excitation.room_ge J)
  let r := table κ θ p d i t
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr).trans ?_
  calc
    _ ≤ Excitation.room J * ((∑ j, |c j|) * growth n (r+ε)) := by
      rw [Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hr
      intro j _
      rw [Device.ev_smul]
      exact (B.part_bound c j hi t).trans
        (mul_le_mul_of_nonneg_left (growth_mono n (hc j).le) (abs_nonneg _))
    _ ≤ growth n ε * growth n (r+ε) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (growth_pos _ _).le
    _ = _ := by rw [← growth_add,show ε+(r+ε) = r+2*ε by ring]

end GaussianActivation.Strength.Collection
end
