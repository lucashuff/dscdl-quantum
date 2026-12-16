module

public import GaussianActivation.Packets

@[expose] public section
noncomputable section

namespace GaussianActivation.Excitation
open Matrix
open scoped InnerProductSpace ComplexConjugate Kronecker

def slots (J : ℕ) := 16 * ((J:ℝ)+1)
def room (J : ℕ) := slots J * (1 + Real.sqrt (loss J))

lemma slots_ge (J : ℕ) : 16 ≤ slots J := by unfold slots; linarith [(Nat.cast_nonneg (α := ℝ) J)]
lemma slots_pos (J : ℕ) : 0 < slots J := by unfold slots; positivity
lemma room_ge (J : ℕ) : slots J ≤ room J := by
  unfold room
  rw [mul_add,mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (slots_pos _).le (Real.sqrt_nonneg _))
lemma room_sqrt (J : ℕ) : slots J * Real.sqrt (loss J) ≤ room J := by
  unfold room
  rw [mul_add,mul_one]
  exact le_add_of_nonneg_left (slots_pos _).le

lemma range_estimate {V : Type} [NormedAddCommGroup V] {J m : ℕ} (hm : m ≤ J+1)
    (Z : ℕ → V) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i < m, slots J * ‖Z i‖ ≤ r) :
    16 * ‖∑ i ∈ Finset.range m, Z i‖ ≤ r := by
  have ht := Finset.sum_le_sum (s := Finset.range m) (fun i hi => h i (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht
  have hs := mul_le_mul_of_nonneg_left (norm_sum_le (Finset.range m) Z) (slots_pos J).le
  have hm' : (m:ℝ) ≤ J+1 := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (show 0 < (J:ℝ)+1 by positivity)
  rw [← mul_assoc,mul_comm _ (16:ℝ)]
  exact (hs.trans ht).trans (mul_le_mul_of_nonneg_right hm' hr)

structure Bounds {H : Device} {J : ℕ} (P : Packet H J) (n : ℕ) (a f l t b : ℝ) : Prop where
  main : room J * ‖H.ev P.L (P.U 0)‖ ≤ growth n f
  later : ∀ i < J, room J * ‖H.ev P.L (P.U (i+1))‖ ≤ growth n l
  tax : ∀ i ≤ J, room J * ‖H.ev P.M (P.U i)‖ ≤ growth n t
  top : room J * ‖H.ev P.Lᴴ (P.U J)‖ ≤ growth n b
  err : ∀ i ≤ J, room J * ‖H.ev P.Mᴴ (P.U i)‖ ≤ growth n (b+a)

structure Outcome (D : Device) (n : ℕ) (m s f l c b o : ℝ) where
  x : D.In
  w : D.In
  O : D.Obs
  head : D.Out
  unit : ‖w‖ = 1
  main : ‖head‖^2 = s
  size : 16 * ‖head‖ ≤ growth n f
  fwd : 16 * ‖D.ev O x‖ ≤ 16 * ‖head‖ + growth n l + growth n c
  rev : 16 * ‖D.ev Oᴴ x‖ ≤ 2*growth n b
  hit : 16*m - growth n o ≤ 16*‖⟪D.ev 1 w,D.ev O x⟫_ℂ‖

namespace Packet
variable {H E : Device} {J n : ℕ} {a k f l t b : ℝ} (P : Packet H J)
  (A : Ladder E J (n*a) (n*k)) (B : Bounds P n a f l t b)
include B

lemma rest_bound : 16 * ‖P.rest A‖ ≤ growth n l := by
  apply range_estimate (J := J) (Nat.le_succ _) _ (growth_pos _ _).le
  intro i hi
  rw [direct_norm P A (show i+1 ≤ J from hi)]
  exact (mul_le_mul_of_nonneg_right (room_ge J) (norm_nonneg _)).trans (B.later i hi)

lemma penalty_bound : 16 * ‖P.penalty A‖ ≤ growth n (t+k) := by
  apply range_estimate (J := J) le_rfl _ (growth_pos _ _).le
  intro i hi
  have hi' := Nat.le_of_lt_succ hi
  rw [extra,Device.mix_norm,growth_add]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (A.reverse hi') (norm_nonneg _)) (slots_pos J).le).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_right_comm (slots J)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (room_sqrt J) (norm_nonneg _)).trans (B.tax i hi'))
    (growth_pos _ _).le

lemma overlap_bound :
    16 * ‖⟪(H.prod E).ev 1 (P.target A),P.penalty A⟫_ℂ‖ ≤ growth n (t-a) := by
  rw [target,Device.ev_prod_id,penalty,inner_sum]
  apply range_estimate (J := J) le_rfl _ (growth_pos _ _).le
  intro i hi
  have hi' := Nat.le_of_lt_succ hi
  rw [extra,Device.mix_inner,norm_mul,sub_eq_add_neg,growth_add]
  have hu := norm_inner_le_norm (𝕜 := ℂ) (H.ev 1 P.aim) (H.ev P.M (P.U i))
  rw [Device.ev_unit,P.unit,one_mul] at hu
  rw [← mul_assoc]
  exact mul_le_mul ((mul_le_mul (room_ge J) hu (norm_nonneg _)
    ((slots_pos _).le.trans (room_ge _))).trans (B.tax i hi')) (A.overlap hi')
    (norm_nonneg _) (growth_pos _ _).le

lemma errors_bound : 16 * ‖P.errors A‖ ≤ growth n b := by
  apply range_estimate (J := J) le_rfl _ (growth_pos _ _).le
  intro i hi
  have hi' := Nat.le_of_lt_succ hi
  rw [residual,Device.mix_norm]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (A.forward hi') (norm_nonneg _)) (slots_pos J).le).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_right_comm (slots J)]
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (room_sqrt J) (norm_nonneg _)).trans (B.err i hi'))
    (growth_pos _ _).le).trans_eq ?_
  rw [← growth_add,add_neg_cancel_right]

include A in
theorem result {m s : ℝ}
    (hm : ⟪H.ev 1 P.aim,H.ev P.L (P.U 0)⟫_ℂ = (m:ℂ)) (hs : ‖H.ev P.L (P.U 0)‖^2 = s) :
    Nonempty (Outcome (H.prod E) n m s f l (t+k) b (t-a)) := by
  have hslt := (slots_ge J).trans (room_ge J)
  refine ⟨⟨P.source A,P.target A,P.obs A,P.direct A 0,P.target_unit A,?_,?_,?_,?_,?_⟩⟩
  · rwa [direct_norm P A (Nat.zero_le _)]
  · rw [direct_norm P A (Nat.zero_le _)]
    exact (mul_le_mul_of_nonneg_right hslt (norm_nonneg _)).trans B.main
  · rw [expansion]
    have hp := P.penalty_bound A B
    have hr := P.rest_bound A B
    linarith only [hp,hr,norm_sub_le (P.direct A 0 + P.rest A) (P.penalty A),
      norm_add_le (P.direct A 0) (P.rest A)]
  · rw [adjoint_expansion]
    have ht : 16*‖P.back A J‖ ≤ growth n b := by
      rw [back,Device.mix_norm,Device.ev_unit,A.unit J le_rfl,mul_one]
      exact (mul_le_mul_of_nonneg_right hslt (norm_nonneg _)).trans B.top
    linarith only [ht,P.errors_bound A B,norm_sub_le (P.back A J) (P.errors A)]
  · rw [expansion,inner_sub_right,inner_add_right,leading,hm,rest_zero,add_zero]
    have h := norm_sub_norm_le (m:ℂ) ⟪(H.prod E).ev 1 (P.target A),P.penalty A⟫_ℂ
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    linarith only [h,le_abs_self m,P.overlap_bound A B]

end Packet
end GaussianActivation.Excitation
end
