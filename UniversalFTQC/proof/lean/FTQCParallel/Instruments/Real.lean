module
public import FTQCParallel.Instruments.Families

@[expose] public section
noncomputable section
namespace FTQC.Instruments
open scoped Classical BigOperators
open FTQC.Outputs FTQCParallel.Entropy

variable {W : Type} [Fintype W] {L d p C S g : ℕ} {ε : ℝ}

/-- Use real base-two logarithms in both parts of the conclusion. -/
def lg (x : ℕ) : ℝ := Real.log x / Real.log 2
def scaleK (L d S : ℕ) : ℝ := min ((d:ℝ)*L*lg L) S

theorem floor_le {x : ℕ} (hx : 0 < x) : (Nat.log 2 x : ℝ) ≤ lg x := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hx.ne')

theorem lg_le {x : ℕ} (hx : 2 ≤ x) : lg x ≤ 2 * (Nat.log 2 x : ℝ) := by
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  have h : x ≤ 2^(2*Nat.log 2 x) := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1<2) x).le.trans
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.log_pos (by decide : 1<2) hx; omega)
  have a := Real.log_le_log (show 0 < (x:ℝ) by positivity)
    (show (x:ℝ) ≤ 2^(2*Nat.log 2 x) by exact_mod_cast h)
  rw [Real.log_pow] at a
  push_cast at a
  exact a

theorem scale_le (hl : 2 ≤ L) :
    scaleK L d S ≤ 2*((min (d*L*Nat.log 2 L) S : ℕ) : ℝ) := by
  rw [scaleK, Nat.cast_min, Nat.cast_mul, Nat.cast_mul, mul_min_of_nonneg _ _ (by norm_num)]
  apply min_le_min
  · apply le_trans (mul_le_mul_of_nonneg_left (lg_le hl) (by positivity : 0 ≤ (d:ℝ)*L))
    exact le_of_eq (by ring)
  · linarith [Nat.cast_nonneg (α:=ℝ) S]

theorem real_cost (hl : 2 ≤ L)
    (cost : min (d*L*Nat.log 2 L) S ≤ C*(g*Nat.log 2 (2+L*g))) :
    scaleK L d S ≤ 2*(C:ℝ)*(g*lg (2+L*g)) := by
  have h := (scale_le (d:=d) (S:=S) hl).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr cost) (by norm_num))
  push_cast at h
  rw [mul_assoc 2]
  apply h.trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (floor_le (by omega)) (by positivity)) (by positivity))
    (by norm_num)

/-- Uniform statement at a fixed member of either distribution sequence.
The exponent is fixed before the competing machine is chosen. The exceptional
set is chosen before any program. No lower cutoff on positive success. -/
def Guarantee (L d S C : ℕ) (ε : ℝ) (E : Ensemble W) : Prop :=
  scaleK L d S ≤ 4*(C:ℝ)*((E.k-1 : ℕ) : ℝ) ∧
  ∀ (n q r A : ℕ), n ≤ L^A → ∀ (H R : Type) [Fintype H] [Fintype R]
    (v : Ket n q H) (D : Readout n q H W R),
    ∃ bad : Finset E.T, bad.card * 2^(E.k-1) ≤ Fintype.card E.T ∧
      ∀ t ∉ bad, ∀ P : Plan n q r, accurate v D P (graph E.e (E.F t)) ε →
        let g := operations v D P
        scaleK L d S ≤ 2*((C*coefficient A q r : ℕ):ℝ)*(g*lg (2+L*g)) ∧
        ∀ a : ℕ, 2^(2*(a+2)) ≤ L → d ≤ L^a →
          d*L ≤ (1+C*coefficient A q r*(2*(a+3)))*g

theorem guarantee (E : Ensemble W) (hp : Budget E.F p E.k)
    (eta : Capacity.tol p ≤ 1-ε) (hl : 2 ≤ L) (hc : 0 < C)
    (large : 2*C ≤ L) (hd : 1 ≤ d) (ceiling : 2^L ≤ S)
    (rate : min (d*L*Nat.log 2 L) S ≤ C*E.k) : Guarantee L d S C ε E := by
  have h : 2*C ≤ min (d*L*Nat.log 2 L) S := by
    apply large.trans
    exact le_min ((Nat.le_mul_of_pos_left L hd).trans (Nat.le_mul_of_pos_right _ (Nat.log_pos
      (by decide) hl))) (Nat.lt_two_pow_self.le.trans ceiling)
  have hk : 2 ≤ E.k := le_of_mul_le_mul_left (by rw [mul_comm C 2]; exact h.trans rate) hc
  constructor
  · apply (scale_le hl).trans
    have z : min (d*L*Nat.log 2 L) S ≤ C*(2*(E.k-1)) :=
      rate.trans (Nat.mul_le_mul_left _ (by omega))
    have t := Nat.cast_le (α:=ℝ) |>.mpr z
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at t
    linarith
  intro n q r A hn H R _ _ v D
  obtain ⟨bad,count,hard⟩ := ensemble_law E hp eta (by omega) ceiling rate n q r A hn H R v D
  refine ⟨bad, ?_, fun t ht P pass => ?_⟩
  · apply le_of_mul_le_mul_left _ (by decide : 0 < (2:ℕ))
    apply le_trans _ count
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega)]
  · obtain ⟨cost,poly⟩ := hard t ht P pass
    exact ⟨real_cost hl cost,poly⟩

end FTQC.Instruments
end

