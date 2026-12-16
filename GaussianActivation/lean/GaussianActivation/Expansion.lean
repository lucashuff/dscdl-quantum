module

public import GaussianActivation.Filters

@[expose] public section
noncomputable section
namespace GaussianActivation
open Matrix Leg
open scoped InnerProductSpace ComplexConjugate Kronecker

lemma norm_rc {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (c : ℝ) (x : V) : ‖(c : ℂ) • x‖ = |c| * ‖x‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]

lemma norm_growth {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (n : ℕ) (a : ℝ) (x : V) : ‖(growth n a : ℂ) • x‖ = growth n a * ‖x‖ := by
  rw [norm_rc,abs_of_pos (growth_pos _ _)]

namespace Transition
variable {D E : Device} (Q : Transition E)

def Grouped (n : ℕ) (a k : ℝ) : Prop :=
  ‖E.ev Q.F Q.u‖ ≤ growth n (-a) ∧
  ‖E.ev Q.F Q.w - E.ev 1 Q.u‖ ≤ 2 * growth n (-a) ∧
  ‖E.ev Q.Fᴴ Q.u‖ ≤ growth n k ∧
  ‖E.ev Q.Fᴴ Q.w‖ ≤ 2 * growth n k

def source (u v : D.In) (n : ℕ) (l : ℝ) : (D.prod E).In :=
  pairKet u Q.u + (growth n l : ℂ) • pairKet v Q.w
def goal (x : D.In) : (D.prod E).In := pairKet x Q.u
lemma goal_unit {x : D.In} (h : ‖x‖ = 1) : ‖Q.goal (D := D) x‖ = 1 := pair_unit h Q.unit

lemma source_norm {u v : D.In} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) (l : ℝ) :
    ‖Q.source (D := D) u v n l‖^2 = 1 + growth n l ^2 := by
  have ho : ⟪pairKet u Q.u,(growth n l : ℂ) • pairKet v Q.w⟫_ℂ = 0 := by
    rw [inner_smul_right,pair_inner,Q.orth,mul_zero,mul_zero]
  rw [source,pow_two,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
    norm_growth,pair_unit hu Q.unit,pair_unit hv Q.other,mul_one,mul_one,pow_two]

end Transition

namespace Word
variable {D E : Device} {n : ℕ} {c : Leg → ℝ} {u v : D.In} (W : Word D u v n c)
  (Q : Transition E) (l : ℝ)

/-- Four forward terms and three reverse terms. Each sign is carried in
the expansion, so the entries here have no alternating prefactor. -/
def term : Leg → (D.prod E).Out
  | .main => D.mix E (D.ev W.L u) (E.ev 1 Q.u)
  | .leak => (growth n l : ℂ) • D.mix E (D.ev W.L v) (E.ev 1 Q.w)
  | .back => (growth n (-l) : ℂ) • D.mix E (D.ev W.P u) (E.ev Q.Fᴴ Q.u)
  | .cross => D.mix E (D.ev W.P v) (E.ev Q.Fᴴ Q.w)
  | .cancel => D.mix E (D.ev W.Lᴴ u) (E.ev 1 Q.u - E.ev Q.F Q.w)
  | .displaced => (growth n l : ℂ) • D.mix E (D.ev W.Lᴴ v) (E.ev 1 Q.w)
  | .last => (growth n (-l) : ℂ) • D.mix E (D.ev W.Pᴴ u) (E.ev Q.F Q.u)

def operator : (D.prod E).Obs :=
  W.L ⊗ₖ (1:E.Obs) - (growth n (-l) : ℂ) • (W.P ⊗ₖ Q.Fᴴ)

lemma gain_cancel (n : ℕ) (l : ℝ) :
    (growth n l : ℂ) * (growth n (-l) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul,← growth_add,add_neg_cancel,growth_zero,Complex.ofReal_one]

theorem expansion :
    (D.prod E).ev (W.operator Q l) (Q.source (D := D) u v n l) =
      W.term Q l Leg.main + W.term Q l Leg.leak - W.term Q l Leg.back - W.term Q l Leg.cross := by
  rw [Transition.source,operator,Device.ev_vadd,Device.ev_vsmul,Device.ev_sub,Device.ev_sub,
    Device.ev_smul,Device.ev_smul,Device.ev_prod,Device.ev_prod,Device.ev_prod,Device.ev_prod,
    smul_sub,smul_smul,gain_cancel,one_smul]
  simp only [term]
  abel

theorem reverse_expansion :
    (D.prod E).ev (W.operator Q l)ᴴ (Q.source (D := D) u v n l) =
      W.term Q l Leg.cancel + W.term Q l Leg.displaced - W.term Q l Leg.last := by
  rw [Transition.source,operator,conjTranspose_sub,conjTranspose_smul,
    conjTranspose_kronecker,conjTranspose_kronecker,conjTranspose_one,conjTranspose_conjTranspose,
    Complex.star_def,Complex.conj_ofReal,Device.ev_vadd,Device.ev_vsmul,Device.ev_sub,Device.ev_sub,
    Device.ev_smul,Device.ev_smul,Device.ev_prod,Device.ev_prod,Device.ev_prod,Device.ev_prod,
    smul_sub,smul_smul,gain_cancel,one_smul,W.agree]
  simp only [term,Device.mix_sub']
  abel

lemma vanishing (w : D.In) :
    ⟪(D.prod E).ev 1 (Q.goal (D := D) w), W.term Q l Leg.leak⟫_ℂ = 0 ∧
    ⟪(D.prod E).ev 1 (Q.goal (D := D) w), W.term Q l Leg.back⟫_ℂ = 0 := by
  rw [Transition.goal,Device.ev_prod_id]
  constructor <;> rw [term,inner_smul_right,Device.mix_inner]
  · rw [Device.ev_id,Q.orth,mul_zero,mul_zero]
  · rw [Q.rev_center,mul_zero,mul_zero]

lemma estimate {a k : ℝ} (h : Q.Grouped n a k) (i : Leg) :
    ‖W.term Q l i‖ ≤ 2*growth n (extra a k l i + c i) := by
  obtain ⟨hf,he,hb,hr⟩ := h
  cases i
  · rw [term,Device.mix_norm,W.main,Device.ev_unit,Q.unit,mul_one,extra,zero_add]
    linarith only [growth_pos n (c Leg.main)]
  · rw [term,norm_growth,Device.mix_norm,W.leak,Device.ev_unit,Q.other,mul_one,extra,← growth_add]
    linarith only [growth_pos n (l + c Leg.leak)]
  · rw [term,norm_growth,Device.mix_norm,W.back,extra,sub_eq_add_neg,growth_add,growth_add]
    calc
      _ ≤ growth n (-l) * (growth n (c Leg.back) * growth n k) := by
        gcongr <;> apply (growth_pos _ _).le
      _ ≤ _ := by
        have := growth_pos n k
        have := growth_pos n (-l)
        have := growth_pos n (c Leg.back)
        rw [show ∀ a b c : ℝ, a*(b*c) = c*a*b by intros; ring]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · rw [term,Device.mix_norm,W.cross,extra,growth_add]
    exact (mul_le_mul_of_nonneg_left hr (growth_pos _ _).le).trans_eq (by ring)
  · rw [term,Device.mix_norm,W.cancel,norm_sub_rev,extra,growth_add]
    exact (mul_le_mul_of_nonneg_left he (growth_pos _ _).le).trans_eq (by ring)
  · rw [term,norm_growth,Device.mix_norm,W.displaced,Device.ev_unit,Q.other,mul_one,
      extra,← growth_add]
    linarith only [growth_pos n (l + c Leg.displaced)]
  · rw [term,norm_growth,Device.mix_norm,W.last,extra,sub_eq_add_neg,growth_add,growth_add]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf
      (growth_pos n (c Leg.last)).le) (growth_pos n (-l)).le).trans ?_
    rw [show ∀ a b c : ℝ, a*(b*c) = a*c*b by intros; ring]
    exact le_mul_of_one_le_left (by
      exact mul_nonneg (mul_nonneg (growth_pos _ _).le (growth_pos _ _).le)
        (growth_pos _ _).le) (by norm_num)

end Word
end GaussianActivation
end
