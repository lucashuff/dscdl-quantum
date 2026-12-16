module

public import GaussianActivation.Expansion

@[expose] public section
noncomputable section
namespace GaussianActivation
open Matrix Leg Filter
open scoped InnerProductSpace ComplexConjugate

def amplitude {I : Type} [Fintype I] (z θ p : ℝ) (n : ℕ) (o : I → Offset) (c : I → ℝ) :=
  ∑ j, c j * hit z (near z θ p n (o j))

def square {I : Type} [Fintype I] (o : I → Offset) (c : I → ℝ) :=
  ∑ i, ∑ j, c i * c j * kernel (o i) (o j)

def weights {I : Type} (z θ p : ℝ) (n : ℕ) (c : I → ℝ) : I → ℝ :=
  fun j => c j * growth n (normal z θ p)

namespace Bank
variable {D E : Device} {I : Type} [Fintype I] {o : I → Offset} {w θ p : ℝ}
  {n : ℕ} (B : Bank D w θ p n o) (Q : Transition E) (l : ℝ) (c : I → ℝ)

def obs : (D.prod E).Obs :=
  ∑ j, (c j : ℂ) • (B.filters j).operator Q l
def terms (i : Leg) : (D.prod E).Out :=
  ∑ j, (c j : ℂ) • (B.filters j).term Q l i

theorem expansion :
    (D.prod E).ev (B.obs Q l c) (Q.source (D := D) B.u B.v n l) =
      B.terms Q l c main + B.terms Q l c leak - B.terms Q l c back - B.terms Q l c cross := by
  rw [obs, Device.ev_sum]
  simp only [terms,Device.ev_smul,Word.expansion,smul_sub,smul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

theorem reverse_expansion :
    (D.prod E).ev (B.obs Q l c)ᴴ (Q.source (D := D) B.u B.v n l) =
      B.terms Q l c cancel + B.terms Q l c displaced - B.terms Q l c last := by
  rw [obs, conjTranspose_sum, Device.ev_sum]
  simp only [terms,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Device.ev_smul,
    Word.reverse_expansion,smul_sub,smul_add]

theorem vanishing :
    ⟪(D.prod E).ev 1 (Q.goal (D := D) B.ref), B.terms Q l c leak⟫_ℂ = 0 ∧
    ⟪(D.prod E).ev 1 (Q.goal (D := D) B.ref), B.terms Q l c back⟫_ℂ = 0 := by
  constructor <;> rw [terms,inner_sum] <;> apply Finset.sum_eq_zero <;> intro j _
  · rw [inner_smul_right,((B.filters j).vanishing Q l B.ref).1,mul_zero]
  · rw [inner_smul_right,((B.filters j).vanishing Q l B.ref).2,mul_zero]

theorem leading_ip :
    ⟪(D.prod E).ev 1 (Q.goal (D := D) B.ref), B.terms Q l c main⟫_ℂ =
      (amplitude (ratio w) θ p n o c : ℂ) := by
  rw [Transition.goal,Device.ev_prod_id,terms,inner_sum,amplitude,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_right,Word.term,Device.mix_inner,Device.ev_id,ip_one Q.unit,
    B.aim_ip,mul_one,Complex.ofReal_mul]

theorem leading_sq : ‖B.terms Q l c main‖ ^ 2 = square o c := by
  have h : ⟪B.terms Q l c main,B.terms Q l c main⟫_ℂ = (square o c : ℂ) := by
    rw [terms,sum_inner,square,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_right,inner_smul_left,Complex.conj_ofReal,Word.term,Word.term,
      Device.mix_inner,Device.ev_id,ip_one Q.unit,B.gram,mul_one,Complex.ofReal_mul,
      Complex.ofReal_mul]
    ring
  rw [norm_sq_ip,h,Complex.ofReal_re]

omit [Fintype I] in
theorem scaled_estimate {a k d : ℝ} (hq : Q.Grouped n a k) (j : I) (i : Leg) :
    ‖(weights (ratio w) θ p n c j : ℂ) • (B.filters j).term Q (transfer θ p d) i‖ ≤
      2*|c j| * growth n (cost a k d θ p (setting w) (smallOffset (ratio w) (o j) n) i) := by
  let e := extra a k (transfer θ p d) i
  let t := exponent w θ p n (o j) i
  rw [norm_rc,weights,abs_mul,abs_of_pos (growth_pos _ _)]
  refine (mul_le_mul_of_nonneg_left ((B.filters j).estimate Q _ hq i)
    (mul_nonneg (abs_nonneg _) (growth_pos _ _).le)).trans_eq ?_
  change |c j| * growth n (normal (ratio w) θ p) * (2*growth n (e + t)) =
    2*|c j| * growth n (normal (ratio w) θ p + e + t)
  rw [add_assoc,growth_add n (normal _ _ _)]
  ring

end Bank
end GaussianActivation

namespace GaussianActivation
open Matrix Leg Filter
open scoped InnerProductSpace ComplexConjugate

/-- A finite receiver comparison. The two recorded inputs belong to the
same product experiment. The forward and adjoint actions use one matrix. -/
structure Comparison (D : Device) (n : ℕ) (t : Leg → ℝ) (m s : ℝ) where
  x : D.In
  w : D.In
  O : D.Obs
  z : Leg → D.Out
  unit : ‖w‖ = 1
  fwd : D.ev O x = z main + z leak - z back - z cross
  rev : D.ev Oᴴ x = z cancel + z displaced - z last
  leak_zero : ⟪D.ev 1 w,z leak⟫_ℂ = 0
  back_zero : ⟪D.ev 1 w,z back⟫_ℂ = 0
  leading : ⟪D.ev 1 w,z main⟫_ℂ = (m : ℂ)
  sq_main : ‖z main‖^2 = s
  bound : ∀ i, 24*‖z i‖ ≤ growth n (t i)

/-- One width works for every subsequently chosen finite bank of dyads.
The threshold for the integer power can depend on the entire bank. -/
theorem comparisons {S : Alphabet} {D : Device} {a k ε : ℝ}
    (P : Transition D) (hd : Uses (parallel S Fixed.alphabet) D)
    (hg : P.Good a k) (ha : 0 < a) (hk : 0 < k) (d θ p : ℝ) (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ {I : Type} [Fintype I] (o : I → Offset) (c : I → ℝ),
      ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∃ E : Device, Uses (parallel S Fixed.alphabet) E ∧
        Nonempty (Comparison E n (fun i => target a k d θ (p^2) i + 2*ε)
          (amplitude (ratio w) θ p n o (weights (ratio w) θ p n c))
          (square o (weights (ratio w) θ p n c))) := by
  obtain ⟨w,hw,hwit⟩ := choose_scale a k d θ p hε
  refine ⟨w,hw,?_⟩
  intro I _ o c
  let M := ∑ j, 2*|c j|
  filter_upwards [hwit o, growth_absorb hε (24*M)] with n h hM
  obtain ⟨hn,hc⟩ := h
  obtain ⟨E,Q,he,hq⟩ := grouped P hd hg ha hk n hn
  obtain ⟨A,hh,⟨B⟩⟩ := bank S hw θ p hn o
  let l := transfer θ p d
  let C := weights (ratio w) θ p n c
  obtain ⟨hl,hb⟩ := B.vanishing Q l C
  refine ⟨hn,A.prod E,hh.prod he,⟨⟨Q.source (D := A) B.u B.v n l,Q.goal (D := A) B.ref,
    B.obs Q l C,B.terms Q l C,Q.goal_unit B.ref_unit,B.expansion Q l C,
    B.reverse_expansion Q l C,hl,hb,B.leading_ip Q l C,B.leading_sq Q l C,?_⟩⟩⟩
  intro i
  let t := target a k d θ (p^2) i
  have hnorm : ‖B.terms Q l C i‖ ≤ M * growth n (t + ε) := by
    unfold Bank.terms M
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    exact (B.scaled_estimate Q c (d := d) hq j i).trans
      (mul_le_mul_of_nonneg_left (growth_mono n (hc j i).le) (by positivity))
  rw [growth_zero,mul_one] at hM
  refine (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0:ℝ) ≤ 24)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hM (growth_pos _ _).le).trans_eq ?_
  rw [← growth_add,show ε + (t + ε) = t + 2*ε by ring]

end GaussianActivation
end
