module

public import UnitaryCapacity.PathDerivative
public import UnitaryCapacity.Bloch

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A one-qubit positivity test for the bias bound. We apply the
positive local functional to the difference of the two unnormalized
receiver effects. This avoids normalization of the conditioned signal. -/
namespace UnitaryCapacity.Bias
open Operators PauliData Pauli UnitaryCapacity.Path Walsh FourierBlocks Bloch
open scoped ComplexOrder

theorem response_eq (b : ℝ) (y : Mask) :
    response b y = coordinates (fun i => b*Path.u*χ (oneBit i) y) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have h : axis 0=0 := rfl
    simp [response,coordinates,h,Walsh.zero]
  | succ j => simp [response,coordinates,oneBit]

theorem within (l : Interval) {b : ℝ} (hl : edge (initial l) ≤ b)
    (hr : b ≤ edge (PauliData.terminal l)) :
    0 < b ∧ 3*(b*Path.u)^2 < 1 ∧
      (b*Path.u)^2*(1+k l^2)^2 < (1-k l^2)^2*(1-2*(b*Path.u)^2) := by
  obtain ⟨_,_,_,hx,hm⟩ := margins l
  have hb : 0 < b := lt_of_lt_of_le (by unfold edge; have := (increasing l).1; positivity) hl
  have hu : 0 ≤ Path.u := by norm_num [Path.u]
  have hle := pow_le_pow_left₀ (mul_nonneg hb.le hu) (mul_le_mul_of_nonneg_right hr hu) 2
  exact ⟨hb,by linarith,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
    (hm.trans_le (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)))⟩

theorem response_pd (l : Interval) {b : ℝ} (hl : edge (initial l) ≤ b)
    (hr : b ≤ edge (PauliData.terminal l)) (y : Mask) :
    (avg P (response b y)).PosDef := by
  rw [response_eq]
  exact test_effect (within l hl hr).2.1 y

def biased (v t : ℝ) (s : Slot) (y : Mask) (i : Slot) : ℝ :=
  (if i=s then -(v*(1+t^2)/(1-t^2)) else v) * χ (oneBit i) y

theorem biased_pd {v t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hm : v^2*(1+t^2)^2 < (1-t^2)^2*(1-2*v^2)) (s : Slot) (y : Mask) :
    (avg P (coordinates (biased v t s y))).PosDef := by
  apply definite
  have ht0 : 0 < 1-t^2 := by nlinarith
  have h : (v*(1+t^2)/(1-t^2))^2 < 1-2*v^2 := by
    rw [div_pow,mul_pow,div_lt_iff₀ (pow_pos ht0 2),mul_comm (1-2*v^2)]
    exact hm
  have he (i : Slot) : biased v t s y i^2 =
      (if i=s then (v*(1+t^2)/(1-t^2))^2-v^2 else 0)+v^2 := by
    rw [biased,mul_pow,pow_two (χ _ _),Walsh.square,mul_one]
    split <;> ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith

theorem compare {b t : ℝ} (ht : 0 < t) (ht' : t < 1) (s : Slot) (y : Mask) (i : Label) :
    response b (turn s y) i - t^2*response b y i =
      (1-t^2)*coordinates (biased (b*Path.u) t s y) i := by
  have ht0 : 0 < 1-t^2 := by nlinarith
  rw [response_eq,response_eq]
  cases i using Fin.cases with
  | zero => simp [coordinates]
  | succ j =>
    simp only [coordinates,Fin.cases_succ,biased,Walsh.flip,hit_axis]
    split
    · field_simp
      ring
    · ring

variable {J : Type} [Fintype J]

omit [Fintype J] in
theorem flip_bias (l : Interval) {b : ℝ} (hl : edge (initial l) ≤ b)
    (hr : b ≤ edge (PauliData.terminal l)) {r : J → Label → ℝ}
    (h : ∀ j w,(avg P w).PosDef → 0 < ∑ i,r j i*w i)
    (j : J) (s : Slot) (y : Mask) :
    k l*Local.test r (response b) j (turn s y) ≤ Local.test r (response b) j y := by
  obtain ⟨ht,ht',_⟩ := margins l
  have hp (z) : 0 < Local.mean r (response b) j z := h j _ (response_pd l hl hr z)
  have hh := mul_pos (show 0 < 1-k l^2 by nlinarith) (h j _
    (biased_pd ht ht' (within l hl hr).2.2 s y))
  have he : k l^2*Local.mean r (response b) j y ≤ Local.mean r (response b) j (turn s y) := by
    rw [← sub_nonneg]
    apply le_of_lt
    refine hh.trans_eq ?_
    unfold Local.mean
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,← compare ht ht']
    ring
  unfold Local.test
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.sqrt_pos.mpr (hp _)),
    inv_mul_eq_div,le_div_iff₀ (Real.sqrt_pos.mpr (hp _))]
  exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt (hp _).le,Real.sq_sqrt (hp _).le]; exact he)
    (Real.sqrt_nonneg _)

theorem sign_linear (b : ℝ) (s : Slot) (y : Mask) (i : Slot) :
    b*Path.u*χ (oneBit i) y - b*Path.u*χ (oneBit i) (turn s y) =
      if i=s then 2*b*(Path.u*χ (oneBit i) y) else 0 := by
  simp only [Walsh.flip,hit_axis]
  split <;> ring

theorem difference (b : ℝ) (y : Mask) (i : Label) (hb : 0 < b) :
    HasDerivAt (fun t => response t y i)
      ((∑ s,(response b y i-response b (turn s y) i))/(2*b)) b := by
  cases i using Fin.cases with
  | zero =>
    simp only [response_eq,coordinates,Fin.cases_zero,sub_self,Finset.sum_const_zero,
      zero_div]
    exact hasDerivAt_const _ _
  | succ j =>
    simp only [response_eq,coordinates,Fin.cases_succ,sign_linear,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,mul_div_cancel_left₀ _ (by positivity : 2*b ≠ 0)]
    simpa using (((hasDerivAt_id' b).mul_const Path.u).mul_const (χ (oneBit j) y))

omit [Fintype J] in
theorem deriv (l : Interval) {b : ℝ} (hl : edge (initial l) ≤ b)
    (hr : b ≤ edge (PauliData.terminal l)) {r : J → Label → ℝ}
    (h : ∀ j w,(avg P w).PosDef → 0 < ∑ i,r j i*w i)
    (j : J) (y : Mask) :
    let f := fun t => Local.test r (response t) j
    HasDerivAt (fun t => f t y)
      (((∑ s,projection s (f b) y)+Polarized.total (f b) y)/b) b := by
  have hb := (within l hl hr).1
  refine PathDerivative.sqrt_deriv (fun t z => Local.mean r (response t) j z) hb y
    (fun z => h j _ (response_pd l hl hr z)) ?_
  convert! HasDerivAt.fun_sum (u := univ) (fun i _ =>
    (difference b y i hb).const_mul (r j i)) using 1
  unfold Local.mean
  simp only [← mul_div_assoc,← Finset.sum_div,Finset.mul_sum,mul_sub,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

end UnitaryCapacity.Bias

