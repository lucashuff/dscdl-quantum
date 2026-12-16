module

public import GaussianActivation.Assembly

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Filter Topology Matrix
open scoped InnerProductSpace

def boost (κ : ℝ) := 1 + 3/(4*κ^2)

lemma boost_gt {κ : ℝ} (hk : 0 < κ) : 1 + 1/(2*κ^2) < boost κ := by
  unfold boost
  field_simp
  linarith

lemma boost_one {κ : ℝ} (hk : 0 < κ) : 1 < boost κ :=
  lt_trans (lt_add_of_pos_right _ (by positivity)) (boost_gt hk)

lemma choose_levels (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ J : ℕ, 0 < J ∧ a < J*d ∧ a ≤ ((J:ℝ)+1)*d := by
  obtain ⟨j,hj⟩ := exists_nat_gt (a/d)
  have h := (div_lt_iff₀ hd).mp hj
  refine ⟨j+1,by omega,?_,?_⟩ <;> rw [Nat.cast_succ] <;> linarith

/-- Use ε = d/2. The total tolerance allocated in the assembly is 2ε. -/
lemma slack {κ k r : ℝ} (hk : 0 < κ) (ht : 0 < k) (hr : 0 < r) :
    ∃ p d : ℝ, 0 < d ∧ (1+κ^2)*p^2 = k+d ∧
      boost κ*r*(rise κ 1 p + 2*(d/2)) < k*r - d - 2*(d/2) := by
  let C (x : ℝ) := boost κ*r*(κ^2*((k+x)/(1+κ^2))+x)+2*x
  have h0 : C 0 < k*r := by
    unfold C boost
    field_simp
    linarith only [show 0 < κ^2*r*k by positivity]
  have hc : Continuous C := by unfold C; fun_prop
  obtain ⟨d,hd,h⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x)
    ((hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually (gt_mem_nhds h0))).exists
  refine ⟨Real.sqrt ((k+d)/(1+κ^2)),d,hd,?_,?_⟩
  · rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  · rw [rise,one_pow,one_mul,Real.sq_sqrt (by positivity)]
    unfold C at h
    linarith only [h]

/-- Finite strict improvement with the same auxiliary channel throughout. -/
theorem improve_ratio {S : Alphabet} {κ r : ℝ} (hk : 0 < κ) (hr : 0 < r)
    (h : Attains (parallel S (alphabet κ)) r) :
    Attains (parallel S (alphabet κ)) (boost κ*r) := by
  obtain ⟨D,P,k,hD,ht,hg⟩ := h
  obtain ⟨p,d,hd,hp,hsl⟩ := slack hk ht hr
  let f := rise κ 1 p + 2*(d/2)
  let b := miss κ 1 p + d - k*r + 2*(d/2)
  let e := -p^2 + d + 2*(d/2) - k*r
  have hf : 0 < f := by unfold f rise; positivity
  have hb' : b < -(boost κ*r*f) := by
    have h0 : miss κ 1 p = 0 := by simp [miss]
    unfold b f
    rw [h0]
    linarith only [hsl]
  have hb := hb'.trans (neg_neg_of_pos
    (mul_pos (mul_pos (zero_lt_one.trans (boost_one hk)) hr) hf))
  have he : e < 0 := by
    unfold e
    unfold b miss at hb
    simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul] at hb
    linarith only [hb,sq_nonneg p]
  obtain ⟨J,_,_,hj⟩ := choose_levels (k*r) hd
  obtain ⟨w,hw,hwit⟩ := comparisons hk P hD hg (mul_pos ht hr) ht hd 1 p J hj
    (by positivity : 0 < d/2)
  obtain ⟨hz,hu⟩ := z_range hk hw
  have hl := hwit (fun _ : Unit => 0) (fun _ => (Fixed.q0 (z κ w))⁻¹)
  obtain ⟨n,⟨hn,E,hE,⟨R⟩⟩,hbn,hen⟩ := (hl.and
    ((growth_small hb (by norm_num : (0:ℝ) < 1/4)).and
      (growth_small he (by norm_num : (0:ℝ) < 1/4)))).exists
  obtain ⟨Q,hQ,hQ'⟩ := R.improve (overlap_one hz hu _ _ _)
    (by linarith only [hd,sq_nonneg p])
    (by unfold rise; rw [one_pow,one_mul]; linarith only [hp]) hbn hen
  refine ⟨E,Q,n*f,hE,mul_pos (by positivity) hf,?_,?_⟩
  · refine (pow_le_pow_left₀ (norm_nonneg _) hQ 2).trans ?_
    rw [growth_sq,Real.exp_le_exp]
    convert (mul_le_mul_of_nonneg_left hb'.le (Nat.cast_nonneg (α := ℝ) n)) using 1
    ring
  · exact (pow_le_pow_left₀ (norm_nonneg _) hQ' 2).trans_eq (growth_sq _ _)

/-- Only finitely many transitions need be improved before the terminal
comparison becomes possible. -/
theorem iterate {S : Alphabet} {κ : ℝ} (hk : 0 < κ)
    (h : ∃ r, 0 < r ∧ Attains (parallel S (alphabet κ)) r) :
    ∃ (D : Device) (Q : Transition D) (a k : ℝ), Uses (parallel S (alphabet κ)) D ∧
      0 < a ∧ 0 < k ∧ κ^2*k < a ∧ Q.Good a k := by
  obtain ⟨r,hr,h⟩ := h
  have hb := zero_lt_one.trans (boost_one hk)
  have steps (i : ℕ) : Attains (parallel S (alphabet κ)) (boost κ^i*r) := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact improve_ratio hk (by positivity) ih
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (κ^2/r) (boost_one hk)
  obtain ⟨D,Q,k,hD,hk',hg⟩ := steps i
  refine ⟨D,Q,_,k,hD,by positivity,hk',?_,hg⟩
  rw [mul_comm (κ^2)]
  exact mul_lt_mul_of_pos_left ((div_lt_iff₀ hr).mp hi) hk'

end GaussianActivation.Strength
end
