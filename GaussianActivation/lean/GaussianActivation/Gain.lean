module

public import GaussianActivation.Combination

@[expose] public section
noncomputable section
namespace GaussianActivation
open Matrix Leg Filter
open scoped InnerProductSpace ComplexConjugate

namespace Comparison
variable {D : Device} {n : ℕ} {t : Leg → ℝ} {m s : ℝ} (R : Comparison D n t m s)

lemma norm_fwd : ‖D.ev R.O R.x‖ ≤ ‖R.z main‖ + ‖R.z leak‖ + ‖R.z back‖ + ‖R.z cross‖ := by
  rw [R.fwd]
  exact (norm_sub_le _ _).trans (add_le_add_left
    ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)

lemma norm_rev : ‖D.ev R.Oᴴ R.x‖ ≤ ‖R.z cancel‖ + ‖R.z displaced‖ + ‖R.z last‖ := by
  rw [R.rev]
  exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

lemma transition : m - ‖R.z cross‖ ≤ ‖⟪D.ev 1 R.w,D.ev R.O R.x⟫_ℂ‖ := by
  rw [R.fwd,inner_sub_right,inner_sub_right,inner_add_right,R.leak_zero,R.back_zero,
    add_zero,sub_zero,R.leading]
  have hi := norm_inner_le_norm (𝕜 := ℂ) (D.ev 1 R.w) (R.z cross)
  rw [Device.ev_unit,R.unit,one_mul] at hi
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact sub_le_sub (le_abs_self _) hi

lemma ceiling {i : Leg} {b : ℝ} (ht : t i ≤ b) : 24*‖R.z i‖ ≤ growth n b :=
  (R.bound i).trans (growth_mono n ht)

include R in
theorem gain {f b : ℝ} (hm : m = 1) (hx : growth n (t cross) ≤ 1/4)
    (hb : growth n b ≤ 1/4)
    (h₁ : t main ≤ f) (h₂ : t leak ≤ f) (h₃ : t back ≤ f) (h₄ : t cross ≤ f)
    (h₅ : t cancel ≤ b) (h₆ : t displaced ≤ b) (h₇ : t last ≤ b) :
    ∃ Q : Transition D, ‖D.ev Q.F Q.u‖ ≤ growth n b ∧ ‖D.ev Q.Fᴴ Q.u‖ ≤ growth n f := by
  have hfwd : 2*‖D.ev R.O R.x‖ ≤ growth n f := by
    linarith only [R.norm_fwd,R.ceiling h₁,R.ceiling h₂,R.ceiling h₃,R.ceiling h₄,growth_pos n f]
  have hrev : 2*‖D.ev R.Oᴴ R.x‖ ≤ growth n b := by
    linarith only [R.norm_rev,R.ceiling h₅,R.ceiling h₆,R.ceiling h₇,growth_pos n b]
  exact Transition.amplify R.unit (by linarith only [hm,R.transition,R.bound cross,hx])
    (by linarith only [hb,hrev]) hrev hfwd

theorem terminal (hm : 19/20 ≤ m) (hs : s ≤ (21/20)^2)
    (h : ∀ i, i ≠ main → growth n (t i) ≤ 1/4) : D.Strict R.x R.w R.O := by
  have hmain : ‖R.z main‖ ≤ 21/20 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 21/20)).mp (R.sq_main.le.trans hs)
  have he : ∀ i, i ≠ main → 24*‖R.z i‖ ≤ 1/4 := fun i hi => (R.bound i).trans (h i hi)
  refine ⟨R.unit,strict_test ?_ (norm_nonneg _) ?_ (norm_nonneg _) ?_⟩
  · linarith only [hm,R.transition,he cross (by decide)]
  · linarith only [R.norm_fwd,hmain,he leak (by decide),he back (by decide),he cross (by decide)]
  · linarith only [R.norm_rev,he cancel (by decide),he displaced (by decide),he last (by decide)]

end Comparison

lemma overlap_one {z : ℝ} (hz : 0 < z) (hu : z < 1) (θ p : ℝ) (n : ℕ) :
    amplitude z θ p n (fun _ : Unit => 0) (weights z θ p n (fun _ => (Fixed.q0 z)⁻¹)) = 1 := by
  have hq : 0 < Fixed.q0 z := sq_gap hz hu
  rw [amplitude,Fintype.sum_unique,hit_zero hz hu,weights,growth_neg]
  have hg := growth_pos n (normal z θ p)
  field_simp

end GaussianActivation

namespace GaussianActivation
open Matrix Leg Filter
open scoped InnerProductSpace ComplexConjugate

/-- The new centered transition has twice the old ratio. The main term
is normalized by its overlap, not by the norm of the large source. -/
theorem double_ratio {S : Alphabet} (r : ℝ) (hr : 0 < r) (hu : r ≤ 1/2)
    (h : Attains (parallel S Fixed.alphabet) r) :
    Attains (parallel S Fixed.alphabet) (2*r) := by
  obtain ⟨D,P,k,hd,hk,hg⟩ := h
  let p := Real.sqrt (k+k*r/2)
  have hp : p^2 = k+k*r/2 := Real.sq_sqrt (by positivity)
  obtain ⟨η,ε,hε,hpos,hf,hb,hx⟩ := normalized_step hk hr hu
  let f := forward k r + η
  let b := -(2*r*f)
  have hneg : b < 0 := neg_neg_of_pos (mul_pos (by positivity) hpos)
  obtain ⟨w,hw,hwit⟩ := comparisons P hd hg (mul_pos hk hr) hk (k*r/2) (1-r) p hε
  obtain ⟨hz,hz'⟩ := ratio_range hw
  have hc := hwit (fun _ : Unit => 0) (fun _ => (Fixed.q0 (ratio w))⁻¹)
  obtain ⟨n,⟨hn,E,he,⟨R⟩⟩,hcx,hcb⟩ := (hc.and
    ((growth_small hx (by norm_num : (0:ℝ) < 1/4)).and
      (growth_small hneg (by norm_num : (0:ℝ) < 1/4)))).exists
  rw [hp] at R
  obtain ⟨h1,h2,h3,h4,_,h5,h6,h7⟩ := gain_ceilings hk hr hu
  obtain ⟨Q,hq,hq'⟩ := R.gain (f := f) (b := b) (overlap_one hz hz' _ _ _) hcx hcb
    ((add_le_add_left h1 _).trans hf.le) ((add_le_add_left h2 _).trans hf.le)
    ((add_le_add_left h3 _).trans hf.le) ((add_le_add_left h4 _).trans hf.le)
    ((add_le_add_left h5 _).trans hb.le) ((add_le_add_left h6 _).trans hb.le)
    ((add_le_add_left h7 _).trans hb.le)
  refine ⟨E,Q,n*f,he,mul_pos (by positivity) hpos,?_,?_⟩
  · refine (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans_eq ?_
    rw [growth_sq,show (n:ℝ)*b = -(n*f*(2*r)) by unfold b; ring]
  · exact (pow_le_pow_left₀ (norm_nonneg _) hq' 2).trans_eq (growth_sq _ _)

theorem reach_terminal {S : Alphabet}
    (h : ∃ r, 0 < r ∧ Attains (parallel S Fixed.alphabet) r) :
    ∃ (D : Device) (P : Transition D) (a : ℝ), Uses (parallel S Fixed.alphabet) D ∧
      0 < a ∧ P.Good a a := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨D,P,a,hd,ha,hg⟩ := reach_one _ r hr h lower_ratio double_ratio
  rw [mul_one] at hg
  exact ⟨D,P,a,hd,ha,hg⟩

lemma terminal_weights {I : Type} (z p : ℝ) (n : ℕ) (c : I → ℝ) :
    weights z 0 p n c = c := by
  funext j
  simp [weights,normal,sampleX,aim,sq]

/-- Evaluate the last comparison with a fixed finite coherent expansion
at the previously selected width. All six errors decay. -/
theorem terminal_test {S : Alphabet} {D : Device} {a : ℝ}
    (P : Transition D) (hd : Uses (parallel S Fixed.alphabet) D)
    (ha : 0 < a) (hg : P.Good a a)
    (approximation : ∀ z : ℝ, 0 < z → z < 1 →
      ∃ (I : Type) (_ : Fintype I) (o : I → Offset) (c : I → ℝ),
        19/20 ≤ ∑ i, c i * hit z (o i) ∧ square o c ≤ (21/20)^2) :
    ∃ (E : Device) (x w : E.In) (O : E.Obs), Uses (parallel S Fixed.alphabet) E ∧
      E.Strict x w O := by
  let p := Real.sqrt (7*a/4)
  have hp : p^2 = 7*a/4 := Real.sq_sqrt (by positivity)
  have hneg : -a/16 + 2*(a/64) < 0 := by linarith
  obtain ⟨w,hw,hwit⟩ := comparisons P hd hg ha ha (a/2) 0 p (by positivity : 0 < a/64)
  obtain ⟨hz,hu⟩ := ratio_range hw
  obtain ⟨I,inst,o,c,hm,hs⟩ := approximation _ hz hu
  obtain ⟨n,⟨_,E,he,⟨R⟩⟩,hn⟩ := ((hwit o c).and
    (growth_small hneg (by norm_num : (0:ℝ) < 1/4))).exists
  simp only [hp,terminal_weights,amplitude,near_zero] at R
  refine ⟨E,R.x,R.w,R.O,he,R.terminal hm hs ?_⟩
  intro i hi
  exact (growth_mono n (add_le_add_left ((end_ceilings ha).2 i hi) _)).trans hn

end GaussianActivation
end
