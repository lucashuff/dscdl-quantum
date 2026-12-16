module

public import GaussianActivation.Improvement

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Filter Matrix
open scoped InnerProductSpace

lemma terminal_choice {κ k a : ℝ} (hk : 0 < k) (hm : κ^2*k < a) :
    ∃ d p : ℝ, 0 < d ∧ k+d < p^2 ∧ κ^2*p^2 < a-d ∧
        rise κ 0 p - (2*p^2+d) + 2*(d/4) < 0 ∧
        -p^2+d+2*(d/4)+k < 0 ∧ miss κ 0 p+d-a+2*(d/4) < 0 ∧
        -p^2+d+2*(d/4)-a < 0 := by
  let d := (a-κ^2*k)/(4*(1+κ^2))
  have hd : 0 < d := div_pos (sub_pos.mpr hm) (by positivity)
  have he : d*(4*(1+κ^2)) = a-κ^2*k := div_mul_cancel₀ _ (by positivity)
  have hp : 0 < κ^2*d + d := by positivity
  have ha : 0 < a := lt_of_le_of_lt (by positivity) hm
  refine ⟨d,Real.sqrt (k+2*d),hd,?_⟩
  simp only [Real.sq_sqrt (by positivity : 0 ≤ k+2*d),rise,miss,zero_pow (by decide : 2 ≠ 0),
    zero_mul,sub_zero,one_pow,one_mul]
  have ht : 0 ≤ κ^2*d := by positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- In the final step, choose the width, then the real dyad sum,
and only then n and its grouping. All comparisons are strict at the
chosen finite values. -/
theorem terminal {S : Alphabet} {D : Device} {κ a k : ℝ} (hk : 0 < κ)
    (P : Transition D) (hD : Uses (parallel S (alphabet κ)) D) (ha : 0 < a)
    (ht : 0 < k) (hm : κ^2*k < a) (hg : P.Good a k) :
    ∃ (E : Device) (x w : E.In) (O : E.Obs), Uses (parallel S (alphabet κ)) E ∧
      E.Strict x w O := by
  obtain ⟨d,p,hd,_,_,hl,hc,hb,ho⟩ := terminal_choice ht hm
  obtain ⟨J,_,_,hj⟩ := choose_levels a hd
  obtain ⟨w,hw,hwit⟩ := comparisons hk P hD hg ha ht hd 0 p J hj (by positivity : 0 < d/4)
  obtain ⟨hz,hu⟩ := z_range hk hw
  obtain ⟨I,inst,o,c,hip,hs⟩ := Fock.approximation _ hz hu
  have hδ : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨n,⟨_,E,he,⟨R⟩⟩,h1,h2,h3,h4⟩ := ((hwit o c).and
    ((growth_small hl hδ).and ((growth_small hc hδ).and
      ((growth_small hb hδ).and (growth_small ho hδ))))).exists
  simp only [show angle κ 0 = 0 by simp [angle],terminal_weights,amplitude,near_zero] at R
  exact ⟨E,R.x,R.w,R.O,he,R.finish hip hs h1 h2 h3 h4⟩

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

theorem witness {κ : ℝ} (hk : 0 < κ) (N : Gaussian A B) (h : N.CP) (ht : ¬N.PPT) :
    ∃ (D : Device) (x w : D.In) (O : D.Obs), Uses (parallel N.alphabet (alphabet κ)) D ∧
      D.Strict x w O := by
  obtain ⟨D,Q,a,k,hD,ha,hk',hm,hg⟩ := iterate hk (N.seed h ht (alphabet κ))
  exact terminal hk Q hD ha hk' hm hg

theorem finite_code {κ E : ℝ} (hk : 0 < κ) (N : Gaussian A B) (h : N.CP) (ht : ¬N.PPT)
    (he : 0 < E) : Positive (parallel N.alphabet (alphabet κ)) E := by
  obtain ⟨D,x,w,O,hd,hs⟩ := witness hk N h ht
  exact strict_positive hd hs he

end GaussianActivation.Strength
end
