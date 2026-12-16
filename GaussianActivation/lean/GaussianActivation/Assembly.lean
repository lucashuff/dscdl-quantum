module

public import GaussianActivation.LinearFilters

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Matrix Face Filter Excitation
open scoped InnerProductSpace ComplexConjugate

theorem Collection.bounds {I : Type} [Fintype I] {H : Device} {κ w θ p d a ε : ℝ}
    {n J : ℕ} {o : I → Offset} (B : Collection H κ w θ p d n J o) (c : I → ℝ)
    (hd : 0 < d) (hj : a ≤ ((J:ℝ)+1)*d)
    (hc : ∀ j, ∀ i ≤ J, ∀ t,
      cost κ θ p d (setting κ w) (smallOffset (z κ w) (o j) n) i t < table κ θ p d i t + ε)
    (hm : room J * ∑ j, |c j| ≤ growth n ε) :
    Bounds (B.expand c) n a (rise κ θ p+2*ε) (rise κ θ p-(2*p^2+d)+2*ε)
      (-p^2+d+2*ε) (miss κ θ p+d-a+2*ε) := by
  have h (i : ℕ) (hi : i ≤ J) (t : Face) := B.bound c hi t (fun j => hc j i hi t) hm
  have hp : 0 < 2*p^2+d := by positivity
  constructor
  · simpa only [select,table,Nat.cast_zero,zero_mul,sub_zero] using h 0 (Nat.zero_le _) left
  · intro i hi
    refine (h (i+1) hi left).trans (growth_mono n ?_)
    rw [table,Nat.cast_succ]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hp.le]
  · intro i hi
    refine (h i hi right).trans (growth_mono n ?_)
    rw [table]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hp.le]
  · refine (h J le_rfl leftAdj).trans (growth_mono n ?_)
    rw [table]
    linarith only [hj]
  · intro i hi
    refine (h i hi rightAdj).trans (growth_mono n ?_)
    rw [table]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd.le]

/-- The width is chosen before the finite approximation. Once its
offsets and coefficients are fixed, sufficiently large finite n work.
The grouping construction is performed for that n, not uniformly in n. -/
theorem comparisons {S : Alphabet} {D : Device} {κ a k d ε : ℝ} (hk : 0 < κ)
    (P : Transition D) (hD : Uses (parallel S (alphabet κ)) D) (hg : P.Good a k)
    (ha : 0 < a) (hk' : 0 < k) (hd : 0 < d) (θ p : ℝ) (J : ℕ)
    (hj : a ≤ ((J:ℝ)+1)*d) (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ {I : Type} [Fintype I] (o : I → Offset) (c : I → ℝ),
      ∀ᶠ n : ℕ in atTop, 0 < n ∧
        ∃ E : Device, Uses (parallel S (alphabet κ)) E ∧
          Nonempty (Outcome E n
            (amplitude (z κ w) (angle κ θ) p n o (weights (z κ w) (angle κ θ) p n c))
            (square o (weights (z κ w) (angle κ θ) p n c))
            (rise κ θ p+2*ε) (rise κ θ p-(2*p^2+d)+2*ε)
            (-p^2+d+2*ε+k) (miss κ θ p+d-a+2*ε) (-p^2+d+2*ε-a)) := by
  obtain ⟨w,hw,hwit⟩ := common_width hk θ p d J hε
  refine ⟨w,hw,?_⟩
  intro I _ o c
  filter_upwards [hwit o,growth_absorb hε (room J * ∑ j, |c j|)] with n h hM
  obtain ⟨hn,hc⟩ := h
  rw [growth_zero,mul_one] at hM
  obtain ⟨H,hH,⟨B⟩⟩ := collect S hk hw θ p d hn J o
  obtain ⟨E,hE,⟨A⟩⟩ := many P hD ha hk' hg J n hn
  exact ⟨hn,H.prod E,hH.prod hE,(B.expand c).result A (B.bounds c hd hj hc hM)
    (B.leading _) (B.leading_sq _)⟩

end GaussianActivation.Strength
end
