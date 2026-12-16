module

public import GaussianActivation.Normalized

@[expose] public section
noncomputable section

namespace GaussianActivation.Excitation
open Matrix Filter Topology
open scoped InnerProductSpace ComplexConjugate
variable {D : Device} (P : Transition D)

lemma bb_bound (L : D.Obs) : ‖bb P L‖^2 ≤ g P L := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (D.ev 1 P.w) (D.ev L P.u)
  rw [Device.ev_unit,P.other,one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma limit_err (i : ℕ) : errAt P i 0 = g P P.F + i*‖bb P P.F‖^2 := by
  cases i with
  | zero => simp [errAt,sqAt]
  | succ i =>
    simp only [errAt,sqAt,h2,show aa P P.F = 1 from P.jump,norm_one,link,Nat.cast_succ,
      mul_zero,sub_zero,mul_one]
    rw [mul_assoc 2,← pow_two,Real.sq_sqrt (by positivity)]
    ring

lemma limit_adj (i : ℕ) : sqAt P P.Fᴴ i 0 =
    g P P.Fᴴ + i*(‖bb P P.F‖^2 + ‖bb P P.Fᴴ‖^2) := by
  have h : ‖aa P P.Fᴴ‖ = ‖bb P P.F‖ := by
    rw [aa,Device.ev_star,Complex.norm_conj,bb]
  simp [sqAt,h2,h]

def loss (J : ℕ) := 4*((J:ℝ)+1)

lemma loss_pos (J : ℕ) : 0 < loss J := by unfold loss; positivity

variable {a k : ℝ} {J i : ℕ}

theorem err_margin (hg : P.Good a k) (hi : i ≤ J) :
    errAt P i 0 < loss J * Real.exp (-a) := by
  rw [limit_err]
  have hb : g P P.F ≤ Real.exp (-a) := hg.1
  have hc := mul_le_mul_of_nonneg_left ((bb_bound P _).trans hb) (Nat.cast_nonneg (α := ℝ) i)
  have hd := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Real.exp_pos (-a)).le
  unfold loss
  nlinarith only [hb,hc,hd,Real.exp_pos (-a),mul_nonneg (Nat.cast_nonneg (α := ℝ) J)
    (Real.exp_pos (-a)).le]

theorem rev_margin (ha : 0 < a) (hk : 0 < k) (hg : P.Good a k) (hi : i ≤ J) :
    sqAt P P.Fᴴ i 0 < loss J * Real.exp k := by
  rw [limit_adj]
  have hb : g P P.Fᴴ ≤ Real.exp k := hg.2
  have ht := ((bb_bound P P.F).trans hg.1).trans
    (Real.exp_le_exp.mpr (show -a ≤ k by linarith))
  have hc := mul_le_mul_of_nonneg_left (add_le_add ht ((bb_bound P _).trans hb))
    (Nat.cast_nonneg (α := ℝ) i)
  have hd := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Real.exp_pos k).le
  unfold loss
  nlinarith only [hb,hc,hd,Real.exp_pos k,mul_nonneg (Nat.cast_nonneg (α := ℝ) J)
    (Real.exp_pos k).le]

theorem eventual_level (ha : 0 < a) (hk : 0 < k) (hg : P.Good a k) (hi : i ≤ J) :
    ∀ᶠ m : ℕ in atTop, errAt P i (m:ℝ)⁻¹ ≤ loss J * Real.exp (-a) ∧
      sqAt P P.Fᴴ i (m:ℝ)⁻¹ ≤ loss J * Real.exp k := by
  have h : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have h₁ : Continuous (errAt P i) := by
    change Continuous (fun x => errAt P i x)
    cases i <;> simp only [errAt,sqAt,link] <;> fun_prop
  have h₂ : Continuous (sqAt P P.Fᴴ i) := by unfold sqAt; fun_prop
  filter_upwards [((h₁.tendsto 0).comp h).eventually (gt_mem_nhds (err_margin P hg hi)),
    ((h₂.tendsto 0).comp h).eventually (gt_mem_nhds (rev_margin P ha hk hg hi))] with m hm hn
  exact ⟨le_of_lt hm,le_of_lt hn⟩

/-- The normalizations and inequalities that enter the packet argument.
    Only a finite initial segment of Z is used. -/
structure Ladder (E : Device) (J : ℕ) (a k : ℝ) where
  Z : ℕ → E.In
  T : E.Obs
  unit : ∀ i ≤ J, ‖Z i‖ = 1
  orth : ∀ i j, i ≠ j → ⟪Z i,Z j⟫_ℂ = 0
  ground : ‖E.ev T (Z 0)‖^2 ≤ Real.exp (-a)
  fwd : ∀ i ≤ J, ‖E.ev T (Z i) - lead E Z i‖^2 ≤ loss J * Real.exp (-a)
  rev : ∀ i ≤ J, ‖E.ev Tᴴ (Z i)‖^2 ≤ loss J * Real.exp k

theorem grouped (ha : 0 < a) (hk : 0 < k) (hg : P.Good a k) (J : ℕ) :
    ∃ m > J, Nonempty (Ladder (layer P m).E J a k) := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ i : Fin (J+1),
      errAt P i (m:ℝ)⁻¹ ≤ loss J * Real.exp (-a) ∧
      sqAt P P.Fᴴ i (m:ℝ)⁻¹ ≤ loss J * Real.exp k := by
    rw [eventually_all]
    exact fun i => eventual_level P ha hk hg (Nat.le_of_lt_succ i.isLt)
  obtain ⟨m,hm,hs⟩ := ((eventually_gt_atTop J).and h).exists
  have hm' : 0 < m := by omega
  refine ⟨m,hm,⟨⟨vector P m,test P P.F m,fun i hi => unit P m i (by omega),distinct P m,
    ?_,?_,?_⟩⟩⟩
  · rw [normalized_sq P _ P.center _ _ hm' (Nat.zero_le _)]
    simpa [sqAt,g] using hg.1
  · intro i hi
    rw [normalized_err P _ _ hm' (by omega)]
    exact (hs ⟨i,by omega⟩).1
  · intro i hi
    rw [adjoint_test,normalized_sq P _ P.rev_center _ _ hm' (by omega)]
    exact (hs ⟨i,by omega⟩).2

theorem many {S : Alphabet} (h : Uses S D) (ha : 0 < a) (hk : 0 < k)
    (hg : P.Good a k) (J n : ℕ) (hn : 0 < n) :
    ∃ E : Device, Uses S E ∧ Nonempty (Ladder E J (n*a) (n*k)) := by
  obtain ⟨E,Q,hE,hQ⟩ := copy_transition P h hg n hn
  obtain ⟨m,hm,hL⟩ := grouped Q (mul_pos (by positivity) ha) (mul_pos (by positivity) hk) hQ J
  exact ⟨_,uses Q hE (show 0 < m by omega),hL⟩

namespace Ladder
variable {n : ℕ} (A : Ladder D J (n*a) (n*k))

lemma scale_bound {H : Type} [NormedAddCommGroup H] {v : H} {r : ℝ}
    (h : ‖v‖^2 ≤ loss J * Real.exp (n*r)) :
    ‖v‖ ≤ Real.sqrt (loss J) * growth n r := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (growth_pos _ _).le),
    mul_pow,Real.sq_sqrt (loss_pos _).le,growth_sq]
  exact h

lemma forward (hi : i ≤ J) : ‖D.ev A.T (A.Z i) - lead D A.Z i‖ ≤
    Real.sqrt (loss J) * growth n (-a) := by
  apply scale_bound
  rw [mul_neg]
  exact A.fwd i hi

lemma reverse (hi : i ≤ J) : ‖D.ev A.Tᴴ (A.Z i)‖ ≤
    Real.sqrt (loss J) * growth n k := scale_bound (A.rev i hi)

lemma overlap (hi : i ≤ J) :
    ‖⟪D.ev 1 (A.Z 0),D.ev A.Tᴴ (A.Z i)⟫_ℂ‖ ≤ growth n (-a) := by
  rw [← Device.ev_adjoint,conjTranspose_conjTranspose]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [Device.ev_unit,A.unit i hi,mul_one,← sq_le_sq₀ (norm_nonneg _) (growth_pos _ _).le,
    growth_sq,mul_neg]
  exact A.ground

end Ladder
end GaussianActivation.Excitation
end
