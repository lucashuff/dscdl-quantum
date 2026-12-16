module

public import GaussianActivation.PrivateCode

@[expose] public section
noncomputable section
namespace GaussianActivation.Private
open Matrix Variance Variance.Channel Filter
open scoped ComplexOrder

theorem no_code {D : Device} {t : Bool} (h : D.Extend t)
    {n : ℕ} {r : ℝ} (hn : 0 < n) (hr : 0 < r) : ¬Sends D n r (1/8) := by
  rintro ⟨d,a,U,M,_,hd,hu,hm,hsum,hc,hs⟩
  have hd' : 1 < d := by
    have hp : 0 < Real.log (d:ℝ) := lt_of_lt_of_le
      (mul_pos (by positivity) (Real.log_pos (by norm_num))) hd
    by_contra! h'
    exact hp.not_ge (Real.log_nonpos (by positivity) (by exact_mod_cast h'))
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d from hd')
  have htest := hs (fun i => pull D.K (M i)) (fun i => simulate h (hm i))
  have hnorm (j : Fin d) : ∑ i, chance U j (pull D.K (M i)) = 1 := by
    unfold chance
    rw [← Complex.re_sum,← Matrix.sum_apply,← map_sum,← map_sum,hsum,pull_one D.K D.tp,
      pull_one U hu,Matrix.one_apply_eq,Complex.one_re]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at htest
  rw [Finset.sum_comm (f := fun i j => chance U j (pull D.K (M i)))] at htest
  simp only [hnorm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at htest
  unfold Correct at hc
  nlinarith only [htest,mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ d),
    mul_le_mul_of_nonneg_left hd2 (by positivity : (0:ℝ) ≤ d),hd2]

theorem zero {S : Alphabet} {t : Bool}
    (h : ∀ D c, S D c → D.Extend t) : ¬Free S := by
  have all (D b c) (hd : Circuit S D b c) : D.Extend t := by
    induction hd with
    | one hD => exact h _ _ hD
    | tensor _ _ ih ik => exact ih.prod ik
    | reps n _ ih => exact ih.power n
  rintro ⟨r,hr,hc⟩
  obtain ⟨n,hn,D,b,c,hd,_,hs⟩ :=
    ((eventually_gt_atTop 0).and (hc (1/8) (by norm_num))).exists
  exact no_code (all _ _ _ hd) hn hr hs

theorem private_of_quantum {S : Alphabet} {E : ℝ} (h : GaussianActivation.Positive S E) :
    Positive S E := by
  obtain ⟨r,hr,hh⟩ := h
  refine ⟨r,hr,fun ε he => ?_⟩
  let δ := min (ε/4) (ε^2/64)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hh δ hd] with n hn
  obtain ⟨D,b,c,hb,hc,he',hs⟩ := hn
  exact ⟨D,b,c,hb,hc,he',from_worst he hd.le (min_le_left _ _) (min_le_right _ _) hs⟩

theorem parallel_extension {S T : Alphabet} {t : Bool}
    (h : ∀ D c, S D c → D.Extend t) (k : ∀ D c, T D c → D.Extend t) :
    ∀ D c, parallel S T D c → D.Extend t := by
  rintro D c (hs|ht|⟨E,F,d,e,rfl,rfl,hs,ht⟩)
  · exact h _ _ hs
  · exact k _ _ ht
  · exact (h _ _ hs).prod (k _ _ ht)

end GaussianActivation.Private

namespace GaussianActivation

theorem Gaussian.private_zero {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (h : N.CP) (ht : N.PPT) : ¬Private.Free N.alphabet :=
  Private.zero (N.transpose_extension h ht)

theorem Phase.private_zero {τ y : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) :
    ¬Private.Free (phase τ y).alphabet := Private.zero (Phase.extension ht hy)

theorem Gaussian.private_activate {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (N : Gaussian A B)
    (h : N.CP) (ht : ¬N.PPT) {E : ℝ} (he : 0 < E) :
    Private.Positive N.withHelper E :=
  Private.private_of_quantum (N.activate h ht he)

end GaussianActivation
end
