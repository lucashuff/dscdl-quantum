module

public import GaussianActivationFull.FiniteCompression

@[expose] public section
noncomputable section

namespace GaussianActivation.Truncation
open Matrix Variance.Entropy Real Filter
open scoped ComplexOrder ComplexConjugate InnerProductSpace Topology

variable {A B D I : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D]
    {M N : Mat A}

theorem small_entropy (A : Type) [Fintype A] [DecidableEq A] {ε : ℝ} (h : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {M : Mat A} (hM : M.PosSemidef), tr M < δ → entropy hM.1 < ε := by
  let u := ε / ((Fintype.card A:ℝ) + 1)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨δ,hd,hs⟩ := Metric.continuousAt_iff.mp (continuous_negMulLog.continuousAt (x := 0)) u hu
  refine ⟨min δ 1,lt_min hd one_pos,fun {M} hM ht => ?_⟩
  obtain ⟨ht,h1⟩ := lt_min_iff.mp ht
  refine (diagonal_upper hM h1.le).trans_lt ?_
  have hn (i : A) : 0 ≤ (M i i).re := (Complex.nonneg_iff.mp (show 0 ≤ M i i from hM.diag_nonneg)).1
  have hb (i : A) : negMulLog (M i i).re ≤ u := by
    have hm : (M i i).re < δ := by
      rw [tr_sum] at ht
      exact (Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ i)).trans_lt ht
    have he := hs (x := (M i i).re) (by simpa [Real.dist_eq,abs_of_nonneg (hn i)] using hm)
    rw [Real.dist_eq,negMulLog_zero,sub_zero] at he
    exact (le_abs_self _).trans he.le
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)).trans_lt ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he : u * ((Fintype.card A:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith only [hu,he]

theorem receiver_lower {ε δ : ℝ} (hs : ∀ {L : Mat A} (hL : L.PosSemidef),
    tr L < δ → entropy hL.1 < ε) (hM : M.PosSemidef) {q : A → ℝ}
    (h : (Variance.Entropy.diag q - M).PosSemidef) (hq : ∑ a, q a = 1) (hm : 1 - tr M < δ) :
    (∑ i, negMulLog (q i)) - ε < entropy hM.1 := by
  have hd : tr (Variance.Entropy.diag q - M) < δ := by rwa [tr_sub,diagonal_sum,hq]
  have hu := subadditive h hM
  have he : (Variance.Entropy.diag q).IsHermitian := diag_star _
  rw [Variance.States.entropy_eq _ he (sub_add_cancel _ _),entropy_diag] at hu
  linarith only [hu,hs h hd]

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Matrix Variance.Entropy Real Filter
open scoped ComplexOrder ComplexConjugate InnerProductSpace Topology

variable {A B D I : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D]
    {M N : Mat A}

lemma uniform_tail {J : Type} {p : I → ℝ} (hu : ∀ i, p i ≤ 1) (hp : Summable p)
    (hs : Summable (fun i => negMulLog (p i)))
    {f : Finset J → I → ℝ} (hf : ∀ s i, 0 ≤ f s i) (he : ∀ s i, f s i ≤ p i)
    (hl : ∀ i, Tendsto (fun s => f s i) atTop (𝓝 0)) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ s in atTop, ∀ u : Finset I, ∑ i ∈ u, (negMulLog (f s i) + f s i) < ε := by
  classical
  let F (i : I) := negMulLog (p i) + p i
  let G s (i : I) := negMulLog (f s i) + f s i
  have hF : Summable F := hs.add hp
  have hle (s i) : G s i ≤ F i := cost_mono (hf s i) (he s i) (hu i)
  have hn (s i) : 0 ≤ G s i :=
    add_nonneg (negMulLog_nonneg (hf s i) ((he s i).trans (hu i))) (hf s i)
  obtain ⟨v,hv⟩ := (hF.hasSum.eventually (lt_mem_nhds (sub_lt_self _ h))).exists
  have ht : Tendsto (fun s => ∑ i ∈ v, (F i - G s i)) atTop (𝓝 (∑ i ∈ v, F i)) := by
    apply tendsto_finsetSum
    intro i _
    simpa only [G,Function.comp_apply,negMulLog_zero,add_zero,sub_zero] using
      (tendsto_const_nhds (x := F i)).sub ((continuous_negMulLog.continuousAt.tendsto.comp (hl i)).add (hl i))
  filter_upwards [ht.eventually (lt_mem_nhds hv)] with s hs'
  intro u
  have hm : ∑ i ∈ u, G s i ≤ ∑ i ∈ u ∪ v, G s i :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ => hn s i)
  have hk : ∑ i ∈ v, (F i-G s i) ≤ ∑ i ∈ u ∪ v, (F i-G s i) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      (fun i _ _ => sub_nonneg.mpr (hle s i))
  have hd := hF.sum_le_tsum (u ∪ v) (fun i _ => (hn s i).trans (hle s i))
  change ∑ i ∈ u, G s i < ε
  change (∑' i, F i) - ε < ∑ i ∈ v, (F i-G s i) at hs'
  simp only [Finset.sum_sub_distrib] at hk hs'
  linarith only [hm,hk,hd,hs']

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Matrix Variance.Entropy Real Filter
open scoped ComplexOrder ComplexConjugate InnerProductSpace Topology

variable {A B D I : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D]
    {M N : Mat A}

lemma select {p : I → ℝ} (hn : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    {ε : ℝ} (h : 0 < ε) : ∃ s : Finset I, (∀ i ∈ s, 0 < p i) ∧
    0 < ∑ i ∈ s, p i ∧ ∑ i ∈ s, p i ≤ 1 ∧ 1 - ∑ i ∈ s, p i < ε := by
  classical
  obtain ⟨s,hs⟩ := (hp.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) (lt_min h one_pos)))).exists
  let u := s.filter fun i => 0 < p i
  have he : ∑ i ∈ u, p i = ∑ i ∈ s, p i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    exact fun i hi h' => le_antisymm (not_lt.mp (fun e => h' (Finset.mem_filter.mpr ⟨hi,e⟩))) (hn i)
  refine ⟨u,fun i hi => (Finset.mem_filter.mp hi).2,?_,?_,?_⟩
  · rw [he]
    exact lt_of_le_of_lt (sub_nonneg.mpr (min_le_right _ _)) hs
  · exact (hp.summable.sum_le_tsum u (fun i _ => hn i)).trans_eq hp.tsum_eq
  rw [he]
  exact lt_of_lt_of_le (sub_lt_comm.mp hs) (min_le_left _ _)

end GaussianActivation.Truncation

end
