module

public import GaussianActivation.PPTOverlap

@[expose] public section
noncomputable section

namespace GaussianActivation.Private
open Matrix Variance Variance.Channel
open scoped ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A] {Φ Ψ : Heis A A} {x : ℝ}

lemma branch_bound (x a b c d : ℝ) (ha : a^2+c^2 ≤ 1) (hb : b^2+d^2 ≤ 1) :
    x * (a^2-b^2 - (c^2-d^2)) ≤ x^2 + ((a-b)^2+(c-d)^2) := by
  have hs : (a+b)^2+(c+d)^2 ≤ 4 := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (c-d)]
  nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg x),
    sq_nonneg (x*(a+b)-2*(a-b)),sq_nonneg (x*(c+d)+2*(c-d))]

/-- Use both complementary branches of the binary test. The signed
difference is controlled by a sum of squares on the diagonal amplitudes. -/
lemma binary_pair (hc : Kraus Φ) (h1 : Φ 1 = 1) (hx : 0 ≤ x)
    (h : Binary Φ Ψ) (i j : A) :
    2*x*(prob Ψ i-prob Ψ j) ≤
      x*((1-entry Φ i i)+(1-entry Φ j j)) + x^2 + defect Φ i j := by
  obtain ⟨a,b,_,_,ha,hb,hf⟩ := h.1.separate i j
  obtain ⟨c,d,_,_,hc',hd,hg⟩ := h.2.separate i j
  rw [defect_sub] at hg
  rw [entry_sub] at hc' hd
  have hu (k : A) : entry Φ k k ≤ 1 :=
    (hc.prob_bounds k).2.trans_eq (prob_one h1 k)
  have hh := branch_bound x a b c d (by linarith [hu i]) (by linarith [hu j])
  have hi := (h.bounds h1 i).2.2
  have hj := (h.bounds h1 j).1
  rw [ha,hb,hc',hd] at hh
  linarith only [hh,hf,hg,mul_le_mul_of_nonneg_left hi hx,mul_le_mul_of_nonneg_left hj hx]

lemma total_entry_le (hc : Kraus Φ) (h1 : Φ 1 = 1) :
    ∑ i, entry Φ i i ≤ Fintype.card A := by
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (hc.prob_bounds i).2.trans_eq (prob_one h1 i))

lemma defect_sum (Φ : Heis A A) :
    ∑ i, ∑ j, defect Φ i j =
      2*(Fintype.card A:ℝ)*(∑ i, entry Φ i i) - 2*(∑ i, ∑ j, entry Φ i j) := by
  simp only [defect,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  ring

lemma success_sum [Nonempty A] (hc : Kraus Φ) (h : 1-x^2 ≤ Fe Φ) :
    (Fintype.card A:ℝ)*(1-x^2) ≤ ∑ i, entry Φ i i := by
  have hz := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun j _ => hc.defect_nonneg i j))
  rw [defect_sum] at hz
  change 1-x^2 ≤ (∑ i, ∑ j, entry Φ i j)/(Fintype.card A:ℝ)^2 at h
  rw [le_div_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card A:ℝ))
  linarith only [hz,h]

lemma side_secret [Nonempty A] (hc : Kraus Φ) (h1 : Φ 1 = 1)
    (hx : 0 < x) (hu : x ≤ 1/2) (h : 1-x^2 ≤ Fe Φ)
    (L : A → Mat A) (hL : ∀ i, Side Φ (L i)) :
    ∑ i, ∑ j, ((L i i i).re - (L i j j).re) ≤ (Fintype.card A:ℝ)^2 * (2*x) := by
  let D : ℝ := Fintype.card A
  have hd : 0 < D := by unfold D; positivity
  have hi (i j : A) : 2*x*((L i i i).re - (L i j j).re) ≤
      x*((1-entry Φ i i)+(1-entry Φ j j)) + x^2 + defect Φ i j := by
    obtain ⟨Ψ,hm,he⟩ := hL i
    rw [← he]
    exact binary_pair hc h1 hx.le hm i j
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi i j))
  have hδ := success_sum hc h
  change 1-x^2 ≤ (∑ i, ∑ j, entry Φ i j)/D^2 at h
  rw [le_div_iff₀ (by positivity)] at h
  have hz : ∑ i, ∑ j, defect Φ i j ≤ 2*D^2*x^2 := by
    rw [defect_sum]
    change 2*D*(∑ i, entry Φ i i) - _ ≤ _
    have hv : ∑ i, entry Φ i i ≤ D := total_entry_le hc h1
    linarith only [h,mul_le_mul_of_nonneg_left hv hd.le]
  have he : (∑ i, (1-entry Φ i i)) ≤ D*x^2 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    unfold D
    linarith only [hδ]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.mul_sum] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*x)
  refine hh.trans ?_
  change x*(D*(∑ i, (1-entry Φ i i))+D*(∑ i, (1-entry Φ i i))) + D*(D*x^2) +
    (∑ i, ∑ j, defect Φ i j) ≤ 2*x*(D^2*(2*x))
  linarith only [hz,mul_le_mul_of_nonneg_left he (show 0 ≤ x*D by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ D^2*x^2 by positivity)]

end GaussianActivation.Private
end
