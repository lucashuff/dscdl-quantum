module
public import FTQCParallel.Outputs.Metric

/-! Attainment by the positive spectral projection, and normalization
for arbitrary successful mixtures. -/
@[expose] public section
noncomputable section
namespace FTQC.Outputs
open Matrix Finset
open scoped Classical BigOperators ComplexConjugate ComplexOrder
variable {W B H X Y : Type} [Fintype W] [Fintype B] [Fintype H] [Fintype X] [Fintype Y]
  {ρ σ : Mat W} {ε : ℝ}

theorem trace_mix (u : B → W → H → ℂ) (pos : 0 < ∑ i, weight (u i)) : (mix u).trace = 1 := by
  rw [mix, Matrix.trace_smul, Matrix.trace_sum,smul_eq_mul]
  simp only [trace_density, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    inv_mul_cancel₀ pos.ne', Complex.ofReal_one]

theorem mixed_prob [DecidableEq W] [Nonempty X] (e : X × Y ↪ W)
    (psd : ρ.PosSemidef) (one : ρ.trace = 1) :
    ∃ v : Capacity.Vec X Y (W × Bool), ∀ (f : X → Y) (ε : ℝ),
      Close ρ (pure (graph e f)) ε → 1-ε ≤ Capacity.prob f v := by
  obtain ⟨u,w,rfl⟩ := purify psd one
  exact ⟨project e u, fun f _ => close_prob e f u w⟩

theorem expect_left_sum (s : Finset W) (A : W → Mat W) :
    expect (∑ i ∈ s, A i) ρ = ∑ i ∈ s, expect (A i) ρ := by
  simp only [expect,Matrix.sum_apply,sum_mul,← Complex.re_sum]
  congr 1
  conv_lhs => enter [2,p]; rw [sum_comm]
  rw [sum_comm]

variable [DecidableEq W]

def spectralProjection (U : Matrix.unitaryGroup W ℂ) (s : Finset W) : Mat W :=
  ∑ i ∈ s, pure (fun p => U p i)

theorem spectral_effect (U : Matrix.unitaryGroup W ℂ) (s : Finset W) :
    Effect (spectralProjection U s) := by
  have all : spectralProjection U univ = 1 := by
    refine Eq.trans ?_ (Unitary.coe_mul_star_self U)
    ext p q
    simp only [spectralProjection,Matrix.sum_apply,pure,of_apply,Matrix.mul_apply]
    rfl
  intro v
  have h : expect (1 : Mat W) (pure v) = energy v := by
    simp [expect,Matrix.one_apply,ite_mul,pure,Complex.mul_conj, Complex.normSq_eq_norm_sq,energy,-Complex.ofReal_pow]
  rw [← h,← all,spectralProjection,spectralProjection,expect_left_sum,expect_left_sum]
  exact ⟨sum_nonneg fun _ _ => (pure_effect _ (column_one U _) v).1,
    sum_le_univ_sum_of_nonneg fun i => (pure_effect _ (column_one U i) v).1⟩

theorem spectral_outcome (U : Matrix.unitaryGroup W ℂ) (s : Finset W) (j : W) :
    expect (spectralProjection U s) (pure (fun p => U p j)) = if j ∈ s then 1 else 0 := by
  have ortho (i : W) : (∑ p, conj (U p i) * U p j) = if i = j then 1 else 0 := by
    simpa only [star_eq_conjTranspose,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
      Matrix.one_apply] using congrArg (fun A : Mat W => A i j) (Unitary.coe_star_mul_self U)
  rw [spectralProjection,expect_left_sum]
  simp [expect_pure,ortho,apply_ite norm,ite_pow]

theorem close_iff_trace (h : (ρ - σ).IsHermitian) (eq : ρ.trace = σ.trace) :
    Close ρ σ ε ↔ halfTrace h ≤ ε := by
  refine ⟨fun close => ?_,trace_to_close h eq⟩
  let s := univ.filter fun i => 0 ≤ h.eigenvalues i
  have z : ∑ i, h.eigenvalues i = 0 := by
    have q := h.trace_eq_sum_eigenvalues
    rw [Matrix.trace_sub,eq,sub_self] at q
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero]
    exact q.symm
  have k := (abs_le.mp (close _ (spectral_effect h.eigenvectorUnitary s))).2
  rw [← expect_sub] at k
  conv at k => lhs; arg 2; rw [spectral h]
  rw [expect_sum] at k
  simp_rw [expect_scale,spectral_outcome] at k
  have a (i : W) : |h.eigenvalues i| =
      2 * (h.eigenvalues i * (if i ∈ s then 1 else 0)) - h.eigenvalues i := by
    simp only [s,mem_filter,mem_univ,true_and]
    split
    next b => rw [abs_of_nonneg b]; ring
    next b => rw [abs_of_neg (lt_of_not_ge b)]; ring
  unfold halfTrace
  simp_rw [a]
  rw [sum_sub_distrib,← mul_sum,z,sub_zero]
  linarith

theorem trace_success [Nonempty X] (e : X × Y ↪ W) (f : X → Y)
    (u : B → W → H → ℂ) (pos : 0 < ∑ i, weight (u i))
    (h : (mix u - pure (graph e f)).IsHermitian) (le : halfTrace h ≤ ε) :
    (1 - ε) * (∑ i, weight (u i)) ≤ ∑ i, weight (u i) * Capacity.prob f (project e (u i)) :=
  success_weight e f u pos (trace_to_close h
    (by rw [trace_mix _ pos,trace_pure,graph_unit,Complex.ofReal_one]) le)

end FTQC.Outputs
end
