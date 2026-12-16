module

public import Variance.Typical

@[expose] public section

noncomputable section
namespace Variance.Coding
open Real Filter

variable {δ r B C t : ℝ} {n : ℕ}

def dimension (r : ℝ) (n : ℕ) : ℕ := ⌈exp (r*n*log 2)⌉₊

lemma rounding (hr : 0 < r) (n : ℕ) :
    1 ≤ dimension r n ∧ r*n*log 2 ≤ log (dimension r n) ∧
      (((2*dimension r n:ℕ):ℝ)) ≤ 4*exp (r*n*log 2) := by
  let x := r*n*log 2
  have h : 1 ≤ exp x := one_le_exp_iff.mpr
    (mul_nonneg (by positivity) (log_nonneg (by norm_num)))
  have hp : 0 < dimension r n := Nat.ceil_pos.mpr (exp_pos x)
  refine ⟨hp,(Real.le_log_iff_exp_le (by positivity)).mpr (Nat.le_ceil x.exp),?_⟩
  unfold dimension
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have hh := Nat.ceil_lt_add_one (exp_pos x).le
  change 2*(⌈exp x⌉₊:ℝ) ≤ 4*exp x
  linarith

lemma effective_size (hr : 0 < r) (hgap : 4*δ = B-C-r*log 2)
    {m : ℝ} (hm : 0 ≤ m) (hb : m ≤ exp (n*(C+δ))) :
    2*((2*dimension r n:ℕ):ℝ)*m*exp (-(n:ℝ)*(B-δ)) ≤
      (√8 * exp (-(n:ℝ)*δ))^2 := by
  calc
    _ ≤ 2*(4*exp (r*n*log 2))*exp (n*(C+δ))*exp (-(n:ℝ)*(B-δ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
        (rounding hr n).2.2 (by norm_num)) hb hm (by positivity)) (by positivity)
    _ = 8 * exp ((r*n*log 2+n*(C+δ))+(-(n:ℝ)*(B-δ))) := by
      rw [exp_add,exp_add]
      ring
    _ = _ := by
      rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8),sq,← exp_add]
      congr 2
      linarith only [congrArg (fun y : ℝ => n*y) hgap]

/-- A sufficient length using exp(x) ≥ x. Both typical tails
and the overlap term are bounded by an explicit reciprocal. -/
lemma budget_length (hn : 0 < n) (hd : 0 < δ) (ht : 0 < t)
    (h : 4*(B+C+√8*δ)/(δ^2*t^2) ≤ (n:ℝ)) :
    4*(B/(n*δ^2)+C/(n*δ^2)+√8*exp (-(n:ℝ)*δ)) ≤ t^2 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h1 : exp (-(n:ℝ)*δ) ≤ ((n:ℝ)*δ)⁻¹ := by
    rw [neg_mul,Real.exp_neg]
    apply inv_anti₀ (by positivity)
    linarith only [Real.add_one_le_exp ((n:ℝ)*δ)]
  apply le_trans (b := 4*(B/(n*δ^2)+C/(n*δ^2)+√8*((n:ℝ)*δ)⁻¹))
  · exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))) (by norm_num)
  rw [div_le_iff₀ (by positivity)] at h
  field_simp
  linarith only [h]

end Variance.Coding
end
