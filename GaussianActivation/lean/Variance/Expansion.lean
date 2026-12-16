module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Variance.Expansion

variable {R T : Type*} [NormedRing R] [NormedRing T]
    {δ C D : ℝ} {x a b y c d : R}

/-- A contraction, its linear and quadratic terms, and explicit
remainder bounds, all at the same small scale. -/
structure Second (δ C : ℝ) (x a b : R) : Prop where
  unit : ‖x‖ ≤ 1
  linear : ‖a‖ ≤ C*δ
  quadratic : ‖b‖ ≤ C*δ^2
  first : ‖x-1‖ ≤ C*δ
  second : ‖x-1-a‖ ≤ C*δ^2
  third : ‖x-1-a-b‖ ≤ C*δ^3

def combine (C D : ℝ) := C+D+2*C*D

theorem Second.map [NormedAlgebra ℂ R] [NormedAlgebra ℂ T]
    (f : R →ₗ[ℂ] T) (hf : f 1 = 1) (hn : ∀ u, ‖f u‖ ≤ ‖u‖) (h : Second δ C x a b) :
    Second δ C (f x) (f a) (f b) := by
  refine ⟨(hn _).trans h.unit,(hn _).trans h.linear,(hn _).trans h.quadratic,?_,?_,?_⟩
  · simpa only [map_sub,hf] using (hn _).trans h.first
  · simpa only [map_sub,hf] using (hn _).trans h.second
  · simpa only [map_sub,hf] using (hn _).trans h.third

lemma prod_bound {a b : R} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖a*b‖ ≤ A*B := (norm_mul_le _ _).trans
      (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

lemma unit_left {a b : R} {B : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ B) :
    ‖a*b‖ ≤ B := (prod_bound ha hb).trans_eq (one_mul _)

lemma sum_bound {a b : R} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖a+b‖ ≤ A+B := (norm_add_le _ _).trans (add_le_add ha hb)

theorem Second.mul (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : Second δ C x a b) (hy : Second δ D y c d) :
    Second δ (combine C D) (x*y) (a+c) (b+a*c+d) := by
  have h₁ : C*δ+D*δ ≤ combine C D*δ := by
    unfold combine
    linarith only [show 0 ≤ C*D*δ by positivity]
  have h₂ : C*δ^2+C*δ*(D*δ)+D*δ^2 ≤ combine C D*δ^2 := by
    unfold combine
    linarith only [show 0 ≤ C*D*δ^2 by positivity]
  refine ⟨unit_left hx.unit hy.unit, (sum_bound hx.linear hy.linear).trans h₁,
    (sum_bound (sum_bound hx.quadratic (prod_bound hx.linear hy.linear)) hy.quadratic).trans h₂,
    ?_, ?_, ?_⟩
  · rw [show x*y-1 = (x-1)+x*(y-1) by noncomm_ring]
    exact (sum_bound hx.first (unit_left hx.unit hy.first)).trans h₁
  · rw [show x*y-1-(a+c) = (x-1-a)+(x-1)*c+x*(y-1-c) by noncomm_ring]
    exact (sum_bound (sum_bound hx.second (prod_bound hx.first hy.linear))
      (unit_left hx.unit hy.second)).trans h₂
  · rw [show x*y-1-(a+c)-(b+a*c+d) =
        (x-1-a-b)+(x-1-a)*c+(x-1)*d + x*(y-1-c-d) by noncomm_ring]
    exact (sum_bound (sum_bound (sum_bound hx.third (prod_bound hx.second hy.linear))
      (prod_bound hx.first hy.quadratic)) (unit_left hx.unit hy.third)).trans_eq
      (by unfold combine; ring)

lemma third_exp {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1 - w - w^2/2‖ ≤ ‖w‖^3 := by
  have h := Complex.exp_bound hw (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [show Complex.exp w - 1 - w - w^2/2 = Complex.exp w - (1+w+w^2/2) by ring]
  exact h.trans (by nlinarith [pow_nonneg (norm_nonneg w) 3])

theorem exp_small {w : ℂ} (hw : ‖w‖ ≤ δ) (hδ : δ ≤ 1)
    (h : ‖Complex.exp w‖ ≤ 1) :
    Second δ 2 (Complex.exp w) w (w^2/2) := by
  have hp := (norm_nonneg w).trans hw
  have hu := hw.trans hδ
  have hsq := pow_le_pow_left₀ (norm_nonneg w) hw 2
  refine ⟨h, by linarith, ?_, (Complex.norm_exp_sub_one_le hu).trans (by linarith),
    (Complex.norm_exp_sub_one_sub_id_le hu).trans (by nlinarith), ?_⟩
  · rw [norm_div,norm_pow,show ‖(2:ℂ)‖ = 2 by simp]
    nlinarith
  · exact (third_exp hu).trans ((pow_le_pow_left₀ (norm_nonneg w) hw 3).trans
      (by linarith [pow_nonneg hp 3]))

lemma telescope {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n-y^n‖ ≤ n * ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show x^n*x - y^n*y = x*(x^n-y^n)+y^n*(x-y) by ring,
      Nat.cast_succ,add_mul,one_mul]
    exact sum_bound (unit_left hx ih) (unit_left
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy) le_rfl)

/-- Compare the powers of the two contractions. The truncating polynomial
does not enter the iteration. -/
theorem power_error {x b : ℂ} (hx : Second δ C x 0 b)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hc : 0 ≤ C) (hu : C*δ ≤ 1)
    (hb : b.re ≤ 0) (n : ℕ) :
    ‖x^n - Complex.exp (n*b)‖ ≤ n * (2*C*δ^3) := by
  have he : ‖Complex.exp b‖ ≤ 1 := by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hb
  have hb₂ : ‖b‖ ≤ 1 := hx.quadratic.trans (by
    rw [sq, ← mul_assoc]
    exact (mul_le_of_le_one_left hδ hu).trans hδ')
  have ha := hx.third
  rw [sub_zero] at ha
  have hn := (Complex.norm_exp_sub_one_sub_id_le hb₂).trans
    (pow_le_pow_left₀ (norm_nonneg _) hx.quadratic 2)
  have hsq : (C*δ^2)^2 ≤ C*δ^3 := by
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ C*δ^3 by positivity)]
  rw [Complex.exp_nat_mul]
  apply (telescope hx.unit he n).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show x-Complex.exp b = (x-1-b)-(Complex.exp b-1-b) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add ha (hn.trans hsq)).trans_eq (by ring))

end Variance.Expansion
end
