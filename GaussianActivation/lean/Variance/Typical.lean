module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Variance.Typical
open Real Finset
variable {κ A : Type*} [Fintype A] [Fintype κ] [DecidableEq κ] {p : A → ℝ}

/-- Product probability in a coordinate basis, including null strings. -/
def mass (p : A → ℝ) (x : κ → A) := ∏ i, p (x i)

lemma law (p : A → ℝ) (f : κ → A → ℝ) :
    ∑ x : κ → A, mass p x * (∏ i, f i (x i)) = ∏ i, ∑ a, p a * f i a := by
  simp only [mass, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => p a * f i a)).symm

lemma total (κ : Type*) [Fintype κ] [DecidableEq κ] (h : ∑ a, p a = 1) :
    ∑ x : κ → A, mass p x = 1 := by
  simpa only [prod_const_one,mul_one,h] using law p (fun (_ : κ) _ => 1)

omit [Fintype A] [DecidableEq κ] in
lemma mass_nonneg (hp : ∀ i, 0 ≤ p i) (x : κ → A) : 0 ≤ mass p x :=
  prod_nonneg (fun i _ => hp (x i))

lemma mean_one (h : ∑ a, p a = 1) (f : A → ℝ) (i : κ) :
    ∑ x : κ → A, mass p x * f (x i) = ∑ a, p a * f a := by
  have he := law p (fun k a => if k = i then f a else 1)
  have hs (k : κ) : ∑ a, p a * (if k = i then f a else 1) =
      if k = i then ∑ a, p a * f a else 1 := by
    split <;> simp_all
  simp only [hs] at he
  simpa using he

lemma zero_cross (f : A → ℝ) (hf : ∑ a, p a * f a = 0) {i j : κ} (hij : i ≠ j) :
    ∑ x : κ → A, mass p x * (f (x i)*f (x j)) = 0 := by
  let g := fun k a => (if k = i then f a else 1) * (if k = j then f a else 1)
  have he : ∑ x : κ → A, mass p x * (∏ k, g k (x k)) = 0 := by
    rw [law]
    exact prod_eq_zero (mem_univ i) (by simp [g,hij,hf])
  simp only [g, Finset.prod_mul_distrib] at he
  simpa using he

lemma second_moment (κ : Type*) [Fintype κ] [DecidableEq κ] (h : ∑ a, p a = 1)
    (f : A → ℝ) (hf : ∑ a, p a * f a = 0) :
    ∑ x : κ → A, mass p x * (∑ i, f (x i))^2 =
      Fintype.card κ * ∑ a, p a * f a ^ 2 := by
  simp only [sq,Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i : κ, ∑ a, p a * (f a * f a) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm,Finset.sum_eq_single i]
      · exact mean_one h (fun a => f a * f a) i
      · intro j _ hj
        exact zero_cross f hf hj.symm
      · simp
    _ = _ := by simp [Finset.mul_sum]

def entropy (p : A → ℝ) := -∑ a, p a * log (p a)
def deviation (p : A → ℝ) (a : A) := -log (p a) - entropy p
def variance (p : A → ℝ) := ∑ a, p a * deviation p a ^ 2

lemma centered (h : ∑ a, p a = 1) : ∑ a, p a * deviation p a = 0 := by
  simp only [deviation,mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    ← Finset.sum_mul,h,one_mul,entropy,sub_self]

lemma nonnegative (hp : ∀ a, 0 ≤ p a) : 0 ≤ variance p :=
  sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

variable {n : ℕ} {δ : ℝ}

omit [Fintype A] in
lemma log_mass (p : A → ℝ) (x : Fin n → A) (h : mass p x ≠ 0) :
    log (mass p x) = ∑ i, log (p (x i)) :=
  Real.log_prod (fun _ hi h0 => h (Finset.prod_eq_zero hi h0))

lemma deviation_sum (x : Fin n → A) (h : mass p x ≠ 0) :
    ∑ i, deviation p (x i) = -log (mass p x) - n * entropy p := by
  simp [deviation,Finset.sum_sub_distrib,log_mass p x h]

def low (p : A → ℝ) (n : ℕ) (δ : ℝ) := exp (-(n:ℝ)*(entropy p + δ))
def high (p : A → ℝ) (n : ℕ) (δ : ℝ) := exp (-(n:ℝ)*(entropy p - δ))

lemma tail_bound (hn : 0 < n) (hd : 0 < δ) (hp : ∀ a, 0 ≤ p a) (h : ∑ a, p a = 1)
    (S : Finset (Fin n → A)) (bad : ∀ x ∈ S, mass p x < low p n δ ∨ high p n δ < mass p x) :
    ∑ x ∈ S, mass p x ≤ variance p / (n * δ^2) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hi (x : Fin n → A) (hxs : x ∈ S) :
      mass p x * (n*δ)^2 ≤ mass p x * (∑ i, deviation p (x i))^2 := by
    have hx := mass_nonneg hp x
    rcases hx.eq_or_lt with h0|h0
    · simp [← h0]
    have he := deviation_sum x h0.ne'
    apply mul_le_mul_of_nonneg_left _ hx
    rcases bad x hxs with h1|h1
    · unfold low at h1
      have h2 := (Real.log_lt_iff_lt_exp h0).mpr h1
      exact pow_le_pow_left₀ (by positivity) (by linarith : (n:ℝ)*δ ≤ ∑ i, deviation p (x i)) 2
    · unfold high at h1
      have h2 := (Real.lt_log_iff_exp_lt h0).mpr h1
      rw [← neg_sq (∑ i, deviation p (x i))]
      exact pow_le_pow_left₀ (by positivity) (by linarith : (n:ℝ)*δ ≤ -(∑ i, deviation p (x i))) 2
  have ht : (∑ x ∈ S, mass p x)*(n*δ)^2 ≤ n*variance p := by
    rw [Finset.sum_mul]
    refine (sum_le_sum hi).trans ?_
    have hh := second_moment (Fin n) h (fun a => deviation p a) (centered h)
    rw [Fintype.card_fin] at hh
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun x _ _ =>
      mul_nonneg (mass_nonneg hp x) (sq_nonneg _))).trans hh.le
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ hn'
  linarith only [ht]

lemma heavy_count (n : ℕ) (δ : ℝ) (hp : ∀ a, 0 ≤ p a) (h : ∑ a, p a = 1) :
    (Fintype.card {x : Fin n → A // low p n δ ≤ mass p x} : ℝ) ≤
      exp (n*(entropy p+δ)) := by
  let S := univ.filter (fun x : Fin n → A => low p n δ ≤ mass p x)
  have hb : (S.card:ℝ)*low p n δ ≤ 1 := by
    calc
      _ = ∑ _ ∈ S, low p n δ := by simp
      _ ≤ ∑ x ∈ S, mass p x := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
      _ ≤ ∑ x, mass p x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
        mass_nonneg hp x)
      _ = 1 := total _ h
  rw [Fintype.card_subtype]
  unfold low at hb
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)] at hb
  exact hb

end Variance.Typical
end
