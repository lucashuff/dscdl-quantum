module

public import Variance.Entropy
public import Variance.Typical

@[expose] public section

noncomputable section
namespace Variance.Cuts
open Matrix Entropy Typical Finset

variable {A : Type*} [Fintype A] {n : ℕ} {p : A → ℝ} {δ : ℝ}

lemma kept (hn : 0 < n) (hd : 0 < δ) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (Q : (Fin n → A) → Prop) [DecidablePred Q]
    (hq : ∀ x, ¬ Q x → mass p x < low p n δ ∨ high p n δ < mass p x) :
    1 - variance p / (n * δ^2) ≤ ∑ x ∈ univ.filter Q, mass p x := by
  have hh := tail_bound hn hd hp h (univ.filter (fun x => ¬ Q x))
    (fun x hx => hq x (mem_filter.mp hx).2)
  have h1 := Finset.sum_filter_add_sum_filter_not univ Q (fun x => mass p x)
  rw [total _ h] at h1
  linarith only [hh,h1]

lemma environment (hn : 0 < n) (hd : 0 < δ) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) :
    1 - variance p / (n * δ^2) ≤
      ∑ x : {x : Fin n → A // low p n δ ≤ mass p x}, mass p x.val := by
  let Q := fun x : Fin n → A => low p n δ ≤ mass p x
  let : DecidablePred Q := fun x => inferInstanceAs (Decidable (low p n δ ≤ mass p x))
  have hh := kept hn hd hp h Q (fun x hx => Or.inl (lt_of_not_ge hx))
  rwa [Finset.sum_subtype (univ.filter Q) (p := Q) (by simp)] at hh

variable [DecidableEq A]

lemma product_diag (a b : A → ℝ) :
    Entropy.diag a * Entropy.diag b = Entropy.diag (fun i => a i * b i) := by
  simp only [Entropy.diag,Matrix.diagonal_mul_diagonal,Complex.ofReal_mul]

lemma rotate_mul (U : Op A) (hU : Uᴴ * U = 1) (a b : A → ℝ) :
    (U * Entropy.diag a * Uᴴ) * (U * Entropy.diag b * Uᴴ) =
      U * Entropy.diag (fun i => a i * b i) * Uᴴ := by
  rw [← product_diag]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul]

lemma rotate_trace (U : Op A) (hU : Uᴴ * U = 1) (a : A → ℝ) :
    tr (U * Entropy.diag a * Uᴴ) = ∑ i, a i := by
  rw [cycle,← Matrix.mul_assoc,hU,Matrix.one_mul,diagonal_sum]

lemma receiver (hn : 0 < n) (hd : 0 < δ) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (U : Op (Fin n → A)) (hU : Uᴴ * U = 1) :
    let B := U * Entropy.diag (fun x => mass p x) * Uᴴ
    ∃ P : Op (Fin n → A), Pᴴ = P ∧ P*P = P ∧
      1 - variance p / (n * δ^2) ≤ tr (P*B*P) ∧
        tr ((P*B*P)*(P*B*P)) ≤ high p n δ := by
  let Q := fun x : Fin n → A => mass p x ≤ high p n δ
  let : DecidablePred Q := fun x => inferInstanceAs (Decidable (mass p x ≤ high p n δ))
  let q : (Fin n → A) → ℝ := fun x => if Q x then 1 else 0
  let w : (Fin n → A) → ℝ := fun x => if Q x then mass p x else 0
  have hw : (fun x => q x * mass p x * q x) = w := by
    funext x
    by_cases hx : Q x <;> simp [w,q,hx]
  intro B
  refine ⟨U * Entropy.diag q * Uᴴ,?_,?_,?_⟩
  · simp only [conjTranspose_mul,diag_star,conjTranspose_conjTranspose,Matrix.mul_assoc]
  · rw [rotate_mul U hU]
    have hi : (fun x => q x * q x) = q := by
      funext x
      by_cases hx : Q x <;> simp [q,hx]
    rw [hi]
  · dsimp only [B]
    rw [rotate_mul _ hU,rotate_mul _ hU,hw,rotate_trace _ hU,rotate_mul _ hU,
      rotate_trace _ hU]
    constructor
    · simpa only [sum_filter,w] using
        kept hn hd hp h Q (fun x hx => Or.inr (lt_of_not_ge hx))
    · calc
        _ ≤ ∑ x : Fin n → A, high p n δ * mass p x := by
          refine sum_le_sum fun x _ => ?_
          by_cases hx : Q x
          · simp only [w,ite_eq_left hx]
            exact mul_le_mul_of_nonneg_right hx (mass_nonneg hp _)
          · simp only [w,ite_eq_right hx,zero_mul]
            exact mul_nonneg (Real.exp_pos _).le (mass_nonneg hp _)
        _ = _ := by rw [← Finset.mul_sum,total _ h,mul_one]

end Variance.Cuts
end
