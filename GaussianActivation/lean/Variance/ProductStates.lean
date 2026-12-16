module

public import Variance.RandomCode
public import Variance.Products
public import Variance.Typical

@[expose] public section

noncomputable section
namespace Variance.ProductStates
open Matrix Entropy RandomCode Tensor

variable {A B I κ : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype κ] [DecidableEq κ]
    {F : Op A} {V : Op B} {K H : I → Matrix B A ℂ}

lemma trace_pack (M : κ → Op A) : (pack M).trace = ∏ i, (M i).trace := by
  simp only [trace,Matrix.diag_apply,pack,of_apply]
  exact (Fintype.prod_sum (fun i j => M i j j)).symm

omit [Fintype A] [DecidableEq κ] in
lemma product_diag [DecidableEq A] (a : A → ℝ) :
    power κ (Entropy.diag a) = Entropy.diag (fun x : κ → A => Typical.mass a x) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [power,pack,Entropy.diag,Typical.mass]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    simp only [power,pack,of_apply,Entropy.diag,Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

omit [Fintype B] in
lemma product_state (T : I → Matrix B A ℂ) :
    flat (family κ T) * (flat (family κ T))ᴴ = power κ (flat T * (flat T)ᴴ) := by
  rw [state_identity,state_identity]
  simp only [family,power,pack_star,pack_mul]
  exact pack_sum (fun _ i => T i * (T i)ᴴ)

omit [Fintype I] in
lemma product_env (T : I → Matrix B A ℂ) :
    reduced (family κ T) = power κ (reduced T) := by
  ext i j
  simp only [reduced,family,of_apply,pack_star,pack_mul,trace_pack,power]
  rfl

omit [Fintype B] [Fintype I] in
lemma product_list (K : I → Matrix B A ℂ) (F : Op A) :
    (fun i => family κ K i * power κ F) = family κ (fun i => K i * F) := by
  funext i
  simp only [family,power,pack_mul]

omit [Fintype A] in
lemma pull_equal [DecidableEq B] (h : Channel.pull K = Channel.pull H) :
    Channel.pull (family κ K) = Channel.pull (family κ H) := by
  apply ext_pack
  intro T
  rw [pull_pack,pull_pack,h]

variable [DecidableEq A] [DecidableEq B] [DecidableEq I] {a : A → ℝ} {b : B → ℝ} {c : I → ℝ}

lemma product_norm (hF : Fᴴ * F = Entropy.diag a) :
    (power κ F)ᴴ * power κ F = Entropy.diag (fun x => Typical.mass a x) := by
  rw [← product_diag]
  simp only [power,pack_star,pack_mul,hF]

omit [DecidableEq A] [DecidableEq B] [Fintype I] in
lemma product_reduced (hC : reduced (fun i => K i * F) = Entropy.diag c) :
    reduced (fun i => family κ K i * power κ F) =
      Entropy.diag (fun x => Typical.mass c x) := by
  rw [product_list,product_env,hC,product_diag]

omit [DecidableEq A] [DecidableEq I] in
lemma product_receive (hB : let T := flat (fun i => K i * F)
      T * Tᴴ = V * Entropy.diag b * Vᴴ) :
    let T := flat (fun i => family κ K i * power κ F)
    T * Tᴴ = power κ V * Entropy.diag (fun x => Typical.mass b x) * (power κ V)ᴴ := by
  dsimp only at *
  rw [product_list,product_state,hB,← product_diag]
  simp only [power,pack_star,pack_mul]

lemma product_unitary (hV : Vᴴ * V = 1) :
    (power κ V)ᴴ * power κ V = 1 := by
  rw [← power_one]
  simp only [power,pack_star,pack_mul,hV]

end Variance.ProductStates
end
