module

public import Variance.Tensor

@[expose] public section

noncomputable section
namespace Variance.Tensor

open Channel Matrix
variable {κ A B C I J : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype J]

omit [Fintype A] [Fintype B] [DecidableEq κ] in
lemma pack_single [DecidableEq A] [DecidableEq B] (x : κ → A) (y : κ → B) :
    pack (fun i => Matrix.single (x i) (y i) (1:ℂ)) = Matrix.single x y 1 := by
  ext a b
  by_cases h : x = a ∧ y = b
  · obtain ⟨rfl,rfl⟩ := h
    simp [pack]
  · have hf : ∃ i, ¬ (x i = a i ∧ y i = b i) := by
      by_contra! hh
      exact h ⟨funext (fun i => (hh i).1),funext (fun i => (hh i).2)⟩
    obtain ⟨i,hi⟩ := hf
    simp only [pack, of_apply, Matrix.single_apply]
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

omit [Fintype A] [DecidableEq κ] in
theorem ext_pack [DecidableEq B] {Φ Ψ : Heis A (κ → B)}
    (hp : ∀ T : κ → Op B, Φ (pack T) = Ψ (pack T)) : Φ = Ψ := by
  apply LinearMap.ext
  intro X
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q h₁ h₂ => rw [map_add,map_add,h₁,h₂]
  | h_std_basis x y c =>
    have he : Matrix.single x y c = c • pack (fun i => Matrix.single (x i) (y i) (1:ℂ)) := by
      rw [pack_single,Matrix.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,map_smul,hp]

omit [Fintype A] in
lemma pull_pack (K : I → Matrix B A ℂ) (T : κ → Op B) :
    pull (family κ K) (pack T) = pack (fun i => pull K (T i)) := by
  simp only [pull_apply, family, pack_star, pack_mul]
  exact pack_sum (fun a i => (K i)ᴴ * T a * K i)

omit [Fintype A] in
theorem pull_compose [DecidableEq C] {R : Type*} [Fintype R]
    (κ : Type*) [Fintype κ] [DecidableEq κ] (K : I → Matrix B A ℂ)
    (L : J → Matrix C B ℂ) (H : R → Matrix C A ℂ)
    (h : ∀ T, pull K (pull L T) = pull H T) :
    (pull (family κ K)).comp (pull (family κ L)) = pull (family κ H) := by
  apply ext_pack
  intro T
  simp only [LinearMap.comp_apply,pull_pack,h]

end Variance.Tensor
end
