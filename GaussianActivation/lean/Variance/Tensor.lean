module

public import Variance.Response

@[expose] public section

noncomputable section
namespace Variance.Tensor

open Matrix Channel Windows
open scoped ComplexConjugate
variable {κ A B C I l : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype l]

/-- Tensor product in product bases indexed by functions on the slots. -/
def pack (T : κ → Matrix A B ℂ) : Matrix (κ → A) (κ → B) ℂ :=
  of fun x y => ∏ i, T i (x i) (y i)

def vec (u : κ → A → ℂ) (x : κ → A) := ∏ i, u i (x i)

def power (κ : Type*) [Fintype κ] (T : Matrix A B ℂ) :=
  pack (fun _ : κ => T)

def seed (κ : Type*) [Fintype κ] (u : A → ℂ) := vec (fun _ : κ => u)

def family (κ : Type*) [Fintype κ] (K : I → Matrix B A ℂ) (j : κ → I) :=
  pack (fun i => K (j i))

omit [Fintype A] [Fintype B] [DecidableEq κ] in
lemma pack_star (T : κ → Matrix A B ℂ) : (pack T)ᴴ = pack (fun i => (T i)ᴴ) := by
  ext x y
  simp [pack]

omit [Fintype A] [Fintype C] in
lemma pack_mul (T : κ → Matrix A B ℂ) (U : κ → Matrix B C ℂ) :
    pack T * pack U = pack (fun i => T i * U i) := by
  ext x y
  simp only [pack, Matrix.mul_apply, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => T i (x i) j * U i j (y i))).symm

omit [Fintype A] in
lemma pack_vec (T : κ → Matrix A B ℂ) (u : κ → B → ℂ) :
    pack T *ᵥ vec u = vec (fun i => T i *ᵥ u i) := by
  funext x
  simp only [pack, vec, mulVec, dotProduct, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => T i (x i) j * u i j)).symm

omit [Fintype A] [Fintype B] in
lemma pack_sum (T : κ → I → Matrix A B ℂ) :
    (∑ j : κ → I, pack (fun i => T i (j i))) = pack (fun i => ∑ r, T i r) := by
  ext x y
  simp only [pack, Matrix.sum_apply, of_apply]
  exact (Fintype.prod_sum (fun i j => T i j (x i) (y i))).symm

omit [Fintype A] [Fintype B] [DecidableEq κ] in
lemma pack_smul (T : κ → Matrix A B ℂ) (z : κ → ℂ) :
    (∏ i, z i) • pack T = pack (fun i => z i • T i) := by
  ext x y
  simp only [pack, Matrix.smul_apply, smul_eq_mul, of_apply, Finset.prod_mul_distrib]

lemma vec_pair (u v : κ → A → ℂ) :
    star (vec u) ⬝ᵥ vec v = ∏ i, star (u i) ⬝ᵥ v i := by
  simp only [dotProduct, Pi.star_apply, vec, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => conj (u i j) * v i j)).symm

lemma vec_seed (u v : A → ℂ) :
    star (seed κ u) ⬝ᵥ seed κ v = (star u ⬝ᵥ v)^(Fintype.card κ) := by
  rw [seed,seed,vec_pair]
  simp

lemma seed_one {u : A → ℂ} (hu : star u ⬝ᵥ u = 1) :
    star (seed κ u) ⬝ᵥ seed κ u = 1 := by rw [vec_seed,hu,one_pow]

omit [Fintype A] in
lemma family_pull (K : I → Matrix B A ℂ) (T : Op B) :
    pull (family κ K) (power κ T) = power κ (pull K T) := by
  simp only [pull_apply, family,power,pack_star,pack_mul]
  exact pack_sum (fun _ i => (K i)ᴴ * T * K i)

omit [Fintype A] [Fintype B] [DecidableEq κ] [Fintype I] in
lemma pack_ite [DecidableEq I] (e : κ → Matrix A B ℂ) (x y : κ → I) :
    pack (fun i => if x i = y i then e i else 0) =
      if x = y then pack e else 0 := by
  split
  next h => subst y; simp
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    ext a b
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

omit [Fintype A] [DecidableEq κ] in
lemma power_one [DecidableEq A] : power κ (1 : Op A) = 1 := by
  ext x y
  simp only [power,pack,of_apply,Matrix.one_apply]
  split
  next h => subst y; simp
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

omit [Fintype A] in
lemma trace_preserving [DecidableEq A] {K : I → Matrix B A ℂ}
    (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ j, (family κ K j)ᴴ * family κ K j = 1 := by
  simp only [family,pack_star,pack_mul]
  rw [pack_sum (T := fun _ i => (K i)ᴴ * K i),hK]
  exact power_one

theorem resolution [DecidableEq A] [DecidableEq l] {E : l → Op A}
    (hE : Resolution E) : Resolution (family κ E) where
  orth x y := by
    simp only [family,pack_star,pack_mul,hE.orth]
    exact pack_ite (fun i => E (x i)) x y
  total := by
    unfold family
    rw [pack_sum (T := fun _ i => E i), hE.total]
    exact power_one

lemma expect_power (u : A → ℂ) (T : Op A) :
    Operator.expect (seed κ u) (power κ T) = Operator.expect u T ^ Fintype.card κ := by
  change star (seed κ u) ⬝ᵥ power κ T *ᵥ seed κ u = (star u ⬝ᵥ T *ᵥ u) ^ Fintype.card κ
  rw [seed,power,pack_vec,vec_pair]
  simp

omit [Fintype A] [Fintype C] in
lemma power_mul (T : Matrix A B ℂ) (U : Matrix B C ℂ) :
    power κ T * power κ U = power κ (T*U) :=
  pack_mul _ _


open Frequency

def spectrumSum (t : ℝ) (x : l → ℝ) (z : κ → l) := t * ∑ i, x (z i)

omit [DecidableEq κ] [Fintype l] in
lemma tone_sum (t : ℝ) (x : l → ℝ) (z : κ → l) (s : ℝ) :
    tone s (spectrumSum t x z) = ∏ i, tone (t*s) (x (z i)) := by
  simp only [spectrumSum,tone, wave, ← Complex.exp_sum, ← Finset.sum_mul,
    ← Complex.ofReal_sum, ← Finset.mul_sum]
  ring_nf

omit [Fintype A] in
lemma multiplier_pack (E : l → Op A) (x : l → ℝ) (t s : ℝ) :
    multiplier (family κ E) (fun z => tone s (spectrumSum t x z)) =
      power κ (multiplier E (fun i => tone (t*s) (x i))) := by
  simp only [multiplier,tone_sum,family,power,pack_smul]
  exact pack_sum (fun _ i => tone (t*s) (x i) • E i)

open Response

variable {q p : Type*} [Fintype q] [Fintype p]

theorem physical_power (K : I → Matrix B A ℂ) (u : A → ℂ)
    (Q : q → Op A) (L : l → Op B) (P : p → Op B)
    (x : q → ℝ) (y : l → ℝ) (z : p → ℝ) (t k a b c d : ℝ) :
    physical (family κ K) (seed κ u) (family κ Q) (family κ L) (family κ P)
      (spectrumSum t x) (spectrumSum t y) (spectrumSum t z) k
      (tone a) (tone b) (tone c) (tone d) =
    (physical K u Q L P x y z (t*k) (tone (t*a)) (tone (t*b)) (tone (t*c)) (tone (t*d))) ^
      Fintype.card κ := by
  simp only [physical, ordered,multiplier_pack,power_mul,family_pull,expect_power]

end Variance.Tensor
end
