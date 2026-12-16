module

public import Variance.Polar
public import Variance.Signs

@[expose] public section

noncomputable section
namespace Variance.RandomCode

open Entropy Polar Signs Matrix
open scoped ComplexConjugate ComplexOrder
variable {A B D J : Type*} [Fintype A] [Fintype B] [Fintype D] [Fintype J]
  [DecidableEq D] [DecidableEq A]

def signs (s : D × A → Bool) : Matrix A D ℂ := of fun a i => sign s (i,a)

def mix (T : J → Matrix B A ℂ) (s : D × A → Bool) : Matrix B (D × J) ℂ :=
  of fun b ie => (T ie.2 * signs s) b ie.1

def flat (T : J → Matrix B A ℂ) : Matrix B (J × A) ℂ :=
  of fun b ea => T ea.1 b ea.2

def reduced (T : J → Matrix B A ℂ) : Op J :=
  of fun e f => trace ((T e)ᴴ * T f)

def repeated (D : Type*) [DecidableEq D] (Y : Op J) : Op (D × J) :=
  of fun ie jf => if ie.1 = jf.1 then Y ie.2 jf.2 else 0

omit [Fintype J] [Fintype D] [DecidableEq A] [DecidableEq D] in
lemma mix_entry (T : J → Matrix B A ℂ) (s : D × A → Bool) (i j : D) (e f : J) :
    ((mix T s)ᴴ * mix T s) (i,e) (j,f) =
    ((signs s)ᴴ * (((T e)ᴴ*T f) * signs s)) i j := by
  rw [Matrix.mul_assoc (T e)ᴴ, ← Matrix.mul_assoc,← conjTranspose_mul]
  rfl

omit [Fintype D] in
lemma center_entry (s : D × A → Bool) (i j : D) (Z : Op A) :
    ((signs s)ᴴ * (Z * signs s)) i j - (if i = j then Z.trace else 0) =
      ∑ p : A × A, centered s (i,p.1) (j,p.2) * Z p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  have ht (x y : A) :
      centered s (i,x) (j,y) * Z x y =
      star (signs s x i)*(Z x y * signs s y j) -
        (if x = y then if i = j then Z x y else 0 else 0) := by
    rw [centered_eq]
    by_cases h : i = j <;> by_cases k : x = y <;>
      simp [signs,h,k,mul_left_comm,mul_comm]
  simp only [ht,Matrix.mul_apply,conjTranspose_apply,Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero,trace,Matrix.diag_apply]

omit [Fintype J] in
lemma expected_entry (T : J → Matrix B A ℂ) (i j : D) (e f : J) :
    ∑ s : D × A → Bool, ‖((mix T s)ᴴ * mix T s - repeated D (reduced T)) (i,e) (j,f)‖^2 ≤
      (Fintype.card (D × A → Bool) : ℝ) *
        (2 * ∑ p : A × A, ‖((T e)ᴴ * T f) p.1 p.2‖^2) := by
  simp only [Matrix.sub_apply,mix_entry,repeated,reduced,of_apply,center_entry]
  exact average i j (fun p => ((T e)ᴴ*T f) p.1 p.2)

omit [DecidableEq A] in
lemma collision (T : J → Matrix B A ℂ) :
    ∑ e, ∑ f, ∑ p : A × A, ‖((T e)ᴴ * T f) p.1 p.2‖^2 =
      tr ((flat T * (flat T)ᴴ)*(flat T * (flat T)ᴴ)) := by
  let N := flat T
  have he : tr ((N*Nᴴ)*(N*Nᴴ)) = tr ((Nᴴ*N)ᴴ*(Nᴴ*N)) := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      cycle N]
    simp only [Matrix.mul_assoc]
  rw [he, Polar.frobenius]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  rfl

omit [DecidableEq A] [Fintype B] in
lemma state_identity (T : J → Matrix B A ℂ) :
    flat T * (flat T)ᴴ = ∑ e, T e * (T e)ᴴ := by
  ext i j
  simp only [flat,Matrix.mul_apply,conjTranspose_apply,of_apply,Matrix.sum_apply,
    Fintype.sum_prod_type]

omit [DecidableEq A] [DecidableEq D] in
lemma rows (f : J → J → ℝ) (D : Type*) [Fintype D] :
    ∑ i : D × J, ∑ j : D × J, f i.2 j.2 =
      (Fintype.card D:ℝ)^2 * ∑ e, ∑ k, f e k := by
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum,sq,mul_assoc]

omit [DecidableEq D] [DecidableEq A] in
lemma exchange {L : Type*} [Fintype L] (W : L → Op J) :
    ∑ s, tr ((W s)ᴴ * W s) = ∑ a, ∑ b, ∑ s, ‖W s a b‖^2 := by
  simp only [Polar.frobenius]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- One fixed sign table controls the combined squared overlap defect. -/
theorem choose_signs (D : Type*) [Fintype D] [DecidableEq D] (T : J → Matrix B A ℂ) :
    ∃ s : D × A → Bool,
      let W := (mix T s)ᴴ * mix T s - repeated D (reduced T)
      tr (Wᴴ*W) ≤ 2*(Fintype.card D:ℝ)^2 *
        tr ((flat T * (flat T)ᴴ)*(flat T * (flat T)ᴴ)) := by
  let W := fun s : D × A → Bool => (mix T s)ᴴ * mix T s - repeated D (reduced T)
  let n := (Fintype.card (D × A → Bool) : ℝ)
  let h := fun a b : J => ∑ p : A × A, ‖((T a)ᴴ*T b) p.1 p.2‖^2
  have hh : ∑ s, tr ((W s)ᴴ*W s) ≤ n*(2*(Fintype.card D:ℝ)^2 *
      tr ((flat T * (flat T)ᴴ)*(flat T * (flat T)ᴴ))) := by
    rw [exchange]
    calc
      _ ≤ ∑ a : D × J, ∑ b : D × J, n*(2*h a.2 b.2) :=
        Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
          expected_entry T a.1 b.1 a.2 b.2))
      _ = _ := by
        rw [rows (fun a b => n * (2 * h a b))]
        simp only [← Finset.mul_sum,h,collision]
        ring
  dsimp only
  by_contra! he
  have ht := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty)
    (fun s _ => he s)
  rw [Finset.sum_const,Finset.card_univ, nsmul_eq_mul] at ht
  exact hh.not_gt ht

end Variance.RandomCode
end
