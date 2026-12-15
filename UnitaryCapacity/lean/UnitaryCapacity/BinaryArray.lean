module

public import UnitaryCapacity.Binary
public import UnitaryCapacity.Local

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Binary comparison with different positive input weights in each
row, and a positive semidefinite, entrywise nonnegative cross weight.
This is the form that applies after contracting other kinds of sites. -/
namespace UnitaryCapacity.BinaryArray
open Binary
open scoped ComplexOrder

abbrev Bits (I : Type) := I → Bool
abbrev Index (I J : Type) := J × Bits I
abbrev Row (I J : Type) := Index I J × Bits I
abbrev Cross (I J : Type) := Matrix (Index I J) (Index I J) ℝ

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def value (T : Cross I J) (p : J → Bits I → ℝ) (β : I → ℝ) :=
  ∑ i : Row I J, ∑ j : Row I J,
    T i.1 j.1*(∏ t,law (β t) (i.1.2 t) (i.2 t) (j.1.2 t) (j.2 t))*
      (test (p i.1.1) id β i.2 * test (p j.1.1) id β j.2)

def factor (T : Cross I J) (β : I → ℝ) (t : I) : Matrix (Row I J) (Row I J) ℝ :=
  Matrix.of fun i j => T i.1 j.1 * ∏ r ∈ univ.erase t,
    law (β r) (i.1.2 r) (i.2 r) (j.1.2 r) (j.2 r)

theorem bounds {p : Bits I → ℝ} (hp : ∀ i, 0 < p i)
    {β : I → ℝ} (hb : ∀ t, β t ∈ Set.Icc v 1) (t : I) (y : Bits I) :
    0 < offset p id β t y ∧ |bias p id β t y| ≤ u*offset p id β t y := by
  have h (i : Bits I) : 0 < rest p id β t y i :=
    mul_pos (hp i) (Finset.prod_pos fun r _ => effect_pos (hb r) _ _)
  refine ⟨Finset.sum_pos (fun _ _ => h _) univ_nonempty, ?_⟩
  unfold bias offset
  rw [Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  have hs : |sign (id i t)|=1 := by cases id i t <;> norm_num [sign]
  rw [abs_mul,hs,mul_one,abs_of_nonneg (mul_nonneg (h i).le u_pos.le),mul_comm]

omit [Fintype I] [DecidableEq I] in
theorem interval {β : I → ℝ} (hb : ∀ t,β t=v ∨ β t=1) (r : I) : β r ∈ Set.Icc v 1 := by
  rcases hb r with h|h <;> rw [h] <;> exact ⟨by linarith [v_lt],by linarith [v_lt]⟩

theorem factor_good {T : Cross I J} (ht : T.PosSemidef) (he : ∀ i j,0 ≤ T i j)
    {β : I → ℝ} (hb : ∀ t, β t=v ∨ β t=1) (t : I) :
    (factor T β t).PosSemidef ∧ ∀ i j,0 ≤ factor T β t i j := by
  constructor
  · have H := psd_prod (univ.erase t)
      (fun r (i j : Row I J) => law (β r) (i.1.2 r) (i.2 r) (j.1.2 r) (j.2 r))
      (fun r _ => by
        rcases hb r with h|h
        · rw [h]; exact psd_start (fun i : Row I J => i.1.2 r) (fun i => i.2 r)
        · rw [h]; exact psd_end (fun i : Row I J => i.1.2 r) (fun i => i.2 r))
    exact (ht.submatrix (fun i : Row I J => i.1)).hadamard H
  · exact fun i j => mul_nonneg (he _ _)
      (Finset.prod_nonneg fun r _ => law_nonneg (interval hb r) _ _ _ _)

theorem value_step (T : Cross I J) (p : J → Bits I → ℝ) (β : I → ℝ) (t : I) (b : ℝ) :
    4*value T p (Function.update β t b) =
    ∑ i, ∑ j, factor T β t i j * step (i.1.2 t) (j.1.2 t)
      (offset (p i.1.1) id β t i.2) (bias (p i.1.1) id β t i.2) (offset (p j.1.1) id β t j.2) (bias (p j.1.1) id β t j.2) b := by
  unfold value
  rw [← replace_pair t]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold step
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro Y _
  simp only [replace, test_update, factor, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (mem_univ t)]
  simp only [Function.update_self]
  have h : (∏ r ∈ univ.erase t, law (Function.update β t b r) (i.1.2 r)
      (Function.update i.2 t y r) (j.1.2 r) (Function.update j.2 t Y r)) =
      (∏ r ∈ univ.erase t, law (β r) (i.1.2 r) (i.2 r) (j.1.2 r) (j.2 r)) := by
    exact Finset.prod_congr rfl fun r hr => by
      simp [Function.update_of_ne (mem_erase.mp hr).1]
  rw [h]
  ring

theorem local_order {T : Cross I J} (ht : T.PosSemidef) (he : ∀ i j,0 ≤ T i j)
    {p : J → Bits I → ℝ} (hp : ∀ j i,0 < p j i)
    {β : I → ℝ} (hb : ∀ t,β t=v ∨ β t=1) (t : I) :
    value T p (Function.update β t v) ≤ value T p (Function.update β t 1) := by
  have facts (i : Row I J) := bounds (hp i.1.1) (interval hb) t i.2
  obtain ⟨h₁,h₂⟩ := factor_good ht he hb t
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  rw [value_step,value_step]
  exact step_mono _ h₁ h₂ (fun i => i.1.2 t)
    (fun i => offset (p i.1.1) id β t i.2)
    (fun i => bias (p i.1.1) id β t i.2) (fun i => (facts i).1) (fun i => (facts i).2)
    ⟨le_rfl,v_lt.le⟩ ⟨v_lt.le,le_rfl⟩ v_lt.le

theorem compare {T : Cross I J} (ht : T.PosSemidef) (he : ∀ i j,0 ≤ T i j)
    {p : J → Bits I → ℝ} (hp : ∀ j i,0 < p j i) :
    value T p (fun _ => v) ≤ value T p (fun _ => 1) := by
  let param (s : Finset I) := fun i => if i ∈ s then (1:ℝ) else v
  have h (s : Finset I) : value T p (fun _ => v) ≤
      value T p (param s) := by
    induction s using Finset.induction_on with
    | empty => simp [param]
    | @insert t s hnot ih =>
      have hb (i) : param s i = v ∨ param s i = 1 := by
        unfold param
        split <;> simp
      have h₀ : Function.update (param s) t v = param s := by
        funext i
        by_cases he : i=t
        · subst i; simp [param,hnot]
        · rw [Function.update_of_ne he]
      have h₁ : Function.update (param s) t 1 = param (insert t s) := by
        funext i
        by_cases he : i=t
        · subst i; simp [param]
        · simp [param,he]
      have H := local_order ht he hp hb t
      rw [h₀,h₁] at H
      exact ih.trans H
  simpa [param] using h univ

end UnitaryCapacity.BinaryArray

