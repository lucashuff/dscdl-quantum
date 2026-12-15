module

public import UnitaryCapacity.PauliCore

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Real Walsh coordinates on the three local Pauli signs. We use
unnormalized sums. The terminal orthogonality factor is exactly eight. -/
namespace UnitaryCapacity.Walsh
open Exact PauliData Pauli

abbrev Slot := Fin 3
def oneBit (s : Slot) := axis s.succ
abbrev hit (b : Mask) (s : Slot) : Prop := meet b (oneBit s) ≠ 0
def χ (b y : Mask) : ℝ := parity b y
def turn (s : Slot) (y : Mask) := toggle y (oneBit s)
def projection (s : Slot) (h : Mask → ℝ) (y : Mask) := (h y-h (turn s y))/2
def delete (s : Slot) (h : Mask → ℝ) (y : Mask) := χ (oneBit s) y * projection s h y
def fourier (h : Mask → ℝ) (b : Mask) : ℝ := ∑ y,χ b y * h y

theorem toggle_twice (b s : Mask) : toggle (toggle b s) s=b := by
  have h : every (fun b => every (fun s => decide (toggle (toggle b s) s=b)))=true := by
    decide +kernel
  simp only [every_true,decide_eq_true_eq] at h
  exact h b s

theorem interchange (b s a : Mask) : toggle (toggle b s) a=toggle (toggle b a) s := by
  have h : every (fun b => every (fun s => every (fun a =>
      decide (toggle (toggle b s) a=toggle (toggle b a) s))))=true := by decide +kernel
  simp only [every_true,decide_eq_true_eq] at h
  exact h b s a

def swap (s : Mask) : Mask ≃ Mask where
  toFun b := toggle b s
  invFun b := toggle b s
  left_inv b := toggle_twice b s
  right_inv b := toggle_twice b s

theorem turn_sum {R : Type*} [AddCommMonoid R] (s : Slot) (f : Mask → R) :
    ∑ y,f (turn s y) = ∑ y,f y := (swap (oneBit s)).sum_comp f

theorem turn_twice (s : Slot) (b : Mask) : turn s (turn s b)=b := toggle_twice _ _

theorem xor (b s y : Mask) : χ (toggle b s) y = χ b y * χ s y := by
  simp only [χ,parity_xor,Int.cast_mul]

theorem sym (b y : Mask) : χ b y=χ y b := by rw [χ,χ,parity_sym]

theorem zero (y : Mask) : χ 0 y=1 := by simp [χ,parity_sym 0 y,parity_zero]

theorem square (b y : Mask) : χ b y * χ b y = 1 := by
  simp only [χ,← Int.cast_mul,parity_sq,Int.cast_one]

theorem flip (b : Mask) (s : Slot) (y : Mask) :
    χ b (turn s y) = if hit b s then -χ b y else χ b y := by
  rw [turn,sym,xor,sym y,sym (oneBit s)]
  have h : χ b (oneBit s)=if hit b s then -1 else 1 := by
    have he : parity b (oneBit s)=if hit b s then -1 else 1 := by
      fin_cases b <;> fin_cases s <;> decide
    simp [χ,he]
  rw [h]
  split <;> ring

theorem hit_axis (j s : Slot) : hit (oneBit j) s ↔ j=s := by
  fin_cases j <;> fin_cases s <;> decide

theorem hit_toggle (b : Mask) (s : Slot) : hit (turn s b) s ↔ ¬ hit b s := by
  fin_cases b <;> fin_cases s <;> decide

theorem hit_both (b d : Mask) (s : Slot) :
    meet (meet b d) (oneBit s) ≠ 0 ↔ hit b s ∧ hit d s := by
  have h : every (fun b : Mask => every (fun d : Mask => every (fun s : Slot =>
    decide (meet (meet b d) (oneBit s) ≠ 0 ↔ hit b s ∧ hit d s))))=true := by decide +kernel
  simp only [every_true,decide_eq_true_eq] at h
  exact h b d s

theorem loss (b : Mask) (s : Slot) (h : hit b s) : bits b = bits (turn s b)+1 := by
  revert h
  fin_cases b <;> fin_cases s <;> decide

theorem count (b : Mask) : ∑ s : Slot, (if hit b s then (1:ℝ) else 0) = bits b := by
  have h : ∑ s : Slot, (if hit b s then (1:ℕ) else 0) = bits b := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
    fin_cases b <;> decide
  simpa using congrArg (fun n : ℕ => (n:ℝ)) h

theorem orthogonal (y z : Mask) : (∑ d,χ d y*χ d z) = if y=z then 8 else 0 := by
  have h : every (fun y : Mask => every (fun z : Mask => decide
      (sumZ (fun d => parity d y*parity d z) = if y=z then 8 else 0)))=true := by
    decide +kernel
  simp only [every_true,decide_eq_true_eq] at h
  have hr := congrArg (fun n : ℤ => (n:ℝ)) (h y z)
  simpa [sumZ_eval,χ] using hr

theorem half_sum (d : Mask) : (∑ y,χ d y) = if d=0 then 8 else 0 := by
  have h := orthogonal d 0
  simp only [show ∀ y,χ y d=χ d y from fun y => sym _ _,
    show ∀ y,χ y 0=1 from fun y => (sym _ _).trans (zero _),mul_one] at h
  exact h

theorem shift (s : Slot) (h : Mask → ℝ) (b : Mask) :
    fourier (projection s h) b = if hit b s then fourier h b else 0 := by
  have he : (∑ y,χ b y*h (turn s y))=∑ y,(if hit b s then -χ b y else χ b y)*h y := by
    conv_lhs => rw [← turn_sum s (fun y => χ b y*h (turn s y))]
    simp only [flip,turn_twice]
  unfold fourier projection
  simp only [← mul_div_assoc,mul_sub,← Finset.sum_div,Finset.sum_sub_distrib,he]
  split <;> simp [neg_mul,Finset.sum_neg_distrib]

theorem removed (s : Slot) (h : Mask → ℝ) (b : Mask) :
    fourier (delete s h) (turn s b)=if hit b s then fourier h b else 0 := by
  rw [← shift]
  simp only [fourier,turn,delete,xor,mul_assoc,← mul_assoc (χ (oneBit s) _),
    square,one_mul]

theorem degree_sum (h : Mask → ℝ) (b : Mask) :
    (∑ s, fourier (projection s h) b)=(bits b:ℝ)*fourier h b := by
  rw [← count,Finset.sum_mul]
  simp only [shift,ite_mul,one_mul,zero_mul]

end UnitaryCapacity.Walsh

