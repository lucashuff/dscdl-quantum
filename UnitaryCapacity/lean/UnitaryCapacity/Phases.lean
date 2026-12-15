module

public import UnitaryCapacity.Bloch

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exact Pauli phases for the physical weighted columns. For each
choice of the two error labels and the input label only one test label
survives. All 256 trace coefficients are checked by integer arithmetic. -/
namespace UnitaryCapacity.Phases
open PauliData Pauli Exact Walsh
open scoped ComplexOrder

def tag (j k i : Label) := Fin.ofNat 4 (j.val ^^^ k.val ^^^ i.val)
def phase : Label → Label → Label → GI := ![
  ![![(1,0),(1,0),(1,0),(1,0)],![(1,0),(1,0),(0,-1),(0,1)],![(1,0),(0,1),(1,0),(0,-1)],![(1,0),(0,-1),(0,1),(1,0)]],
  ![![(1,0),(1,0),(0,1),(0,-1)],![(1,0),(1,0),(-1,0),(-1,0)],![(0,1),(1,0),(1,0),(0,-1)],![(0,-1),(1,0),(0,1),(1,0)]],
  ![![(1,0),(0,-1),(1,0),(0,1)],![(0,-1),(1,0),(1,0),(0,1)],![(1,0),(-1,0),(1,0),(-1,0)],![(0,1),(0,-1),(1,0),(1,0)]],
  ![![(1,0),(0,1),(0,-1),(1,0)],![(0,1),(1,0),(0,-1),(1,0)],![(0,-1),(0,1),(1,0),(1,0)],![(1,0),(-1,0),(-1,0),(1,0)]]]

def raw (b j i k : Label) : GI :=
  let X := productT (productT (productT (sig b) (sig j)) (sig i)) (sig k)
  addG (X 0 0) (X 1 1)

theorem raw_eq (b j i k : Label) :
    raw b j i k = if b=tag j k i then scaleG 2 (phase j k i) else (0,0) := by
  have h : every (fun b => every (fun j => every (fun i => every (fun k =>
    decide (raw b j i k = if b=tag j k i then scaleG 2 (phase j k i) else (0,0))))))=true := by
    decide +kernel
  simp only [every_true,decide_eq_true_eq] at h
  exact h b j i k

theorem trace_eq (b j i k : Label) :
    (P b * P j * P i * P k).trace/2 =
      if b=tag j k i then evalG (phase j k i) else 0 := by
  have h : (P b * P j * P i * P k).trace=evalG (raw b j i k) := by
    simp only [P,← product_eval]
    simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,raw,matrix,add_eval]
    rfl
  rw [h,raw_eq]
  split
  · rw [scale_eval,Int.cast_ofNat]
    ring
  · simp [evalG,Complex.ext_iff]

theorem tag_sym (j k i : Label) : tag k j i=tag j k i := by
  unfold tag
  rw [Nat.xor_comm k.val]

theorem phase_sym (j k i : Label) : phase k j i=conjG (phase j k i) := by
  have h : every (fun j => every (fun k => every (fun i =>
    decide (phase k j i=conjG (phase j k i)))))=true := by decide +kernel
  simp only [every_true,decide_eq_true_eq] at h
  exact h j k i

def gate (t : Label → ℝ) (b : Label) := if b=0 then (1:ℝ) else t b

def mix (t : Label → ℝ) (x : Mask → Label → ℝ) (j k : Label) :=
  ∑ i, ((gate t (tag j k i) * x (toggle (axis i) (axis (tag j k i))) i : ℝ) : ℂ)*
    evalG (phase j k i)

theorem mix_sym (t : Label → ℝ) (x : Mask → Label → ℝ) (j k : Label) :
    mix t x k j=star (mix t x j k) := by
  simp only [mix,star_sum,star_mul,tag_sym j k,phase_sym j k,conj_eval,Complex.star_def,
    Complex.conj_ofReal,mul_comm]

def diagonalEntry (t : Label → ℝ) (x : Label → ℝ) (j : Label) :=
  ∑ i, (Bloch.commute j i:ℝ)*gate t i*x i

theorem diag_phase (j i : Label) : phase j j i=(Bloch.commute j i,0) := by
  fin_cases j <;> fin_cases i <;> decide

theorem same (j i : Label) : tag j j i=i := by
  fin_cases j <;> fin_cases i <;> decide

theorem cancel (i : Label) : toggle (axis i) (axis i)=0 := by fin_cases i <;> decide

theorem diag (t : Label → ℝ) (x : Mask → Label → ℝ) (j : Label) :
    mix t x j j=diagonalEntry t (x 0) j := by
  simp only [mix,same,cancel,diag_phase,real_eval,diagonalEntry,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_intCast]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem normal (t : Label → ℝ) (x : Mask → Label → ℝ) (j : Label) :
    Complex.normSq (mix t x j j)=diagonalEntry t (x 0) j ^ 2 := by
  rw [diag,Complex.normSq_ofReal,sq]

theorem square_01 (t : Label → ℝ) (x : Mask → Label → ℝ) :
    Complex.normSq (mix t x 0 1) =
      (x 1 1+t 1*x 1 0)^2+(t 3*x 6 2-t 2*x 6 3)^2 := by
  norm_num [mix,Fin.sum_univ_succ,tag,gate,phase,evalG,axis,toggle,Fin.ofNat,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem square_02 (t : Label → ℝ) (x : Mask → Label → ℝ) :
    Complex.normSq (mix t x 0 2) =
      (x 2 2+t 2*x 2 0)^2+(t 3*x 5 1-t 1*x 5 3)^2 := by
  norm_num [mix,Fin.sum_univ_succ,tag,gate,phase,evalG,axis,toggle,Fin.ofNat,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem square_03 (t : Label → ℝ) (x : Mask → Label → ℝ) :
    Complex.normSq (mix t x 0 3) =
      (x 4 3+t 3*x 4 0)^2+(t 2*x 3 1-t 1*x 3 2)^2 := by
  norm_num [mix,Fin.sum_univ_succ,tag,gate,phase,evalG,axis,toggle,Fin.ofNat,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem square_12 (t : Label → ℝ) (x : Mask → Label → ℝ) :
    Complex.normSq (mix t x 1 2) =
      (x 4 3-t 3*x 4 0)^2+(t 2*x 3 1+t 1*x 3 2)^2 := by
  norm_num [mix,Fin.sum_univ_succ,tag,gate,phase,evalG,axis,toggle,Fin.ofNat,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem square_13 (t : Label → ℝ) (x : Mask → Label → ℝ) :
    Complex.normSq (mix t x 1 3) =
      (x 2 2-t 2*x 2 0)^2+(t 3*x 5 1+t 1*x 5 3)^2 := by
  norm_num [mix,Fin.sum_univ_succ,tag,gate,phase,evalG,axis,toggle,Fin.ofNat,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem square_23 (t : Label → ℝ) (x : Mask → Label → ℝ) :
    Complex.normSq (mix t x 2 3) =
      (x 1 1-t 1*x 1 0)^2+(t 3*x 6 2+t 2*x 6 3)^2 := by
  norm_num [mix,Fin.sum_univ_succ,tag,gate,phase,evalG,axis,toggle,Fin.ofNat,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

end UnitaryCapacity.Phases

