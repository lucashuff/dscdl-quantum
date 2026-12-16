module

public import Variance.Channel
public import Variance.Processing

@[expose] public section

noncomputable section
namespace Variance.Local

open Matrix Entropy Processing
open scoped ComplexOrder

variable {a b e q : Type*} [Fintype a] [Fintype b] [Fintype e] [Fintype q]
    {K : q → Matrix b a ℂ}

/-- The Schrödinger action of a finite Kraus family. -/
def push (K : q → Matrix b a ℂ) (A : Op a) : Op b := ∑ j, K j * A * (K j)ᴴ

/-- Apply the channel to the row index of a pure joint coefficient matrix.
The discarded index lists the new Kraus label followed by the old environment. -/
def dilate (K : q → Matrix b a ℂ) (X : Matrix a e ℂ) : Matrix b (q × e) ℂ :=
  Matrix.of fun i u => (K u.1 * X) i u.2

lemma trace_dual (K : q → Matrix b a ℂ) (A : Op a) (T : Op b) :
    tr (A * Channel.pull K T) = tr (push K A * T) := by
  simp only [tr, Channel.pull_apply, push, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm _ (K j)]
  simp only [Matrix.mul_assoc]

omit [Fintype b] in
lemma out_retained (K : q → Matrix b a ℂ) (X : Matrix a e ℂ) :
    retained (dilate K X) = push K (retained X) := by
  have he (j) : K j * retained X * (K j)ᴴ = retained (K j * X) := by
    simp only [retained, conjTranspose_mul, Matrix.mul_assoc]
  simp only [push, he]
  ext i j
  simp only [retained, Matrix.mul_apply, dilate, Matrix.of_apply, conjTranspose_apply,
    Matrix.sum_apply, Fintype.sum_prod_type]

variable [DecidableEq a] [DecidableEq b] [DecidableEq q] [DecidableEq e]

omit [DecidableEq q] in
lemma preserves (hk : ∑ j, (K j)ᴴ*K j = 1) (A : Op a) :
    tr (push K A) = tr A := by
  have h := trace_dual K A 1
  rw [Channel.pull_one K hk, Matrix.mul_one, Matrix.mul_one] at h
  exact h.symm

omit [DecidableEq e] [DecidableEq q] in
lemma weight_dilate (hk : ∑ j, (K j)ᴴ*K j = 1) (X Y : Matrix a e ℂ) :
    weight (dilate K X) (dilate K Y) = weight X Y := by
  rw [weight, weight, tr_add, tr_add, out_retained, out_retained, preserves hk, preserves hk]

omit [DecidableEq q] in
lemma uncertainty_push {A C : Op a} {Y Z : Op b} (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hY : Y.PosSemidef) (hZ : Z.PosSemidef)
    (hk : ∑ j, (K j)ᴴ*K j = 1) (hy : Y = push K A) (hz : Z = push K C) :
    uncertainty hA hC ≤ uncertainty hY hZ := by
  apply data_processing hA hC hY hZ (Channel.pull K) (Channel.pull_one K hk)
    (Channel.schwarz K hk) (Channel.pull_star K)
  · intro T
    rw [hy, trace_dual]
  · intro T
    rw [hz, trace_dual]

def cut (j : q) : Matrix e (q × e) ℂ :=
  Matrix.of fun t u => if (j,t) = u then 1 else 0

lemma cut_apply {c : Type*} (j : q) (X : Matrix (q × e) c ℂ) (i : e) (k : c) :
    (cut (e := e) j * X) i k = X (j,i) k := by
  simp [Matrix.mul_apply, cut]

lemma cut_pair (j : q) (X : Op (q × e)) (i k : e) :
    (cut (e := e) j * X * (cut (e := e) j)ᴴ) i k = X (j,i) (j,k) := by
  simp only [Matrix.mul_assoc, cut_apply]
  simp [Matrix.mul_apply, cut]

theorem cut_tp : ∑ j : q, (cut j)ᴴ * (cut j : Matrix e (q × e) ℂ) = 1 := by
  ext ⟨i,v⟩ ⟨k,w⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, cut, Matrix.one_apply, Prod.mk.injEq, ite_and, eq_comm]
  split_ifs <;> simp

omit [DecidableEq b] in
lemma out_discarded (hk : ∑ j, (K j)ᴴ*K j = 1) (X : Matrix a e ℂ) :
    discarded X = push (cut (e := e) (q := q)) (discarded (dilate K X)) := by
  have h : (∑ j, (K j * X)ᴴ * (K j * X)) = Xᴴ * X := by
    simp only [conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.sum_mul]
    simp_rw [Matrix.mul_assoc Xᴴ]
    rw [← Matrix.mul_sum, hk, Matrix.mul_one]
  ext i k
  rw [push, Matrix.sum_apply]
  simp only [cut_pair, discarded, transpose_apply, ← h, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- A local receiver preserves mass and can only lower the coherent
information. The comparison includes the receiver's entire extra environment. -/
theorem receiver (hk : ∑ j, (K j)ᴴ*K j = 1) (X Y : Matrix a e ℂ)
    (h : 0 < weight X Y) (h' : 0 < weight (dilate K X) (dilate K Y)) :
    coherent (dilate K X) (dilate K Y) h' ≤ coherent X Y h := by
  have hr := uncertainty_push (retained_psd X) (retained_psd Y)
    (retained_psd (dilate K X)) (retained_psd (dilate K Y)) hk
    (out_retained K X) (out_retained K Y)
  have hd := uncertainty_push (discarded_psd (dilate K X)) (discarded_psd (dilate K Y))
    (discarded_psd X) (discarded_psd Y) cut_tp (out_discarded hk X) (out_discarded hk Y)
  have hc := cancellation (dilate K X) (dilate K Y) h'
  have hxy := weight_dilate hk X Y
  apply le_of_mul_le_mul_left _ h
  calc
    _ = weight (dilate K X) (dilate K Y) * coherent (dilate K X) (dilate K Y) h' :=
      congrArg (· * coherent (dilate K X) (dilate K Y) h') hxy.symm
    _ ≤ _ := by rw [hc, cancellation]; exact sub_le_sub hd hr

end Variance.Local
end
