module

public import Variance.Experiment
public import Variance.Compression
public import Variance.Local

@[expose] public section

noncomputable section
namespace Variance.Receiver

open Matrix Compression Local Experiment MeasureTheory
open scoped ComplexOrder ComplexConjugate InnerProductSpace
variable {α a d e : Type*} [Fintype α] [Fintype a] [Fintype d] [Fintype e]
    {f : α → ℝ → ℂ} {B : Bool → Matrix α α ℂ}

/-- Attach the finite Gram coordinates to the retained output. -/
def part (B : Bool → Matrix α α ℂ) (N : α → Matrix d a ℂ) (k : Bool × α) : Matrix d a ℂ :=
  ∑ i, B k.1 k.2 i • N i

def kraus (B : Bool → Matrix α α ℂ) (N : α → Matrix d a ℂ) (z : d) : Matrix (Bool × α) a ℂ :=
  Matrix.of fun k i => part B N k z i

omit [Fintype a] in
lemma part_pair (B : Bool → Matrix α α ℂ) (N : α → Matrix d a ℂ) (k : Bool × α) :
    (part B N k)ᴴ * part B N k =
      ∑ i, ∑ j, (conj (B k.1 k.2 i) * B k.1 k.2 j) • ((N i)ᴴ * N j) := by
  rw [part, conjTranspose_sum, Matrix.sum_mul]
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul,
    Complex.star_def, smul_smul, mul_comm]

lemma pair_sum (hf : squareIntegrable volume f) (hb : realizes f B) (i j : α) :
    (∑ k : Bool × α, conj (B k.1 k.2 i) * B k.1 k.2 j) = overlap volume f i j := by
  have he (b : Bool) : (∑ k, conj (B b k i) * B b k j) =
      ∫ x in half b, conj (f i x) * f j x := by
    have h := congrArg (fun M : Matrix α α ℂ => M i j) (hb b)
    simpa only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, overlap, of_apply] using h
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, he, he]
  exact intervalIntegral.integral_Iic_add_Ioi (hf i j).integrableOn (hf i j).integrableOn

omit [Fintype a] in
lemma completeness (hf : squareIntegrable volume f) (hb : realizes f B)
    (N : α → Matrix d a ℂ) :
    (∑ z, (kraus B N z)ᴴ * kraus B N z) =
    ∑ i, ∑ j, overlap volume f i j • ((N i)ᴴ * N j) := by
  have he : (∑ z, (kraus B N z)ᴴ * kraus B N z) =
      ∑ k, (part B N k)ᴴ * part B N k := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, kraus, of_apply, conjTranspose_apply]
    exact Finset.sum_comm
  simp only [he, part_pair, ← pair_sum hf hb, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def ket (X : Matrix d e ℂ) : Vec (d × e) :=
  WithLp.toLp 2 (fun z => X z.1 z.2)

def field (f : α → ℝ → ℂ) (N : α → Matrix d a ℂ) (X : Matrix a e ℂ) : ℝ → Vec (d × e) :=
  mix f (fun i => ket (N i * X))

lemma continuous_field (hf : ∀ i, Continuous (f i)) (N : α → Matrix d a ℂ)
    (X : Matrix a e ℂ) : Continuous (field f N X) :=
  continuous_finsetSum _ fun i _ => (hf i).smul continuous_const

lemma row_dilate (B : Bool → Matrix α α ℂ) (N : α → Matrix d a ℂ) (X : Matrix a e ℂ)
    (k : Bool × α) :
    Experiment.row (dilate (kraus B N) X) k = block (B k.1) (fun i => ket (N i * X)) k.2 := by
  ext z
  change ((kraus B N z.1) * X) k z.2 = _
  simp only [kraus, Matrix.mul_apply, of_apply, part, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, block, ket, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem all_tests [DecidableEq d] [DecidableEq e] {L : ℝ} (hL : 0 ≤ L) (hf : squareIntegrable volume f) (hb : realizes f B)
    (N : α → Matrix d a ℂ) (X : Matrix a e ℂ) (b : Bool) :
    observed Prod.fst b L (dilate (kraus B N) X) (field f N X) := by
  intro T
  simp only [row_dilate]
  exact restricted_map hL hf hb _ T.toEuclideanLin b

lemma field_add (f : α → ℝ → ℂ) (N : α → Matrix d a ℂ) (X Y : Matrix a e ℂ) :
    field f N (X+Y) = field f N X + field f N Y := by
  have he (U V : Matrix d e ℂ) : ket (U+V) = ket U + ket V := by
    ext z
    rfl
  funext x
  simp only [field, mix, Matrix.mul_add, he, smul_add, Finset.sum_add_distrib, Pi.add_apply]

open Real Scales Detection Set Entropy

variable [DecidableEq α] [DecidableEq a] [DecidableEq d] [DecidableEq e]

/-- Positive coherent information of the actual pair, before any local
receiver. Only the finite field, mass and kernel conditions occur as inputs. -/
theorem original_gap {L M D v r : ℝ}
    (h : 10000 ≤ M) (hd : 1/M ≤ D) (hd' : D ≤ M)
    (hv : 1/M ≤ v) (hv' : v ≤ M) (hr : 0 < r) (hr' : r ≤ 1) (hL : 0 ≤ L)
    (hf : squareIntegrable volume f) (hf' : ∀ i, Continuous (f i))
    (N : α → Matrix d a ℂ) (htp : (∑ i, ∑ j, overlap volume f i j • ((N i)ᴴ * N j)) = 1)
    (X Y : Matrix a e ℂ) (hw : 0 < weight X Y) (hw' : weight X Y ≤ size M)
    (hkern : ∀ x ∈ Icc (-(radius M)) (radius M), ∀ y ∈ Icc (-(radius M)) (radius M),
      ‖inner ℂ (field f N (X+Y) x) (field f N (X+Y) y) -
        ideal (1/sqrt (sqrt r)) (D/v) (sqrt v) x y‖ ≤ exp (-(cutoff M)^2/(32*M)))
    (hcorrect : weight X Y - sampled L true (field f N X) - sampled L false (field f N Y) ≤ 4*M) :
    1 / size M < coherent X Y hw := by
  obtain ⟨B,hb⟩ := exists_split hf
  have hk := (completeness hf hb N).trans htp
  let Z : Bool → ℝ → Vec (d × e) := fun b => if b then field f N X else field f N Y
  have hz : ∀ b, Continuous (Z b) := by
    intro b
    cases b <;> exact continuous_field hf' N _
  have hA : 0 ≤ radius M := (exp_pos _).le
  rw [field_add] at hkern
  have he := weight_dilate hk X Y
  have hp := lt_of_lt_of_eq hw he.symm
  refine lt_of_lt_of_le ?_ (receiver hk X Y hw hp)
  exact finite_experiment h hd hd' hv hv' hr hr' _ _ Prod.fst hp (he.trans_le hw') Z hz hkern
    (all_tests hA hf hb N X) (all_tests hA hf hb N Y) (all_tests hL hf hb N X true)
    (all_tests hL hf hb N Y false) (by rw [he]; exact hcorrect)

end Variance.Receiver
end
