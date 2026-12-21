module

public import GaussianActivationFull.HalfLoss
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

open Filter
open scoped Topology
variable (T : Triad) (D : Data)

def list : Fin 3 → Vec := ![T.u,T.v,T.w]

def col (x : Vec) : Fin 3 → ℝ := ![x.1.1,x.1.2,x.2]

def changeAxes : M3 := .of fun i j => col (list T j) i

lemma row_dot (x y : Vec) : (∑ i, col x i * col y i) = dot x y := by
  simp [dot,dotR,col,Fin.sum_univ_succ,add_assoc]

lemma orthogonality : (changeAxes T)ᵀ * changeAxes T = 1 := by
  ext i j
  rw [mul_apply]
  simp only [transpose_apply,changeAxes,of_apply,row_dot]
  fin_cases i <;> fin_cases j <;>
    norm_num [list,T.uu,T.vv,T.ww,T.uv,T.uw,T.vw,dot_comm T.v T.u,
      dot_comm T.w T.u,dot_comm T.w T.v,Matrix.one_apply]

lemma twist_form (x y : Vec) :
    (∑ j, (∑ i, col x i * twist D i j) * col y j) = D.L x y := by
  simp [twist,col,Fin.sum_univ_succ,Data.L,dotR,rot]
  ring

lemma rotated_L :
    LR D (list T) = (changeAxes T)ᵀ * twist D * changeAxes T := by
  ext i j
  simp only [LR,of_apply,mul_apply,transpose_apply,changeAxes,twist_form]

lemma rotated_det :
    det (LR D (list T)) = (D.a^2+D.b^2)*D.k := by
  rw [rotated_L,det_mul,det_mul,mul_right_comm,← det_mul,orthogonality,det_one,
    one_mul,twist_det]

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

open Filter
open scoped Topology
variable (T : Triad) (D : Data)

abbrev Six := Fin 3 ⊕ Fin 3
def rearrange : Six → Six :=
  Sum.elim ![Sum.inl 0,Sum.inl 2,Sum.inr 1] ![Sum.inl 1,Sum.inr 0,Sum.inr 2]

def order : Six ≃ Six :=
  ⟨rearrange,Sum.elim ![Sum.inl 0,Sum.inr 0,Sum.inl 1] ![Sum.inr 1,Sum.inl 2,Sum.inr 2],
    by rintro (x|x) <;> fin_cases x <;> rfl,
    by rintro (x|x) <;> fin_cases x <;> rfl⟩

def compressed (δ t : ℝ) : M3 :=
  !![D.Y T.u T.u,D.Y T.u T.w,t*D.L T.u T.v;
    D.Y T.w T.u,D.Y T.w T.w+δ,t*D.L T.w T.v;
    t*D.L T.u T.v,t*D.L T.w T.v,D.Y T.v T.v]

def noiseMatrix (t : ℝ) : Matrix Six Six ℝ :=
  let Y : M3 := .of fun i j => D.Y (list T i) (list T j)
  fromBlocks Y (t • LR D (list T)) (t • (LR D (list T))ᵀ) Y

def pencil6 (r δ t : ℝ) :=
  fromBlocks (QQ D (list T) (input T r δ)) (t • LR D (list T))
    (t • (LR D (list T))ᵀ) (PP D (list T) (input T r δ))

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

open Filter
open scoped Topology
variable (T : Triad) (D : Data)

def turned (t : ℝ) := (noiseMatrix T D t).submatrix order order

def signal (r δ : ℝ) : Six → ℝ :=
  Sum.elim ![r⁻¹,r⁻¹+δ,r⁻¹] (fun _ => r)

lemma turned_pencil (r δ t : ℝ) : (pencil6 T D r δ t).submatrix order order =
    turned T D t + diagonal (signal r δ) := by
  have h (v : Vec) : dot v 0 = 0 := by simp [dot,dotR]
  have hvu := (dot_comm T.v T.u).trans T.uv
  have hwu := (dot_comm T.w T.u).trans T.uw
  have hwv := (dot_comm T.w T.v).trans T.vw
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pencil6,turned,order,rearrange,signal,QQ,PP,input,single_val,noiseMatrix,diagonal_apply,
      list,h,hvu,hwu,hwv,T.uu,T.vv,T.ww,T.uv,T.uw,T.vw] <;> ring

def small (δ : ℝ) : Fin 3 → ℝ := ![0,δ,0]

lemma compression (δ t : ℝ) :
    (turned T D t).toBlocks₁₁ + diagonal (small δ) = compressed T D δ t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turned,noiseMatrix,order,rearrange,list,LR,compressed,small,diagonal_apply,
      Matrix.toBlocks₁₁]

def weight (q : ℝ) : Six → ℝ := Sum.elim (fun _ => 1) (fun _ => q)

lemma weight_det (q : ℝ) : det (diagonal (weight q)) = q^3 := by
  rw [det_diagonal,Fintype.prod_sum_type]
  simp [weight]

def regularized (δ t q : ℝ) : Matrix Six Six ℝ :=
  diagonal (weight q) * turned T D t +
    diagonal (Sum.elim (fun i => q + small δ i) (fun _ => 1))

lemma rescaled (hr : 0 < r) (δ t : ℝ) :
    regularized T D δ t r⁻¹ = diagonal (weight r⁻¹) * (pencil6 T D r δ t).submatrix order order := by
  rw [turned_pencil,mul_add,regularized,diagonal_mul_diagonal]
  congr 2
  funext i
  rcases i with i|i
  · fin_cases i <;> simp [weight,signal,small]
  exact (inv_mul_cancel₀ hr.ne').symm

lemma scaled_det (hr : 0 < r) (δ t : ℝ) :
    det (regularized T D δ t r⁻¹) = (r⁻¹)^3 * det (pencil6 T D r δ t) := by
  rw [rescaled T D hr,det_mul,weight_det,det_submatrix_equiv_self]

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

open Filter
open scoped Topology
variable (T : Triad) (D : Data)

lemma zero_rows (δ t : ℝ) :
    regularized T D δ t 0 = fromBlocks (compressed T D δ t) (turned T D t).toBlocks₁₂ 0 1 := by
  rw [← compression]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [regularized,weight,diagonal_mul,Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,
      diagonal_apply,Matrix.one_apply]

lemma regular_cont (δ t : ℝ) : Continuous (regularized T D δ t) := by
  apply continuous_matrix
  intro i j
  rw [show (fun q => regularized T D δ t q i j) = fun q =>
    weight q i * turned T D t i j +
      (diagonal (Sum.elim (fun k => q + small δ k) (fun _ : Fin 3 => (1:ℝ)))) i j by
        funext q; rw [regularized,Matrix.add_apply,diagonal_mul]]
  rcases i with i|i <;> simp only [weight,diagonal_apply,Sum.elim_inl,Sum.elim_inr] <;>
    split <;> fun_prop

lemma limit_det (δ t : ℝ) : Tendsto (fun r : ℝ => (r⁻¹)^3 * det (pencil6 T D r δ t))
    atTop (𝓝 (det (compressed T D δ t))) := by
  have h := ((regular_cont T D δ t).matrix_det.tendsto 0).comp tendsto_inv_atTop_zero
  simp only [Function.comp_def,zero_rows,det_fromBlocks_zero₂₁,det_one,mul_one] at h
  exact h.congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr using scaled_det T D hr δ t)

end GaussianActivation.Loss

end
