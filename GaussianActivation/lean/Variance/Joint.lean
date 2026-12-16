module

public import Variance.Products

@[expose] public section

noncomputable section
namespace Variance.Joint
open Channel Matrix
open scoped ComplexOrder
variable {A B X I : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype I]
    [DecidableEq A] [DecidableEq B]

/-- Include receiver matrices as the first or second factor. -/
def left (T : Op B) : Op (B × B) :=
  of fun x y => if x.2 = y.2 then T x.1 y.1 else 0
def right (T : Op B) : Op (B × B) :=
  of fun x y => if x.1 = y.1 then T x.2 y.2 else 0

omit [Fintype B] in
lemma left_star (T : Op B) : (left T)ᴴ = left Tᴴ := by
  ext x y
  simp [left, eq_comm,apply_ite (starRingEnd ℂ)]
omit [Fintype B] in
lemma right_star (T : Op B) : (right T)ᴴ = right Tᴴ := by
  ext x y
  simp [right, eq_comm,apply_ite (starRingEnd ℂ)]

lemma left_mul (U V : Op B) : left U * left V = left (U*V) := by
  ext x y
  simp [Matrix.mul_apply,left,Fintype.sum_prod_type,ite_mul,mul_ite,Finset.sum_ite_irrel]

lemma right_mul (U V : Op B) : right U * right V = right (U*V) := by
  ext x y
  simp [Matrix.mul_apply,right,Fintype.sum_prod_type_right,ite_mul,mul_ite,Finset.sum_ite_irrel]

lemma commute (U V : Op B) : left U * right V = right V * left U := by
  ext x y
  simp [Matrix.mul_apply,left,right,Fintype.sum_prod_type,mul_ite,mul_comm]

omit [Fintype B] in
lemma left_unit : left (1:Op B) = 1 := by
  ext ⟨x,y⟩ ⟨z,w⟩
  simp [left,Matrix.one_apply,ite_and]
  split_ifs <;> simp_all

def first (e : X ≃ (B × B)) : Heis X B where
  toFun T := (left T).submatrix e e
  map_add' T S := by ext i j; simp [left]; split <;> simp
  map_smul' z T := by ext i j; simp [left,mul_ite]

def second (e : X ≃ (B × B)) : Heis X B where
  toFun T := (right T).submatrix e e
  map_add' T S := by ext i j; simp [right]; split <;> simp
  map_smul' z T := by ext i j; simp [right,mul_ite]

omit [Fintype B] [Fintype X] in
lemma first_one [DecidableEq X] (e : X ≃ (B × B)) :
    first e 1 = 1 := by
  change (left (1:Op B)).submatrix e e = 1
  rw [left_unit,submatrix_one_equiv]

omit [DecidableEq B] in
lemma split_cost (T : Op B) :
    let L := (2:ℂ)⁻¹ • (T + Tᴴ)
    let P := (2:ℂ)⁻¹ • (T - Tᴴ)
    L * L - P * P = symmCost T := by
  simp only [symmCost, Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub]
  module

lemma joint_cost (e : X ≃ (B × B)) (L P : Op B) (hL : Lᴴ = L) (hP : Pᴴ = -P) :
    (first e L + second e P)ᴴ * (first e L + second e P) =
      first e (L*L) - second e (P*P) := by
  have hn : right (-P) = -right P := by ext i j; simp [right]; split <;> simp
  change ((left L + right P).submatrix e e)ᴴ * (left L + right P).submatrix e e =
    (left (L*L) - right (P*P)).submatrix e e
  rw [conjTranspose_submatrix,submatrix_mul_equiv,conjTranspose_add,
    left_star,right_star,hL,hP,hn,← sub_eq_add_neg,Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_add,commute, left_mul,right_mul]
  congr 1
  abel

/-- A joint output with the same marginal twice forces the variance order. -/
theorem compatible (e : X ≃ (B × B)) (J : I → Matrix X A ℂ) (Φ : Heis A B)
    (hJ : ∑ i, (J i)ᴴ * J i = 1) (hL : ∀ T, pull J (first e T) = Φ T)
    (hR : ∀ T, pull J (second e T) = Φ T) : Holds Φ := by
  intro T
  let L := (2:ℂ)⁻¹ • (T + Tᴴ)
  let P := (2:ℂ)⁻¹ • (T - Tᴴ)
  have h₁ : Lᴴ = L := by simp [L,add_comm]
  have h₂ : Pᴴ = -P := by simp [P,← smul_neg]
  have ht : L+P = T := by unfold L P; module
  have hg : L*L-P*P = symmCost T := split_cost T
  have h := schwarz J hJ (first e L + second e P)
  rw [joint_cost e L P h₁ h₂,map_sub,hL,hR,← map_sub,hg,map_add,hL,hR,← map_add,ht] at h
  exact h

open Tensor
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def regroup (κ B : Type*) : (κ → B × B) ≃ ((κ → B) × (κ → B)) where
  toFun x := (fun i => (x i).1,fun i => (x i).2)
  invFun x i := (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype B] [DecidableEq κ] in
lemma first_pack (T : κ → Op B) :
    first (regroup κ B) (pack T) = pack (fun i => left (T i)) := by
  ext x y
  change (if (fun i => (x i).2) = (fun i => (y i).2) then
    ∏ i, T i (x i).1 (y i).1 else 0) =
    ∏ i, if (x i).2 = (y i).2 then T i (x i).1 (y i).1 else 0
  split
  next h => exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

omit [Fintype B] [DecidableEq κ] in
lemma second_pack (T : κ → Op B) :
    second (regroup κ B) (pack T) = pack (fun i => right (T i)) := by
  ext x y
  change (if (fun i => (x i).1) = (fun i => (y i).1) then
    ∏ i, T i (x i).2 (y i).2 else 0) =
    ∏ i, if (x i).1 = (y i).1 then T i (x i).2 (y i).2 else 0
  split
  next h => exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

/-- Preservation of the order under every tensor power of a broadcastable
channel, including completely arbitrary collective receiver matrices. -/
theorem all_powers {D : Type*} [Fintype D] (κ : Type*) [Fintype κ] [DecidableEq κ]
    (J : I → Matrix (B × B) A ℂ) (K : D → Matrix B A ℂ)
    (hJ : ∑ i, (J i)ᴴ * J i = 1)
    (hL : ∀ T, pull J (left T) = pull K T)
    (hR : ∀ T, pull J (right T) = pull K T) :
    Holds (pull (family κ K)) := by
  apply compatible (regroup κ B) (family κ J) _ (trace_preserving hJ)
  · suffices h : (pull (family κ J)).comp (first (regroup κ B)) = pull (family κ K) from
      fun T => DFunLike.congr_fun h T
    apply ext_pack
    intro T
    simp only [LinearMap.comp_apply,first_pack,pull_pack,hL]
  · suffices h : (pull (family κ J)).comp (second (regroup κ B)) = pull (family κ K) from
      fun T => DFunLike.congr_fun h T
    apply ext_pack
    intro T
    simp only [LinearMap.comp_apply,second_pack,pull_pack,hR]

end Variance.Joint
end
