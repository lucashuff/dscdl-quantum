module

public import UnitaryCapacity.Transport

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Adding one site to a product of channels is unitarily equivalent
to applying its amplification. The input may be any complex matrix. -/
namespace UnitaryCapacity.InsertChannel
open Operators Channel Distance Stationary Products
open Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem with_aux {A E R : Type} [Fintype A] [Fintype R] [DecidableEq R] [Fintype E]
    (K : E → Matrix A A ℂ) (X : Matrix A A ℂ) (Y : Matrix R R ℂ) :
    recv (amp K R) (X ⊗ₖ Y)=recv K X ⊗ₖ Y := by
  simp only [recv,amp,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]
  ext p q
  simp [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]

variable {S : Type} [Fintype S] [DecidableEq S] {E A : S → Type}
    [∀ s,Fintype (A s)] [∀ s,DecidableEq (A s)] [∀ s,Fintype (E s)]

abbrev Rest (A : S → Type) (i : S) := ∀ j : {s // s ≠ i},A j

def part (K : ∀ s,E s → Matrix (A s) (A s) ℂ) (T : Finset S)
    (s : S) : E s ⊕ Unit → Matrix (A s) (A s) ℂ :=
  if s ∈ T then Sum.elim (K s) (fun _ => 0) else Sum.elim (fun _ => 0) (fun _ => 1)

omit [Fintype S] in
theorem single (K : ∀ s,E s → Matrix (A s) (A s) ℂ) (T : Finset S) (s : S)
    (X : Matrix (A s) (A s) ℂ) :
    recv (part K T s) X=if s ∈ T then recv (K s) X else X := by
  by_cases h : s ∈ T <;> simp [recv,part,h,Fintype.sum_sum_type]

omit [(s : S) → Fintype (A s)] [(s : S) → DecidableEq (A s)] in
theorem separate (i : S) (X : ∀ s,Matrix (A s) (A s) ℂ) :
    let e := Equiv.piSplitAt i A
    (tensor X).submatrix e.symm e.symm =
    X i ⊗ₖ tensor (S := {s // s ≠ i}) (A := fun s => A s) (B := fun s => A s)
      (fun s => X s) := by
  intro e
  ext p q
  obtain ⟨p,rfl⟩ := e.surjective p
  obtain ⟨q,rfl⟩ := e.surjective q
  rw [Matrix.submatrix_apply,e.symm_apply_apply,e.symm_apply_apply]
  change (∏ j,X j (p j) (q j)) = X i (p i) (q i) *
    ∏ j : {s // s ≠ i},X j (p j) (q j)
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  rw [Finset.prod_subtype (p := fun s => s ≠ i) (univ.erase i) (by simp)]

theorem order (K : ∀ s,E s → Matrix (A s) (A s) ℂ) (T : Finset S)
    (i : S) (hi : i ∉ T) (X : Matrix (∀ s,A s) (∀ s,A s) ℂ) :
    let e := Equiv.piSplitAt i A
    (recv (prodK (part K (insert i T))) X).submatrix e.symm e.symm =
      recv (amp (K i) (Rest A i)) ((recv (prodK (part K T)) X).submatrix e.symm e.symm) := by
  intro e
  have h (Z : ∀ s,Matrix (A s) (A s) ℂ) :
      (recv (prodK (part K (insert i T))) (tensor Z)).submatrix e.symm e.symm =
      recv (amp (K i) (Rest A i)) ((recv (prodK (part K T)) (tensor Z)).submatrix e.symm e.symm) := by
    have he : (fun s : {s // s ≠ i} => recv (part K (insert i T) s) (Z s))=
        (fun s : {s // s ≠ i} => recv (part K T s) (Z s)) := by
      funext s
      simp [single,s.property]
    rw [recv_tensor,recv_tensor,separate i,separate i,he,with_aux,single K _ i,single K T i,
      ite_eq_left (mem_insert_self i T),ite_eq_right hi]
  let L := (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap
  let F := L.comp (recvL (prodK (part K (insert i T))))
  let G := (recvL (amp (K i) (Rest A i))).comp (L.comp (recvL (prodK (part K T))))
  change F X=G X
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hm : Matrix.single x y (X x y)=X x y • Matrix.single x y (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [hm,map_smul,map_smul,← tensor_single x y]
  exact congrArg (fun Z => X x y • Z) (h _)

end UnitaryCapacity.InsertChannel
