module

public import UnitaryCapacity.Local
public import UnitaryCapacity.Path
public import UnitaryCapacity.Walsh

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Moving the eight four-dimensional blocks to sign outcomes.
The kernel tested by the path certificate is the slice used here. -/
namespace UnitaryCapacity.FourierBlocks
open PauliData Pauli UnitaryCapacity.Path Walsh Operators
open scoped ComplexOrder

abbrev LabelMask := Label × Mask

def mode (d : Mask) (i : Label) := toggle d (axis i)

def pack (X : Family) : Matrix LabelMask LabelMask ℝ :=
  Matrix.of fun a b => ∑ d,X d a.1 b.1 * (χ (mode d a.1) a.2 * χ (mode d b.1) b.2)

def response (b : ℝ) (y : Mask) (i : Label) : ℝ :=
  (if i=0 then 1 else b*Path.u) * χ (axis i) y

theorem pair_pack (X : Family) (y w : Mask) :
    Local.pair P (Local.slice (pack X) y w) = theta X y w := by
  simp only [Local.pair,Local.slice,pack,Matrix.of_apply,mode,χ,Complex.ofReal_sum,
    Finset.sum_smul,Complex.ofReal_mul,Complex.ofReal_intCast,theta,cross,sign,Int.cast_mul]

theorem pack_psd (X : Family) (hp : ∀ d,(Matrix.of (X d)).PosSemidef) :
    (pack X).PosSemidef := by
  let T (d) : Matrix Label LabelMask ℝ := Matrix.of fun i a =>
    if i=a.1 then χ (mode d i) a.2 else 0
  have he : pack X=∑ d,(T d)ᴴ * Matrix.of (X d) * T d := by
    ext a b
    simp [pack,T,Matrix.mul_apply,Matrix.sum_apply,mul_ite,ite_mul]
    simp only [mul_assoc,mul_comm]
  rw [he]
  exact Matrix.posSemidef_sum _ fun d _ => (hp d).conjTranspose_mul_mul_same _

theorem final_rank (d : Mask) (i j : Label) :
    atNode 4 d i j = (if i=0 then 1 else Path.u)*(if j=0 then 1 else Path.u) := by
  fin_cases i <;> fin_cases j <;> norm_num [atNode,node,PauliData.amp,Path.u]

theorem final_pack :
    pack (atNode 4)=Local.terminal (response 1) := by
  ext ⟨i,y⟩ ⟨j,z⟩
  have he (d : Mask) : atNode 4 d i j*(χ (mode d i) y*χ (mode d j) z) =
      χ d y*χ d z * (response 1 y i * response 1 z j) := by
    simp only [response,mode,Walsh.xor,final_rank,one_mul]
    ring
  simp only [pack,Local.terminal,of_apply,he,← Finset.sum_mul,orthogonal,Fintype.card_fin]
  by_cases hy : y=z
  · subst z; simp [mul_assoc]
  · simp [hy]

variable {J : Type} [Fintype J]

def energy (C : Matrix (J × Label) (J × Label) ℝ) (X : Family)
    (f g : J → Mask → ℝ) :=
  ∑ j,∑ k,∑ i,∑ l,∑ d, C (j,i) (k,l)*X d i l *
    (fourier (f j) (mode d i)*fourier (g k) (mode d l))

theorem transpose_five {I L V Y Z : Type} [Fintype I] [Fintype L] [Fintype V] [Fintype Y]
    [Fintype Z] (f : I → L → V → Y → Z → ℝ) :
    (∑ i,∑ l,∑ v,∑ y,∑ z,f i l v y z) = ∑ y,∑ z,∑ i,∑ l,∑ v,f i l v y z := by
  have h : (∑ p : (I × L) × V, ∑ q : Y × Z, f p.1.1 p.1.2 p.2 q.1 q.2) =
      ∑ q : Y × Z,∑ p : (I × L) × V,f p.1.1 p.1.2 p.2 q.1 q.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

theorem outcome (C : Matrix (J × Label) (J × Label) ℝ) (X : Family)
    (f g : J → Mask → ℝ) :
    energy C X f g=Local.cost C (pack X) f g := by
  unfold energy Local.cost
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Local.integrate,Local.slice,pack,Matrix.of_apply,fourier,Finset.sum_mul,
    Finset.mul_sum]
  rw [transpose_five,Finset.sum_comm]
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem nonneg {C : Matrix (J × Label) (J × Label) ℝ} (hc : C.PosSemidef)
    (X : Family) (hp : ∀ d,(Matrix.of (X d)).PosSemidef) (f : J → Mask → ℝ) :
    0 ≤ energy C X f f := by
  have h := Local.tensor_weight hc (pack_psd X hp)
  have h' := h.dotProduct_mulVec_nonneg (fun t => f t.1 t.2)
  rw [outcome]
  simp only [dotProduct,Pi.star_apply,star_trivial,Matrix.mulVec,of_apply,
    Fintype.sum_prod_type,Finset.mul_sum] at h'
  unfold Local.cost
  refine h'.trans_eq ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc,mul_comm]

end UnitaryCapacity.FourierBlocks

