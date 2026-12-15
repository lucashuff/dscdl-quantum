module

public import UnitaryCapacity.PauliReference
public import UnitaryCapacity.FourierBlocks

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Domination of the Kraus-weighted Gram matrix by the initial
Walsh blocks. The support can have any size from one through four. -/
namespace UnitaryCapacity.PauliGram
open Operators Channel PauliData Pauli Walsh Bloch Phases Physical
open UnitaryCapacity.Path FourierBlocks PauliChannel PauliReference
open scoped ComplexOrder

def column (p : Weights) (a : LabelMask) :=
  weighted (L p) (r p) (R a.1) (V p a.2)

def transform (w : LabelMask → ℝ) (d : Mask) (i : Label) :=
  fourier (fun y => w (i,y)) (mode d i)

theorem test (p : Weights) (b i : Label) (j k : Support p) :
    weighted (L p) (r p) (R i) (P b) j k =
    (r p j:ℂ)*r p k * (if b=tag j.val k.val i then Exact.evalG (phase j.val k.val i)
      else 0) := by
  rw [weighted_entry,← trace_eq]
  simp only [L,K,R,conjTranspose_smul,(hermitian _).eq,Complex.star_def,
    Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    ← Matrix.mul_assoc]
  have hj : (r p j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (r_pos p j).ne'
  have hk : (r p k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (r_pos p k).ne'
  rw [← r_sq p j,← r_sq p k,Complex.ofReal_pow,Complex.ofReal_pow]
  field_simp

theorem entry (p : Weights) (i : Label) (y : Mask) (j k : Support p) :
    column p (i,y) j k =
      (r p j:ℂ)*r p k * ((gate (tilt p) (tag j.val k.val i) *
        χ (axis (tag j.val k.val i)) y:ℝ):ℂ)*Exact.evalG (phase j.val k.val i) := by
  simp only [column,V,avg,weighted_sum_right,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,test,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem mode_tag (i b : Label) : mode (toggle (axis i) (axis b)) i=axis b := by
  fin_cases i <;> fin_cases b <;> decide

theorem combination (p : Weights) (w : LabelMask → ℝ) (j k : Support p) :
    (∑ a,(w a:ℂ) • column p a) j k =
      (r p j:ℂ)*r p k*mix (tilt p) (transform w) j.val k.val := by
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,
    entry,mix,transform,mode_tag,fourier,Finset.mul_sum,Finset.sum_mul,Complex.ofReal_mul,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem restrict_sum (p : Weights) (f : Label → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Support p, f i.val ≤ ∑ i,f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < p i) f]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hf _)

theorem square_bound (p : Weights) (w : LabelMask → ℝ) :
    hsSq (∑ a,(w a:ℂ) • column p a) ≤ ∑ j,∑ k,piece p (transform w) j k := by
  rw [hsSq_entries]
  have hn (j k) : 0 ≤ piece p (transform w) j k :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Complex.normSq_nonneg _)
  refine le_trans ?_ (restrict_sum p (fun j => ∑ k,piece p (transform w) j k)
    (fun j => Finset.sum_nonneg fun k _ => hn j k))
  refine Finset.sum_le_sum fun j _ => le_trans ?_ (restrict_sum p _ (hn j.val))
  refine Finset.sum_le_sum fun k _ => le_of_eq ?_
  rw [combination,map_mul,map_mul,Complex.normSq_ofReal,Complex.normSq_ofReal,
    ← pow_two,← pow_two,r_sq,r_sq]
  rfl

theorem five {I J : Type} [Fintype I] [Fintype J] (f : I → I → J → ℝ) :
    (∑ i,∑ j,∑ d,f i j d) = ∑ d,∑ i,∑ j,f i j d := by
  have h : (∑ a : I × I, ∑ d,f a.1 a.2 d)=∑ d,∑ a : I × I,f a.1 a.2 d := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

theorem pack_form (X : Family) (w : LabelMask → ℝ) :
    star w ⬝ᵥ (pack X *ᵥ w)=∑ d,quad (Matrix.of (X d)) (transform w d) := by
  simp only [star_trivial,dotProduct,Matrix.mulVec,pack,Matrix.of_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [five]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Fintype.sum_prod_type,quad,dotProduct,Matrix.mulVec,Matrix.of_apply,
    transform,fourier,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem majorant {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ Corners.pMax) :
    hsGram (column p) ≤ pack (G 0 (edge 0)) := by
  have he : edge (initial 0) ≤ edge (PauliData.terminal 0) :=
    div_le_div_of_nonneg_right (increasing 0).2.1.le (by norm_num)
  have ht : (pack (G 0 (edge 0))).PosSemidef := pack_psd _ (G_psd 0 le_rfl he)
  rw [Matrix.le_iff]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (ht.isHermitian.sub (hsGram_hermitian _))
  intro w
  rw [Matrix.sub_mulVec,dotProduct_sub,sub_nonneg,hsGram_form,pack_form]
  exact (square_bound p w).trans (Physical.bound hp hm hb _)

end UnitaryCapacity.PauliGram

