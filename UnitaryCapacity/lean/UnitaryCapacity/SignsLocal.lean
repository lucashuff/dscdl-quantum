module

public import UnitaryCapacity.BinaryArray
public import UnitaryCapacity.Frames

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! First-order character averages for a binary site. Every incidence
of the receiver strings uses ordinary sums, with the factor of two
per bit made explicit. -/
namespace UnitaryCapacity.SignsLocal
open Operators Packing BinaryArray
open scoped ComplexOrder

variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def noise (β : ℝ) (x y : Bits I) :=
  ∏ t,(1+β*Binary.u*Binary.sign (x t)*Binary.sign (y t))

def reply (β : ℝ) (y : Bits I) (i : Option I) :=
  if i=none then 1 else β*Binary.u*ch i y

def distribution (r : J → Option I → ℝ) (j : J) (x : Bits I) :=
  (∑ i,r j i*ch i x)/2^Fintype.card I

omit [Fintype I] in
theorem one (β : ℝ) (b : Bool) (i : Option I) (t : I) :
    (∑ x : Bool,(if i=some t then Binary.sign x else 1) *
      (1+β*Binary.u*Binary.sign x*Binary.sign b)) =
      2*(if i=some t then β*Binary.u*Binary.sign b else 1) := by
  by_cases h : i=some t <;> simp [h,Binary.sign] <;> ring

theorem average (β : ℝ) (y : Bits I) (i : Option I) :
    ∑ x,ch i x*noise β x y = 2^Fintype.card I * reply β y i := by
  have h := Fintype.prod_sum (κ := fun _ : I => Bool)
    (fun t x => (if i=some t then Binary.sign x else 1) *
      (1+β*Binary.u*Binary.sign x*Binary.sign (y t)))
  simp_rw [one,Finset.prod_mul_distrib,← ch_prod] at h
  rw [show (∑ x,ch i x*noise β x y) = _ from h.symm]
  cases i <;> simp [reply,ch]

theorem smooth (β : ℝ) (r : J → Option I → ℝ) (j : J) (y : Bits I) :
    Binary.smooth (distribution r j) id (fun _ => β) y=Local.mean r (reply β) j y := by
  change (∑ x,distribution r j x*noise β x y)=_
  simp only [distribution,Finset.sum_div,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : (2:ℝ)^Fintype.card I ≠ 0 := by positivity
  simp_rw [div_mul_eq_mul_div,mul_assoc]
  rw [← Finset.sum_div,← Finset.mul_sum,average]
  field_simp

theorem card : (Fintype.card (Bits I):ℝ)=2^Fintype.card I := by
  simp [Bits]

omit [Fintype A] [DecidableEq A] in
theorem strict {β : ℝ} (hb : β ∈ Set.Icc Binary.v 1)
    {D : Option I → Matrix A A ℂ} (hd : ∀ x,(Frames.signs D x).PosDef) (y : Bits I) :
    (avg D (reply β y)).PosDef := by
  have hn : (2:ℝ)^Fintype.card I ≠ 0 := by positivity
  have hh : avg D (reply β y)=
      ∑ x : Bits I,((noise β x y/2^Fintype.card I:ℝ):ℂ) • Frames.signs D x := by
    simp only [avg,Frames.signs,Finset.smul_sum,smul_smul,← Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul,← Complex.ofReal_sum]
    congr 2
    simp_rw [div_mul_eq_mul_div,mul_comm (noise β _ y)]
    rw [← Finset.sum_div,average]
    field_simp
  rw [hh]
  refine Matrix.posDef_sum univ_nonempty fun x _ => (hd x).smul ?_
  have hp : 0 < noise β x y := Finset.prod_pos fun _ _ => Binary.effect_pos hb _ _
  have hq := div_pos hp (show (0:ℝ)<2^Fintype.card I by positivity)
  exact lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨hq.le,rfl⟩)
    (Ne.symm (Complex.ofReal_ne_zero.mpr hq.ne'))

omit [Fintype A] in
theorem total (β : ℝ) {D : Option I → Matrix A A ℂ} (h : D none=1) :
    ∑ y,avg D (reply β y)=(Fintype.card (Bits I):ℂ) • (1 : Matrix A A ℂ) := by
  unfold avg
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,← Complex.ofReal_sum]
  rw [Fintype.sum_option]
  have hs (i : I) : ∑ y : Bits I,reply β y (some i)=0 := by
    simp only [reply,reduceCtorEq,ite_false,← Finset.mul_sum,Frames.ch_sum,mul_zero]
  simp_rw [hs]
  simp [reply,h]

omit [Fintype A] in
theorem header {D : Option I → Matrix A A ℂ} (h : D none=1) :
    ∑ y,Frames.signs D y=(Fintype.card (Bits I):ℂ) • (1 : Matrix A A ℂ) := by
  rw [Frames.signs_total,h]
  simp [Bits]

end UnitaryCapacity.SignsLocal

