module

public import UnitaryCapacity.Censor
public import UnitaryCapacity.Filters

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Partial averaging of outcome densities for a product measurement
on one arbitrary state. Measurements are scaled by the alphabet size. -/
namespace UnitaryCapacity.Refresh
open Operators Expect Context Censor Replacement
open scoped ComplexOrder

variable {S : Type} [DecidableEq S] {A Y : S → Type} [∀ s,DecidableEq (A s)]

def choose (V G : Family Y A) (W T : Finset S) : Family Y A :=
  fun s y => if s ∈ W then 1 else if s ∈ T then V s y else G s y

variable [Fintype S] [∀ s,Fintype (A s)] [∀ s,Fintype (Y s)] {V G : Family Y A}

def profile (V G : Family Y A) (ρ : Matrix (Tuple A) (Tuple A) ℂ)
    (W T : Finset S) (y : Tuple Y) : ℝ :=
  (expansion (choose V G W T) y*ρ).trace.re

omit [(s : S) → Fintype (Y s)] in
theorem independent (ρ : Matrix (Tuple A) (Tuple A) ℂ)
    (W T : Finset S) (y z : Tuple Y) (h : T ⊆ W) :
    profile V G ρ W ∅ (change T y z)=profile V G ρ W ∅ y := by
  have hh : (fun s => choose V G W ∅ s (change T y z s)) =
      fun s => choose V G W ∅ s (y s) := by
    funext s
    by_cases hs : s ∈ T
    · simp [choose,h hs]
    simp [change,hs]
  rw [profile,profile,expansion,expansion,hh]

omit [(s : S) → Fintype (A s)] in
theorem averaged
    (hg : ∀ s,∑ y,G s y=(Fintype.card (Y s):ℂ) • (1 : Matrix (A s) (A s) ℂ))
    (W T : Finset S) (y : Tuple Y) :
    ∑ z,expansion (choose V G W ∅) (change T y z) =
      (Fintype.card (Tuple Y):ℂ) • expansion (choose V G (W ∪ T) ∅) y := by
  let H := fun s (z : Y s) => choose V G W ∅ s (if s ∈ T then z else y s)
  have hh (s) : ∑ z,H s z=(Fintype.card (Y s):ℂ) • choose V G (W ∪ T) ∅ s (y s) := by
    by_cases h : s ∈ W
    · simp only [H,choose,h,Finset.mem_union,true_or,ite_true,Finset.sum_const,
        Finset.card_univ,Nat.cast_smul_eq_nsmul]
    by_cases ht : s ∈ T
    · simp [H,choose,h,ht,hg s]
    simp only [H,choose,h,ht,Finset.mem_union,false_or,Finset.notMem_empty,
      ite_false,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  change (∑ z : Tuple Y,tensor (fun s => H s (z s)))=_
  rw [← tensor_sum H]
  simp_rw [hh,tensor_smul]
  simp [Tuple,Fintype.card_pi,expansion]

theorem mean (ρ : Matrix (Tuple A) (Tuple A) ℂ)
    (hg : ∀ s,∑ y,G s y=(Fintype.card (Y s):ℂ) • (1 : Matrix (A s) (A s) ℂ))
    (W T : Finset S) (y : Tuple Y) :
    ∑ z,profile V G ρ W ∅ (change T y z) =
      (Fintype.card (Tuple Y):ℝ)*profile V G ρ (W ∪ T) ∅ y := by
  simp only [profile,← Complex.re_sum,← trace_sum,← Matrix.sum_mul,
    averaged hg,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]

variable [∀ s,Nonempty (A s)]

omit [(s : S) → Fintype (Y s)] in
theorem positive (hv : ∀ s y,(V s y).PosDef) (hg : ∀ s y,(G s y).PosDef)
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace=1)
    (W T : Finset S) (y : Tuple Y) : 0 < profile V G ρ W T y := by
  refine strict (Regroup.positive fun s => ?_) hp ht
  unfold choose
  split_ifs
  · exact Matrix.PosDef.one
  · exact hv _ _
  exact hg _ _

end UnitaryCapacity.Refresh
