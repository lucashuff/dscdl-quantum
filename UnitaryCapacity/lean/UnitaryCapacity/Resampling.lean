module

public import UnitaryCapacity.Refresh

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A product of independently refreshed measurements contracts
classical relative entropy to the uniform reference with a common
single-site factor. This is a statement for correlated signals. -/
namespace UnitaryCapacity.Resampling
open Operators Expect Context Refresh Replacement
open scoped ComplexOrder

variable {S : Type} [Fintype S] [DecidableEq S] {A Y : S → Type}
    [∀ s,DecidableEq (A s)] [∀ s,Fintype (A s)] [∀ s,Fintype (Y s)]
    {V G : Family Y A} {a : ℝ}

omit [(s : S) → DecidableEq (A s)] [(s : S) → Fintype (A s)] in
theorem one_factor {U H L : ∀ s,Matrix (A s) (A s) ℂ} {i : S}
    (he : L i=(a:ℂ) • H i+((1-a:ℝ):ℂ) • U i)
    (hu : ∀ j,j ≠ i → L j=U j) (hh : ∀ j,j ≠ i → H j=U j) :
    tensor L=(a:ℂ) • tensor H+((1-a:ℝ):ℂ) • tensor U := by
  ext x y
  simp only [tensor,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have h (Z : ∀ s,Matrix (A s) (A s) ℂ) (hz : ∀ j,j ≠ i → Z j=U j) :
      ∏ s,Z s (x s) (y s) =
        Z i (x i) (y i)*∏ s ∈ univ.erase i,U s (x s) (y s) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [hz j (mem_erase.mp hj).1]
  rw [h L hu,h H hh,h U (fun _ _ => rfl),he]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

omit [(s : S) → Fintype (Y s)] in
theorem one_site
    (he : ∀ s y,V s y=(a:ℂ) • (1 : Matrix (A s) (A s) ℂ)+((1-a:ℝ):ℂ) • G s y)
    (ρ : Matrix (Tuple A) (Tuple A) ℂ) (W T : Finset S) (i : S) (hi : i ∉ T) (y : Tuple Y) :
    profile V G ρ W (insert i T) y=a*profile V G ρ (insert i W) T y+
      (1-a)*profile V G ρ W T y := by
  have h : expansion (Refresh.choose V G W (insert i T)) y =
      (a:ℂ) • expansion (Refresh.choose V G (insert i W) T) y+
      ((1-a:ℝ):ℂ) • expansion (Refresh.choose V G W T) y := by
    refine one_factor (i := i) ?_ ?_ ?_
    · by_cases h : i ∈ W
      · simp only [Refresh.choose,h,mem_insert,or_true,true_or,ite_true]
        rw [← add_smul,← Complex.ofReal_add,add_sub_cancel,Complex.ofReal_one,one_smul]
      simp [Refresh.choose,h,hi,he]
    · intro j hj
      simp [Refresh.choose,hj]
    intro j hj
    simp [Refresh.choose,hj]
  simp only [profile,h,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem contract [∀ s,Nonempty (A s)] [∀ s,Nonempty (Y s)]
    (ha : 0 < a) (ha' : a < 1) (hv : ∀ s y,(V s y).PosDef) (hg : ∀ s y,(G s y).PosDef)
    (hu : ∀ s,∑ y,G s y=(Fintype.card (Y s):ℂ) • (1 : Matrix (A s) (A s) ℂ))
    (he : ∀ s y,V s y=(a:ℂ) • (1 : Matrix (A s) (A s) ℂ)+((1-a:ℝ):ℂ) • G s y)
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace=1) :
    energy (coefficient V ρ) ≤ (1-a)*energy (coefficient G ρ) := by
  let D := fun W T => energy (profile V G ρ W T)
  have hc (W T) (i : S) (hi : i ∉ T) : D W (insert i T) ≤ (1-a)*D W T+a*D (insert i W) T :=
    convex ha ha' (Refresh.positive hv hg hp ht _ _) (Refresh.positive hv hg hp ht _ _)
      (one_site he ρ W T i hi)
  have hl (W T : Finset S) (i : S) :
      D (W ∪ T) ∅+D (insert i W) ∅ ≤ D W ∅+D (insert i (W ∪ T)) ∅ :=
    Censor.comparison (Y := Y) (r := fun W => profile V G ρ W ∅)
      (fun W => Refresh.positive hv hg hp ht W ∅)
      (Refresh.mean ρ hu) (independent ρ) W T i
  have h := induction_step ha ha' D hc hl univ ∅
  have er : D univ ∅=0 := by
    simp [D,energy,profile,expansion,Refresh.choose,tensor_one,ht]
  rw [empty_union,er,mul_zero,add_zero] at h
  have hV : profile V G ρ ∅ univ = coefficient V ρ := by
    funext y
    simp [profile,coefficient,expansion,Refresh.choose]
  have hG : profile V G ρ ∅ ∅ = coefficient G ρ := by
    funext y
    simp [profile,coefficient,expansion,Refresh.choose]
  simpa only [D,hV,hG] using h

end UnitaryCapacity.Resampling
