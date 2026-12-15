module

public import UnitaryCapacity.Tilt

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A finite alphabet of environment bins independent of block length.
Natural logs are used for thresholds. -/
namespace UnitaryCapacity.Levels

def count {E : Type*} [Fintype E] (q : E → ℝ) (ε : ℝ) :=
  ⌊(∑ e,|Real.log (q e)|)/ε⌋₊+1

theorem partition {S E : Type*} [Fintype S] [Fintype E] [Nonempty S]
    {q : E → ℝ} (hpos : ∀ e,0 ≤ q e) (hq : ∀ e,q e ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : (S → E) → Fin (count q ε), ∀ e,
      (Fintype.card S:ℝ)*((l e).val*ε) ≤ -(∑ i,Real.log (q (e i))) ∧
      -(∑ i,Real.log (q (e i))) < (Fintype.card S:ℝ)*((l e).val*ε+ε) := by
  let n := (Fintype.card S:ℝ)
  have hn : 0 < n := by unfold n; positivity
  let f (e : S → E) := -(∑ i,Real.log (q (e i)))
  let m := ∑ e,|Real.log (q e)|
  have hf (e) : f e ≤ n*m := by
    rw [show n*m=∑ _ : S,m by simp [n],show f e=∑ i,-Real.log (q (e i)) by simp [f]]
    exact Finset.sum_le_sum fun i _ => (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun a => |Real.log (q a)|)
        (fun _ _ => abs_nonneg _) (mem_univ _))
  have hl (e) : ⌊f e/(n*ε)⌋₊ < count q ε := by
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    rw [div_le_div_iff₀ (by positivity) hε]
    calc
      _ ≤ n*m*ε := mul_le_mul_of_nonneg_right (hf e) hε.le
      _ = _ := by unfold m; ring
  refine ⟨fun e => ⟨_,hl e⟩,fun e => ?_⟩
  have h0 : 0 ≤ f e := by
    unfold f
    exact neg_nonneg.mpr (Finset.sum_nonpos fun i _ => Real.log_nonpos (hpos (e i)) (hq _))
  have h1 := (le_div_iff₀ (by positivity : 0 < n*ε)).mp
    (Nat.floor_le (div_nonneg h0 (by positivity : 0 ≤ n*ε)))
  have h2 := (div_lt_iff₀ (by positivity : 0 < n*ε)).mp
    (Nat.lt_floor_add_one (f e/(n*ε)))
  change n*((⌊f e/(n*ε)⌋₊:ℝ)*ε) ≤ f e ∧ f e < n*((⌊f e/(n*ε)⌋₊:ℝ)*ε+ε)
  constructor <;> linarith

theorem boundaries {S B E : Type*} [Fintype S] [Fintype E] [Nonempty S]
    [Fintype B] [DecidableEq S] {q : E → ℝ} (hq : ∀ e,0 < q e)
    (hq1 : ∀ e,q e ≤ 1) {p : B → ℝ} (hp : ∀ i,0 < p i)
    {ε H m : ℝ} (hε : 0 < ε) (hm : 0 < m) (hr : (Fintype.card S:ℝ)*(H+4*ε) ≤ Real.log m) :
    ∃ (l : (S → E) → Fin (count q ε)) (b c : Fin (count q ε) → ℝ)
        (T : Fin (count q ε) → Finset (S → B)),
      (∀ j,0 ≤ b j) ∧ (∀ j,0 < c j) ∧
      (∀ e,(∏ i,q (e i)) ≤ b (l e)) ∧
      (∀ j x,x ∈ T j → c j ≤ ∏ i,p (x i)) ∧
      (∀ j,b j ≤ Real.exp (-((Fintype.card S:ℝ)*ε))^2*m*c j) ∧
      (∀ e x,x ∉ T (l e) → (Fintype.card S:ℝ)*ε ≤
        ∑ i, (Real.log (q (e i))-Real.log (p (x i))-H)) := by
  obtain ⟨l,hl⟩ := partition (S := S) (fun e => (hq e).le) hq1 hε
  let n := (Fintype.card S:ℝ)
  let b (j : Fin (count q ε)) := Real.exp (-(n*(j.val*ε)))
  let c (j : Fin (count q ε)) := Real.exp (-(n*(j.val*ε+H+2*ε)))
  let T (j : Fin (count q ε)) := univ.filter fun x : S → B => c j ≤ ∏ i,p (x i)
  refine ⟨l,b,c,T,fun j => (Real.exp_pos _).le,fun j => Real.exp_pos _,?_,?_,?_,?_⟩
  · intro e
    apply (Real.log_le_log_iff (Finset.prod_pos fun _ _ => hq _) (Real.exp_pos _)).mp
    rw [Real.log_prod (fun i _ => (hq (e i)).ne'),Real.log_exp]
    exact le_neg.mpr (hl e).1
  · exact fun j x hx => (mem_filter.mp hx).2
  · intro j
    change _ ≤ Real.exp (-(n*ε))^2*m*c j
    unfold b c
    nth_rw 1 [← Real.exp_log hm]
    rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    unfold n
    linarith
  · intro e x hx
    have h : ∏ i,p (x i) < c (l e) := lt_of_not_ge fun hh => hx
      (mem_filter.mpr ⟨mem_univ x,hh⟩)
    have h' := Real.log_lt_log (Finset.prod_pos fun _ _ => hp _) h
    unfold c n at h'
    rw [Real.log_prod (fun i _ => (hp (x i)).ne'),Real.log_exp] at h'
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,card_univ,nsmul_eq_mul]
    linarith [(hl e).2]

end UnitaryCapacity.Levels

