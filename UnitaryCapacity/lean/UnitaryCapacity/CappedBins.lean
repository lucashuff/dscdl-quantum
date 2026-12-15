module

public import UnitaryCapacity.Tilt

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The final bin contains the whole excess environment tail.
Its receiver projection is the identity. The number of bins
depends only on the rate gap and the dimension bound. -/
namespace UnitaryCapacity.CappedBins

def count (L ε : ℝ) : ℕ := ⌊L/ε⌋₊+1

theorem partition {E : Type*} (f : E → ℝ) (hf : ∀ e,0 ≤ f e)
    {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) (L : ℝ) :
    ∃ l : E → Fin (count L ε),∀ e,n*((l e).val*ε) ≤ f e ∧
      (f e < n*((l e).val*ε+ε) ∨ L < (l e).val*ε+ε) := by
  let i (e) := ⌊f e/(n*ε)⌋₊
  let j := ⌊L/ε⌋₊
  refine ⟨fun e => ⟨min (i e) j,Nat.lt_succ_of_le (min_le_right _ _)⟩,fun e => ?_⟩
  change n*(((min (i e) j:ℕ):ℝ)*ε) ≤ f e ∧
      (f e < n*(((min (i e) j:ℕ):ℝ)*ε+ε) ∨ L < ((min (i e) j:ℕ):ℝ)*ε+ε)
  constructor
  · have h₁ : ((min (i e) j:ℕ):ℝ) ≤ f e/(n*ε) :=
      (Nat.cast_le.mpr (min_le_left (i e) j)).trans (Nat.floor_le (div_nonneg (hf e)
        (by positivity)))
    linarith [(le_div_iff₀ (by positivity : 0 < n*ε)).mp h₁]
  rcases le_total (i e) j with h|h
  · left
    rw [min_eq_left h]
    have hh := (div_lt_iff₀ (by positivity : 0 < n*ε)).mp (Nat.lt_floor_add_one (f e/(n*ε)))
    unfold i
    linarith
  · right
    rw [min_eq_right h]
    unfold j
    linarith [(div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (L/ε))]

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {A E : S → Type}
    [∀ i,Fintype (A i)] [∀ i,Fintype (E i)]

omit [(i : S) → Fintype (E i)] in
theorem boundaries {q : ∀ i,E i → ℝ} (hq : ∀ i e,0 < q i e) (hq1 : ∀ i e,q i e ≤ 1)
    {p : ∀ i,A i → ℝ} (hp : ∀ i b,0 < p i b)
    {L : ℝ} (hp' : ∀ i b,-Real.log (p i b) ≤ L)
    {H : S → ℝ} (hh : 0 ≤ ∑ i,H i)
    {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hr : (∑ i,H i)+(Fintype.card S:ℝ)*(4*ε) ≤ Real.log m) :
    ∃ (l : (∀ i,E i) → Fin (count L ε)) (b c : Fin (count L ε) → ℝ)
        (T : Fin (count L ε) → Finset (∀ i,A i)),
      (∀ j,0 ≤ b j) ∧ (∀ j,0 < c j) ∧
      (∀ e,(∏ i,q i (e i)) ≤ b (l e)) ∧
      (∀ j x,x ∈ T j → c j ≤ ∏ i,p i (x i)) ∧
      (∀ j,b j ≤ Real.exp (-((Fintype.card S:ℝ)*ε))^2*m*c j) ∧
      (∀ e x,x ∉ T (l e) → (Fintype.card S:ℝ)*ε ≤
        ∑ i, (Real.log (q i (e i))-Real.log (p i (x i))-H i)) := by
  let n := (Fintype.card S:ℝ)
  have hn : 0 < n := by unfold n; positivity
  let f (e : ∀ i,E i) := -(∑ i,Real.log (q i (e i)))
  have hf (e) : 0 ≤ f e := neg_nonneg.mpr
    (Finset.sum_nonpos fun i _ => Real.log_nonpos (hq i (e i)).le (hq1 _ _))
  obtain ⟨l,hl⟩ := partition f hf hn hε L
  let b (j : Fin (count L ε)) := Real.exp (-(n*(j.val*ε)))
  let c (j : Fin (count L ε)) := Real.exp (-(n*(j.val*ε+2*ε)+(∑ i,H i)))
  let T (j : Fin (count L ε)) := univ.filter fun x : ∀ i,A i => c j ≤ ∏ i,p i (x i)
  refine ⟨l,b,c,T,fun j => (Real.exp_pos _).le,fun j => Real.exp_pos _,?_,?_,?_,?_⟩
  · intro e
    apply (Real.log_le_log_iff (Finset.prod_pos fun _ _ => hq _ _) (Real.exp_pos _)).mp
    rw [Real.log_prod (fun i _ => (hq i (e i)).ne'),Real.log_exp]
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
    have h : ∏ i,p i (x i) < c (l e) := lt_of_not_ge fun hx' => hx
      (mem_filter.mpr ⟨mem_univ x,hx'⟩)
    have h' := Real.log_lt_log (Finset.prod_pos fun _ _ => hp _ _) h
    unfold c at h'
    rw [Real.log_prod (fun i _ => (hp i (x i)).ne'),Real.log_exp] at h'
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    rcases (hl e).2 with he|he
    · unfold f at he
      change n*ε ≤ _
      linarith
    have hsum : -(∑ i,Real.log (p i (x i))) ≤ n*L := by
      rw [← Finset.sum_neg_distrib,show n*L=∑ _ : S,L by simp [n]]
      exact Finset.sum_le_sum fun i _ => hp' _ _
    linarith [mul_lt_mul_of_pos_left he hn,mul_pos hn hε]

end UnitaryCapacity.CappedBins
