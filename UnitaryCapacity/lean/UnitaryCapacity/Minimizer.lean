module

public import UnitaryCapacity.WalshRows

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Optimal higher-character coefficients for the finite Gram
comparison. They solve the singleton quadratic simultaneously. -/
namespace UnitaryCapacity.Minimizer
open Binary Packing WalshRows

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem eliminate_eq (X : ℝ) :
    let n := (Fintype.card I:ℝ)
    let p := z*X/(e+n*z^2)
    d*(X-z*(n*p))^2 + (∑ _i : I,d*e*(-p)^2)=d*e/(e+n*z^2)*X^2 := by
  intro n p
  have he : 0 < e := by norm_num [e]
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 < e+n*z^2 := by positivity
  rw [Finset.sum_const,card_univ,nsmul_eq_mul]
  change d*(X-z*(n*p))^2 + n*(d*e*(-p)^2)=_
  unfold p
  field_simp
  ring

variable (C : Option I → Option I → ℝ)

def entry (i : I) := C none (some i)+b/d*C (some i) none

def correction (i : I) :=
  z*entry C i/(e+(Fintype.card {j : I // j ≠ i}:ℝ)*z^2)

def target : Picks I → ℝ
  | .inl none => first C
  | .inl (some i) => entry C i-z*((Fintype.card {j : I // j ≠ i}:ℝ)*correction C i)
  | .inr ⟨i,false,none⟩ => C (some i) none
  | .inr ⟨i,true,none⟩ => C (some i) (some i)
  | .inr ⟨i,false,some j⟩ => C (some i) (some j.val)
  | .inr ⟨_,true,some j⟩ => -correction C j.val

def point := Function.extend (pick (I := I)) (target C) (fun _ => 0)

theorem selected (j : Picks I) : point C (pick j)=target C j :=
  pick_inj.extend_apply _ _ _

theorem marked (s : Option I) :
    point C (mark₀ s)=target C (.inl s) := selected C (.inl s)

theorem marked' (i : I) (u : Bool) (s : Option {j : I // j ≠ i}) :
    point C (mark₁ i u s)=target C (.inr ⟨i,u,s⟩) := selected C (.inr ⟨i,u,s⟩)

theorem vanishes (l : I → Bool × Bool) (h : ¬ ∃ i s,tile i s=l) : point C l=0 := by
  apply Function.extend_apply'
  rintro ⟨(s|⟨i,u,s⟩),rfl⟩
  · exact h ⟨none,fun k => (mark₀ s k).2,by funext k; rfl⟩
  apply h
  refine ⟨some i,fun k => (mark₁ i u s k).2,?_⟩
  funext k
  by_cases hk : i=k
  · subst k
    simp [tile,pick,mark₁]
  simp [tile,pick,mark₁,mark₀,hk,Ne.symm hk]

theorem inverse : recover (point C)=C := by
  funext i j
  cases i with
  | none =>
    cases j with
    | none => simp [recover,marked,marked',target,first]
    | some j =>
      simp only [recover,marked,marked',target,entry,Finset.sum_const,card_univ,nsmul_eq_mul]
      ring
  | some i =>
    cases j with
    | none => simp [recover,marked',target]
    | some j =>
      rw [recover]
      split
      · subst j
        rw [marked',target]
      rw [marked',target]

theorem support_cost :
    ∑ l,wt l*point C l^2 = ∑ j : Picks I,wt (pick j)*target C j^2 := by
  let S := (Finset.univ : Finset (Picks I)).image pick
  refine Eq.trans (b := ∑ l ∈ S,wt l*point C l^2) ?_ ?_
  · refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro l _ hl
    have hn : ¬∃ j,pick j=l := by simpa [S] using hl
    rw [point,Function.extend_apply' _ _ _ hn]
    ring
  unfold S
  rw [Finset.sum_image pick_inj.injOn]
  simp_rw [selected]

end UnitaryCapacity.Minimizer
