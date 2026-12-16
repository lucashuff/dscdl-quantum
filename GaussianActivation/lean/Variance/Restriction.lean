module

public import Variance.RandomCode
public import Variance.Overlap

@[expose] public section

noncomputable section
namespace Variance.Restriction
open Matrix Entropy RandomCode
open scoped MatrixOrder ComplexOrder

variable {A B D I J : Type*} [Fintype A] [Fintype B] [Fintype D] [Fintype I]
  [Fintype J] [DecidableEq D] [DecidableEq I] [DecidableEq J] [DecidableEq B]
  {P : Op B} {T : I → Matrix B A ℂ} {g : J → I} {c : I → ℝ}

omit [DecidableEq I] [DecidableEq B] in
lemma gram (T : I → Matrix B A ℂ) : (reduced T).PosSemidef := by
  let L : Matrix (A × B) I ℂ := of fun q e => T e q.2 q.1
  have he : reduced T = Lᴴ * L := by
    ext i j
    simp only [reduced,L,of_apply,trace,Matrix.diag_apply,Matrix.mul_apply,
      Fintype.sum_prod_type,conjTranspose_apply]
  rw [he]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq I] in
lemma missing (T : I → Matrix B A ℂ) (hp : Pᴴ = P) (h2 : P*P = P) :
    (reduced T - reduced (fun i => P*T i)).PosSemidef := by
  have he : reduced T - reduced (fun i => P*T i) = reduced (fun i => (1-P)*T i) := by
    ext e f
    have hr : (1-P)ᴴ * (1-P) = 1-P := by
      rw [conjTranspose_sub,conjTranspose_one,hp,Matrix.sub_mul,Matrix.one_mul,
        Matrix.mul_sub P,Matrix.mul_one,h2,sub_self,sub_zero]
    simp only [reduced,Matrix.sub_apply,of_apply,conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1-P)ᴴ,hr,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,trace_sub,
      hp,← Matrix.mul_assoc P,h2]
  rw [he]
  exact gram _

omit [DecidableEq B] [Fintype I] [Fintype J] in
lemma restrict (hg : Function.Injective g) (h : reduced T = Entropy.diag c) :
    reduced (fun j => T (g j)) = Entropy.diag (fun j => c (g j)) := by
  have he : reduced (fun j => T (g j)) = (reduced T).submatrix g g := rfl
  rw [he,h,Entropy.diag,submatrix_diagonal _ _ hg]
  rfl

omit [DecidableEq I] [DecidableEq B] in
lemma totals (T : I → Matrix B A ℂ) :
    tr (reduced T) = tr (flat T * (flat T)ᴴ) := by
  rw [state_identity,tr_sum]
  simp only [reduced,of_apply,tr,trace_sum,Complex.re_sum,trace_mul_comm (T _)]

omit [DecidableEq J] [DecidableEq I] [DecidableEq B] in
lemma trace_subset {Y : Op I} (hY : Y.PosSemidef) (hg : Function.Injective g) :
    tr (Y.submatrix g g) ≤ tr Y := by
  rw [tr_sum,tr_sum]
  exact Overlap.subset_sum hg (fun i => (Y i i).re)
    (fun i => (Complex.nonneg_iff.mp (hY.diag_nonneg (i := i))).1)

lemma retain (h : reduced T = Entropy.diag c) (hs : ∑ i, c i = 1)
    (hp : Pᴴ = P) (h2 : P*P = P) (hg : Function.Injective g)
    {β γ : ℝ} (hb : 1-β ≤ tr (P*(flat T * (flat T)ᴴ)*P))
    (hc : 1-γ ≤ ∑ j, c (g j)) :
    let W := fun j => P*T (g j)
    (Entropy.diag (fun j => c (g j)) - reduced W).PosSemidef ∧
      1-β-γ ≤ tr (reduced W) := by
  dsimp only
  have hl := missing T hp h2
  have hd := restrict hg h
  have ha : (reduced T - reduced (fun i => P*T i)).submatrix g g =
      Entropy.diag (fun j => c (g j)) - reduced (fun j => P*T (g j)) := by
    rw [← hd]
    rfl
  refine ⟨ha ▸ hl.submatrix g,?_⟩
  have hi := trace_subset hl hg
  have he : flat (fun i => P*T i) = P*flat T := rfl
  rw [ha,tr_sub,diagonal_sum,tr_sub,h,diagonal_sum,hs,totals (fun i => P*T i),he,
    conjTranspose_mul,hp,Matrix.mul_assoc P,← Matrix.mul_assoc (flat T),
    ← Matrix.mul_assoc P] at hi
  linarith only [hb,hc,hi]

omit [DecidableEq I] [DecidableEq J] [DecidableEq B] in
lemma collision_le (T : I → Matrix B A ℂ) (hg : Function.Injective g)
    (hp : Pᴴ = P) :
    let W := fun j => P*T (g j)
    let C := P*(flat T * (flat T)ᴴ)*P
    tr ((flat W * (flat W)ᴴ)*(flat W * (flat W)ᴴ)) ≤ tr (C*C) := by
  let V := fun i => P*T i
  let w := fun i k => ∑ p : A × A, ‖((V i)ᴴ * V k) p.1 p.2‖^2
  have h (i k : I) : 0 ≤ w i k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh : P*(flat T * (flat T)ᴴ)*P = flat V * (flat V)ᴴ := by
    have he : flat V = P*flat T := rfl
    rw [he,conjTranspose_mul,hp]
    simp only [Matrix.mul_assoc]
  dsimp only
  rw [hh,← collision,← collision]
  exact le_trans (Finset.sum_le_sum (fun j _ => Overlap.subset_sum hg (w (g j)) (h (g j))))
    (Overlap.subset_sum hg (fun i => ∑ k, w i k) fun i => Finset.sum_nonneg fun k _ => h i k)

end Variance.Restriction
end
