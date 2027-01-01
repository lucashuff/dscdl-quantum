module
public import FTQCParallel.Banks
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section
noncomputable section
namespace Capacity
open scoped Classical BigOperators
open Finset

variable {I J X Y R U A D B : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [Fintype R] [Fintype U] [Fintype A] [Fintype D]

abbrev Slots (A D X Y R : Type) := MultilinearMap ℝ (fun _ : A => D → ℝ) (Vec X Y R)

def tensor (f : Slots A D X Y R) : Network A D X Y R :=
  fun w => f (fun i => Pi.single (w i) 1)

omit [Fintype X] [Fintype Y] [Fintype R] in
theorem expansion (f : Slots A D X Y R) (x : A → D → ℝ) :
    f x = run (tensor f) x := by
  let u (i : A) (j : D) : D → ℝ := x i j • (Pi.single j 1 : D → ℝ)
  have h : (fun i => ∑ j, u i j) = x := by
    funext i j
    simp [u,Finset.sum_apply,Pi.single_apply]
  have t := f.map_sum (α:=fun _ => D) u
  rw [h] at t
  have r (w : A → D) : f (fun i => u i (w i)) = (∏ i, x i (w i)) • tensor f w :=
    f.map_smul_univ (fun i => x i (w i)) (fun i => Pi.single (w i) 1)
  rw [t]
  simp_rw [r]
  funext i j k
  simp [run,Finset.sum_apply]

def possible {B : Type} (f : U → Slots A D X Y R) (goal : X → Y) (a : ℝ) :=
  ∃ (s : Finset B) (weight : B → ℝ) (shape : B → U) (entry : B → A → D → ℝ),
    (∀ i, 0 ≤ weight i) ∧ 0 < ∑ i ∈ s, weight i ∧
    a * (∑ i ∈ s, weight i) ≤ ∑ i ∈ s, weight i * prob goal (f (shape i) (entry i))

def targets (B : Type) (F : I → X → Y) (f : U → Slots A D X Y R) (a : ℝ) :=
  univ.filter fun i => possible (B:=B) f (F i) a

theorem shape_bound {p k : ℕ} {E : J → X → Y} (hp : Strong (I:=I) E p k)
    (f : U → Slots A D (I × X) Y R) (B : Type)
    (cap : Fintype.card U * (k+1) ^ (2 * Fintype.card A * Fintype.card D) ≤ 2^k) :
    (targets B (read E) f (tol p)).card * 2^k ≤ 2*Fintype.card (I → J) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (hp.2 A D U R (fun u => tensor (f u)) cap)
  intro t ht
  obtain ⟨s,w,c,x,h,l,e⟩ := (mem_filter.mp ht).2
  obtain ⟨i,_,_,a⟩ := select_path s w h (fun i => f (c i) (x i)) _ _ l e
  refine mem_filter.mpr ⟨mem_univ _,c i,x i,?_⟩
  rwa [← expansion]

/-- The cost bound for g consecutive local matrix slots. Shape choices cost v
bits each. q bounds the bit length of k+1, not an amplitude precision. -/
theorem postselection {p k v q g : ℕ} {E : J → X → Y} (hp : Strong (I:=I) E p k)
    (f : U → Slots (Fin g) D (I × X) Y R) (B : Type)
    (supports : Fintype.card U ≤ (2^v)^g) (bits : k+1 ≤ 2^q)
    (short : g*(v+2*Fintype.card D*q) ≤ k) :
    (targets B (read E) f (tol p)).card * 2^k ≤ 2*Fintype.card (I → J) := by
  apply shape_bound hp
  rw [Fintype.card_fin]
  apply le_trans (Nat.mul_le_mul supports (Nat.pow_le_pow_left bits _))
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by convert short using 1; ring)

theorem records {p k : ℕ} {E : J → X → Y} (hp : Strong (I:=I) E p k)
    (v : U → Vec (I × X) Y R) :
    (univ.filter fun t : I → J => ∃ i, tol p / 2 ≤ prob (read E t) (v i)).card *
      2^(2*k) ≤ Fintype.card U * Fintype.card (I → J) := by
  let S := fun i => univ.filter fun t : I → J => tol p/2 ≤ prob (read E t) (v i)
  have e : (univ.filter fun t : I → J => ∃ i, tol p / 2 ≤ prob (read E t) (v i)) =
      univ.biUnion S := by ext; simp [S]
  rw [e]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s:=univ) fun i _ => hp.1 R (v i)

theorem long_weight (s : Finset B) (w z : B → ℝ) (p : ℕ) (long : B → Prop)
    (nn : ∀ i, 0 ≤ w i) (one : ∑ i ∈ s, w i = 1)
    (bound : ∀ i, z i ≤ 1) (bad : ∀ i, ¬long i → z i ≤ tol p/2)
    (avg : tol p ≤ ∑ i ∈ s, w i*z i) :
    tol p ≤ (2-tol p) * ∑ i ∈ s with long i, w i := by
  have a (i) : w i*z i ≤ (tol p/2)*w i + (1-tol p/2)*(if long i then w i else 0) := by
    split
    · nlinarith [mul_le_mul_of_nonneg_left (bound i) (nn i)]
    next z => nlinarith [mul_le_mul_of_nonneg_left (bad i z) (nn i)]
  have h := avg.trans (sum_le_sum (s:=s) fun i _ => a i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,one,← sum_filter] at h
  linarith

end Capacity
end
