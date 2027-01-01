module
public import FTQCParallel.Instruments.Rates
public import FTQCParallel.Paths
public import FTQCParallel.Entropy.Tail

@[expose] public section
noncomputable section
namespace FTQC.Instruments
open scoped Classical BigOperators
open Capacity Finset FTQCParallel.Entropy

variable {n q r g L A p k : ℕ} {X Y R H I J T : Type}
  [Fintype X] [Fintype Y] [Fintype R] [Fintype I] [Fintype J] [Fintype T]

/-- A single fixed test map. It can include a channel dilation, discarding
registers to the hidden index, a fixed projection, and realification. -/
abbrev Test (n q : ℕ) (H X Y R : Type) := Ket n q H →ₗ[ℝ] Vec X Y R

def slots (v : Ket n q H) (D : Test n q H X Y R) (s : Shape n r g) :
    Slots (Fin g) (Coord q r) X Y R :=
  D.compMultilinearMap (product v s)

/-- Removing independent scalar coin amplitudes cannot lower the normalized
score. The zero scalar and the zero projected vector need no division lemma. -/
theorem remove_coin (f : X → Y) (u : Vec X Y R) (c : ℝ) :
    prob f (c • u) ≤ prob f u := by
  by_cases h : c = 0
  · simpa [h, prob, score] using (bounds f u).1
  have sm : mass (c • u) = c^2 * mass u := by
    simp [mass, Capacity.sq, mul_pow, mul_sum]
  have ss : score f (c • u) = c^2 * score f u := by
    simp only [score, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_pow]
  rw [prob, sm, ss, mul_left_comm _ (c^2), mul_div_mul_left _ _ (pow_ne_zero _ h)]
  exact le_rfl

/-- A successful test is witnessed by a genuine positive-weight leaf.
Its path omits all free coin draws but retains every local operation. -/
theorem good_leaf (v : Ket n q H) (D : Test n q H X Y R) (P : Plan n q r)
    (f : X → Y) (w : P.Leaf → ℝ) (a : ℝ) (nn : ∀ i, 0 ≤ w i) (live : 0 < ∑ i, w i)
    (avg : a * (∑ i, w i) ≤ ∑ i, w i * prob f (D (P.branch v i))) :
    ∃ i, 0 < w i ∧ a ≤ prob f (D (execute v (P.path i))) := by
  obtain ⟨i,_,hi,h⟩ := select_path univ w nn (fun i => D (P.branch v i)) f a live avg
  rw [Plan.branch, map_smul] at h
  exact ⟨i, hi, h.trans (remove_coin _ _ _)⟩

/-- No program, branching alphabet or coin distribution is fixed in advance.
The exceptional set even allows an arbitrary unnormalized matrix at each step. -/
def easy (r g : ℕ) (v : Ket n q H) (D : Test n q H X Y R) (F : T → X → Y) (a : ℝ) :=
  univ.filter fun t => ∃ l : List (Step n q r),
    l.length ≤ g ∧ a ≤ prob (F t) (D (execute v l))

theorem realize (v : Ket n q H) (D : Test n q H X Y R) (F : T → X → Y) (a : ℝ)
    {t : T} (h : t ∈ easy r g v D F a) :
    ∃ (s : Shape n r g) (x : Fin g → Coord q r → ℝ), a ≤ prob (F t) (slots v D s x) := by
  obtain ⟨l,hl,hp⟩ := (mem_filter.mp h).2
  obtain ⟨s,x,hx⟩ := pad v l hl
  refine ⟨s,x,?_⟩
  change a ≤ prob _ (D (product v s x))
  rwa [hx]

theorem tables {E : J → X → Y} (hp : Strong (I:=I) E p k) (hn : n ≤ L^A)
    (v : Ket n q H) (D : Test n q H (I × X) Y R) (r : ℕ) :
    (easy r (cutoff L k A q r) v D (read E) (tol p)).card * 2^k ≤ 2*Fintype.card (I → J) := by
  let G := cutoff L k A q r
  let M := fun s : Shape n r G => slots v D s
  apply le_trans _ (postselection hp M Unit (support_budget hn) (room k) (short_cost L k A q r))
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro t ht
  obtain ⟨s,x,h⟩ := realize v D (read E) _ ht
  exact mem_filter.mpr ⟨mem_univ _, univ, fun _ => 1, fun _ => s, fun _ => x,
    fun _ => le_rfl.trans zero_le_one, by simp, by simpa [M] using h⟩

theorem histogram (hn : n ≤ L^A) (k q r : ℕ) :
    Fintype.card (Shape n r (cutoff L k A q r)) *
    (k+1)^(2 * Fintype.card (Fin (cutoff L k A q r)) * Fintype.card (Coord q r)) ≤ 2^k := by
  rw [Fintype.card_fin]
  apply le_trans (Nat.mul_le_mul (support_budget hn) (Nat.pow_le_pow_left (room k) _))
  rw [← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := short_cost L k A q r
  unfold charge at h
  convert h using 1
  ring

/-- In particular, this applies to distinct-target permutations, without
requiring a table interpretation or a product distribution of outputs. -/
theorem exceptional [Nonempty X] {F : T → X → Y} (hp : Budget F p k) (hn : n ≤ L^A)
    (v : Ket n q H) (D : Test n q H X Y R) (r : ℕ) :
    (easy r (cutoff L k A q r) v D F (tol p)).card * 2^k ≤ 2*Fintype.card T := by
  let M := fun s : Shape n r (cutoff L k A q r) => tensor (slots v D s)
  apply le_trans _ (hp.rare M (histogram hn k q r))
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro t ht
  obtain ⟨s,x,h⟩ := realize v D F _ ht
  rw [expansion] at h
  exact mem_filter.mpr ⟨mem_univ _,s,x,h⟩

def longest (P : Plan n q r) (w : P.Leaf → ℝ) :=
  (univ.filter fun i => 0 < w i).sup fun i => (P.path i).length

theorem long_path {F : T → X → Y} {t : T} {v : Ket n q H} {D : Test n q H X Y R}
    (absent : t ∉ easy r g v D F (tol p)) (P : Plan n q r) (w : P.Leaf → ℝ)
    (nn : ∀ i, 0 ≤ w i) (live : 0 < ∑ i, w i)
    (avg : tol p * (∑ i, w i) ≤ ∑ i, w i * prob (F t) (D (P.branch v i))) :
    g < longest P w := by
  obtain ⟨i,hi,h⟩ := good_leaf v D P (F t) w _ nn live avg
  have a : g < (P.path i).length := by
    by_contra! small
    exact absent (mem_filter.mpr ⟨mem_univ _,P.path i,small,h⟩)
  exact a.trans_le (le_sup (f:=fun j => (P.path j).length) (mem_filter.mpr ⟨mem_univ _,hi⟩))

end FTQC.Instruments
end

