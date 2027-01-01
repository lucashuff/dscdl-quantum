module

public import FTQCParallel.Cells

/-! # The complementary scalar complex

All joint placements can be made on ordinary cochain systems.
The second fixed test is the complementary diagonal. Cup and
summation send this placement to the desired transpose, even if
the cup pairing on the whole class space has a radical.
-/

@[expose] public section
noncomputable section
namespace FTQC.Scalar
open scoped Classical BigOperators
open Module

variable {D K G T : Type} [Field K] [DecidableEq D] [Fintype D]
  {A : D → Type} [∀ i, Fintype (A i)] [Fintype G] [Fintype T]
  {b : Book K T G A} {m n w : D → ℕ}

/-- The top functional vanishes along every fully weighted line. -/
structure Balanced (b : Book K T G A) (w : D → ℕ) : Prop where
  length : ∀ i, Fintype.card (A i) = w i + 2
  cancel : ∀ (p : Book.Cell D) (v : T → K), v ∈ (b.band p w).code (w p.2) →
    ∑ t, v t = 0

namespace Balanced

theorem converse (h : Balanced b w) (e : m+n = w) (p : Book.Cell D) :
    (b.band p n).code (n p.2) = Test.orth ((b.band p m).code (m p.2)) := by
  subst w
  have len : Fintype.card (A p.2) = m p.2 + n p.2 + 2 := h.length p.2
  apply Submodule.eq_of_le_of_finrank_eq
  · intro v hv
    apply Test.evaluate.mpr
    intro u hu
    simpa only [add_comm n m] using h.cancel p (fun t => v t * u t)
      (by rw [add_comm m n]; exact b.multiply p (m:=n) (n:=m) hv hu)
  apply Nat.add_right_cancel (m:=finrank K ((b.band p m).code (m p.2)))
  rw [Test.rank,(b.band p m).rank (by change m p.2 < Fintype.card (A p.2); omega),
    (b.band p n).rank (by change n p.2 < Fintype.card (A p.2); omega),
    (b.band p n).size]
  change Fintype.card (G × Density.Others A p.2) * (n p.2 + 1) +
      Fintype.card (G × Density.Others A p.2) * (m p.2 + 1) =
    Fintype.card (G × Density.Others A p.2) * Fintype.card (A p.2)
  rw [← Nat.mul_add,len]
  congr 1
  omega

open Cube

def total : Data D T K →ₗ[K] K := Cube.read Finset.univ (fun _ => false) (fun _ => 1)

theorem vanishes (h : Balanced b w) {x : Data D T K} (hx : Admits b w x) :
    total (δ x) = 0 := by
  apply kill (b:=b) (m:=w) _ _ hx
  intro t i _
  apply Test.evaluate.mpr
  intro y hy
  simp only [one_mul]
  exact h.cancel (t,i) y hy

/-- The required sparse map into the dual. -/
def cross : Data D T K →ₗ[K] Data D T K →ₗ[K] K :=
  (LinearMap.llcomp K _ _ _ total).comp cup.flip

theorem adjoint [CharP K 2] (h : Balanced b w) (e : m+n=w)
    {x y : Data D T K} (hx : Admits b m x) (hy : Admits b n y) :
    cross y (δ x) = cross (δ y) x := by
  subst w
  have r := h.vanishes (hx.cup hy)
  rw [leibniz,map_add] at r
  exact CharTwo.add_eq_zero.mp r

theorem probe (I : Finset D) (f v : T → K) :
    cross (mult f (diagonal Iᶜ v)) = (Cube.read I (fun _ => false) v).comp (mult f) := by
  apply LinearMap.ext
  intro x
  change (∑ t, (1:K) * cup x (mult f (diagonal Iᶜ v)) Finset.univ (fun _ => false) t) =
    ∑ t, v t * mult f x I (fun _ => false) t
  rw [formula,Finset.sum_eq_single I]
  · rw [mult_at,Cube.value,show Finset.univ \ I = Iᶜ from rfl,ite_eq_left rfl,mult_at,
      show setOn (Finset.univ : Finset D) (fun _ => false) false = (fun _ => false) by
        funext i; simp [setOn]]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Pi.mul_apply]
    ring
  · intro J _ ne
    have nz : Finset.univ \ J ≠ Iᶜ := fun e => ne (compl_injective e)
    rw [mult_at,Cube.value,ite_eq_right nz,zero_mul,mul_zero]
  simp

end Balanced
end FTQC.Scalar
end
end

/-! ## The actual walking charts -/

@[expose] public section
noncomputable section
namespace FTQC.Lines.Panel

open Geometry Chambers Scalar Scalar.Density Coordinate Decor
open scoped Classical BigOperators

section Chart
variable {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [CharP K 2]

theorem rotation (r : Coordinate.Row F K) (b : Bool) (v : Vec F) :
    (r.encode b v).1 ^ Fintype.card F = (r.encode b v).2 := by
  have add (x y : K) : (x+y)^Fintype.card F = x^Fintype.card F+y^Fintype.card F := by
    rw [r.length,← iterateFrobenius_def,← iterateFrobenius_def,← iterateFrobenius_def,map_add]
  change ((r.chart.c+1)*(r.value b v.1) + 1*(r.value b v.2)) ^ Fintype.card F =
    r.chart.c*(r.value b v.1) + 1*(r.value b v.2)
  rw [one_mul,add,mul_pow,add,r.chart.step,one_pow,add_assoc,
    CharTwo.add_self_eq_zero,add_zero,← map_pow,← map_pow,FiniteField.pow_card,FiniteField.pow_card]

end Chart

variable {R D C K : Type} [CommRing R] [IsDomain R] [DecidableEq D] [DecidableEq C]
  [Fintype C] {P : Alphabet D R} [∀ j, CharP (P.k j) 2] [∀ j, Fintype (P.k j)]
  [Field K] [CharP K 2] {f : C ↪ D} (r : Rows P f K)

theorem conductor (t : C → Bool) (x : Box (Letters P f)) (i : C) :
    (pair r t x i).1 ^ (Fintype.card (P.k (f i))-1) = point r t i (x i) := by
  rw [← (read r t x i).2,eq_div_iff (read r t x i).1,← pow_succ,
    Nat.sub_add_cancel Fintype.card_pos]
  exact rotation _ _ _

variable (w : C → ℕ) (card : ∀ i, w i = Fintype.card (P.k (f i))-1)
include card

theorem density (t : C → Bool) (i : C) (y : Others (Letters P f) i) :
    ∃ c : K, ∀ a, (((marks r).axis t i y).atDegree w).base a = c * point r t i a := by
  let box (a) := ((order Unit (Letters P f) i).symm (((),y),a)).2
  let k := P.letter (f i) none
  refine ⟨∏ j ∈ Finset.univ.erase i, point r t j (box k j), fun a => ?_⟩
  have eq (b) := (order Unit (Letters P f) i).apply_symm_apply (((),y),b)
  have same : box a i = a := congrArg Prod.snd (eq a)
  change (∏ j, (pair r t (box a) j).1 ^ w j) = _
  simp_rw [card,conductor]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),same,mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  let p : {u // u ≠ i} := ⟨j,(Finset.mem_erase.mp hj).1⟩
  have h (b) : box b j = y p := congrArg (fun z => z.1.2 p) (eq b)
  rw [h,h]

variable [∀ i, Fintype (Letters P f i)]

theorem sum_row (t : C → Bool) (i : C) (y : Others (Letters P f) i)
    {v : Letters P f i → K} (h : v ∈ (((marks r).axis t i y).atDegree w).code (w i)) :
    ∑ a, v a = 0 := by
  obtain ⟨p,hp,he⟩ := (Axis.member _).mp h
  obtain ⟨c,hc⟩ := density r w card t i y
  have l : 0 + w i + 1 < (grid r i).card := by
    rw [card,size]
    have := Fintype.card_pos (α:=P.k (f i))
    omega
  have M : Recovery.ScalarPair.Roots (grid r) := ⟨unity r⟩
  have z := M.moment w i hp l
  rw [← (index r t i).sum_comp] at z
  simp only [index_val,pow_zero,one_mul] at z
  refine Eq.trans ?_ ((congrArg (c * ·) z).trans (mul_zero _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [he,hc,mul_assoc]
  rfl

variable {G T : Type} [Fintype G] [Fintype T] (U : Tile G (Letters P f))
    (e : Tile.Top G (Letters P f) ≃ T)

theorem balanced : Balanced ((marks r).book U e) w := by
  constructor
  · intro i
    rw [Fintype.card_congr (index r (fun _ => false) i),Fintype.card_coe,size,card]
    have := Fintype.card_pos (α:=P.k (f i))
    omega
  intro p v hv
  let b := (((marks r).book U e).band p w)
  rw [← b.point.sum_comp v,Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun a _ => sum_row r w card p.1 p.2 a.2 (b.member.mp hv a)

end FTQC.Lines.Panel
end
end

/-! ## The second diagonal -/

@[expose] public section
noncomputable section
namespace FTQC.Scalar

open scoped Classical BigOperators
variable {D K T G : Type} [Field K] [DecidableEq D] [Fintype D]
  {A : D → Type} [∀ i, Fintype (A i)] [Fintype G]
  {b : Book K T G A} {Q : ℕ}

namespace Book

def full (b : Book K T G A) (Q : ℕ) (i : D) := (Q+1)*b.size i

def start (Q : ℕ) (I : Finset D) (i : D) := if i ∈ I then Q-1520 else 1361

def mirror (b : Book K T G A) (Q : ℕ) (I : Finset D) (n : ℕ) (i : D) :=
  (start Q I i + 2*n) * b.size i

omit [Fintype G] in
theorem opposite (s : b.Scale Q) (I : Finset D) {m n : ℕ} (h : m+n=40) :
    b.degree Q I m + b.mirror Q I n = b.full Q := by
  funext i
  simp only [Pi.add_apply,degree,mirror,full,← Nat.add_mul]
  congr 1
  have := s.large
  unfold base start
  split <;> omega

omit [Fintype D] [(i : D) → Fintype (A i)] [Fintype G] in
theorem more (b : Book K T G A) (Q : ℕ) (I : Finset D) (m n : ℕ) :
    b.mirror Q I (m+n) = b.mirror Q I m + b.scalar n := by
  funext i
  simp [mirror,scalar,mul_add,add_mul,add_assoc]

end Book

namespace Cube
variable {G' H : Type} [Fintype G'] [Fintype H] [Fintype T]
    {u : Book K (T × H) G' A} (r : b.Above u) (s : b.Scale Q) {I : Finset D}

def second (p : (s.list I).Pairs) : Data D (T × H) K :=
  diagonal Iᶜ (fun t => p.2.val t.1)

include r in
omit [Fintype H] in
theorem second_mem (h : Balanced b (b.full Q)) (p : (s.list I).Pairs) :
    second s p ∈ space u (u.mirror Q I 0) (Iᶜ).card := by
  apply valid
  intro t j hj
  have hz := s.dual p.2.property t (j:=j) (by simpa using hj)
  rw [← h.converse (Book.opposite s I (m:=40) (n:=0) rfl) (t,j)] at hz
  have l := r.pull (p:=(t,j)) hz
  rw [show u.mirror Q I 0 = b.mirror Q I 0 by funext i; rw [Book.mirror,r.size]; rfl]
  exact l

theorem gives (p : (s.list I).Pairs) (v : T × H → K) :
    Balanced.cross (mult v (second s p)) =
      (right s (fun _ => false) p).comp (mult v) :=
  Balanced.probe _ _ _

end Cube
end FTQC.Scalar
end
end
