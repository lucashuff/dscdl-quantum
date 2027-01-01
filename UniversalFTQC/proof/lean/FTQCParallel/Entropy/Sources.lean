module
public import FTQCParallel.Entropy.Classes
public import FTQCParallel.Entropy.Deep
public import FTQCParallel.Lowering.Bank

@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open FTQC FTQC.Flagship.Converse FTQC.Flagship.Converse.Online FTQC.Outputs FTQC.Lowering
open scoped Classical BigOperators
variable {L d k p n : ℕ}

def Both (L d p K C : ℕ) :=
  Achieves (States L (d+1)) p K C ∧ Achieves (Permutations L d) p K C

theorem xor_inj {X Y V : Type} [AddRightCancelSemigroup Y]
    (e : Bits L ≃ X × Y × V) (f : X → Y) :
    Function.Injective (xorMap e f) := by
  intro x y he
  have z := congrArg e he
  rw [xorMap_eq,xorMap_eq] at z
  simp only [Prod.mk.injEq] at z
  obtain ⟨a,b,c⟩ := z
  rw [a] at b
  exact e.injective (Prod.ext a (Prod.ext (add_right_cancel b) c))

theorem xor_achieves {T X Y V : Type} [Fintype T] [Fintype X] [Fintype Y] [Fintype V]
    [Nonempty T] [Nonempty X] [AddCommGroup Y] [Zero V] {K C : ℕ}
    (e : Bits L ≃ X × Y × V) (S : Finset (Fin L)) (z : ZeroSlice e S)
    (F : T → X → Y) (cost : ∀ t, Precision.Cost d (xorMap e (F t)))
    (b : Budget F p k) (rate : K ≤ C*k) : Both L d p K C := by
  let a : Ensemble (Bits L) :=
    { T := T, X := X, Y := Y, e := stateEmbed e, F := F, k := k }
  let r : Ensemble (Bits L × Bits L) :=
    { T := T, X := X × Y × V, Y := Y, e := choiEmbed e, F := Capacity.extend V F, k := k }
  refine ⟨⟨a,?_,b,rate⟩,⟨r,?_,b.xor,rate⟩⟩
  · intro t
    obtain ⟨us,u,_,_,_,_,good,dep,eq⟩ := xor_tests e S z F t (cost t)
    exact ⟨u::us,good,dep,eq⟩
  · intro t
    obtain ⟨us,_,good,dep,eq,h,_⟩ := xor_tests e S z F t (cost t)
    let f := Equiv.ofBijective (xorMap e (F t)) (Finite.injective_iff_bijective.mp (xor_inj e _))
    exact ⟨us,good,dep,⟨f,eq⟩,h⟩

open Capacity (Addr Block Grid Inputs repeatBlock quad read reps width pages time store factor)

theorem banks (roomy : Room p L n) (pos : 1 ≤ d)
    (small : d ≤ 2^(L-(4+8*(reps p*n)))) :
    Both L d p (stateRate L d) (baseC p) := by
  have big := roomy.big
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨m,b,s⟩ := Capacity.design (by have := roomy.slack; omega : 4+8*(reps p*n) ≤ L)
    (by omega) pos small
  let sh : Fin b ↪ Fin (2*n) := Fin.castLEEmb s.bounded
  let E := repeatBlock (reps p) (quad sh)
  obtain ⟨ca,sep,_⟩ := Capacity.parallelG m p sh
  obtain ⟨mat,r⟩ := bank_scale roomy s
  obtain ⟨e,S,z,c⟩ := bank s.fit
  have bgt := tableBudget (I:=Addr m) sep (Capacity.blockBits n b) mat
  rw [Capacity.pages_eq] at bgt
  have ok : Budget (read (I:=Addr m) E) p (bankK p n m b) := by
    unfold bankK blockSize E
    convert! bgt using 1
  have rate : stateRate L d ≤ baseC p * bankK p n m b :=
    (min_le_left _ _).trans (r.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  refine xor_achieves e S z (read E) ?_ ok rate
  exact fun t => c _ ((ca t).slack s.cost)

/-- The precise interface required of the elementary lookup module. -/
def LookupGate : Prop :=
  ∀ {L n w d : ℕ}, 1024 ≤ n → 1 ≤ w → n+w+5 ≤ L → affordable w d n →
    ∃ (e : Bits L ≃ Bits n × Bits w × Bits (L-(n+w))) (S : Finset (Fin L)),
      ZeroSlice e S ∧ ∀ f : Bits n → Bits w, Precision.Cost d (xorMap e f)

theorem base_targets (lut : LookupGate) (hl : threshold p ≤ L) (pos : 1 ≤ d) :
    Both L d p (stateRate L d) (baseC p) := by
  have h := room hl
  by_cases small : d ≤ 2^(L-(4+8*(reps p*(L/stride p))))
  · exact banks h pos small
  obtain ⟨n,hn,hf,pay,r⟩ := bulk_scale h (lt_of_not_ge small)
  obtain ⟨e,S,z,c⟩ := lut hn (factor_pos p) hf pay
  exact xor_achieves e S z (fun f => f) c (lutBudget n p)
    (r.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

end FTQCParallel.Entropy
end
