module
public import FTQCParallel.Entropy.Union

@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open Capacity Finset
open scoped Classical BigOperators

structure Ensemble (W : Type) where
  T : Type
  X : Type
  Y : Type
  [ft : Fintype T]
  [fx : Fintype X]
  [fy : Fintype Y]
  [nt : Nonempty T]
  [nx : Nonempty X]
  [ny : Nonempty Y]
  e : X × Y ↪ W
  F : T → X → Y
  k : ℕ

attribute [instance] Ensemble.ft Ensemble.fx Ensemble.fy Ensemble.nt Ensemble.nx Ensemble.ny

variable {T X Y V W : Type} [Fintype T] [Fintype X] [Fintype W] [Fintype V]
  {F : T → X → Y} {p k n j : ℕ}

/-- Matching of new labels implies matching of original labels after
a single, target-independent bijection on the inputs. -/
theorem Budget.relabel {Z : Type} {G : T → W → Z} (b : Budget F p k)
    (e : W ≃ X) (ok : ∀ t s x, G t x = G s x → F t (e x) = F s (e x)) :
    Budget G p k := by
  apply b.transport
  intro t s h
  rw [← Fintype.card_congr e]
  refine h.trans_le ?_
  unfold coll
  rw [← Equiv.sum_comp e]
  apply sum_le_sum
  intro x _
  by_cases a : G t x = G s x
  · simp [a,ok t s x a]
  · simp only [a,ite_false]
    split <;> norm_num

def withIdle (e : W ≃ X × V) (f : X → X) (w : W) :=
  e.symm (f (e w).1,(e w).2)

omit [Fintype X] [Fintype W] [Fintype V] in
theorem withIdle_injective (e : W ≃ X × V) {f : X → X} (h : Function.Injective f) :
    Function.Injective (withIdle e f) := by
  intro a b eq
  have z := e.symm.injective eq
  have a₁ := congrArg Prod.fst z
  have a₂ := congrArg Prod.snd z
  exact e.injective (Prod.ext (h a₁) a₂)

theorem fullBudget [Nonempty V] (e : W ≃ Bits (n+1) × V)
    (v : Fin j → Fin (n+1)) (hv : Function.Injective v) (h : factor p ≤ j) :
    Budget (fun t => withIdle e (family v t)) p (gain p (2^(n+1)) j) := by
  apply ((roundsBudget v hv h).duplicate (V:=V)).relabel e
  intro t s x eq
  exact congrArg Prod.fst (e.symm.injective eq)

theorem Budget.xor [Nonempty V] [Fintype Y] [Nonempty Y] [AddLeftCancelSemigroup Y]
    (b : Budget F p k) : Budget (extend V F) p k := by
  apply (b.duplicate (V:=Y × V)).relabel (Equiv.refl _)
  intro t s x eq
  exact add_left_cancel eq

theorem symbols {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (c : 2^(factor p) ≤ Fintype.card J) :
    Budget (fun t : I → J => t) p (Fintype.card I) := by
  have hp : 0 < factor p := by unfold factor; positivity
  have b := tableBudget (I:=I) (distinct p) c le_rfl
  rw [gain,Nat.mul_div_cancel _ hp] at b
  exact b.relabel (Equiv.prodPUnit I).symm (fun _ _ _ h => h)

theorem lutBudget (n p : ℕ) :
    Budget (fun t : Bits n → Bits (factor p) => t) p (2^n) := by
  have c : 2^(factor p) ≤ Fintype.card (Bits (factor p)) := by simp [Bit,ZMod.card]
  have h := symbols (I:=Bits n) c
  rw [show Fintype.card (Bits n) = 2^n by simp [Bit,ZMod.card]] at h
  convert! h using 1

def stateRate (L d : ℕ) := min (d * L * Nat.log 2 L) (2^L)
def permRate (L d : ℕ) := min (d * L * Nat.log 2 L) (L * 2^L)

end FTQCParallel.Entropy
end
