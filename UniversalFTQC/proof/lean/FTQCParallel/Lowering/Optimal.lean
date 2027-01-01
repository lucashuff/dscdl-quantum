module
public import FTQCParallel.Lowering.Lookup
public import FTQCParallel.Entropy.Count

@[expose] public section
noncomputable section
namespace FTQC.Lowering
open Flagship.Converse Flagship.Converse.Online Flagship.Converse.Precision
open scoped Classical BigOperators
variable {L m n s h w d e : ℕ}

open Capacity.Lookup
open FTQCParallel.Entropy (count)
variable {r B : ℕ}

def Universal (e : Bits L ≃ Bits n × Bits w × Bits r) (d : ℕ) :=
  ∀ f : Bits n → Bits w, Cost d (xorMap e f)

theorem target_injective (e : Bits L ≃ Bits n × Bits w × Bits r) :
    Function.Injective (fun f : Bits n → Bits w => wire (xorMap e f)) := by
  intro f g h
  have p (x : Bits L) : xorMap e f x = xorMap e g x := by
    by_contra ne
    have z := congrArg (fun A : Mat (Bits L) => A (xorMap e f x) x) h
    simp [wire,ne] at z
  funext x
  have z := congrArg e (p (e.symm (x,0,0)))
  simp only [xorMap_eq,e.apply_symm_apply,zero_add,Prod.mk.injEq,true_and,and_true] at z
  exact z

/-- No synthesis hypotheses. One description per table is already necessary. -/
theorem description (hL : 1 ≤ L) (e : Bits L ≃ Bits n × Bits w × Bits r)
    (z : Universal e d) : w * 2^n ≤ d*L*(7+3*Nat.log 2 L) := by
  choose us ok depth exactTarget using fun f => xorMap_gateList e f (z f)
  have bound := FTQCParallel.Entropy.count hL us ok depth (by
    intro f g h
    apply target_injective e
    exact (exactTarget f).symm.trans ((congrArg target h).trans (exactTarget g)))
  rw [Fintype.card_fun,bits_card,bits_card,← pow_mul] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

def factorWidth (B : ℕ) := B * (10 + 3*B)

/-- At any fixed linear width multiplier the same order is necessary. -/
theorem linearWidth (hn : 2 ≤ n) (hL : 1 ≤ L) (lim : L ≤ B*n)
    (e : Bits L ≃ Bits n × Bits w × Bits r) (z : Universal e d) :
    w*2^n ≤ factorWidth B * (d * Capacity.Lookup.weight n) := by
  have logn : 1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n ≠ 0)).mpr (by simpa using hn)
  have t : Nat.log 2 L ≤ B + Nat.log 2 n := by
    have y : 2^(Nat.log 2 L) < 2^(B + (Nat.log 2 n + 1)) := by
      rw [pow_add]
      exact lt_of_le_of_lt ((Nat.pow_log_le_self _ (by omega : L ≠ 0)).trans
        (lim.trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=B)).le)))
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
          (by positivity))
    have v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp y
    omega
  have c : 7+3*Nat.log 2 L ≤ (10+3*B)*Nat.log 2 n := by
    nlinarith [Nat.mul_le_mul_left B logn]
  exact (description hL e z).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left d lim) c).trans
    (by unfold factorWidth Capacity.Lookup.weight; apply le_of_eq; ring))

/-- Least universal budget and an actual table attaining that worst case. -/
theorem hardest (e : Bits L ≃ Bits n × Bits w × Bits r)
    (z : Universal e d) :
    ∃ D ≤ d, Universal e D ∧
      ∃ f : Bits n → Bits w, ∀ k, Cost k (xorMap e f) → D ≤ k := by
  have a : ∃ k, Universal e k := ⟨d,z⟩
  let D := Nat.find a
  refine ⟨D,Nat.find_min' a z,Nat.find_spec a,?_⟩
  by_contra! bad
  have pos : 0 < D := by
    obtain ⟨k,_,v⟩ := bad 0
    omega
  have less : Universal e (D-1) := by
    intro f
    obtain ⟨k,h,v⟩ := bad f
    exact h.bound (by omega)
  have : D ≤ D-1 := Nat.find_min' a less
  omega

theorem optimal (hn : 1024 ≤ n) (hw : 1 ≤ w) (room : n+w+5 ≤ L) (lim : L ≤ B*n) :
    ∃ (e : Bits L ≃ Bits n × Bits w × Bits (L-(n+w))) (S : Finset (Fin L)) (D : ℕ),
      ZeroSlice e S ∧ Universal e D ∧
      (∃ f : Bits n → Bits w, ∀ k, Cost k (xorMap e f) → D ≤ k) ∧
      w * 2^n ≤ factorWidth B * (D * Capacity.Lookup.weight n) ∧
      D * Capacity.Lookup.weight n ≤ tariff w * 2^n := by
  obtain ⟨e,S,zero,_,a⟩ := lookup room
  obtain ⟨d,le,x⟩ := (a hn hw).1
  obtain ⟨D,h,u,y⟩ := hardest e x
  exact ⟨e,S,D,zero,u,y,linearWidth (by omega) (by omega) lim e u,
    (Nat.mul_le_mul_right _ h).trans le⟩

/-- Five borrowed wires suffice throughout 1 ≤ w ≤ B n. -/
theorem optimalFive (hn : 1024 ≤ n) (hw : 1 ≤ w) (cap : w ≤ B*n) :
    ∃ (e : Bits (n+w+5) ≃ Bits n × Bits w × Bits 5) (S : Finset (Fin (n+w+5))) (D : ℕ),
      ZeroSlice e S ∧ Universal e D ∧
      (∃ f : Bits n → Bits w, ∀ k, Cost k (xorMap e f) → D ≤ k) ∧
      w * 2^n ≤ factorWidth (B+2) * (D * Capacity.Lookup.weight n) ∧
      D * Capacity.Lookup.weight n ≤ tariff w * 2^n := by
  have lim : n+w+5 ≤ (B+2)*n := by rw [Nat.add_mul]; omega
  have z := optimal hn hw le_rfl lim
  rw [show n+w+5-(n+w) = 5 by omega] at z
  exact z

end FTQC.Lowering
end
end
