module
public import FTQCParallel.Entropy.Realized

/-! Direct elementary realizations of the two finite alternatives in
Capacity.combined and Capacity.Lookup.saturation. -/
@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open Capacity Capacity.Lookup
open FTQC.Lowering
open scoped Classical
variable {L d p n w : ℕ}

theorem combined_circuits [NeZero n] (budget : 4+8*(reps p*n) ≤ L)
    (big : factor p ≤ Nat.log 2 n * n)
    (pos : 1 ≤ d) (limit : d ≤ 2^(L-(4+8*(reps p*n)))) :
    ∃ (m b k : ℕ) (sh : Fin b ↪ Fin (2*n))
      (e : Bits L ≃ BankIn m (reps p) (2*n) × Grid (reps p) (2*n) ×
        BankAux (reps p) (2*n) (L-width m (reps p) (2*n))) (S : Finset (Fin L)),
      ZeroSlice e S ∧ width m (reps p) (2*n) ≤ L ∧
      d*n*(Nat.log 2 n * n) ≤ 512*L*((k+1)*factor p) ∧
      (∀ t : Addr m → Block (2*n) b, FTQC.Flagship.Converse.Precision.Cost d
        (xorMap e (read (repeatBlock (reps p) (quad sh)) t))) ∧
      Strong (I:=Addr m) (repeatBlock (reps p) (quad sh)) p k ∧
      Strong (I:=Addr m)
        (extend (Grid (reps p) (2*n) × Bits 4) (repeatBlock (reps p) (quad sh))) p k := by
  obtain ⟨m,b,k,sh,le,r,c,a,z⟩ := combined budget big pos limit
  obtain ⟨e,S,h,g⟩ := bank le
  exact ⟨m,b,k,sh,e,S,h,le,r,fun t => g _ (c t),a,z⟩

theorem padded_circuits (hn : 1024 ≤ n) (large : factor p ≤ w) (fit : n+w+5 ≤ L)
    (pay : affordable w d n) :
    ∃ (m t u k : ℕ) (e : Bits L ≃ Domain m t u × Bits w × Bits (L-(size m t u+w)))
      (S : Finset (Fin L)), Layout n m t u ∧ ZeroSlice e S ∧ 2^n ≤ k ∧
      (∀ f, FTQC.Flagship.Converse.Precision.Cost d (xorMap e f)) ∧
      Strong (I:=Domain m t u) (symbol (J:=Bits w)) p k ∧
      Strong (I:=Domain m t u) (extend (Bits 4) (symbol (J:=Bits w))) p k := by
  obtain ⟨m,t,u,a,_,k,hk,g,h⟩ := saturation hn large
  have z : size m t u+w+4 ≤ L := by have := a.pad; omega
  obtain ⟨e,S,b,c⟩ := domainLookup a z
  have hw : 1 ≤ w := (factor_pos p).trans_le large
  have hp : 0 < weight n := Nat.mul_pos (by omega) (log_pos (by omega))
  have time : fastTime m t w ≤ d :=
    le_of_mul_le_mul_right ((price a hw).trans pay) hp
  exact ⟨m,t,u,k,e,S,a,b,hk,fun f => (c f).bound time,g,h⟩

end FTQCParallel.Entropy
end
