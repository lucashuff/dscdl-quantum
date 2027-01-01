module
public import FTQCParallel.Lowering.Rack

@[expose] public section
noncomputable section
namespace FTQC.Lowering
open Flagship.Converse Flagship.Converse.Online Flagship.Converse.Precision
open scoped Classical BigOperators
variable {L m n s h w d e : ℕ}

open Capacity.Lookup
open Capacity (pages Addr)

variable {R : Type} {t u r k : ℕ}

abbrev ArrayWire (n w r : ℕ) := Fin n ⊕ Fin w ⊕ Fin r

def table (f : Bits n → Bits w) (x : Word (ArrayWire n w r)) : Word (ArrayWire n w r) :=
  Sum.elim (fun i => x (.inl i))
    (Sum.elim (fun j => x (.inr (.inl j)) + f (fun i => x (.inl i)) j)
      (fun j => x (.inr (.inr j))))

def cable (a : Bus m R ≃ Fin n ⊕ Fin k) (q : Fin k ⊕ Fin 4 ↪ Fin r) :
    Rack m w R ↪ ArrayWire n w r where
  toFun := Sum.elim (fun i => Sum.elim Sum.inl (fun j => .inr (.inr (q (.inl j)))) (a i))
    (Sum.elim (fun j => .inr (.inl j)) (fun j => .inr (.inr (q (.inr j)))))
  inj' := by
    rintro (i|i|i) (j|j|j) <;> simp
    all_goals
      first
      | obtain ⟨b,rfl⟩ := a.symm.surjective i
        obtain ⟨c,rfl⟩ := a.symm.surjective j
        cases b <;> cases c <;> simp
      | cases h : a i <;> simp
      | cases h : a j <;> simp

/-- Padding is read as a real input wire, completely ignored by f and restored. -/
theorem pad [Fintype R] (lo : n ≤ Fintype.card (Bus m R))
    (hi : Fintype.card (Bus m R) + 4 ≤ n + r)
    (all : ∀ v : Word (Bus m R) → Bits w, Runs d (write v))
    (f : Bits n → Bits w) : Runs d (table (r:=r) f) := by
  let k := Fintype.card (Bus m R) - n
  let a : Bus m R ≃ Fin n ⊕ Fin k := Fintype.equivOfCardEq (by
    conv_rhs => rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    unfold k; omega)
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k ⊕ Fin 4) ≤ Fintype.card (Fin r) by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]; unfold k; omega)
  let v (x : Word (Bus m R)) := f (fun i => x (a.symm (.inl i)))
  apply (all v).embed (cable a q)
  · intro x; funext i
    rcases i with i|i|i
    · obtain ⟨b,rfl⟩ := a.symm.surjective i
      cases b <;> simp [table,write,emit,bus,bitsAt,cable]
    · simp [table,write,emit,out,v,bus,bitsAt,cable]
    · rfl
  · rintro x (i|i|i) h
    · rfl
    · exact False.elim (h (.inr (.inl i)) rfl)
    · rfl

theorem bus_card : Fintype.card (Bus m (Tail t u)) = size m t u := by
  unfold Bus Key Tail
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum]
  simp only [Fintype.card_fin,size]; omega

theorem pageTable (room : fit m t) (shape : 2^u ≤ t)
    (v : Word (Bus m (Tail t u)) → Bits w) :
    Runs (pages m * sliceTime m t w) (write v) := by
  obtain ⟨C,h,_⟩ := oracle room shape (fun a x => v (loadQuery a x))
  have z := lowerPlan C
  simp only [Plan.cost,h,loadQuery_eq] at z
  exact z

def fastTime (m t w : ℕ) := pages m * sliceTime m t w

theorem layoutTable (a : Layout n m t u) (hr : 5 ≤ r)
    (f : Bits n → Bits w) : Runs (fastTime m t w) (table (r:=r) f) :=
  pad (m:=m) (R:=Tail t u) (by rw [bus_card]; exact a.bits)
    (by rw [bus_card]; have := a.pad; omega) (pageTable a.room a.pay) f

theorem anyTable (hr : 5 ≤ r) (f : Bits n → Bits w) :
    Runs (slow ((n+1)/2) w) (table (r:=r) f) := by
  let m := (n+1)/2
  have sz : Fintype.card (Bus m (Fin 0)) = 2*m := by
    unfold Bus Key; rw [Fintype.card_sum,Fintype.card_sum]
    simp [two_mul]
  apply pad (m:=m) (R:=Fin 0) (by rw [sz]; unfold m; omega) (by rw [sz]; unfold m; omega)
  intro v
  let a (z : Addr m) : Word (Bus m (Fin 0)) := Sum.elim (Sum.elim z.1 z.2) Fin.elim0
  have e (x : Word (Bus m (Fin 0))) : a (address x) = x := by
    funext i; rcases i with (i|i)|i
    · rfl
    · rfl
    · exact Fin.elim0 i
  have g := fallback (R:=Fin 0) (fun z => v (a z))
  simp only [e] at g; exact g

theorem weight_pos (hn : 1024 ≤ n) : 0 < Capacity.Lookup.weight n := by
  have lg : 1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n ≠ 0)).mpr (by simp; omega)
  unfold Capacity.Lookup.weight; exact Nat.mul_pos (by omega) lg

theorem fast (hn : 1024 ≤ n) (hw : 1 ≤ w) (hr : 5 ≤ r)
    (pay : tariff w * 2^n ≤ d * Capacity.Lookup.weight n) (f : Bits n → Bits w) :
    Runs d (table (r:=r) f) := by
  obtain ⟨m,t,u,a⟩ := arrange hn
  exact (layoutTable a hr f).bound
    (Nat.le_of_mul_le_mul_right ((price a hw).trans pay) (weight_pos hn))

theorem numberTable (p : ArrayWire n w r ≃ Fin L) (f : Bits n → Bits w)
    (z : Runs d (table (r:=r) f)) : Cost d (xorMap (registers p) f) := by
  apply z.numbered p
  intro x
  have e := xorMap_eq (registers p) f x
  funext i
  rcases i with i|i|i
  · exact congrFun (congrArg Prod.fst e) i
  · exact congrFun (congrArg (fun z => z.2.1) e) i
  · exact congrFun (congrArg (fun z => z.2.2) e) i

end FTQC.Lowering
end
end
