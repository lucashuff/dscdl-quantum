module
public import FTQCParallel.Lowering.Table

@[expose] public section
noncomputable section
namespace FTQC.Lowering
open Flagship.Converse Flagship.Converse.Online Flagship.Converse.Precision
open scoped Classical BigOperators
variable {L m n s h w d e : ℕ}

open Capacity.Lookup
open Capacity (pages)
variable {r t u : ℕ}

theorem placement (h : n+w ≤ L) : Nonempty (ArrayWire n w (L-(n+w)) ≃ Fin L) := by
  refine ⟨Fintype.equivFinOfCardEq ?_⟩
  unfold ArrayWire
  rw [Fintype.card_sum,Fintype.card_sum]
  simp only [Fintype.card_fin]; omega

/-- A single graph placement for all tables and all admissible depth budgets. -/
theorem lookup (room : n+w+5 ≤ L) :
    ∃ (e : Bits L ≃ Bits n × Bits w × Bits (L-(n+w))) (S : Finset (Fin L)),
      ZeroSlice e S ∧
      (∀ f : Bits n → Bits w, Cost (slow ((n+1)/2) w) (xorMap e f)) ∧
      (1024 ≤ n → 1 ≤ w →
        (∃ d, d * Capacity.Lookup.weight n ≤ tariff w * 2^n ∧ ∀ f : Bits n → Bits w, Cost d (xorMap e f)) ∧
        ∀ {d}, tariff w * 2^n ≤ d * Capacity.Lookup.weight n → ∀ f : Bits n → Bits w, Cost d (xorMap e f)) := by
  obtain ⟨p⟩ := placement (show n+w ≤ L by omega)
  have h : 5 ≤ L-(n+w) := by omega
  refine ⟨_,_,registers_zero p,fun f => numberTable p f (anyTable h f),?_⟩
  intro hn hw
  obtain ⟨m,t,u,a⟩ := arrange hn
  exact ⟨⟨_,price a hw,fun f => numberTable p f (layoutTable a h f)⟩,
    fun pay f => numberTable p f (fast hn hw h pay f)⟩

/-- Full padded input alphabet for saturation. Four more bits cover the entire selector. -/
theorem domainLookup (layout : Layout n m t u) (room : size m t u+w+4 ≤ L) :
    ∃ (e : Bits L ≃ Domain m t u × Bits w × Bits (L-(size m t u+w))) (S : Finset (Fin L)),
      ZeroSlice e S ∧
      ∀ f : Domain m t u → Bits w, Cost (fastTime m t w) (xorMap e f) := by
  obtain ⟨p⟩ := placement (show size m t u+w ≤ L by omega)
  let q : Bits (size m t u) ≃ Domain m t u :=
    Fintype.equivOfCardEq (bits_card.trans domain_card.symm)
  let e := (registers p).trans (Equiv.prodCongr q (Equiv.refl _))
  refine ⟨e,_,registers_zero p,fun f => ?_⟩
  have h : Runs (fastTime m t w)
      (table (r:=L-(size m t u+w)) (fun x => f (q x))) :=
    pad (m:=m) (R:=Tail t u) bus_card.ge (by rw [bus_card]; omega)
      (pageTable layout.room layout.pay) _
  have eq : xorMap e f = xorMap (registers p) (fun x => f (q x)) := by
    funext x
    apply e.injective
    rw [xorMap_eq]
    exact (congrArg (Equiv.prodCongr q (Equiv.refl _))
      (xorMap_eq (registers p) (fun x => f (q x)) x)).symm
  rw [eq]; exact numberTable p _ h

/-- An arbitrary relabelling of the active wires. The other L−n−1 wires may be dirty. -/
theorem singleTarget (hn : 1024 ≤ n) (room : n+1+5 ≤ L)
    (pay : tariff 1 * 2^n ≤ d * Capacity.Lookup.weight n)
    (p : Fin (n+1) ↪ Fin L) (i : Fin (n+1)) (f : Bits n → Bit) :
    Cost d (put (p i) (fun x => f (fun j => x (p (i.succAbove j))))) := by
  obtain ⟨u,hu⟩ := Physical.Ports.extendSites (S:=Fin 5) p (by
    rw [Fintype.card_fin,Fintype.card_fin]; omega)
  have ue (j) : u (.inr j) = p j := DFunLike.congr_fun hu j
  let q : ArrayWire n 1 5 ↪ Fin 5 ⊕ Fin (n+1) :=
    ⟨Sum.elim (fun j => .inr (i.succAbove j)) (Sum.elim (fun _ => .inr i) Sum.inl),
      by rintro (j|j|j) (k|k|k) <;> simp [Fin.succAbove_ne,Fin.ne_succAbove]
         exact Subsingleton.elim _ _⟩
  let e := q.trans u
  have ctrl (j) : e (.inl j) = p (i.succAbove j) := ue _
  have tgt (j) : e (.inr (.inl j)) = p i := ue _
  have h := fast hn (by decide : 1 ≤ 1) (by decide : 5 ≤ 5) pay (fun x _ => f x)
  obtain ⟨g,c,y,z⟩ := h e
  have eq : g = put (p i) (fun x => f (fun j => x (p (i.succAbove j)))) := by
    funext x k
    by_cases hx : ∃ j, k = e j
    · obtain ⟨j,rfl⟩ := hx
      have a := congrFun (y x) j
      rcases j with j|j|j
      · simp [bitsAt,table,ctrl] at a
        simp [put,ctrl,Fin.succAbove_ne,a]
      · simp [bitsAt,table,ctrl,tgt] at a
        simp [put,tgt,a]
      · have ne : e (.inr (.inr j)) ≠ p i := by
          rw [← tgt 0]; simp
        simp [put,ne]
        exact a
    · push Not at hx
      have ne : k ≠ p i := by rw [← tgt 0]; exact hx _
      simp [put,ne,z x k hx]
  rw [← eq]; exact c

end FTQC.Lowering
end
end
