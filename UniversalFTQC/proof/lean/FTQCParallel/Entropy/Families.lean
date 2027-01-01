module
public import FTQCParallel.Entropy.Sources

@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open FTQC FTQC.Flagship.Converse FTQC.Outputs
open scoped Classical BigOperators
variable {L d n p j : ℕ}

def SingleGate : Prop :=
  ∀ {L n d : ℕ}, 1024 ≤ n → n+1+5 ≤ L → affordable 1 d n →
    ∀ (a : Fin (n+1) ↪ Fin L) (i : Fin (n+1)) (f : Table n),
    Precision.Cost d (Precision.put (a i) (fun x => f (fun k => x (a (i.succAbove k)))))

def split (e : Fin (n+1) ⊕ Fin 5 ≃ Fin L) : Bits L ≃ Bits (n+1) × Bits 5 :=
  (e.symm.arrowCongr (Equiv.refl Bit)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem update_cost (one : SingleGate) (hn : 1024 ≤ n) (hl : n+1+5 ≤ L)
    (e : Fin (n+1) ⊕ Fin 5 ≃ Fin L) (i : Fin (n+1)) (f : Table n) :
    Precision.Cost (duration n) (withIdle (split e) (update i f)) := by
  let a : Fin (n+1) ↪ Fin L := ⟨fun k => e (.inl k),
    fun _ _ h => Sum.inl.inj (e.injective h)⟩
  let g := fun x : Bits L => f (fun k => x (a (i.succAbove k)))
  have ae (k) : a k = e (.inl k) := rfl
  convert one hn hl (duration_bound (by omega)).1 a i f using 1
  funext x
  apply (split e).injective
  rw [withIdle,Equiv.apply_symm_apply]
  apply Prod.ext
  · funext k
    change update i f (fun l => x (e (.inl l))) k =
      Precision.put (a i) g x (e (.inl k))
    simp [update,Precision.put,controls,ae,Pi.single_apply,g,Function.comp_def]
  · funext k
    change x (e (.inr k)) = Precision.put (a i) g x (e (.inr k))
    simp [Precision.put,ae]

theorem play_cost (one : SingleGate) (hn : 1024 ≤ n) (hl : n+1+5 ≤ L)
    (e : Fin (n+1) ⊕ Fin 5 ≃ Fin L) (v : Fin j → Fin (n+1)) (t : Script n j) :
    Precision.Cost (j*duration n) (withIdle (split e) (family v t)) := by
  induction j with
  | zero =>
    rw [zero_mul]
    convert (Precision.nil_cost (l:=L)) using 1
    funext x
    simp [withIdle,family,play]
  | succ j ih =>
    rw [Nat.succ_mul,add_comm]
    convert (update_cost one hn hl e (v 0) (t 0)).seq (ih (Fin.tail v) (Fin.tail t)) using 1
    funext x
    simp [withIdle,family,play,step]
    rfl

theorem rounds_achieve (one : SingleGate) {m : ℕ} (h : Room p L m) (e : L = n+6)
    (large : Capacity.factor p ≤ rounds n d) :
    Achieves (Permutations L d) p (permRate L d) (permC p) := by
  let a : Fin (n+1) ⊕ Fin 5 ≃ Fin L :=
    Fintype.equivFinOfCardEq (by simp; omega)
  let v := Fin.castLEEmb (show rounds n d ≤ n+1 from min_le_left _ _)
  let F := fun t => withIdle (split a) (family v t)
  let A : Ensemble (Bits L × Bits L) :=
    { T := Script n (rounds n d), X := Bits L, Y := Bits L,
      e := Function.Embedding.refl _, F := F, k := Capacity.gain p (2^(n+1)) (rounds n d) }
  refine ⟨A,?_,fullBudget (split a) v v.injective large,?_⟩
  · intro t
    have hn : 1024 ≤ n := by have := h.big; have := h.fit; omega
    obtain ⟨us,hg,hd,eq⟩ := (play_cost one hn (by omega) a v t).bound (affordable_rounds n d)
    have inj : Function.Injective (F t) := withIdle_injective _ (play v t).injective
    let f := Equiv.ofBijective (F t) (Finite.injective_iff_bijective.mp inj)
    exact ⟨us,hg,hd,⟨f,eq⟩,by rw [eq]; exact choi_wire _⟩
  · exact (deep_scale h e large).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

theorem targets (lut : LookupGate) (single : SingleGate) (hl : threshold p ≤ L) (pos : 1 ≤ d) :
    Achieves (States L (d+1)) p (stateRate L d) (baseC p) ∧
    Achieves (Permutations L d) p (permRate L d) (permC p) := by
  obtain ⟨a,b⟩ := base_targets lut hl pos
  refine ⟨a,?_⟩
  let n := L-6
  have h := room hl
  have e : L = n+6 := by
    have z : 6 ≤ L := le_trans (Nat.le_add_left _ _) h.fit
    exact (Nat.sub_add_cancel z).symm
  rcases lt_or_ge (rounds n d) (Capacity.factor p) with small|large
  · obtain ⟨A,hA,bA,r⟩ := b
    refine ⟨A,hA,bA,(bounded_rounds h e small).trans ?_⟩
    rw [permC,add_mul,mul_assoc]
    exact (Nat.mul_le_mul_left _ r).trans (Nat.le_add_right _ _)
  · exact rounds_achieve single h e large

end FTQCParallel.Entropy
end
