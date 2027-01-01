module
public import FTQCParallel.Lowering.Prepare

@[expose] public section
noncomputable section
namespace FTQC.Lowering
open Flagship.Converse Flagship.Converse.Online Flagship.Converse.Precision
open scoped Classical BigOperators
variable {L m n s h w d e : ℕ}

variable {I J K : Type} [DecidableEq I] [Fintype J] [Fintype K]
open Capacity.Lookup

def scatter (c : J → I) (v : J → Bit) : Word I := ∑ j, Pi.single (c j) (v j)

theorem scatter_at {c : J → I} (hc : Function.Injective c) (v : J → Bit) (i : J) :
    scatter c v (c i) = v i := by
  simp [scatter,Finset.sum_apply,Pi.single_apply,hc.eq_iff]

theorem scatter_off {c : J → I} (v : J → Bit) {i} (h : ∀ j, i ≠ c j) :
    scatter c v i = 0 := by simp [scatter,Finset.sum_apply,h]

theorem scatter_add (c : J → I) (v w : J → Bit) :
    scatter c (v+w) = scatter c v + scatter c w := by
  unfold scatter; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ext i; simp [Pi.single_apply,← ite_add_zero]

def accumulate (c : J → I) (v : Word I → J → Bit) (x : Word I) :=
  x + scatter c (v x)

theorem accumulate_off (c : J → I) (v : Word I → J → Bit) (x : Word I)
    {i : I} (h : ∀ j, i ≠ c j) : accumulate c v x i = x i := by
  simp [accumulate,scatter_off _ h]

theorem accumulate_at {c : J → I} (hc : Function.Injective c) (v : Word I → J → Bit)
    (x : Word I) (j : J) : accumulate c v x (c j) = x (c j) + v x j := by
  simp [accumulate,scatter_at hc]

theorem paired (a b : K → J → I) (c : J → I)
    (ha : ∀ k, Function.Injective (a k)) (hb : ∀ k, Function.Injective (b k))
    (hc : Function.Injective c) (ab : ∀ k i j, a k i ≠ b k j)
    (ac : ∀ k i j, a k i ≠ c j) (bc : ∀ k i j, b k i ≠ c j) :
    Bi (Fintype.card K) (accumulate c (fun x j => ∑ k, x (a k j) * x (b k j))) := by
  let V (s : Finset K) (x : Word I) (j : J) := ∑ k ∈ s, x (a k j) * x (b k j)
  have go (s : Finset K) : Runs s.card (accumulate c (V s)) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : accumulate c (V ∅) = id := by
        funext x; simp [accumulate,scatter,V]
      rw [e,Finset.card_empty]; exact Runs.skip
    | @insert k s hk ih =>
      let v (x : Word I) (j : J) := x (a k j) * x (b k j)
      have g := products (a k) (b k) c (ha k) (hb k) hc (ab k) (ac k) (bc k)
        (accumulate_at hc v) (fun x _ h => accumulate_off c v x h)
      rw [Finset.card_insert_of_notMem hk]
      convert ih.seq g using 1
      funext x
      have eq : V (insert k s) x = V s x + v (accumulate c (V s) x) := by
        funext j
        simp only [Pi.add_apply,V,Finset.sum_insert hk,v,accumulate_off _ _ _ (ac k j),
          accumulate_off _ _ _ (bc k j),add_comm]
      unfold accumulate at *
      rw [eq,scatter_add,add_assoc]
  apply Bi.invol (go Finset.univ)
  intro x
  have e : V Finset.univ (accumulate c (V Finset.univ) x) = V Finset.univ x := by
    funext j; unfold V
    apply Finset.sum_congr rfl
    intro k _
    rw [accumulate_off _ _ _ (ac k j),accumulate_off _ _ _ (bc k j)]
  change x + scatter c (V Finset.univ x) +
    scatter c (V Finset.univ (accumulate c (V Finset.univ) x)) = x
  rw [e,add_twice]

theorem parity (a b : J → I) (c : I)
    (ab : ∀ j, a j ≠ b j) (ac : ∀ j, a j ≠ c) (bc : ∀ j, b j ≠ c) :
    Bi (Fintype.card J) (bump c (fun x => ∑ j, x (a j) * x (b j))) := by
  have go (s : Finset J) :
      Bi s.card (bump c (fun x => ∑ j ∈ s, x (a j) * x (b j))) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : bump c (fun _ => 0) = id := by funext x; simp [bump]
      simp only [Finset.card_empty, Finset.sum_empty, e]; exact Bi.skip
    | @insert j s h ih =>
      have f := Bi.add (bitCC (ab j) (ac j) (bc j)) (fun x => by simp [ac,bc])
      rw [Finset.card_insert_of_notMem h]
      convert ih.seq f using 1
      funext x i
      by_cases y : i = c
      · subst i
        simp [Finset.sum_insert h,ac,bc,add_comm,add_left_comm,add_assoc]
      · simp [y]
  exact go Finset.univ

variable {t u : ℕ}
abbrev Copies (t u : ℕ) := Bits t ⊕ Bits t ⊕ Label u t
abbrev Scratch (t : ℕ) := Bits t ⊕ Unit

def labelValue : Copies t u → Query t u → Bit :=
  Sum.elim hotA (Sum.elim hotB digit)

theorem bits_card : Fintype.card (Bits t) = 2^t := by
  simp [Bits,Bit,ZMod.card]

theorem copies_card (ht : 2^u ≤ t) : Fintype.card (Copies t u) = 4*2^t := by
  unfold Copies Label
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,bits_card (t:=t),
    bits_card (t:=t+1-2^u),Fintype.card_fun,bits_card (t:=u)]
  have b : Fintype.card Bit = 2 := ZMod.card _
  rw [b,← pow_add,Nat.add_sub_of_le (by omega),pow_succ]
  omega

theorem readout (P Q : Shape t u) (q : Copies t u ↪ I) (r : Scratch t ↪ I)
    (qr : ∀ i j, q i ≠ r j)
    (v : Query t u → Word I) (data : ∀ i x, v x (q i) = labelValue i x)
    (zero : ∀ i x, v x (r i) = 0) :
    ∃ g, Bi (2*2^t+2^t) g ∧ ∀ x, g (v x) (r (.inr ())) = bitOut P Q x := by
  let c (j : Bits t) := r (.inl j)
  let z := r (.inr ())
  let A (i j : Bits t) := q (.inl (i+j))
  let B (j : Bits t) := q (.inr (.inl j))
  let D (R : Shape t u) (i j : Bits t) := q (.inr (.inr (R i j)))
  let V (R : Shape t u) (x : Word I) (j : Bits t) := ∑ i, x (A i j) * x (D R i j)
  let F (R : Shape t u) := accumulate c (V R)
  have ic : Function.Injective c := fun _ _ e => Sum.inl.inj (r.injective e)
  have run (R : Shape t u) : Bi (2^t) (F R) := by
    rw [← bits_card (t:=t)]
    exact paired A (D R) c (by intro i j k; simp [A])
      (by intro i j k; simp [D]) ic (by simp [A,D]) (by simp [A,c,qr]) (by simp [D,c,qr])
  have n : ∀ i j, q i ≠ c j := fun i j => qr i _
  have a : ∀ j, c j ≠ z := by simp [c,z]
  have e (R : Shape t u) (x : Query t u) (j) : V R (v x) j = lut R x j := by
    simp only [V,A,D,data]; rfl
  have on (x : Query t u) (j : Bits t) :
      F Q (F P (v x)) (c j) = lut P x j + lut Q x j := by
    have h : V Q (F P (v x)) j = V Q (v x) j := by
      unfold V
      apply Finset.sum_congr rfl
      intro i _
      unfold F A D
      rw [accumulate_off _ _ _ (n _),accumulate_off _ _ _ (n _)]
    rw [show F Q (F P (v x)) (c j) = F P (v x) (c j) + V Q (F P (v x)) j from
      accumulate_at ic _ _ _, h, e,
      show F P (v x) (c j) = v x (c j) + V P (v x) j from accumulate_at ic _ _ _, e]
    simp [c,zero]
  have off (x : Query t u) (i) (hi : ∀ j, i ≠ c j) :
      F Q (F P (v x)) i = v x i := by
    unfold F; rw [accumulate_off _ _ _ hi,accumulate_off _ _ _ hi]
  have b := parity B c z (fun j => n _ _) (fun j => qr _ _) a
  rw [bits_card] at b
  rw [two_mul]
  refine ⟨_,((run P).seq (run Q)).seq b,fun x => ?_⟩
  change bump z _ _ z = _
  rw [bump_at,off x z (fun j => (a j).symm),show v x z = 0 from zero _ _,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [on,off x (B j) (n _)]
  exact congrArg (· * _) (data (.inr (.inl j)) x)

end FTQC.Lowering
end
end
