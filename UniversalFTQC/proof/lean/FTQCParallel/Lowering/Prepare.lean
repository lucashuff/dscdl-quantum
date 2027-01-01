module
public import FTQCParallel.Lowering.Selector

@[expose] public section
noncomputable section
namespace FTQC.Lowering
open Flagship.Converse Flagship.Converse.Online Flagship.Converse.Precision
open scoped Classical BigOperators
variable {L m n s h w d e : ℕ}

variable {I J X : Type} {S T : Capacity.Lookup.Pool X} {v : X → Bit}
open Capacity.Lookup

/-- The inverse must run in the same budget, on the entire word. -/
def Bi (d : ℕ) (f : Word I → Word I) : Prop :=
  Runs d f ∧ ∃ g, Runs d g ∧ Function.LeftInverse g f

namespace Bi
variable {f g : Word I → Word I}
theorem skip : Bi 0 (id : Word I → Word I) := ⟨Runs.skip,_,Runs.skip,fun _ => rfl⟩

theorem bound (a : Bi d f) (h : d ≤ e) : Bi e f :=
  ⟨a.1.bound h, by obtain ⟨g,b,u⟩ := a.2; exact ⟨g,b.bound h,u⟩⟩

theorem seq (a : Bi d f) (b : Bi e g) : Bi (d+e) (fun x => g (f x)) := by
  obtain ⟨i,x,y⟩ := a.2
  obtain ⟨j,z,w⟩ := b.2
  exact ⟨a.1.seq b.1,_,(z.seq x).bound (Nat.add_comm _ _).le,fun k => by rw [w _,y _]⟩

theorem invol (a : Runs d f) (z : Function.Involutive f) : Bi d f :=
  ⟨a,f,a,z⟩

theorem add [DecidableEq I] {i : I} {a : Word I → Bit}
    (z : Runs d (bump i a)) (fix : ∀ x, a (bump i a x) = a x) : Bi d (bump i a) := by
  apply invol z
  intro x
  change x + Pi.single i (a x) + Pi.single i (a (bump i a x)) = x
  rw [fix,add_twice]
end Bi

structure Space (S : Pool X) (u : X → Word I) (p : Finset I) : Prop where
  zero : ∀ i ∈ p, ∀ x, u x i = 0
  read : ∀ v ∈ S, ∃ i ∉ p, ∀ x, u x i = v x

def Write (I : Type) (S : Pool X) (d : ℕ) (v : X → Bit) : Prop :=
  ∀ (u : X → Word I) (p : Finset I), Space S u p → ∀ i ∈ p,
    ∃ g, Bi d g ∧ (∀ x, g (u x) i = v x) ∧ (∀ x j, j ≠ i → g x j = x j)

theorem Write.bound (a : Write I S d v) (h : d ≤ e) : Write I S e v := by
  intro u p z i hi
  obtain ⟨g,t,q,r⟩ := a u p z i hi
  exact ⟨g,t.bound h,q,r⟩

variable [DecidableEq I]

theorem copyOne (a : v ∈ S) : Write I S 1 v := by
  intro u p z i hi
  obtain ⟨j,nj,r⟩ := z.read _ a
  have ne : j ≠ i := by rintro rfl; contradiction
  exact ⟨_,Bi.add (bitCX ne) (fun x => bump_off _ _ x ne),
    fun x => by simp [z.zero i hi,r],fun x j h => bump_off _ _ x h⟩

theorem freshOne (a : Fresh S v) : Write I S 4 v := by
  cases a with
  | zero =>
    intro u p z i hi
    exact ⟨_,Bi.skip.bound (Nat.zero_le _),z.zero i hi,fun _ _ _ => rfl⟩
  | one =>
    intro u p z i hi
    exact ⟨_,Bi.add (bitX i) (fun _ => rfl),
      fun x => by simp [z.zero i hi],fun x j h => bump_off _ _ x h⟩
  | copy a => exact (copyOne a).bound (by decide)
  | plus a b =>
    intro u p z i hi
    obtain ⟨j,nj,r⟩ := z.read _ a
    obtain ⟨k,nk,t⟩ := z.read _ b
    have ji : j ≠ i := by rintro rfl; contradiction
    have ki : k ≠ i := by rintro rfl; contradiction
    have g := bitSum (bitCX ji) (bitCX ki) (fun x => bump_off _ _ x ki)
    exact ⟨_,Bi.add (g.bound (by decide : 1+1 ≤ 4)) (fun x => by simp [ji,ki]),
      fun x => by simp [z.zero i hi,r,t],fun x l h => bump_off _ _ x h⟩
  | and a b =>
    intro u p z i hi
    obtain ⟨j,nj,r⟩ := z.read _ a
    obtain ⟨k,nk,t⟩ := z.read _ b
    have ji : j ≠ i := by rintro rfl; contradiction
    have ki : k ≠ i := by rintro rfl; contradiction
    by_cases eq : j = k
    · subst k
      refine ⟨_,Bi.add ((bitCX ji).bound (by decide : 1 ≤ 4)) (fun x => bump_off _ _ x ji),
        fun x => ?_,fun x l h => bump_off _ _ x h⟩
      dsimp only
      rw [bump_at,z.zero _ hi,zero_add,← r,← t]
      generalize u x j = q; fin_cases q <;> rfl
    exact ⟨_,Bi.add ((bitCC eq ji ki).bound (by decide : 1 ≤ 4)) (fun x => by simp [ji,ki]),
      fun x => by simp [z.zero i hi,r,t],fun x l h => bump_off _ _ x h⟩
  | neg a b =>
    intro u p z i hi
    obtain ⟨j,nj,r⟩ := z.read _ a
    obtain ⟨k,nk,t⟩ := z.read _ b
    have ji : j ≠ i := by rintro rfl; contradiction
    have ki : k ≠ i := by rintro rfl; contradiction
    by_cases eq : j = k
    · subst k
      refine ⟨_,Bi.skip.bound (Nat.zero_le _),fun x => ?_,fun _ _ _ => rfl⟩
      dsimp only
      rw [id_eq,z.zero _ hi,← r,← t]
      generalize u x j = q; fin_cases q <;> rfl
    exact ⟨_,Bi.add ((bitCCzero eq ji ki).bound (by decide : 2 ≤ 4)) (fun x => by simp [ji,ki]),
      fun x => by simp [z.zero i hi,r,t],fun x l h => bump_off _ _ x h⟩

omit [DecidableEq I] in
theorem slots [Fintype J] (p : Finset I) (le : Fintype.card J ≤ p.card) :
    ∃ q : J ↪ I, ∀ i, q i ∈ p := by
  let e := (Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card ↥p by simpa using le)).some
  exact ⟨⟨fun j => (e j).val,fun _ _ z => e.injective (Subtype.ext z)⟩,fun i => (e i).property⟩

theorem fill [Fintype J] (f : J → X → Bit) (w : ∀ i, Write I S d (f i))
    {u : X → Word I} {p : Finset I} (z : Space S u p) (le : Fintype.card J ≤ p.card) :
    ∃ (g : Word I → Word I) (q : J ↪ I) (r : Finset I),
      Bi (Fintype.card J*d) g ∧ Space S (g ∘ u) r ∧
      (∀ i, q i ∉ r) ∧ (∀ i x, g (u x) (q i) = f i x) ∧
      r.card + Fintype.card J = p.card := by
  obtain ⟨q,a⟩ := slots p le
  have go (s : Finset J) :
      ∃ g r, Bi (s.card*d) g ∧ Space S (g ∘ u) r ∧
        (∀ i, q i ∈ r ↔ i ∉ s) ∧ (∀ i ∈ s, ∀ x, g (u x) (q i) = f i x) ∧
        r.card + s.card = p.card := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨id,p,?_,z,by simp [a],by simp,by simp⟩
      rw [Finset.card_empty,zero_mul]; exact Bi.skip
    | @insert i s hi ih =>
      obtain ⟨g,r,b,c,h,y,t⟩ := ih
      have m := (h i).mpr hi
      obtain ⟨G,k,l,o⟩ := w i _ _ c _ m
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul,one_mul]
      refine ⟨_,r.erase (q i),b.seq k,⟨?_,?_⟩,?_,?_,?_⟩
      · intro j hj x
        obtain ⟨ne,e⟩ := Finset.mem_erase.mp hj
        exact (o _ j ne).trans (c.zero _ e x)
      · intro v hv
        obtain ⟨j,nj,e⟩ := c.read _ hv
        have ne : j ≠ q i := by rintro rfl; contradiction
        exact ⟨j,by simp [nj],fun x => (o _ _ ne).trans (e x)⟩
      · simp [h]
      · intro j hj x
        rcases Finset.mem_insert.mp hj with rfl|e
        · exact l x
        rw [o _ _ (q.injective.ne (show j ≠ i by rintro rfl; contradiction)),y j e]
      · have pos := Finset.card_pos.mpr ⟨_,m⟩
        rw [Finset.card_erase_of_mem m]; omega
  obtain ⟨g,r,b,c,h,y,t⟩ := go Finset.univ
  exact ⟨g,q,r,b,c,fun i z => (h i).mp z (Finset.mem_univ _),fun i => y i (Finset.mem_univ _),t⟩

/-- Allocation consumes at most the abstract slot count, even under slack. -/
theorem prepare (a : Prep X S n T) {u : X → Word I} {p : Finset I}
    (z : Space S u p) (le : n ≤ p.card) :
    ∃ g r, Bi (4*n) g ∧ Space T (g ∘ u) r ∧ p.card ≤ r.card + n := by
  induction a generalizing u p with
  | batch v h =>
    obtain ⟨g,q,r,b,c,y,t,k⟩ := fill v (fun i => freshOne (h i)) z le
    rw [mul_comm]
    refine ⟨g,r,b,⟨c.zero,?_⟩,k.ge⟩
    rintro f (hf|⟨i,rfl⟩)
    · exact c.read f hf
    · exact ⟨q i,y i,t i⟩
  | seq _ _ a b =>
    obtain ⟨g,r,k,c,j⟩ := a z (by omega)
    obtain ⟨h,s,l,e,m⟩ := b c (by omega)
    rw [Nat.mul_add]
    exact ⟨_,s,k.seq l,e,by omega⟩
  | slack _ _ ih =>
    obtain ⟨g,r,k,c,j⟩ := ih z (by omega)
    exact ⟨g,r,k.bound (by omega),c,by omega⟩

end FTQC.Lowering
end
end
