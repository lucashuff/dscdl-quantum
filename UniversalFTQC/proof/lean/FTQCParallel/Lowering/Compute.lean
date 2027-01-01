module
public import FTQCParallel.Lowering.Lanes

@[expose] public section
noncomputable section
namespace FTQC.Lowering
open Flagship.Converse Flagship.Converse.Online Flagship.Converse.Precision
open scoped Classical BigOperators
variable {L m n s h w d e : ℕ}

open Capacity (Addr delta selectCost pages)
open Capacity.Lookup
variable {I R : Type} [DecidableEq I] {t u : ℕ}

theorem normalize (q : Key m ↪ I) (a : Word (Key m)) :
    ∃ g, Bi (8*m) g ∧ (∀ x i, g x (q i) = x (q i) + a i) ∧
      (∀ x j, (∀ i, j ≠ q i) → g x j = x j) := by
  let F := accumulate q (fun _ => a)
  have gate (j : Key m) : Runs 4 (bump (q j) (fun _ => a j)) := by
    generalize a j = b
    fin_cases b
    · have y : bump (q j) (fun _ => 0) = id := by funext x; simp [bump]
      change Runs 4 (bump (q j) (fun _ => 0))
      rw [y]; exact Runs.skip.bound (Nat.zero_le _)
    · exact bitX _
  have h := serial q q.injective (fun _ => a) gate (fun _ _ _ => rfl)
    (accumulate_at q.injective (fun _ => a)) (fun x _ n => accumulate_off _ _ x n)
  have l : Fintype.card (Key m) * 4 = 8*m := by
    unfold Key; rw [Fintype.card_sum,Fintype.card_fin]; omega
  rw [l] at h
  exact ⟨F,Bi.invol h (fun _ => add_twice _ _),accumulate_at q.injective _,
    fun x _ n => accumulate_off _ _ x n⟩

abbrev Tail (t u : ℕ) := Fin t ⊕ Fin t ⊕ Fin u
abbrev Bus (m : ℕ) (R : Type) := Key m ⊕ R

def address (x : Word (Bus m R)) : Addr m :=
  (fun i => x (.inl (.inl i)),fun i => x (.inl (.inr i)))
def query (x : Word (Bus m (Tail t u))) : Query t u :=
  (fun i => x (.inr (.inl i)),fun i => x (.inr (.inr (.inl i))),
    fun i => x (.inr (.inr (.inr i))))

def loadQuery (a : Addr m) (x : Query t u) : Word (Bus m (Tail t u)) :=
  Sum.elim (Sum.elim a.1 a.2) (Sum.elim x.1 (Sum.elim x.2.1 x.2.2))

theorem loadQuery_eq (x : Word (Bus m (Tail t u))) :
    loadQuery (address x) (query x) = x := by
  funext i; rcases i with (i|i)|i|i|i <;> rfl

def time (m t : ℕ) := 8*m + 4*(8*2^t) + 4*2^t + 2*2^t + 2^t

/-- Only this equality is restricted to a slice. The inverse works everywhere. -/
theorem compute (C : Plan m t u w) (a : Addr m) (j : Fin w) :
    ∃ (g : Word (Bus m (Tail t u)) → Word (Bus m (Tail t u))) (i : Bus m (Tail t u)),
      Bi (time m t) g ∧ ∀ x, g (loadQuery a x) i = C.bits a x j := by
  let q : Key m ↪ Bus m (Tail t u) := ⟨Sum.inl,Sum.inl_injective⟩
  let p := Finset.univ.image q
  have card : p.card = 2*m := by
    unfold p; rw [Finset.card_image_of_injective _ q.injective,Finset.card_univ]
    unfold Key; rw [Fintype.card_sum,Fintype.card_fin,two_mul]
  obtain ⟨g,b,on,off⟩ := normalize q (Sum.elim a.1 a.2)
  have hv : Space (initial t u) (g ∘ loadQuery a) p := by
    constructor
    · intro i hi x
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
      rw [Function.comp_apply,on]
      exact CharTwo.add_self_eq_zero _
    · have h (i : Tail t u) : Sum.inr i ∉ p ∧
          ∀ x, g (loadQuery a x) (.inr i) = loadQuery a x (.inr i) :=
        ⟨by simp [p,q],fun x => off _ _ (by simp [q])⟩
      rintro v ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)
      · exact ⟨_,h (.inl i)⟩
      · exact ⟨_,h (.inr (.inl i))⟩
      · exact ⟨_,h (.inr (.inr i))⟩
  have space := C.space
  unfold fit at space
  obtain ⟨f,s,d,z,sz⟩ := prepare C.prep hv (by omega)
  have lab (i : Copies t u) : labelValue i ∈ C.pool := by
    rcases i with i|i|i
    · exact C.wires.1 i
    · exact C.wires.2.1 i
    · exact C.wires.2.2 i
  have cl := copies_card (t:=t) (u:=u) C.shape
  obtain ⟨v,k,r,e,y,kr,read,cr⟩ := fill labelValue (fun i => copyOne (lab i)) z (by omega)
  have pos : 0 < 2^t := by positivity
  have room : Fintype.card (Scratch t) ≤ r.card := by
    unfold Scratch; rw [Fintype.card_sum,bits_card,Fintype.card_unit]; omega
  obtain ⟨l,hl⟩ := slots r room
  obtain ⟨W,E,h⟩ := readout (C.P a j) (C.Q a j) k l
    (fun i j eq => kr i (eq.symm ▸ hl j)) (v ∘ f ∘ g ∘ loadQuery a) read
    (fun i => y.zero _ (hl i))
  rw [cl,mul_one] at e
  exact ⟨_,_,(((b.seq d).seq e).seq E).bound (by unfold time; omega),h⟩

end FTQC.Lowering
end
end
