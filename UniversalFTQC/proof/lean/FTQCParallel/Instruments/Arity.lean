module
public import FTQCParallel.Instruments.Channel

@[expose] public section
noncomputable section
namespace FTQC.Instruments
open scoped Classical BigOperators
open Finset Matrix

variable {n q r m : ℕ} {Z : Type} [Fintype Z]

def portsOf (r : ℕ) (s : Fin m ↪ Fin n) : Ports n r :=
  fun i => if h : i.val < m then some (s ⟨i,h⟩) else none

def restriction [NeZero q] (h : m ≤ r) (x : Ports q r) : Board m q :=
  fun i => (x (Fin.castLE h i)).getD 0

def padded [NeZero q] (h : m ≤ r) (K : Mat (Board m q)) : Block q r :=
  fun y x => K (restriction h y) (restriction h x)

theorem view_ports [NeZero q] (s : Fin m ↪ Fin n) (h : m ≤ r) (x : Board n q) :
    restriction h (view (portsOf r s) x) = x ∘ s := by
  funext i
  simp [restriction, view, portsOf]

theorem off_ports (s : Fin m ↪ Fin n) (h : m ≤ r) (x y : Board n q) :
    sameOff (portsOf r s) y x ↔ ∀ j ∉ Set.range s, y j = x j := by
  constructor
  · intro e j hj
    apply e
    intro i
    unfold portsOf
    split
    · intro a
      exact hj ⟨_, Option.some.inj a⟩
    · simp
  · intro e j hj
    apply e
    rintro ⟨i,rfl⟩
    exact hj (Fin.castLE h i) (by simp [portsOf])

/-- Every ordinary m-site complex matrix acts on those sites and leaves
all other labels untouched. Also covers m = 0. -/
theorem placement [NeZero q] (s : Fin m ↪ Fin n) (h : m ≤ r)
    (K : Mat (Board m q)) (y x : Board n q) :
    placed (portsOf r s) (padded h K) y x =
    if ∀ j ∉ Set.range s, y j = x j then K (y ∘ s) (x ∘ s) else 0 := by
  simp only [placed, of_apply, padded, view_ports, off_ports s h]

variable [NeZero q]

/-- Compile any finite public and private outcome types, retaining their
separate roles. A physical instrument carries its own completeness proof. -/
def node (s : Fin m ↪ Fin n) (h : m ≤ r)
    (I : Instrument (Board m q) (Board m q) Z) (next : Z → Plan n q r) : Plan n q r :=
  let e := (Fintype.equivFin Z).symm
  Plan.op (portsOf r s) (Fintype.card Z) (fun i => Fintype.card (I.priv (e i)))
    (fun i j => padded h (I.K (e i) ((Fintype.equivFin _).symm j)))
    (fun i => next (e i))

theorem node_action (s : Fin m ↪ Fin n) (h : m ≤ r)
    (I : Instrument (Board m q) (Board m q) Z) (next : Z → Plan n q r)
    (ρ : Mat (Board n q)) :
    process (node s h I next) ρ =
      ∑ z, process (next z)
        (kraus (fun i => placed (portsOf r s) (padded h (I.K z i))) ρ) := by
  unfold node
  simp only [process, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [← Equiv.sum_comp (Fintype.equivFin Z).symm]
  apply sum_congr rfl
  intro i _
  congr 1
  rw [kraus_apply, kraus_apply, ← Equiv.sum_comp
    (Fintype.equivFin (I.priv ((Fintype.equivFin Z).symm i))).symm]

end FTQC.Instruments
end

