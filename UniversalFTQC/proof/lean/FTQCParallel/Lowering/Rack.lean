module
public import FTQCParallel.Lowering.Compute

@[expose] public section
noncomputable section
namespace FTQC.Lowering
open Flagship.Converse Flagship.Converse.Online Flagship.Converse.Precision
open scoped Classical BigOperators
variable {L m n s h w d e : ℕ}

open Capacity (Addr delta selectCost pages)
open Capacity.Lookup
variable {R : Type}

abbrev Rack (m w : ℕ) (R : Type) := Bus m R ⊕ Fin w ⊕ Fin 4

def mark : Rack m w R := .inr (.inr 3)
def out (i : Fin w) : Rack m w R := .inr (.inl i)
def bus (x : Word (Rack m w R)) : Word (Bus m R) := fun i => x (.inl i)

variable [DecidableEq R]

def select (a : Addr m) : Word (Rack m w R) → Word (Rack m w R) :=
  bump mark (fun x => delta (address (bus x)) a)

theorem control_inj : Function.Injective (control (m:=m)) := by
  intro x y h
  simp only [control,Capacity.Head.mk.injEq,Prod.mk.injEq,funext_iff] at h
  rcases h with ⟨⟨a,b⟩,c,d,e,f⟩
  funext i; rcases i with (i|i)|i
  · exact a i
  · exact b i
  · fin_cases i <;> assumption

theorem selector (a : Addr m) : Runs (32*m+44) (select (R:=R) (w:=w) a) := by
  obtain ⟨g,t,p⟩ := lowerSelect (selectCost a)
  let e : Control m ↪ Rack m w R := ⟨Sum.elim (fun i => .inl (.inl i))
    (fun i => .inr (.inr i)), by rintro (i|i) (j|j) <;> simp⟩
  apply t.embed e
  · intro x
    apply control_inj
    rw [p]
    have l (i) : e (.inl i) = .inl (.inl i) := rfl
    have h (i) : e (.inr i) = .inr (.inr i) := rfl
    simp [control,select,mark,bitsAt,h,l,Capacity.toggle,address,bus]
  · intro x j h
    exact bump_off _ _ _ (h (.inr 3))

def emit (v : Word (Rack m w R) → Bits w) (x : Word (Rack m w R)) : Word (Rack m w R) :=
  Sum.elim (bus x) (Sum.elim (fun i => x (out i) + v x i) (fun i => x (.inr (.inr i))))

def write (v : Word (Bus m R) → Bits w) : Word (Rack m w R) → Word (Rack m w R) :=
  emit (fun x => v (bus x))
def masked (v : Word (Bus m R) → Bits w) (x : Word (Rack m w R)) (j : Fin w) :=
  x mark * v (bus x) j

theorem taps (v : Word (Bus m R) → Bits w)
    (gate : ∀ j, Runs d (bump (out j) (fun x => masked v x j))) :
    Runs (w*d) (emit (masked v)) := by
  have eq : w*d = Fintype.card (Fin w)*d := by rw [Fintype.card_fin]
  rw [eq]
  apply serial out (by intro i j; simp [out]) (masked v) gate
  · intro x y z
    have e : bus y = bus x := funext fun j => z _ (by simp [out])
    funext i; unfold masked
    rw [e,z mark (by simp [out,mark])]
  · intro x j; rfl
  · intro x k h
    rcases k with k|k|k
    · rfl
    · exact False.elim (h k rfl)
    · rfl

@[simp] theorem bus_emit (v : Word (Rack m w R) → Bits w) (x) :
    bus (emit v x) = bus x := rfl
@[simp] theorem mark_emit (v : Word (Rack m w R) → Bits w) (x) :
    emit v x mark = x mark := rfl
@[simp] theorem out_emit (v : Word (Rack m w R) → Bits w) (x) (i : Fin w) :
    emit v x (out i) = x (out i) + v x i := rfl
@[simp] theorem bus_sel (a : Addr m) (x : Word (Rack m w R)) :
    bus (select a x) = bus x := by funext i; simp [select,bus,mark]
@[simp] theorem mark_sel (a : Addr m) (x : Word (Rack m w R)) :
    select a x mark = x mark + delta (address (bus x)) a := bump_at _ _ _
@[simp] theorem out_sel (a : Addr m) (x : Word (Rack m w R)) (i : Fin w) :
    select a x (out i) = x (out i) := by simp [select,mark,out]

theorem cancelPage (a : Addr m) (v : Word (Bus m R) → Bits w)
    (gate : Runs d (emit (masked v))) :
    Runs (2*(32*m+44)+2*d)
      (write (fun x => if address x = a then v x else 0)) := by
  have r := (selector a).seq gate
  convert r.seq r using 1
  · omega
  funext x i
  rcases i with i|i|i
  · change bus (write _ x) i = bus (emit (masked v) (select a (emit (masked v) (select a x)))) i
    simp [write]
  · change x (out i) + (if address (bus x) = a then v (bus x) else 0) i =
      emit (masked v) (select a (emit (masked v) (select a x))) (out i)
    simp only [out_emit,out_sel,masked,mark_sel,mark_emit,bus_sel,bus_emit]
    have cancel (a b : Bit) : a + (a + b) = b := by
      rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
    by_cases h : address (bus x) = a <;>
      simp [delta,h,add_mul,add_assoc,cancel,add_comm,add_left_comm]
  · by_cases e : i = 3
    · subst i
      change x mark = emit (masked v) (select a (emit (masked v) (select a x))) mark
      simp [add_assoc,CharTwo.add_self_eq_zero]
    · have o (y : Word (Rack m w R)) : select a y (.inr (.inr i)) = y (.inr (.inr i)) :=
        bump_off _ _ _ (by simp [mark,e])
      have u (y : Word (Rack m w R)) : emit (masked v) y (.inr (.inr i)) = y (.inr (.inr i)) := rfl
      rw [u,o,u,o]
      rfl

theorem write_add (a b : Word (Bus m R) → Bits w) :
    (fun x => write b (write a x)) = write (fun x => a x + b x) := by
  funext x i
  rcases i with i|i|i
  · rfl
  · change (x (out i) + a (bus x) i) + b (bus x) i = x (out i) + (a (bus x) i + b (bus x) i)
    exact add_assoc _ _ _
  · rfl

theorem allPages (v : Addr m → Word (Bus m R) → Bits w)
    (h : ∀ a, Runs d (write (fun x => if address x = a then v a x else 0))) :
    Runs (pages m*d) (write (fun x => v (address x) x)) := by
  let F (s : Finset (Addr m)) (x : Word (Bus m R)) :=
    if address x ∈ s then v (address x) x else 0
  have go (s : Finset (Addr m)) : Runs (s.card*d) (write (F s)) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : write (F ∅) = id := by
        funext x i; rcases i with i|i|i
        · rfl
        · simp [write,emit,out,F]
        · rfl
      rw [e,Finset.card_empty,zero_mul]; exact Runs.skip
    | @insert a s ha ih =>
      have z := ih.seq (h a)
      rw [write_add] at z
      rw [Finset.card_insert_of_notMem ha,Nat.add_mul,one_mul]
      convert z using 2
      funext x; by_cases e : address x = a <;> simp [F,e,ha]
  have z := go Finset.univ
  rw [Finset.card_univ,Capacity.pages_eq] at z
  simpa only [F,Finset.mem_univ,ite_true] using z

theorem tapOne {F : Word (Bus m R) → Word (Bus m R)}
    (j : Fin w) (i : Bus m R) (c : Bi d F) :
    Runs (2*d+1) (bump (out j) (fun x : Word (Rack m w R) => x mark * F (bus x) i)) := by
  obtain ⟨a,G,b,left⟩ := c
  let p : Bus m R ↪ Rack m w R := ⟨Sum.inl,Sum.inl_injective⟩
  obtain ⟨f,cf,y,z⟩ := a.lift p
  obtain ⟨g,cg,u,r⟩ := b.lift p
  have gate := bitCC (i:=mark) (j:=p i) (k:=out j)
    (by simp [p,mark]) (by simp [mark,out]) (by simp [p,out])
  have foff (x) (k) : f x (.inr k) = x (.inr k) := z _ _ (by simp [p])
  have goff (x) (k) : g x (.inr k) = x (.inr k) := r _ _ (by simp [p])
  let t := bump (out j) (fun x : Word (Rack m w R) => x mark * x (p i))
  have fixed (x) : bitsAt p (t x) = bitsAt p x := by
    funext i; simp [bitsAt,t,p,out]
  convert (cf.seq gate).seq cg using 1
  · omega
  funext x k
  change _ = g (t (f x)) k
  rcases k with k|k
  · rw [bump_off _ _ _ (by simp [out])]
    exact (congrFun ((u (t (f x))).trans (show G (bitsAt p (t (f x))) = bitsAt p x by
      rw [fixed,y,left _])) k).symm
  · rw [goff]
    have m : f x mark = x mark := foff x _
    have v : f x (p i) = F (bus x) i := congrFun (y x) i
    simp only [t,bump,Pi.add_apply,m,v,foff]

/-- Each off-slice response is a function only of the input bus. -/
theorem lowerPlan {t u : ℕ} (C : Plan m t u w) :
    Runs C.cost (write (fun x : Word (Bus m (Tail t u)) => C.bits (address x) (query x))) := by
  choose F i e tval using compute C
  let v := fun a (x : Word (Bus m (Tail t u))) j => F a j x (i a j)
  have ok (x : Word (Bus m (Tail t u))) : C.bits (address x) (query x) = v (address x) x := by
    funext j; unfold v
    rw [← tval,loadQuery_eq]
  simp only [ok,Plan.cost]
  apply allPages v
  intro a
  have g := taps (v a) (fun j => tapOne j _ (e a j))
  exact (cancelPage a _ g).bound (by unfold sliceTime time; apply le_of_eq; ring)

def slow (m w : ℕ) := pages m * (2*(32*m+44)+2*(w*1))

theorem fallback (v : Addr m → Bits w) :
    Runs (slow m w) (write (fun x : Word (Bus m R) => v (address x))) := by
  apply allPages (fun a _ => v a)
  intro a
  apply cancelPage
  apply taps
  intro j
  change Runs 1 (bump (out j) (fun x : Word (Rack m w R) => x mark * v a j))
  generalize v a j = b
  fin_cases b
  · have e : bump (out j) (fun x : Word (Rack m w R) => x mark * 0) = id := by
      funext x; simp [bump]
    change Runs 1 (bump (out j) (fun x : Word (Rack m w R) => x mark * 0))
    rw [e]; exact Runs.skip.bound (by decide)
  · convert bitCX (i:=mark) (k:=out j) (I:=Rack m w R) (by simp [mark,out]) using 2
    funext x
    exact mul_one _

end FTQC.Lowering
end
end
