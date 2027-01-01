module
public import FTQCParallel.Lowering.Wires

@[expose] public section
noncomputable section
namespace FTQC.Lowering
open Flagship.Converse Flagship.Converse.Online Flagship.Converse.Precision
open scoped Classical BigOperators
variable {L m n s h w d e : ℕ}

variable {I J K : Type}

def bitsAt (p : I → J) (x : Word J) : Word I := fun i => x (p i)

/-- Uniform over every ordered placement, including arbitrary spectators. -/
def Runs (d : ℕ) (f : Word I → Word I) : Prop :=
  ∀ ⦃l : ℕ⦄ (p : I ↪ Fin l), ∃ g, Cost d g ∧
    (∀ x, bitsAt p (g x) = f (bitsAt p x)) ∧
    (∀ x j, (∀ i, j ≠ p i) → g x j = x j)

namespace Runs
variable {f g : Word I → Word I}

theorem skip : Runs 0 (id : Word I → Word I) :=
  fun ⦃_⦄ _ => ⟨_, nil_cost, fun _ => rfl, fun _ _ _ => rfl⟩

theorem bound (hf : Runs d f) (h : d ≤ e) : Runs e f := by
  intro l p
  obtain ⟨v,a,b,c⟩ := hf p
  exact ⟨v,a.bound h,b,c⟩

theorem seq (hf : Runs d f) (hg : Runs e g) : Runs (d+e) (fun x => g (f x)) := by
  intro l p
  obtain ⟨v,a,b,c⟩ := hf p
  obtain ⟨w,u,y,z⟩ := hg p
  exact ⟨_,a.seq u,fun x => by rw [y,b],fun x j hj => by rw [z _ _ hj,c _ _ hj]⟩

theorem embed (hf : Runs d f) (q : I ↪ J) {F : Word J → Word J}
    (on : ∀ x, bitsAt q (F x) = f (bitsAt q x))
    (off : ∀ x j, (∀ i, j ≠ q i) → F x j = x j) : Runs d F := by
  intro l p
  obtain ⟨v,a,b,c⟩ := hf (q.trans p)
  refine ⟨v,a,?_,fun x j hj => c x j (fun i => hj _)⟩
  intro x
  funext j
  by_cases h : ∃ i, j = q i
  · obtain ⟨i,rfl⟩ := h
    exact congrFun ((b x).trans (on (bitsAt p x)).symm) i
  · push Not at h
    exact (c x (p j) (fun i => p.injective.ne (h i))).trans (off (bitsAt p x) _ h).symm

theorem numbered (hf : Runs d f) (p : I ≃ Fin L) {F : Bits L → Bits L}
    (on : ∀ x, bitsAt p (F x) = f (bitsAt p x)) : Cost d F := by
  obtain ⟨g,h,e,_⟩ := hf p.toEmbedding
  have : g = F := by
    funext x j
    obtain ⟨i,rfl⟩ := p.surjective j
    exact congrFun ((e x).trans (on x).symm) i
  exact this ▸ h

end Runs

/-- Point update with the control expressed on the *input* word. -/
def bump [DecidableEq I] (i : I) (v : Word I → Bit) (x : Word I) :=
  x + Pi.single i (v x)

variable [DecidableEq I]

@[simp] theorem bump_at (i : I) (v : Word I → Bit) (x : Word I) :
    bump i v x i = x i + v x := by simp [bump]

@[simp] theorem bump_off (i : I) (v : Word I → Bit) (x : Word I) {j : I}
    (ne : j ≠ i) : bump i v x j = x j := by simp [bump,ne]

theorem single (i : I) (v : Word I → Bit)
    (a : ∀ {l : ℕ} (p : I ↪ Fin l), Cost d (put (p i) (fun x => v (bitsAt p x)))) :
    Runs d (bump i v) := by
  intro l p
  refine ⟨_,a p,?_,?_⟩
  · intro x
    funext j
    simp [bitsAt,put,bump,Pi.single_apply]
  · intro x j hj
    simp [put,hj]

theorem bitX (i : I) : Runs 4 (bump i (fun _ => 1)) := single i _ fun p => xGate (p i)
theorem bitCX {i k : I} (ne : i ≠ k) :
    Runs 1 (bump k (fun x => x i)) := single k _ fun p => cx (p.injective.ne ne)
theorem bitCC {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Runs 1 (bump k (fun x => x i * x j)) :=
  single k _ fun p => cc (p.injective.ne ij) (p.injective.ne ik) (p.injective.ne jk)

theorem bitSum {k : I} {a b : Word I → Bit}
    (ha : Runs d (bump k a)) (hb : Runs e (bump k b))
    (fix : ∀ x, b (bump k a x) = b x) :
    Runs (d+e) (bump k (fun x => a x + b x)) := by
  convert ha.seq hb using 1
  funext x
  change x + Pi.single k _ = bump k a x + Pi.single k (b (bump k a x))
  rw [fix]
  ext i
  simp [bump,Pi.single_apply,add_assoc,← ite_add_zero]

theorem bitCCzero {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Runs 2 (bump k (fun x => x i * x j + x i)) :=
  bitSum (bitCC ij ik jk) (bitCX ik) (fun x => bump_off _ _ x ik)

theorem products [Fintype J] (a b c : J → I)
    (ha : Function.Injective a) (hb : Function.Injective b) (hc : Function.Injective c)
    (ab : ∀ i j, a i ≠ b j) (ac : ∀ i j, a i ≠ c j) (bc : ∀ i j, b i ≠ c j)
    {F : Word I → Word I}
    (on : ∀ x j, F x (c j) = x (c j) + x (a j) * x (b j))
    (off : ∀ x k, (∀ j, k ≠ c j) → F x k = x k) :
    Runs 1 F := by
  let r := (Fintype.equivFin J).symm
  intro l p
  have h := parCC (p.injective.comp (ha.comp r.injective))
    (p.injective.comp (hb.comp r.injective)) (p.injective.comp (hc.comp r.injective))
    (fun i j => p.injective.ne (ab _ _)) (fun i j => p.injective.ne (ac _ _))
    (fun i j => p.injective.ne (bc _ _))
  refine ⟨_,h,?_,?_⟩
  · intro x
    funext k
    by_cases hh : ∃ j, k = c j
    · obtain ⟨j,rfl⟩ := hh
      obtain ⟨i,rfl⟩ := r.surjective j
      rw [on]
      exact congrArg (x (p (c (r i))) + ·)
        (vec_at (p.injective.comp (hc.comp r.injective))
          (fun i => x (p (a (r i))) * x (p (b (r i)))) i)
    · push Not at hh
      rw [off _ _ hh]
      change x (p k) + vec (p ∘ c ∘ r) _ (p k) = x (p k)
      rw [vec_off (w:=p ∘ c ∘ r) _ (fun j => p.injective.ne (hh _)),add_zero]
  · intro x j hj
    change x j + vec (p ∘ c ∘ r) _ j = x j
    rw [vec_off (w:=p ∘ c ∘ r) _ (fun i => hj _),add_zero]

/-- Consecutive updates with a common control are charged separately. -/
theorem serial [Fintype J] (c : J → I) (hc : Function.Injective c)
    (v : Word I → J → Bit) (gate : ∀ j, Runs d (bump (c j) (fun x => v x j)))
    (stable : ∀ x y, (∀ k, (∀ j, k ≠ c j) → y k = x k) → v y = v x)
    {F : Word I → Word I}
    (on : ∀ x j, F x (c j) = x (c j) + v x j)
    (off : ∀ x k, (∀ j, k ≠ c j) → F x k = x k) :
    Runs (Fintype.card J*d) F := by
  let T (s : Finset J) (x : Word I) := x + ∑ j ∈ s, Pi.single (c j) (v x j)
  have away (s : Finset J) (x : Word I) (k : I) (h : ∀ j, k ≠ c j) : T s x k = x k := by
    simp [T,Finset.sum_apply,h]
  have go (s : Finset J) : Runs (s.card*d) (T s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : T ∅ = id := by funext x; simp [T]
      rw [he,Finset.card_empty,zero_mul]
      exact Runs.skip
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul,one_mul]
      convert ih.seq (gate i) using 1
      funext x
      dsimp only [bump]
      rw [stable x (T s x) (away s x)]
      simp [T, Finset.sum_insert hi,add_comm,add_left_comm]
  have eq : F = T Finset.univ := by
    funext x k
    by_cases h : ∃ j, k = c j
    · obtain ⟨j,rfl⟩ := h
      rw [on]
      simp [T,Finset.sum_apply,Pi.single_apply,hc.eq_iff]
    · push Not at h
      exact (off x k h).trans (away _ _ _ h).symm
  rw [eq]; exact go Finset.univ

end FTQC.Lowering
end
end
