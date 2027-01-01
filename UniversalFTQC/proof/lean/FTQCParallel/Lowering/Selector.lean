module
public import FTQCParallel.Lowering.Gates

@[expose] public section
noncomputable section
namespace FTQC.Lowering
open Flagship.Converse Flagship.Converse.Online Flagship.Converse.Precision
open scoped Classical BigOperators
variable {L m n s h w d e : ℕ}

variable {I : Type} [DecidableEq I]
open Capacity (Half HalfCost SelectCost Head Addr)

def halfRead (k : Fin m → I) (w : Fin (m+1) → I) (b : I) (x : Word I) : Half m :=
  ⟨bitsAt k x,bitsAt w x,x b⟩

theorem bitTest {i j k : I} (u : Bit) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Runs 2 (bump k (fun x => if x j = u then x i else 0)) := by
  fin_cases u
  · convert bitCCzero ij ik jk using 2
    funext x
    change (if x j = (0 : Bit) then x i else 0) = _
    generalize x j = a; generalize x i = b; fin_cases a <;> fin_cases b <;> decide
  · convert (bitCC ij ik jk).bound (by decide : 1 ≤ 2) using 2
    funext x
    change (if x j = (1 : Bit) then x i else 0) = _
    generalize x j = a; generalize x i = b; fin_cases a <;> fin_cases b <;> decide

theorem lowerHalf (k : Fin m → I) (w : Fin (m+1) → I) (b : I)
    (iw : Function.Injective w) (kw : ∀ i j, k i ≠ w j)
    (kb : ∀ i, k i ≠ b) (wb : ∀ j, w j ≠ b)
    {f : Half m → Half m} (c : HalfCost m d f) :
    ∃ g, Runs d g ∧ (∀ x, halfRead k w b (g x) = f (halfRead k w b x)) ∧
      (∀ x j, j ≠ b → (∀ i, j ≠ w i) → g x j = x j) := by
  have spec (r : Fin (m+1)) (v : Word I → Bit) (x : Word I) :
      halfRead k w b (bump (w r) v x) =
        ⟨bitsAt k x,bitsAt w x + Pi.single r (v x),x b⟩ := by
    simp only [halfRead,bump_off _ _ _ (wb r).symm]
    congr 1
    · funext i; exact bump_off _ _ _ (kw i _)
    · funext j; simp [bitsAt,bump,Pi.single_apply,iw.eq_iff]
  induction c with
  | step i u =>
    have ne : i.succ ≠ i.castSucc := by simp [Fin.ext_iff]
    exact ⟨_,bitTest u (kw i i.succ).symm (iw.ne ne) (kw i i.castSucc),
      fun x => spec _ _ x, fun x j _ z => bump_off _ _ _ (z _)⟩
  | invert => exact ⟨_,bitX (w (Fin.last m)),fun x => spec _ _ x,
      fun x j _ z => bump_off _ _ _ (z _)⟩
  | copy =>
    refine ⟨_,bitCX (wb 0),?_,fun x j z _ => bump_off _ _ _ z⟩
    intro x
    simp [halfRead,funext_iff,bitsAt,kb,wb]
  | seq _ _ u v =>
    obtain ⟨g,a,y,z⟩ := u
    obtain ⟨q,t,r,s⟩ := v
    exact ⟨_,a.seq t,fun x => by rw [r,y],fun x j b c => by rw [s _ _ b c,z _ _ b c]⟩

/-- The opposite key and one extra wire form the dirty work tape. -/
theorem halfFlag (k w : Fin m → I) (s b : I)
    (iw : Function.Injective w) (sw : ∀ j, s ≠ w j)
    (kw : ∀ i j, k i ≠ w j) (ks : ∀ i, k i ≠ s)
    (kb : ∀ i, k i ≠ b) (wb : ∀ i, w i ≠ b) (sb : s ≠ b)
    (a : Capacity.Bits m → Bit)
    (c : HalfCost m d (fun x => {x with flag := x.flag + a x.key})) :
    Runs d (bump b (fun x => a (bitsAt k x))) := by
  let W : Fin (m+1) → I := Fin.cons s w
  have inj : Function.Injective W := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [W,sw,fun j => (sw j).symm,iw.eq_iff]
  obtain ⟨g,u,v,z⟩ := lowerHalf k W b inj
    (by intro i j; cases j using Fin.cases <;> simp [W,kw,ks]) kb
    (by intro j; cases j using Fin.cases <;> simp [W,wb,sb]) c
  convert u using 1
  funext x i
  by_cases h : i = b
  · subst i
    rw [bump_at]
    exact (congrArg Half.flag (v x)).symm
  rw [bump_off _ _ _ h]
  by_cases y : ∃ j, i = W j
  · obtain ⟨j,rfl⟩ := y
    exact (congrFun (congrArg Half.work (v x)) j).symm
  push Not at y
  exact (z x i h y).symm

omit [DecidableEq I]
variable {A : Type}

def Realizes (r : Word I → A) (d : ℕ) (f : A → A) : Prop :=
  ∃ g, Runs d g ∧ ∀ x, r (g x) = f (r x)

theorem Realizes.seq {r : Word I → A} {f g : A → A}
    (a : Realizes r d f) (b : Realizes r e g) : Realizes r (d+e) (fun x => g (f x)) := by
  obtain ⟨u,c,q⟩ := a
  obtain ⟨v,t,k⟩ := b
  exact ⟨_,c.seq t,fun x => by rw [k,q]⟩

theorem Realizes.bound {r : Word I → A} {f : A → A}
    (a : Realizes r d f) (h : d ≤ e) : Realizes r e f := by
  obtain ⟨u,c,q⟩ := a
  exact ⟨u,c.bound h,q⟩

abbrev Key (m : ℕ) := Fin m ⊕ Fin m
abbrev Control (m : ℕ) := Key m ⊕ Fin 4

def control (x : Word (Control m)) : Head m :=
  ⟨(fun i => x (.inl (.inl i)), fun i => x (.inl (.inr i))),
    x (.inr 0),x (.inr 1),x (.inr 2),x (.inr 3)⟩

theorem lowerSelect {f : Head m → Head m} (c : SelectCost m d f) :
    Realizes control d f := by
  induction c with
  | left a h =>
    have u := halfFlag (I:=Control m) (fun i => .inl (.inl i)) (fun i => .inl (.inr i))
      (.inr 2) (.inr 0) (by intro i j; simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) a h
    refine ⟨_,u,fun x => ?_⟩
    simp [control]; rfl
  | right a h =>
    have u := halfFlag (I:=Control m) (fun i => .inl (.inr i)) (fun i => .inl (.inl i))
      (.inr 2) (.inr 1) (by intro i j; simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) a h
    refine ⟨_,u,fun x => ?_⟩
    simp [control]; rfl
  | mix =>
    refine ⟨_,bitCC (i:=Sum.inr 0) (j:=Sum.inr 1) (k:=Sum.inr 3)
      (by simp) (by simp) (by simp),fun x => ?_⟩
    simp [control]
  | seq _ _ a b => exact a.seq b

theorem Runs.lift {J : Type} {f : Word I → Word I} (h : Runs d f) (q : I ↪ J) :
    ∃ F, Runs d F ∧ (∀ x, bitsAt q (F x) = f (bitsAt q x)) ∧
      (∀ x j, (∀ i, j ≠ q i) → F x j = x j) := by
  let F := fun x : Word J => Function.extend q (f (bitsAt q x)) x
  have a : ∀ x, bitsAt q (F x) = f (bitsAt q x) :=
    fun x => funext fun i => q.injective.extend_apply _ _ _
  have b : ∀ x j, (∀ i, j ≠ q i) → F x j = x j := by
    intro x j z
    simp [F,show ¬∃ i, q i = j from fun ⟨i,e⟩ => z i e.symm]
  exact ⟨F,h.embed q a b,a,b⟩

end FTQC.Lowering
end
end
