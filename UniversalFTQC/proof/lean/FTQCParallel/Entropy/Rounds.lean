module
public import FTQCParallel.Entropy.Tail

/-! Independent truth tables at successive distinct targets. All bounds count
indices, so coincidences among the resulting permutations would be harmless. -/
@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open Capacity Finset
open scoped Classical BigOperators

abbrev Table (n : ℕ) := Bits n → Bit
abbrev Script (n j : ℕ) := Fin j → Table n
variable {n j p : ℕ}

def controls (i : Fin (n+1)) (x : Bits (n+1)) : Bits n := x ∘ i.succAbove

def update (i : Fin (n+1)) (f : Table n) (x : Bits (n+1)) : Bits (n+1) :=
  x + Pi.single i (f (controls i x))

theorem update_other (i : Fin (n+1)) (f : Table n) (x : Bits (n+1))
    {a : Fin (n+1)} (h : a ≠ i) : update i f x a = x a := by
  simp [update,h]

theorem update_invol (i : Fin (n+1)) (f : Table n) : Function.Involutive (update i f) := by
  intro x
  have e : controls i (update i f x) = controls i x :=
    funext fun a => update_other i f x (Fin.succAbove_ne _ _)
  unfold update at *
  rw [e, add_assoc, cancelBits, add_zero]

def step (i : Fin (n+1)) (f : Table n) : Equiv.Perm (Bits (n+1)) :=
  ⟨update i f,update i f,update_invol i f,update_invol i f⟩

def play : {j : ℕ} → (Fin j → Fin (n+1)) → Script n j → Equiv.Perm (Bits (n+1))
  | 0, _, _ => Equiv.refl _
  | _+1, v, t => (step (v 0) (t 0)).trans (play (Fin.tail v) (Fin.tail t))

theorem untouched (v : Fin j → Fin (n+1)) (t : Script n j)
    (x : Bits (n+1)) {i : Fin (n+1)} (h : ∀ k, i ≠ v k) : play v t x i = x i := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [play,Equiv.trans_apply,ih (Fin.tail v) (Fin.tail t) _ (fun k => h k.succ)]
    exact update_other _ _ _ (h 0)

variable (S : Finset (Bits (n+1))) (u : Equiv.Perm (Bits (n+1)))
  (g : Bits (n+1) → Bits (n+1)) (i : Fin (n+1))

theorem many_controls :
    (S.card+1)/2 ≤ (S.image fun x => controls i (u x)).card := by
  let C := S.image fun x => controls i (u x)
  let e : S → C × Bit := fun x =>
    (⟨controls i (u x),mem_image.mpr ⟨x.val,x.property,rfl⟩⟩,u x i)
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply u.injective
    funext a
    by_cases ha : a = i
    · subst a; exact congrArg Prod.snd h
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq ha
    exact congrFun (congrArg (fun z : C × Bit => z.1.val) h) b
  have hh := Fintype.card_le_of_injective e he
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,show Fintype.card Bit = 2 from ZMod.card _] at hh
  change _ ≤ C.card
  omega

def agreesBit (f : Table n) : Prop := ∀ x ∈ S, update i f (u x) i = g x i

theorem one_round :
    (univ.filter (agreesBit S u g i)).card * 2^((S.card+1)/2) ≤ Fintype.card (Table n) := by
  let A := univ.filter (agreesBit S u g i)
  let C := S.image fun x => controls i (u x)
  let D := (univ : Finset (Bits n)) \ C
  let restrict : A → D → Bit := fun f c => f.val c
  have inj : Function.Injective restrict := by
    intro f h eq
    apply Subtype.ext
    funext c
    by_cases hc : c ∈ C
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
      have s := ((mem_filter.mp f.property).2 x hx).trans ((mem_filter.mp h.property).2 x hx).symm
      simpa [update] using s
    · exact congrFun eq ⟨c,mem_sdiff.mpr ⟨mem_univ _,hc⟩⟩
  have he := Fintype.card_le_of_injective restrict inj
  have hb : Fintype.card Bit = 2 := ZMod.card _
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,hb] at he
  refine (Nat.mul_le_mul he (Nat.pow_le_pow_right (by decide : 0 < 2) (many_controls S u i))).trans ?_
  rw [← pow_add,show D.card+C.card = Fintype.card (Bits n) by
    rw [show D = univ \ C from rfl,card_sdiff_add_card_eq_card (subset_univ _),card_univ]]
  simp [Table,hb]

theorem conflict {x y : Bits (n+1)} (hx : x ∈ S) (hy : y ∈ S)
    (same : controls i (u x) = controls i (u y))
    (bad : g x i - u x i ≠ g y i - u y i) : (univ.filter (agreesBit S u g i)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro f hf
  have ok := (mem_filter.mp hf).2
  apply bad
  rw [← ok x hx,← ok y hy]
  simp [update,same]

def agrees (v : Fin j → Fin (n+1)) (t : Script n j) : Prop :=
  ∀ x ∈ S, play v t (u x) = g x

def matching (v : Fin j → Fin (n+1)) := univ.filter (agrees S u g v)

theorem agreement (v : Fin j → Fin (n+1)) (hv : Function.Injective v) :
    (matching S u g v).card * 2^(j*((S.card+1)/2)) ≤ Fintype.card (Script n j) := by
  induction j generalizing u with
  | zero =>
    rw [zero_mul,pow_zero,mul_one]
    exact card_le_univ _
  | succ j ih =>
    let A := univ.filter (agreesBit S u g (v 0))
    let B := fun f : A => matching S (u.trans (step (v 0) f)) g (Fin.tail v)
    have hv' : Function.Injective (Fin.tail v) := fun _ _ h => Fin.succ_injective _ (hv h)
    have fresh : ∀ k, v 0 ≠ Fin.tail v k := fun k h => (Fin.succ_ne_zero k) (hv h).symm
    have fst (t : matching S u g v) : t.val 0 ∈ A := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x hx
      have e := congrFun ((mem_filter.mp t.property).2 x hx) (v 0)
      rw [play,Equiv.trans_apply,untouched _ _ _ fresh] at e
      exact e
    let e : matching S u g v → Σ f : A, ↥(B f) := fun t =>
      ⟨⟨t.val 0, fst t⟩,⟨Fin.tail t.val,mem_filter.mpr ⟨mem_univ _,by
        intro x hx
        exact (mem_filter.mp t.property).2 x hx⟩⟩⟩
    have inj : Function.Injective e := by
      intro s t eq
      apply Subtype.ext
      funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · exact congrArg (fun z : Σ f : A, ↥(B f) => z.1.val) eq
      · exact congrArg (fun z : Σ f : A, ↥(B f) => z.2.val k) eq
    have c := Fintype.card_le_of_injective e inj
    simp only [Fintype.card_coe,Fintype.card_sigma] at c
    let r := (S.card+1)/2
    calc
      _ ≤ (∑ f : A, (B f).card) * 2^((j+1)*r) := Nat.mul_le_mul_right _ c
      _ = (∑ f : A, (B f).card * 2^(j*r)) * 2^r := by
        rw [add_mul,one_mul,pow_add,← mul_assoc,sum_mul]
      _ ≤ (∑ _f : A, Fintype.card (Script n j)) * 2^r :=
        Nat.mul_le_mul_right _ (sum_le_sum fun f _ => ih _ _ hv')
      _ = (A.card * 2^r) * Fintype.card (Script n j) := by
        rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_right_comm]
      _ ≤ Fintype.card (Table n) * Fintype.card (Script n j) :=
        Nat.mul_le_mul_right _ (one_round S u g (v 0))
      _ = _ := by simp only [Script,Fintype.card_fun,Fintype.card_fin,pow_succ']

end FTQCParallel.Entropy
end
