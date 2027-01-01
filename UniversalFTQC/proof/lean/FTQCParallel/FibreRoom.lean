module

public import FTQCParallel.Displacement

/-! # A bounded number of additional jet coefficients for the logical rows

Use the same enlarged binary word for the tape, trajectory and port.
No choice of a multiplicative section is required.
-/

@[expose] public section
noncomputable section
namespace FTQC.Flagship.Room

open JetGroup JetGroup.Trunc JetWalk.LocalRing Passage
open scoped Classical BigOperators


variable {F : Type} [Field F] {g t : ℕ} [NeZero g] (h : g ≤ t)

omit [NeZero g] in
theorem center (h : g ≤ t) {M : Special (A F t)} (a : M ∈ Subgroup.center _) :
    drop F h M ∈ Subgroup.center _ := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨y,rfl⟩ := drop_onto h x
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp a y]

def smaller (F : Type) [Field F] (h : g ≤ t) : Project (A F t) →* Project (A F g) :=
  QuotientGroup.map _ _ (drop F h) (fun _ a => center h a)

theorem first (M : Special (A F t)) :
    drop F h M ∈ level (τ F g) 1 ↔ M ∈ level (τ F t) 1 := by
  have eq : drop F (NeZero.pos g) (drop F h M) = drop F ((show 1 ≤ g from NeZero.pos g).trans h) M := by
    ext j k
    exact JetWalk.LocalRing.comp (NeZero.pos g) h (M j k)
  rw [← at_cut (NeZero.pos g),eq,at_cut]

def shrink (F : Type) [Field F] (h : g ≤ t) :
    Kernel (τ F t) →* Kernel (τ F g) :=
  ((smaller F h).comp (sub (τ F t) 1).subtype).codRestrict (sub (τ F g) 1) (by
    rintro ⟨_,M,hM,rfl⟩
    exact ⟨drop F h M,(first h M).mpr hM,rfl⟩)

theorem onto (h : g ≤ t) : Function.Surjective (shrink F h) := by
  rintro ⟨_,M,hM,rfl⟩
  obtain ⟨N,rfl⟩ := drop_onto h M
  exact ⟨⟨proj _ N,N,(first h N).mp hM,rfl⟩,rfl⟩

def increase (j n : ℕ) := 2^(5*n*j)

theorem size_add (g j n : ℕ) [NeZero g] :
    size (g+2*n) j = increase j n * size g j := by
  unfold size increase wide thin half
  rw [← pow_add]
  congr 1
  simp only [← Nat.add_mul]
  congr 1
  have := NeZero.pos g
  omega

variable {U V : Type} [Group U] [Group V]

def elements (π : U →* V) (onto : Function.Surjective π) : V × π.ker ≃ U where
  toFun x := x.2.val * Function.surjInv onto x.1
  invFun x := (π x,⟨x * (Function.surjInv onto (π x))⁻¹, by
    rw [MonoidHom.mem_ker,map_mul,map_inv,Function.surjInv_eq onto,mul_inv_cancel]⟩)
  left_inv := by
    rintro ⟨x,k⟩
    have e : π (k.val * Function.surjInv onto x) = x := by
      rw [map_mul,MonoidHom.mem_ker.mp k.property,one_mul,Function.surjInv_eq onto]
    exact Prod.ext e (Subtype.ext (by dsimp; rw [e,mul_inv_cancel_right]))
  right_inv _ := inv_mul_cancel_right _ _

theorem multiplicity (π : U →* V) (onto : Function.Surjective π) (r : ℕ)
    [Finite V] (size : Nat.card U = r * Nat.card V) : Nat.card π.ker = r := by
  rw [← Nat.card_congr (elements π onto),Nat.card_prod,mul_comm (Nat.card V)] at size
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos size

theorem indexed (π : U →* V) (onto : Function.Surjective π) {r : ℕ}
    (size : Nat.card π.ker = r) [Finite π.ker] :
    ∃ b : V × Fin r ≃ U, ∀ x, π (b x) = x.1 := by
  let := Fintype.ofFinite π.ker
  let i : Fin r ≃ π.ker := (Fintype.equivFinOfCardEq (by rw [Fintype.card_eq_nat_card,size])).symm
  refine ⟨(Equiv.prodCongr (Equiv.refl V) i).trans (elements π onto),?_⟩
  rintro ⟨x,k⟩
  change π ((i k).val * Function.surjInv onto x) = x
  rw [map_mul,MonoidHom.mem_ker.mp (i k).property,one_mul,Function.surjInv_eq onto]


variable {G L : Type} [Group G] [Group L] {a m k s c d r : ℕ}

structure Positions (L : Type) [Group L] (X : Moves m k) (Y : Moves s c)
    (a d r : ℕ) where
  place : Cell a m d s ↪ L
  base : ∃ i, X i = Equiv.refl _
  pause : ∃ j, Y j = Equiv.refl _
  near : ∀ i j, ∃ b : Fin r → L, ∀ u v : Cell a m d s,
    u.2.2 = X i v.2.2 → u.1.2 = Y j v.1.2 → ∃ l, place u = b l * place v

def Regular (x : G ≃ Fin m) (X : Moves m k) :=
  (∃ i, X i = Equiv.refl _) ∧ ∀ i, ∃ g : G, ∀ u, x.symm (X i u) = g * x.symm u

theorem arrange {X : Moves m k} {Y : Moves s c} (x : G ≃ Fin m) (y : V ≃ Fin s)
    (hx : Regular x X) (hy : Regular y Y) (π : U →* V)
    (b : V × Fin r ≃ U) (co : ∀ x, π (b x) = x.1) (fit : d*a ≤ r) :
    Nonempty (Positions (G × U) X Y a d r) := by
  let row : (Fin d × Fin a) ↪ Fin r :=
    Function.Embedding.nonempty_of_card_le (by simpa using fit) |>.some
  let f (u : Cell a m d s) : G × U := (x.symm u.2.2, b (y.symm u.1.2,row (u.1.1,u.2.1)))
  have inj : Function.Injective f := by
    rintro ⟨⟨i,j⟩,k,l⟩ ⟨⟨i',j'⟩,k',l'⟩ h
    simpa only [f,Prod.mk.injEq,x.symm.injective.eq_iff,b.injective.eq_iff,
      y.symm.injective.eq_iff,row.injective.eq_iff,and_assoc,and_comm,and_left_comm] using h
  refine ⟨⟨⟨f,inj⟩,hx.1,hy.1,?_⟩⟩
  intro i j
  obtain ⟨p,hp⟩ := hx.2 i
  obtain ⟨q,hq⟩ := hy.2 j
  refine ⟨fun l => (p,b (q,l)),?_⟩
  intro u v hu hv
  let y₀ := (f u).2 * (f v).2⁻¹
  have w : π y₀ = q := by
    unfold y₀ f
    rw [map_mul,map_inv,co,co]
    change y.symm u.1.2 * (y.symm v.1.2)⁻¹ = q
    rw [hv,hq,mul_inv_cancel_right]
  have e := co (b.symm y₀)
  rw [b.apply_symm_apply,w] at e
  refine ⟨(b.symm y₀).2, Prod.ext ?_ ?_⟩
  · change x.symm u.2.2 = p * (x.symm v.2.2)
    rw [hu,hp]
  change (f u).2 = b (q,(b.symm y₀).2) * (f v).2
  rw [e,Prod.mk.eta,b.apply_symm_apply]
  exact (inv_mul_cancel_right _ _).symm


section Actual
variable [CharP F 2] {j : ℕ} (f : Binary F j)
theorem regular (g : ℕ) [NeZero g] :
    Regular (Deck.numbering g f) (Deck.moves g f) := by
  constructor
  · refine ⟨Deck.index j none,?_⟩
    ext x
    obtain ⟨v,rfl⟩ := (Deck.numbering g f).surjective x
    rw [Deck.translates,letter,one_mul]
    rfl
  intro i
  obtain ⟨l,rfl⟩ := (Deck.index j).surjective i
  refine ⟨letter g f l,?_⟩
  intro u
  obtain ⟨v,rfl⟩ := (Deck.numbering g f).surjective u
  rw [Deck.translates,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

include f in
theorem expanded (g n : ℕ) [NeZero g] [NeZero (g+2*n)] :
    ∃ b : Kernel (τ F g) × Fin (increase j n) ≃ Kernel (τ F (g+2*n)),
      ∀ x, shrink F (Nat.le_add_right g (2*n)) (b x) = x.1 := by
  let := Fintype.ofEquiv _ (encode g f)
  let := Fintype.ofEquiv _ (encode (g+2*n) f)
  apply indexed _ (onto _)
  apply multiplicity _ (onto _)
  rw [Trunc.card _ f,Trunc.card _ f,size_add]

end Actual



def capacity (j : ℕ) := increase j 2

theorem capacity_ge (j : ℕ) (hj : 1 ≤ j) : (12*j+7+1)*3 ≤ capacity j := by
  unfold capacity increase
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [Nat.mul_succ (5*2), pow_add]
    change (12*(j+1)+7+1)*3 ≤ 2^(5*2*j)*1024
    omega

variable {K : Type} [Field K] [CharP K 2] [CharP F 2] {i j : ℕ}
    (x : Binary K i) (y : Binary F j)

theorem rectangle (e g : ℕ) [NeZero e] [NeZero g] [NeZero (g+4)] (hj : 1 ≤ j) :
    Nonempty (Positions (Kernel (τ K e) × Kernel (τ F (g+4)))
      (Deck.moves e x) (Deck.moves g y) 3 (12*j+7+1) (capacity j)) := by
  obtain ⟨b,w⟩ := expanded y g 2
  exact arrange _ _ (regular x e) (regular y g) _ b w (capacity_ge j hj)


end FTQC.Flagship.Room
end
end

@[expose] public section
noncomputable section
namespace FTQC.Physical
open Compiler Matrix Ports
open scoped Classical Kronecker BigOperators
variable {I J L S A B Z Z' P E : Type}
    [Fintype I] [Fintype J] [Fintype L] [Fintype S] [Fintype P]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq S] [DecidableEq P]
    [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {m n k w l v D C R : ℕ} {g : Bank m n}

namespace Slice
open Padding Grouped
variable (e : S ↪ L)

def outside := (Finset.univ.map e)ᶜ

omit [DecidableEq S] in
theorem within (x : Word L) : part (outside e) x = 0 ↔ ∃ y, put e y = x := by
  have h (j : L) : j ∈ outside e ↔ ¬∃ i, e i = j := by simp [outside]
  constructor
  · intro eq
    refine ⟨x ∘ e,?_⟩
    ext j
    by_cases q : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := q
      rw [at_image]
      rfl
    rw [off_image _ _ q]
    simpa only [part_apply,(h _).mpr q,↓reduceIte,Pi.zero_apply] using (congrFun eq j).symm
  rintro ⟨y,rfl⟩
  ext j
  by_cases b : j ∈ outside e
  · rw [part_apply,ite_eq_left b,off_image _ _ ((h j).mp b)]
    rfl
  rw [part_apply,ite_eq_right b]
  rfl

def code : CSS L (Word S) where
  words := LinearMap.ker (part (outside e))
  shifts := ⊥
  sub := bot_le
  rep := put e
  word x := (within _ _).mpr ⟨x,rfl⟩
  distinct _ _ h := Padding.faithful e ((sum_zero_iff _ _).mp h)
  onto x h := by
    obtain ⟨y,rfl⟩ := (within e x).mp h
    exact ⟨y,twiceWord _⟩

omit [DecidableEq S] in
theorem additive : (code e).Additive := by
  intro x y
  change put e (x+y) + (put e x + put e y) = 0
  rw [plus,twiceWord]

omit [DecidableEq S] in
theorem encode : (code e).encode = wire (put e) := by
  have n : Nat.card (code e).shifts = 1 := by
    change Nat.card (⊥ : Submodule Bit (Word L)) = 1
    exact Nat.card_unique
  ext x y
  simp only [CSS.encode,CSS.norm,n,wire,of_apply]
  change (if x + put e y ∈ (⊥ : Submodule Bit (Word L)) then _ else _) = _
  simp [sum_zero_iff]

def block (s : WordBlock I L D C R) : WordBlock I S D C R :=
  s.nested (code e) (additive e)

theorem bay (s : WordBlock I L D C R) :
    (block e s).bay = s.bay.sub (wire (put e)) (wire_isometry (Padding.faithful e)) := by
  change s.bay.sub (code e).encode (code e).encode_isometry = _
  generalize_proofs h
  revert h
  rw [encode]
  intros
  rfl

abbrev time (D k : ℕ) := WordBlock.testPrice D k k k

theorem available {s : WordBlock I L D C R} [Group L] (h : Actions s k w) :
    (block e s).Available (time D k) (3*w) := by
  have z : (s.bay.pair s.bay).Signs k w
      (fun _ : Unit => fun x => FTQC.pair x.1 (part (outside e) x.2)) := by
    simp_rw [← part_self,part_pair]
    exact Bay.Signs.select h.pair (fun _ => outside e)
  have h₁ : s.Available (time D k) (3*w) :=
    h.ready.more (by unfold time WordBlock.testPrice; omega) (by omega)
  refine ⟨h₁.room,s.nested_zero (code e) (additive e) rfl h₁.zero,?_⟩
  apply s.from_uniform (v:=code e) (additive e) (x:=true)
  rw [show 3*w = WordBlock.testSpace w w w by unfold WordBlock.testSpace; omega]
  exact WordBlock.via_pairing h.ready h.ready (part (outside e)) (@z)

end Slice


namespace Bay
variable {T : Type} [Fintype T] [DecidableEq T]
    {s : Bay I (Word S) D C R} {t : Bay J (Word T) D C R}

omit [DecidableEq S] [DecidableEq T] in
theorem subPair (s : Bay I A D C R) (t : Bay J B D C R)
    (U : Op A (Word S)) (V : Op B (Word T))
    (h : Uᴴ * U = 1) (a : Vᴴ * V = 1) :
    (s.sub U h).pair (t.sub V a) =
      (s.pair t).sub (U ⊗ₖ V) (by
        rw [conjTranspose_kronecker,← mul_kronecker_mul,h,a,one_kronecker_one]) := by
  unfold sub pair
  simp only [← mul_kronecker_mul]

theorem addSums (F G : Z → Word S → Word T)
    (a : (s.pair t).Family k w (fun z => shear (F z)))
    (b : (s.pair t).Family l w (fun z => shear (G z))) :
    (s.pair t).Family (k+l) w (fun z => shear (fun x => F z x + G z x)) := by
  have e (z : Z) : shear (fun x => F z x + G z x) = shear (G z) * shear (F z) := by
    rw [shear,shear,shear,wire_mul]
    congr 1
    funext x
    exact Prod.ext rfl (add_assoc _ _ _).symm
  simp_rw [e]
  apply Family.more (Family.seq a b) <;> simp

theorem sumList {Q : Type} (F : Q → Z → Word S → Word T)
    (zero : (s.pair t).Family k w (fun _ : Z => shear (fun _ => 0)))
    (each : ∀ i, (s.pair t).Family k w (fun z => shear (F i z))) (u : Finset Q) :
    (s.pair t).Family ((u.card+1)*k) w (fun z => shear (fun x => ∑ i ∈ u, F i z x)) := by
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,zero_add,one_mul]
    exact @zero
  | @insert i u hi ih =>
    simp_rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,
      show (u.card+1+1)*k = k+(u.card+1)*k by rw [Nat.succ_mul, add_comm]]
    exact addSums (F i) (fun z x => ∑ j ∈ u, F j z x) (each i) ih

end Bay


namespace Slice
open Padding Flagship.Passage

variable {T : Type} [Fintype T] [DecidableEq T] (e : S ↪ L) (d : T ↪ L)
    {s : WordBlock I L D C R} {r : ℕ}

theorem narrow (F : Z → Word L → Word L) (G : Z → Word S → Word T)
    (a : (s.bay.pair s.bay).Family k w (fun z => shear (F z)))
    (eq : ∀ z x, F z (put e x) = put d (G z x)) :
    ((block e s).bay.pair (block d s).bay).Family k w (fun z => shear (G z)) := by
  rw [bay,bay,Bay.subPair]
  apply Bay.Family.sub a
  intro z
  have h : wire (put e) ⊗ₖ wire (put d) = wire (fun x : Word S × Word T => (put e x.1,put d x.2)) := by
    ext ⟨u,v⟩ ⟨x,y⟩
    by_cases m : u = put e x <;> simp [wire,m]
  rw [h,shear,shear,wire_mul,wire_mul]
  congr 1
  funext x
  exact Prod.ext rfl (by
    change put d x.2 + F z (put e x.1) = put d (x.2 + G z x.1)
    rw [eq,plus])

variable [Group L]

/-- Each output draws from at most one input at a permitted displacement.
The independent local coefficient includes the mask. -/
def Local (r : ℕ) (F : Z → Word S → Word T) : Prop :=
  ∃ b : Fin r → L, ∀ j : T, (∀ z x, F z x j = 0) ∨
    ∃ i : S, ∃ l, d j = b l * e i ∧ ∃ c : Z → Bit, ∀ z x, F z x j = c z * x i

def sumAt (b : Fin r → L) (c : Fin r → Z → Word L) (z : Z) (x : Word L) : Word L :=
  ∑ l, Flagship.Passage.term (fun i => (b l)⁻¹*i) (c l z) x

omit [Fintype L] [DecidableEq S] [DecidableEq T] in
theorem extend {F : Z → Word S → Word T} (v : Local e d r F) :
    ∃ b : Fin r → L, ∃ c : Fin r → Z → Word L, ∀ z x, sumAt b c z (put e x) = put d (F z x) := by
  obtain ⟨b,h⟩ := v
  have rows (j : T) : ∃ a : Fin r → Z → Bit, ∀ z x,
      (∑ l, a l z * put e x ((b l)⁻¹*d j)) = F z x j := by
    rcases h j with p|⟨i,l,g,c,f⟩
    · exact ⟨0,by intro z x; simp [p]⟩
    refine ⟨fun q z => if q = l then c z else 0,?_⟩
    intro z x
    rw [f,Finset.sum_eq_single l]
    · simp [g]
    · exact fun q _ h => by simp [h]
    simp
  choose a ha using rows
  refine ⟨b,fun l z => put d (fun j => a j l z),?_⟩
  intro z x
  ext y
  rw [sumAt,Finset.sum_apply]
  by_cases h : ∃ j, d j = y
  · obtain ⟨j,rfl⟩ := h
    simpa only [Flagship.Passage.term,LinearMap.coe_mk,AddHom.coe_mk,at_image] using ha j z x
  simp [Flagship.Passage.term,off_image d _ h]

theorem perform (h : Actions s k w) {F : Z → Word S → Word T} (v : Local e d r F) :
    ((block e s).bay.pair (block d s).bay).Family ((r+1)*k) w (fun z => shear (F z)) := by
  obtain ⟨b,c,eq⟩ := extend e d v
  intro m n P E _ _ _ _ u f₀ sz
  refine narrow (s:=s) e d (sumAt b c) F ?_ eq u f₀ sz
  have zero : (s.bay.pair s.bay).Family k w
      (fun _ : Z => shear (fun _ : Word L => (0 : Word L))) := by
    have e₀ : ⇑(Flagship.Passage.term (fun i : L => (1 : L)⁻¹*i) 0) =
        (fun _ : Word L => (0 : Word L)) := by ext; simp [Flagship.Passage.term]
    simp_rw [← e₀]
    intro m n P E _ _ _ _ y g room
    exact Bay.Family.pick (h.move 1) (fun _ : Z => 0) y g room
  let f (l : Fin r) (z : Z) := ⇑(Flagship.Passage.term (fun i => (b l)⁻¹*i) (c l z))
  have p : ∀ i, (s.bay.pair s.bay).Family k w (fun z => shear (f i z)) :=
    fun i => Bay.Family.pick (h.move (b i)) (c i)
  have all : (s.bay.pair s.bay).Family (((Finset.univ (α:=Fin r)).card+1)*k) w
      (fun z => shear (sumAt b c z)) := Bay.sumList f zero p Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at all
  exact @all

end Slice



namespace Slice
open Padding Grouped
variable {s : WordBlock I L D C R} [Group L] (e : S ↪ L)

theorem mask (h : Actions s k w) :
    ((block e s).bay.pair (block e s).bay).Signs k w
      (fun t : Finset S => fun x => ∑ i ∈ t, x.1 i * x.2 i) := by
  rw [bay,Bay.subPair]
  have p : (s.bay.pair s.bay).Signs k w
      (fun t : Finset S => fun x => ∑ i ∈ t.map e, x.1 i * x.2 i) :=
    Bay.Signs.select h.pair (fun t : Finset S => t.map e)
  apply Bay.Family.sub p
  intro t
  ext ⟨a,b⟩ ⟨x,y⟩
  rw [diagonal_mul,mul_diagonal,kronecker_apply]
  by_cases e₁ : a = put e x <;> by_cases e₂ : b = put e y <;>
    simp [wire,e₁,e₂,Finset.sum_map]

abbrev fftFee (D k : ℕ) := WordBlock.fourierFee D (time D k) k

theorem transform (h : Actions s k w) :
    (block e s).bay.Family (fftFee D k) (7*w) (fun _ : Unit => fourier S) := by
  rw [show 7*w = 3*w+3*w+w by omega]
  exact WordBlock.transform (available e h) (Bay.allDots (mask e h))

theorem adds (h : Actions s k w) :
    ((block e s).bay.pair (block e s).bay).Family k w
      (fun t : Finset S => shear (part t)) := by
  let M (t : Finset S) : Word L := fun i => if i ∈ t.map e then 1 else 0
  let N (t : Finset S) : Word L → Word L := Flagship.Passage.term (fun i => (1 : L)⁻¹*i) (M t)
  intro m n P E _ _ _ _ u f sz
  refine narrow (s:=s) e e N (fun t => part t) (Bay.Family.pick (h.move 1) M) ?_ u f sz
  intro t x
  ext j
  by_cases b : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := b
    by_cases c : i ∈ t <;> simp [N,Flagship.Passage.term,M,c]
  simp [N,Flagship.Passage.term,off_image _ _ b]

theorem backwards (h : Actions s k w) :
    ((block e s).bay.pair (block e s).bay).Family k w
      (fun t : Finset S => reverseShear (part t)) := by
  refine Bay.Family.permute (adds e h) _ (Equiv.sumComm _ _) (Equiv.prodComm _ _)
    (by intro x y; rw [Bay.flat_pair,Bay.flat_pair,mul_comm]; rfl) _ ?_
  rintro z ⟨x,y⟩ ⟨u,v⟩
  simp [shear,reverseShear,wire,addPair,reversePair,and_comm]

end Slice

end FTQC.Physical
end
end

@[expose] public section
noncomputable section
namespace FTQC.Flagship.Room.Positions
open Passage Physical
open scoped Classical BigOperators

variable {L : Type} [Group L] [Fintype L] [DecidableEq L]
    {a m k s c d r : ℕ} {X : Moves m k} {Y : Moves s c}
    (p : Positions L X Y a d r) (b : Lanes a) (v : Fin d × Fin s)


def tape : (Fin a × Fin m) ↪ L :=
  ⟨fun i => p.place (v,i),fun _ _ h => (Prod.mk.inj (p.place.injective h)).2⟩

def atRole (i : Fin 3) : Fin m ↪ L :=
  ⟨fun j => p.tape v (b.key i,j),fun _ _ h => (Prod.mk.inj ((p.tape v).injective h)).2⟩

omit [Fintype L] [DecidableEq L] in
theorem enter (u : Fin d × Fin s) (hu : u.2 = v.2) :
    Slice.Local (p.tape v) p.place r (fun _ : Unit => ⇑(start a m u)) := by
  obtain ⟨i,hi⟩ := p.base
  obtain ⟨j,hj⟩ := p.pause
  obtain ⟨f,hf⟩ := p.near i j
  refine ⟨f,?_⟩
  rintro ⟨w,x⟩
  by_cases h : w = u
  · subst w
    obtain ⟨l,hl⟩ := hf (u,x) (v,x) (by rw [hi]; rfl) (by rw [hj]; exact hu)
    exact Or.inr ⟨x,l,hl,fun _ => 1,by simp [start]⟩
  exact Or.inl (by simp [h,start])

omit [Fintype L] [DecidableEq L] in
theorem leave (u : Fin d × Fin s) (hu : u.2 = v.2) :
    Slice.Local p.place (p.tape v) r (fun _ : Unit => ⇑(port a m u)) := by
  obtain ⟨i,hi⟩ := p.base
  obtain ⟨j,hj⟩ := p.pause
  obtain ⟨f,hf⟩ := p.near i j
  refine ⟨f,fun x => ?_⟩
  obtain ⟨l,hl⟩ := hf (v,x) (u,x) (by rw [hi]; rfl) (by rw [hj]; exact hu.symm)
  exact Or.inr ⟨(u,x),l,hl,fun _ => 1,by simp [port]⟩

omit [Fintype L] [DecidableEq L] in
theorem moves (u : Key a k d c) :
    Slice.Local p.place p.place r (fun z => ⇑(term (source X Y u) z)) := by
  obtain ⟨f,hf⟩ := p.near u.1.2 u.2.2
  refine ⟨f,fun x => ?_⟩
  obtain ⟨l,hl⟩ := hf x (source X Y u x) (by simp [source]) (by simp [source])
  exact Or.inr ⟨_,l,hl,fun z => z x,fun _ _ => rfl⟩

omit [Fintype L] [DecidableEq L] in
theorem read (i : Fin 3) :
    Slice.Local (p.tape v) (p.atRole b v 0) r (fun _ : Unit => b.read (m:=m) i) := by
  obtain ⟨x,hx⟩ := p.base
  obtain ⟨y,hy⟩ := p.pause
  obtain ⟨f,hf⟩ := p.near x y
  refine ⟨f,fun j => ?_⟩
  obtain ⟨l,hl⟩ := hf (v,b.key 0,j) (v,b.key i,j) (by rw [hx]; rfl) (by rw [hy]; rfl)
  exact Or.inr ⟨(b.key i,j),l,hl,fun _ => 1,by simp [Lanes.read]⟩


omit [Fintype L] [DecidableEq L] in
theorem fork :
    Slice.Local (p.atRole b v 0) (p.tape v) r (fun _ : Unit => b.fork (m:=m)) := by
  obtain ⟨x,hx⟩ := p.base
  obtain ⟨y,hy⟩ := p.pause
  obtain ⟨f,hf⟩ := p.near x y
  refine ⟨f,?_⟩
  rintro ⟨i,j⟩
  obtain ⟨l,hl⟩ := hf (v,i,j) (v,b.key 0,j) (by rw [hx]; rfl) (by rw [hy]; rfl)
  refine Or.inr ⟨j,l,hl,fun _ => if ∃ t, i = b.key t then 1 else 0,?_⟩
  intro _ u
  by_cases h : ∃ t, i = b.key t
  · rw [ite_eq_left h,one_mul]
    obtain ⟨t,rfl⟩ := h
    fin_cases t <;> simp [Lanes.fork,Lanes.pad,b.key.injective.eq_iff]
  simp [Lanes.fork,Lanes.pad,not_exists.mp h]


end FTQC.Flagship.Room.Positions
end
end

@[expose] public section
noncomputable section
namespace FTQC.Physical
open Compiler Matrix Ports
open scoped Classical Kronecker BigOperators
variable {I J L S A B Z Z' P E : Type}
    [Fintype I] [Fintype J] [Fintype L] [Fintype S] [Fintype P]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq S] [DecidableEq P]
    [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {m n k w l v D C R : ℕ} {g : Bank m n}

namespace WordBlock
variable {s : WordBlock I L D C R} {t : WordBlock J S D C R}

theorem reverse {F : Z → Word L → Word S}
    (h : (s.bay.pair t.bay).Family k w (fun z => shear (F z))) :
    (t.bay.pair s.bay).Family k w (fun z => reverseShear (F z)) := by
  refine Bay.Family.permute h _ (Equiv.sumComm _ _) (Equiv.prodComm _ _)
    (by intro x y; rw [Bay.flat_pair,Bay.flat_pair,mul_comm]; rfl) _ ?_
  rintro z ⟨x,y⟩ ⟨u,v⟩
  simp [shear,reverseShear,wire,addPair,reversePair,and_comm]

theorem append (a : t.Available l v) {F : Word L → Word S}
    (h : (s.bay.pair t.bay).Family k w (fun _ : Unit => shear F)) :
    s.bay.Computes t (l+k) (v+s.area+w) F := by
  intro m n P E _ _ _ _ u f space
  unfold area at space
  have b := a.zero (m:=m) (s.bay.pair u) f (by rw [Bay.area_pair]; omega)
  have c := Bay.Family.head (m:=m) (reverse (s:=s) (t:=t) h) u f (by omega)
    (fun _ => wire fun x : Word S × Word L × E => (x.1+F x.2.1,x.2)) (by
      intro _
      rw [reverseShear,wire_tensor,wire_mul,wire_mul]
      rfl)
  refine (b.both c).map ?_
  intro g q j
  have h := j.1.seq (j.2 ()) q.margin
  dsimp only at h
  rw [CSS.seed_zero,wire_mul] at h
  simpa only [Function.comp_def,Equiv.refl_symm,Equiv.refl_apply,zero_add] using h

theorem characters (s : WordBlock I L D C R) (F : Z → Module.Dual Bit (Word L)) :
    s.bay.Signs (4*D+10) s.area (fun z x => F z x) := by
  apply Bay.Signs.of_inside
  intro m n P E _ _ _ _ u f r
  exact (s.bay.character s.flat s.add u f r).map fun _ _ j z => (j (F z)).weaken (by omega)

def functional (M : Check L S) (x : Word S) : Module.Dual Bit (Word L) where
  toFun y := FTQC.pair x (M y)
  map_add' y z := by rw [map_add,pair_add]
  map_smul' c z := by rw [map_smul,pair_comm,pair_smul,pair_comm _ x]; rfl

omit [DecidableEq S] in
theorem dot (s : WordBlock I L D C R) (M : Check L S) :
    s.bay.Signs (4*D+10) s.area (fun z x => FTQC.pair z (M x)) :=
  s.characters (functional M)

end WordBlock


namespace Bay.Computes
variable {s : WordBlock I L D C R} {t : WordBlock J S D C R}
    {q : ℕ} {F G : Check L S}
    {V : Z → Word S × Word L × Word S → Bit}

abbrev dblPrice (D k j : ℕ) := price D k (price D k j (4*D+10)) (4*D+10)

theorem twice (a : s.bay.Computes t k w F) (b : s.bay.Computes t k w G)
    (j : (t.bay.pair (s.bay.pair t.bay)).Signs l v V)
    (u : s.area ≤ w) (z : t.area ≤ w) :
    s.bay.Signs (dblPrice D k l) (12*w+v) (fun m x => V m (F x,x,G x)) := by
  have a' : (s.bay.pair t.bay).Computes t k (w+t.area) (fun x => F x.1) := widen a t.bay
  have fix : (s.bay.pair t.bay).Signs (4*D+10) (s.area+t.area)
      (fun z x => FTQC.pair z (F x.1)) := Signs.widen (s.dot F) t.bay
  let b₁ := workspace (w+t.area) v (s.area+t.area) (s.bay.pair t.bay).area t.area
  have c : (s.bay.pair t.bay).Signs (price D k l (4*D+10)) b₁
      (fun m x => V m (F x.1,x)) :=
    around (s:=s.bay.pair t.bay) (y:=t) (F:=fun x => F x.1) (G:=V) a' j fix
  have d : (t.bay.pair s.bay).Signs (price D k l (4*D+10)) b₁
      (fun m x => V m (F x.2,x.2,x.1)) := Signs.flip c
  have e : s.bay.Signs (dblPrice D k l) (workspace w b₁ s.area s.area t.area)
      (fun m x => V m (F x,x,G x)) :=
    around (s:=s.bay) (y:=t) (F:=G) (G:=fun m x => V m (F x.2,x.2,x.1)) b d (s.dot G)
  apply Family.more e le_rfl
  unfold b₁ workspace
  rw [area_pair]
  unfold WordBlock.area at *
  omega

end Bay.Computes


namespace Slice

open Padding
variable {s : WordBlock I L D C R} (e : S ↪ L) (d : S ↪ J) (f : J ↪ L)

theorem supported (s : WordBlock I L D C R) :
    s.bay.Within (block e s).bay (fun x y => x = put e y) := by
  rw [bay]
  refine ⟨wire (put e),(Matrix.mul_assoc _ _ _),?_⟩
  intro x y h
  by_contra k
  exact h (by simp [wire,k])

variable [Group L]

theorem paired (h : Actions s k w) (eq : ∀ i, e i = f (d i)) :
    ((block e s).bay.pair (block f s).bay).Signs k w
      (fun z : Finset S => fun x => ∑ i ∈ z, x.1 i * x.2 (d i)) := by
  have sub := (supported e s).pair (supported f s)
  have orig : (s.bay.pair s.bay).Signs k w
      (fun z : Finset S => fun x => ∑ i ∈ z.map e, x.1 i * x.2 i) :=
    Bay.Signs.select h.pair (fun z : Finset S => z.map e)
  apply Bay.Within.transfer sub orig
  rintro z x y ⟨p,q⟩
  rw [Finset.sum_map,p,q]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [at_image,eq,at_image]

theorem cubed (h : Actions s k w) (eq : ∀ i, e i = f (d i)) :
    ((block e s).bay.pair ((block f s).bay.pair (block e s).bay)).Signs k w
      (fun z : Finset S => fun x => ∑ i ∈ z, x.2.1 (d i) * (x.1 i * x.2.2 i)) := by
  have sub := (supported e s).pair ((supported f s).pair (supported e s))
  have orig : (s.bay.pair (s.bay.pair s.bay)).Signs k w
      (fun z : Finset S => fun x => ∑ i ∈ z.map e, x.1 i * (x.2.1 i * x.2.2 i)) :=
    Bay.Signs.select h.triple (fun z : Finset S => z.map e)
  apply Bay.Within.transfer sub orig
  rintro z x y ⟨p,q,u⟩
  rw [Finset.sum_map,p,q,u]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [at_image,at_image,eq,at_image,mul_left_comm]

end Slice

end FTQC.Physical
end
end

@[expose] public section
noncomputable section
namespace FTQC.Flagship.Room.Positions
open Passage Physical
open scoped Classical BigOperators

variable {L : Type} [Group L] [Fintype L] [DecidableEq L]
    {a m k s c d r : ℕ} {X : Moves m k} {Y : Moves s c}
    (p : Positions L X Y a d r) (b : Lanes a) (v : Fin d × Fin s)


open Compiler Matrix Grouped
open scoped Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] {D C R q w : ℕ} (t : WordBlock I L D C R)

abbrev main := Slice.block (p.tape v) t
abbrev input := Slice.block (p.atRole b v 0) t
abbrev grid := Slice.block p.place t

def loc (b : Lanes a) (m : ℕ) (i : Fin 3) : Fin m ↪ Fin a × Fin m :=
  ⟨fun j => (b.key i,j), fun _ _ h => (Prod.mk.inj h).2⟩

def inspect (b : Lanes a) (m : ℕ) (i : Fin 3) : Check (Fin a × Fin m) (Fin m) where
  toFun := b.read i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev gather (r D q : ℕ) := Slice.time D q + (r+1)*q
abbrev rate (r D q : ℕ) := Bay.Computes.price D (gather r D q) q (4*D+10)
abbrev rate₂ (r D q : ℕ) := Bay.Computes.dblPrice D (gather r D q) q
abbrev charge (r D q : ℕ) := rate r D q + rate₂ r D q + (r+1)*q + Slice.time D q +
  Slice.fftFee D q + q

variable {t} (ready : Actions t q w)

include ready in
theorem gatherRole (i : Fin 3) :
    (p.main v t).bay.Computes (p.input b v t) (gather r D q)
      (3*w + (p.main v t).area + w) (inspect b m i) :=
  WordBlock.append (Slice.available (p.atRole b v 0) ready)
    (Slice.perform _ _ ready (p.read b v i))

include ready in
theorem two :
    (p.main v t).bay.Family (rate r D q) (9*w)
      (fun S => diagonal (b.pair S)) := by
  let u := p.main v t
  let y := p.input b v t
  let G (S : Finset (Fin m)) (x : Bits m × Tape a m) :=
    ∑ i ∈ S, x.1 i * x.2 (loc b m 0 i)
  have act : (y.bay.pair u.bay).Signs q w G :=
    Slice.paired (p.atRole b v 0) (loc b m 0) (p.tape v) ready (fun _ => rfl)
  have h : u.bay.Signs (rate r D q)
      (Bay.Computes.workspace (3*w+u.area+w) w u.area u.area y.area)
      (fun S x => G S (inspect b m 1 x,x)) :=
    Bay.Computes.around (s:=u.bay) (y:=y) (F:=inspect b m 1) (G:=G)
      (p.gatherRole b v ready 1) act (u.dot (inspect b m 1))
  have e : (fun S x => sgn (G S (inspect b m 1 x,x))) =
      (fun S => b.pair (m:=m) S) := by
    funext S x
    apply congrArg sgn
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  unfold Bay.Signs at h
  have e' : (fun S => diagonal fun x => sgn (G S (inspect b m 1 x,x))) =
      (fun S => diagonal (b.pair S)) := congrArg (fun g S => diagonal (g S)) e
  rw [e'] at h
  have a : u.area ≤ w := ready.ready.room
  have z : y.area ≤ w := ready.ready.room
  apply Bay.Family.more h le_rfl
  unfold Bay.Computes.workspace
  omega

include ready in
theorem three :
    (p.main v t).bay.Family (rate₂ r D q) (61*w)
      (fun S => diagonal (b.triple S)) := by
  let u := p.main v t
  let y := p.input b v t
  let G (S : Finset (Fin m)) (x : Bits m × Tape a m × Bits m) :=
    ∑ i ∈ S, x.2.1 (loc b m 0 i) * (x.1 i * x.2.2 i)
  have act : (y.bay.pair (u.bay.pair y.bay)).Signs q w G :=
    Slice.cubed (p.atRole b v 0) (loc b m 0) (p.tape v) ready (fun _ => rfl)
  have a : u.area ≤ w := ready.ready.room
  have z : y.area ≤ w := ready.ready.room
  have h : u.bay.Signs (rate₂ r D q) (12*(3*w+u.area+w)+w)
      (fun S x => G S (inspect b m 1 x,x,inspect b m 2 x)) :=
    Bay.Computes.twice (s:=u) (t:=y) (F:=inspect b m 1) (G:=inspect b m 2) (V:=G)
      (p.gatherRole b v ready 1) (p.gatherRole b v ready 2) act (by omega) (by omega)
  apply Bay.Family.more h le_rfl
  omega



end FTQC.Flagship.Room.Positions
end
end

@[expose] public section
noncomputable section
namespace FTQC.Physical

open Flagship Flagship.Passage Matrix Grouped
open scoped Classical BigOperators Kronecker

variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {a m k s c d r D C R q w : ℕ}

def Rotates (t : WordBlock I L D C R) (q w : ℕ) :=
  t.bay.Family q w (fun S : Finset L => diagonal (fun x => omegaPhase 3 ^ Mix.power S x))

/-- A common bound on the explicit arrays and the masked operations used
at the input, in the trajectory equation, and at the three aligned rows. -/
structure Operations (X : Moves m k) (Y : Moves s c) (root : Fin s) (b : Lanes a)
    (x : WordBlock I (Fin m) D C R) (t : WordBlock I (Fin a × Fin m) D C R)
    (u : WordBlock I (Cell a m d s) D C R) (q w : ℕ) : Prop where
  base : ∃ i, X i = Equiv.refl _
  io : x.Available q w
  live : t.Available q w
  extra : u.Available q w
  flip : x.bay.Family q w (fun _ : Unit => fourier (Fin m))
  add : (x.bay.pair x.bay).Family q w (fun S : Finset (Fin m) => shear (part S))
  back : (x.bay.pair x.bay).Family q w (fun S : Finset (Fin m) => reverseShear (part S))
  fork : (x.bay.pair t.bay).Family q w (fun _ : Unit => shear b.fork)
  first : (t.bay.pair x.bay).Family q w (fun _ : Unit => shear (b.read 0))
  start : ∀ i : Fin d, (t.bay.pair u.bay).Family q w
    (fun _ : Unit => shear (Passage.start a m (i,root)))
  port : ∀ i : Fin d, (u.bay.pair t.bay).Family q w
    (fun _ : Unit => shear (Passage.port a m (i,root)))
  masks : ∀ j : Key a k d c, (u.bay.pair u.bay).Family q w
    (fun z => shear (Passage.term (source X Y j) z))
  two : t.bay.Family q w (fun S => diagonal (b.pair S))
  three : t.bay.Family q w (fun S => diagonal (b.triple S))

end FTQC.Physical
end
end

@[expose] public section
noncomputable section
namespace FTQC.Flagship.Room.Positions
open Passage Physical
open scoped Classical BigOperators

variable {L : Type} [Group L] [Fintype L] [DecidableEq L]
    {a m k s c d r : ℕ} {X : Moves m k} {Y : Moves s c}
    (p : Positions L X Y a d r) (b : Lanes a) (v : Fin d × Fin s)


open Matrix Grouped
variable {I : Type} [Fintype I] [DecidableEq I] {D C R q w : ℕ} {t : WordBlock I L D C R}

theorem phases (h : Rotates t q w) :
    (p.main v t).bay.Family q w (fun S => diagonal (b.rot S)) := by
  unfold main
  rw [Slice.bay]
  apply Bay.Family.sub (Bay.Family.pick h (fun S : Finset (Fin m) => S.map (p.atRole b v 0)))
  intro z
  ext x y
  rw [diagonal_mul,mul_diagonal]
  by_cases eq : x = Padding.put (p.tape v) y
  · subst x
    rw [Lanes.rot,Mix.power,Mix.power,Finset.sum_map]
    have j : ∀ i, Padding.put (p.tape v) y (p.atRole b v 0 i) = b.read 0 y i :=
      fun i => Padding.at_image (p.tape v) y (b.key 0,i)
    simp_rw [j]
    rw [mul_comm]
  simp [wire,eq]

theorem table (ready : Actions t q w) :
    Operations X Y v.2 b (p.input b v t) (p.main v t) (p.grid t) (charge r D q) (61*w) := by
  unfold charge
  refine ⟨p.base,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (Slice.available (p.atRole b v 0) ready).more (by omega) (by omega)
  · exact (Slice.available (p.tape v) ready).more (by omega) (by omega)
  · exact (Slice.available p.place ready).more (by omega) (by omega)
  · apply Bay.Family.more (Slice.transform (p.atRole b v 0) ready) <;> omega
  · apply Bay.Family.more (Slice.adds (p.atRole b v 0) ready) <;> omega
  · apply Bay.Family.more (Slice.backwards (p.atRole b v 0) ready) <;> omega
  · apply Bay.Family.more (Slice.perform _ _ ready (p.fork b v)) <;> omega
  · apply Bay.Family.more (Slice.perform _ _ ready (p.read b v 0)) <;> omega
  · intro i
    apply Bay.Family.more (Slice.perform _ _ ready (p.enter v (i,v.2) rfl)) <;> omega
  · intro i
    apply Bay.Family.more (Slice.perform _ _ ready (p.leave v (i,v.2) rfl)) <;> omega
  · intro j
    apply Bay.Family.more (Slice.perform _ _ ready (p.moves j)) <;> omega
  · apply Bay.Family.more (p.two b v ready) <;> omega
  apply Bay.Family.more (p.three b v ready) <;> omega

end FTQC.Flagship.Room.Positions
end
end
