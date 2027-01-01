module

public import FTQCParallel.Realization
public import FTQCParallel.Reindex

/-! # Local transport on the actual physical registers

A position can involve several top samples. Count both the samples
above each position and the positions meeting each sample, in the same
binary coordinates used for the two check matrices.
-/

@[expose] public section
noncomputable section
namespace FTQC

open Check
open scoped Classical BigOperators
variable {I J Z R : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype Z] [Fintype R] {A B C D : ℕ}

structure Access (I Z : Type) where
  line : I → Z → Prop

namespace Access
variable (S : Access I Z) (T : Access J Z)

def above (i : I) := Finset.univ.filter fun z => S.line i z
def below (z : Z) := Finset.univ.filter fun i => S.line i z

structure Cost (A B : ℕ) : Prop where
  up : ∀ i, (S.above i).card ≤ A
  down : ∀ z, (S.below z).card ≤ B

def Adjacent (x : I) (y : J) := ∃ z, S.line x z ∧ T.line y z

def Carries (M : Check I J) :=
  ∀ i j, M (Pi.single i 1) j ≠ 0 → S.Adjacent T i j

omit [Fintype Z] in
theorem dual {M : Check I J} (p : S.Carries T M) : T.Carries S (trans M) := by
  intro i j e
  rw [← pair_single (trans M (Pi.single i 1)) j,Check.paired,pair_comm,pair_single] at e
  obtain ⟨z,a,b⟩ := p j i e
  exact ⟨z,b,a⟩

def near (i : I) := (S.above i).biUnion T.below

omit [DecidableEq I] in
theorem envelope (a : S.Cost A B) (b : T.Cost C D) (i : I) :
    (S.near T i).card ≤ A*D := by
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum fun z _ => b.down z).trans
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (a.up i)

theorem transport {M : Check I J} (p : S.Carries T M) (a : S.Cost A B) (b : T.Cost C D) :
    Spread M (A*D) := by
  intro x
  let s := Finset.univ.filter fun i => x i ≠ 0
  have h : (Finset.univ.filter fun j => M x j ≠ 0) ⊆ s.biUnion (S.near T) := by
    intro j hj
    have e := (Finset.mem_filter.mp hj).2
    rw [← pair_single (M x) j,pair_comm,← Check.paired,pair] at e
    obtain ⟨i,_,u⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
    obtain ⟨z,v,w⟩ := dual S T p j i (left_ne_zero_of_mul u)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,right_ne_zero_of_mul u⟩,
      Finset.mem_biUnion.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩⟩⟩
  apply ((Finset.card_le_card h).trans Finset.card_biUnion_le).trans
  apply (Finset.sum_le_sum (fun i _ => envelope S T a b i)).trans
  rw [Finset.sum_const,smul_eq_mul,mul_comm]
  exact le_rfl

/-- The old position is indexed by a test. Its only destination
lies above a single specified edge. -/
def atEdge (R J : Type) (t : R) : Access (J × I) (R × Z) :=
  ⟨fun i p => p.1 = t ∧ S.line i.2 p.2⟩

omit [DecidableEq I] [DecidableEq J] in
theorem atEdge_cost (a : S.Cost A B) (t : R) :
    (S.atEdge R J t).Cost A (Fintype.card J * B) := by
  constructor
  · intro i
    refine le_trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_) (a.up i.2)
    · intro p h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.2⟩
    intro p hp q hq e
    have v : p.1 = t := (Finset.mem_filter.mp hp).2.1
    have w : q.1 = t := (Finset.mem_filter.mp hq).2.1
    exact Prod.ext (v.trans w.symm) e
  intro p
  have u : (S.atEdge R J t).below p ⊆ Finset.univ ×ˢ S.below p.2 := by
    intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.2⟩⟩
  exact (Finset.card_le_card u).trans (by
    rw [Finset.card_product,Finset.card_univ]
    exact Nat.mul_le_mul_left _ (a.down _))

end Access
end FTQC
end
end

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Branch
open Cube Cube.Code Check
open scoped Classical BigOperators
variable {D Z K J : Type} [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    [Fintype (Faces T)] [DecidableEq (Faces T)] [Field K] [CharP K 2] [Algebra Bit K]
    [Fintype J] [Fintype Z] [∀ i, Fintype (P.Letter i)] {L r d : ℕ}
    (B : K ≃ₗ[Bit] Word (Fin d)) (e : Tops T ≃ Z) (U : Code T J K)

def uses (r d : ℕ) : Access (U.system.Data r d) Z :=
  ⟨fun i z => Under i.1.val.1 (peak T (e.symm z))⟩

omit [Algebra Bit K] in
theorem bounds (h : U.system.Thin L) (r d : ℕ) :
    (uses e U r d).Cost (cap P) (Fintype.card (Finset D × (D → Bool)) * (L*d)) := by
  constructor
  · intro i
    refine le_trans (Finset.card_le_card_of_injOn (fun z => peak T (e.symm z)) ?_ ?_)
      (upper_bound i.1.val.1)
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩
    exact (peak_inj.comp e.symm.injective).injOn
  intro z
  have u : (uses e U r d).below z ⊆
      (lower (peak T (e.symm z))).biUnion (atFace U.system r d) := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨i.1.val.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hi).2⟩,by simp only [atFace,Finset.mem_filter,Finset.mem_univ,true_and]; rfl⟩
  apply ((Finset.card_le_card u).trans Finset.card_biUnion_le).trans
  apply (Finset.sum_le_sum (fun f _ => quantity h r d f)).trans
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (lower_bound _)


omit [Fintype Z] [(i : D) → Fintype (P.Letter i)] in
theorem read_off (i : U.system.Data r d) (z : Z) (n : ¬ (uses e U r d).line i z)
    (j : J) (I : Finset D) (t : D → Bool) :
    view B e U r (Pi.single i 1) j I t z = 0 := by
  let x : Word (U.system.Data r d) := Pi.single i 1
  let w := T.tile.face I t (e.symm z)
  have h : w ≠ i.1.val.1 := by
    intro eq
    apply n
    change Under i.1.val.1 (peak T (e.symm z))
    rw [← eq]
    exact at_peak (T:=T) _ _ _
  have l : U.load (Cube.System.restore B U.system r x) w = 0 := by
    apply (U.load_zero _ _).mpr
    intro v
    simp only [Cube.System.restore,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · rename_i a
      have o : (fun t => x (⟨⟨w,v⟩,a⟩,t)) = 0 := by
        funext t
        exact Pi.single_eq_of_ne (fun e => h (congrArg (fun a : U.system.Data r d => a.1.val.1) e)) _
      rw [o,map_zero]
    rfl
  change U.load (Cube.System.restore B U.system r x) w (peak T (e.symm z)) j = 0
  rw [l]
  rfl

omit [(i : D) → Fintype (P.Letter i)] in
theorem detects (x : Word (U.system.Data r d)) (i) (n : x i ≠ 0) :
    ∃ z, (uses e U r d).line i z ∧ ∃ j I t, view B e U r x j I t z ≠ 0 := by
  by_contra no
  let y := Cube.System.restore B U.system r x
  let v := i.1.val.1
  have f : U.load y v = 0 := by
    funext u k
    change Copies.column k (U.load y) v u () = 0
    rw [← Copies.back_all e U y k,Format.split_at]
    split
    · rename_i h
      by_contra b
      apply no
      refine ⟨e (Format.unpeak T u),?_,k,v.1,Cube.bits v,b⟩
      change Under v (peak T (e.symm (e (Format.unpeak T u))))
      rw [Equiv.symm_apply_apply,Format.peak_of h.1]
      exact h.2
    rfl
  have p := (U.load_zero y v).mp f i.1.val.2
  have g : B (y i.1.val) i.2 = 0 := by rw [show y i.1.val = 0 from p,map_zero]; rfl
  change Cube.System.showGrade B U.system r (Cube.System.restore B U.system r x) i = 0 at g
  rw [Cube.System.show_restore] at g
  exact n g

end FTQC.Recovery.Branch
end
end

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Branch
open Cube Check
open scoped Classical BigOperators
variable {D Z K J R : Type} [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    [Fintype (Faces T)] [DecidableEq (Faces T)] [Field K] [CharP K 2] [Algebra Bit K]
    {Q : Letters (Option D)} {W : Family Q} [Fintype (Faces W)] [DecidableEq (Faces W)]
    [Fintype J] [DecidableEq J] [Fintype Z] [Fintype R]
    {r d : ℕ}
    (B : K ≃ₗ[Bit] Word (Fin d)) (e : Tops T ≃ Z) (h : Tops W ≃ R × Z)
    (U : Code T Unit K) (V : Code W J K) (t : R)

abbrev Rows (J : Type) (r d : ℕ) := J × U.system.Data r d

def listView (J : Type) (r : ℕ) : Word (Rows U J r d) →ₗ[Bit] Display D Z K J where
  toFun x j := view B e U r (fun i => x (j,i)) ()
  map_add' x y := by
    funext j
    exact congrFun (map_add (view B e U r) (fun i => x (j,i)) (fun i => y (j,i))) ()
  map_smul' c x := by
    funext j
    exact congrFun (map_smul (view B e U r) c (fun i => x (j,i))) ()

def edgeAt : Display D Z K J →ₗ[K] Display (Option D) (R × Z) K J where
  toFun X j := Total.pack 0 (fun u => if u = t then X j else 0)
  map_add' X Y := by
    funext j I a z
    simp only [Pi.add_apply,Total.pack]
    by_cases a : z.1 = t <;> by_cases q : none ∈ I <;> simp [a,q]
  map_smul' c X := by
    funext j I a z
    simp only [Pi.smul_apply,RingHom.id_apply,Total.pack]
    by_cases a : z.1 = t <;> by_cases q : none ∈ I <;> simp [a,q]

def Inserts (M : Check (Rows U J r d) (V.system.Data (r+1) d)) :=
  ∀ x, view B h V (r+1) (M x) = edgeAt t (listView B e U J r x)


omit [DecidableEq J] [Fintype Z] [Fintype R] in
theorem realize_edge (lands : ∀ x,
    Holds h V (r+1) (edgeAt t (listView B e U J r x))) :
    ∃ M : Check (Rows U J r d) (V.system.Data (r+1) d), Inserts B e h U V t M := by
  choose f a using (fun x => encode B h V (lands x))
  refine ⟨⟨⟨f,?_⟩,?_⟩,a⟩
  · intro x y
    apply injective B h V (r+1)
    rw [a,map_add,map_add,map_add,a,a]
  intro c x
  apply injective B h V (r+1)
  change view B h V (r+1) (f (c • x)) = view B h V (r+1) (c • f x)
  rw [a,map_smul (listView B e U J r),map_smul (view B h V (r+1)),a]
  exact map_smul ((edgeAt t).restrictScalars Bit) _ _


theorem slice {I J : Type} [DecidableEq I] [DecidableEq J] (p : J × I) (j : J) :
    (fun l : I => (Pi.single p 1 : Word (J × I)) (j,l)) = if j = p.1 then (Pi.single p.2 1 : Word I) else 0 := by
  obtain ⟨a,b⟩ := p
  funext l
  by_cases h : j = a <;> simp [Pi.single_apply,h]

omit [Fintype J] [Fintype Z] in
theorem one_entry (x : Rows U J r d) (j : J)
    {I a z} (p : listView B e U J r (Pi.single x 1) j I a z ≠ 0) :
    (uses e U r d).line x.2 z := by
  change view B e U r (fun l : U.system.Data r d => (Pi.single x 1 : Word (Rows U J r d)) (j,l)) () I a z ≠ 0 at p
  rw [slice] at p
  split at p
  · exact Classical.byContradiction fun f => p (read_off B e U x.2 z f () I a)
  rw [map_zero] at p
  exact (p rfl).elim

variable {M : Check (Rows U J r d) (V.system.Data (r+1) d)}

theorem by_edge (m : Inserts B e h U V t M) :
    ((uses e U r d).atEdge R J t).Carries (uses h V (r+1) d) M := by
  intro i j n
  obtain ⟨⟨u,z⟩,f,k,I,a,p⟩ := detects B h V _ j n
  rw [m _] at p
  simp only [edgeAt,LinearMap.coe_mk,AddHom.coe_mk,Total.pack] at p
  split at p
  · split at p
    · rename_i v
      exact ⟨(u,z),⟨v,one_entry B e U i k p⟩,f⟩
    exact (p rfl).elim
  exact (p rfl).elim

variable [∀ i, Fintype (P.Letter i)] [∀ i, Fintype (Q.Letter i)]

abbrev under (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) := Fintype.card (Finset D × (D → Bool)) * n


theorem through {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    {S : Access I Z} {T : Access V (R × Z)} {A C D E : ℕ}
    {M : Check (J × I) V}
    (q : (S.atEdge R J t).Carries T M) (u : S.Cost A C) (v : T.Cost D E) :
    Spread M (A*E) ∧ Spread (trans M) (D * (Fintype.card J * C)) := by
  have b := S.atEdge_cost (J:=J) u t
  exact ⟨Access.transport _ _ q b v,Access.transport _ _ (Access.dual _ _ q) v b⟩

theorem edge_cost {L L' : ℕ} (a : U.system.Thin L) (b : V.system.Thin L')
    (m : Inserts B e h U V t M) :
    Spread M (cap P * under (Option D) (L'*d)) ∧
    Spread (trans M) (cap Q * (Fintype.card J * under D (L*d))) := by
  exact through t (by_edge B e h U V t m) (bounds e U a r d) (bounds h V b (r+1) d)

end FTQC.Recovery.Branch
end
end

/-! ## The adjacent grades for insertion -/

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Branch
open Cube Check
open scoped Classical BigOperators
variable {D Z K J R : Type} [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    [Fintype (Faces T)] [DecidableEq (Faces T)] [Field K] [CharP K 2] [Algebra Bit K]
    {Q : Letters (Option D)} {W : Family Q} [Fintype (Faces W)] [DecidableEq (Faces W)]
    [Fintype J]
    {r d : ℕ}
    (B : K ≃ₗ[Bit] Word (Fin d)) (e : Tops T ≃ Z) (h : Tops W ≃ R × Z)
    (U : Code T Unit K) (V : Code W J K) (t : R)

variable {M : Check (Rows U J r d) (V.system.Data (r+1) d)}

omit [Fintype J] in
theorem list_row (x : Word (Rows U J r d)) (j) :
    listView B e U J r x j = view B e U r (Fibre.row j x) () := rfl

omit [Fintype J] in
theorem list_inj : Function.Injective (listView B e U J r) := by
  intro x y q
  apply (Fibre.by_row x y).mpr
  intro j
  apply injective B e U r
  funext v
  cases v
  exact congrFun q j

omit [Fintype J] in
theorem list_chain (x : Word (Rows U J r d)) :
    listView B e U J (r+1) (Fibre.many J (U.system.upMap B r) x) =
      delta (listView B e U J r x) := by
  funext j
  rw [list_row,Fibre.test_row,arrow]
  rfl

omit [CharP K 2] [Algebra Bit K] [Fintype J] in
theorem delta_edge (X : Display D Z K J) :
    delta (edgeAt t X) = edgeAt t (delta X) := by
  funext j
  change Scalar.Cube.δ (Total.pack 0 (fun u => if u = t then X j else 0)) =
    Total.pack 0 (fun u => if u = t then Scalar.Cube.δ (X j) else 0)
  rw [Total.triangular]
  simp only [Pi.zero_apply,map_zero,add_zero,zero_add,apply_ite]
  rfl

theorem inserted (a : Inserts B e h U V t M)
    {N : Check (Rows U J (r+1) d) (V.system.Data (r+2) d)}
    (b : Inserts B e h U V t N) (x) :
    V.system.upMap B (r+1) (M x) = N (Fibre.many J (U.system.upMap B r) x) := by
  apply injective B h V (r+2)
  rw [arrow,a _,b _,list_chain,delta_edge]

omit [Fintype J] in
theorem list_cycle {x : Word (Rows U J r d)} :
    Fibre.many J (U.system.upMap B r) x = 0 ↔ delta (listView B e U J r x) = 0 := by
  rw [← list_chain,← (listView B e U J (r+1)).map_zero,(list_inj B e U).eq_iff]

omit [Fintype J] in
theorem list_range {x : Word (Rows U J (r+1) d)} :
    x ∈ LinearMap.range (Fibre.many J (U.system.upMap B r)) ↔
      ∃ X : Display D Z K J, (∀ j, Holds e U r (fun _ => X j)) ∧
      delta X = listView B e U J (r+1) x := by
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨listView B e U J r y,fun j => ?_,(list_chain B e U y).symm⟩
    have q : (fun _ : Unit => listView B e U J r y j) = view B e U r (Fibre.row j y) :=
      funext fun v => by cases v; rfl
    rw [q]
    exact available B e U _ _
  rintro ⟨X,a,hx⟩
  choose y hy using fun j => encode B e U (a j)
  let w : Word (Rows U J r d) := fun i => y i.1 i.2
  have q : listView B e U J r w = X := funext fun j => congrFun (hy j) ()
  exact ⟨w,(list_inj B e U) (by rw [list_chain,q,hx])⟩


variable {I₁ I₂ : Type}

omit [Fintype J] in
theorem all_ker (f : Check I₁ I₂) (x : Word (J × I₁)) :
    x ∈ Fibre.allRows J (LinearMap.ker f) ↔ Fibre.many J f x = 0 :=
  (Fibre.by_row (Fibre.many J f x) 0).symm

omit [Fintype J] in
theorem all_range (f : Check I₁ I₂) (x : Word (J × I₂)) :
    x ∈ Fibre.allRows J (LinearMap.range f) ↔ x ∈ LinearMap.range (Fibre.many J f) := by
  constructor
  · intro h
    change ∀ j, ∃ w, f w = Fibre.row j x at h
    choose w e using h
    exact ⟨fun v => w v.1 v.2,(Fibre.by_row _ _).mpr e⟩
  rintro ⟨w,rfl⟩
  exact fun j => ⟨Fibre.row j w,rfl⟩

variable {M₀ : Check (Rows U J 1 d) (V.system.Data 2 d)}
    {M₁ : Check (Rows U J 2 d) (V.system.Data 3 d)}
    {M₂ : Check (Rows U J 3 d) (V.system.Data 4 d)}

theorem insert_class (p : Inserts B e h U V t M₀) (q : Inserts B e h U V t M₁)
    (v : Inserts B e h U V t M₂) :
    (∀ x ∈ Fibre.allRows J (LinearMap.ker (U.system.upMap B 2)),
      M₁ x ∈ LinearMap.ker (V.system.upMap B 3)) ∧
    (∀ x ∈ Fibre.allRows J (LinearMap.range (U.system.upMap B 1)),
      M₁ x ∈ LinearMap.range (V.system.upMap B 2)) := by
  constructor
  · intro x a
    rw [LinearMap.mem_ker,inserted B e h U V t q v,(all_ker _ _).mp a,map_zero]
  intro x a
  obtain ⟨y,rfl⟩ := (all_range _ _).mp a
  exact ⟨_,inserted B e h U V t p q y⟩


open Scalar.Cube
variable {G : Type} [Fintype G] {A : D → Type} [∀ i, Fintype (A i)]
    {b : Scalar.Book K Z G A} {m : D → ℕ}

def Plain (b : Scalar.Book K Z G A) (m : D → ℕ) :=
  ∀ k X, Holds e U k X ↔ X () ∈ space b m k

variable (p : Plain e U b m)

def decodeList (p : Plain e U b m) (J : Type) (r : ℕ) :
    Word (Rows U J r d) →ₗ[Bit] (J → space b m r) where
  toFun x j := ⟨listView B e U J r x j,(p r _).mp (available B e U r (Fibre.row j x))⟩
  map_add' x y := by funext j; exact Subtype.ext (congrFun (map_add (listView B e U J r) x y) j)
  map_smul' c x := by funext j; exact Subtype.ext (congrFun (map_smul (listView B e U J r) c x) j)

omit [Fintype J] in
theorem following (p : Plain e U b m) (x : Word (Rows U J r d)) :
    decodeList B e U p J (r+1) (Fibre.many J (U.system.upMap B r) x) =
      listCob J b m r (decodeList B e U p J r x) := by
  funext j
  exact Subtype.ext (congrFun (list_chain B e U x) j)

theorem hits (p : Plain e U b m) (J : Type) (r : ℕ) : Function.Bijective (decodeList B e U p J r) := by
  constructor
  · intro x y h
    apply list_inj B e U
    exact funext fun i => congrArg Subtype.val (congrFun h i)
  intro X
  choose x hx using fun i => encode B e U ((p r (fun _ => (X i).val)).mpr (X i).property)
  exact ⟨fun t => x t.1 t.2,funext fun i => Subtype.ext (congrFun (hx i) ())⟩


omit [Fintype J] in
theorem edge_display (p : Plain e U b m) (x : Word (Rows U J r d)) :
    edgeAt t (listView B e U J r x) = insertEdge t (decodeList B e U p J r x) := by
  funext j
  change Total.pack 0 (fun u => if u = t then listView B e U J r x j else 0) = _
  rw [insertEdge]
  apply congrArg (Total.pack 0)
  funext u
  rw [Suspension.single_apply]
  split <;> rfl

section
open Suspension.Axis
variable [Group G] [Group J] {J₀ : Type} [Group J₀] (a : Motion b)
    {s : Finset K} {k : ℕ} (σ : R ≃ ↥s) {l : R → J₀} (H : Plan (nodes σ) l k k)
    (g : R → G) (nz : ∀ u, (σ u).val ≠ 0) (π : G →* J)

theorem edge_all (p : Plain e U b m) (q : Target a σ H g nz π h V m) (r : ℕ) :
    ∃ M : Check (Rows U J r d) (V.system.Data (r+1) d), Inserts B e h U V H.t M := by
  apply realize_edge
  intro x
  rw [edge_display B e U H.t p]
  exact (q _ _).mpr (many_legal a σ H g nz π _)

end

omit [Fintype J] in
theorem decode_words (p : Plain e U b m) (x : Word (Rows U J r d)) :
    x ∈ Fibre.allRows J (LinearMap.ker (U.system.upMap B r)) ↔
      listCob J b m r (decodeList B e U p J r x) = 0 := by
  rw [all_ker,← following,← (decodeList B e U p J (r+1)).map_zero,(hits B e U p J _).1.eq_iff]

omit [Fintype J] in
theorem decode_shifts (p : Plain e U b m) (x : Word (Rows U J (r+1) d)) :
    x ∈ Fibre.allRows J (LinearMap.range (U.system.upMap B r)) ↔
      decodeList B e U p J (r+1) x ∈ LinearMap.range (listCob J b m r) := by
  rw [all_range]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(following B e U p y).symm⟩
  rintro ⟨y,f⟩
  obtain ⟨v,rfl⟩ := (hits B e U p J r).2 y
  exact ⟨v,(hits B e U p J _).1 ((following B e U p v).trans f)⟩

end FTQC.Recovery.Branch
end
end

@[expose] public section
noncomputable section
namespace FTQC.Cone
open Clock.Triangle Check
open scoped Classical BigOperators
variable {A I J V W E U : Type}
    {M : Check I V} {N : Check J W} {D : ℕ}

/-- Send both registered lists into their two slots. -/
def feed (A : Type) (M : Check I V) (N : Check J W) :
    Check (I ⊕ J) (A ⊕ V ⊕ W) :=
  (right A _).comp (step M N 0)

theorem fed (A : Type) (x : Word I) (y : Word J) :
    feed A M N (both x y) = both 0 (both (M x) (N y)) := by
  rw [feed,LinearMap.comp_apply,ordinary]
  rfl

variable [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype W]
    [DecidableEq I] [DecidableEq J]

theorem feed_cost (A : Type) [Fintype A] (u : Spread M D) (v : Spread N D)
    (u' : Spread (trans M) D) (v' : Spread (trans N) D) :
    Spread (feed A M N) D ∧ Spread (trans (feed A M N)) D := by
  constructor
  · intro t
    obtain ⟨x,y,rfl⟩ := obtain_pair t
    rw [fed,mass,mass,mass,weight_zero,zero_add,mul_add]
    exact Nat.add_le_add (u x) (v y)
  intro t
  obtain ⟨a,w,rfl⟩ := obtain_pair t
  obtain ⟨x,y,rfl⟩ := obtain_pair w
  have p : trans (feed A M N) (both a (both x y)) = both (trans M x) (trans N y) := by
    apply pair_ext
    intro z
    obtain ⟨s,r,rfl⟩ := obtain_pair z
    rw [Check.paired,fed,dot,pair_zero,zero_add,dot,dot,Check.paired,Check.paired]
  rw [p,mass,mass,mass,mul_add,mul_add]
  exact (Nat.add_le_add (u' x) (v' y)).trans (Nat.le_add_left _ _)


/-- All data required for a protected binary test on two additive
CSS blocks. Its zero condition is on actual words. -/
structure Recognizer (I J S T : Type)
    [Fintype I] [Fintype J] [Fintype S] [Fintype T]
    [DecidableEq I] [DecidableEq J] [DecidableEq S]
    (X X₀ : Submodule Bit (Word I)) (Y Y₀ : Submodule Bit (Word J))
    (goal : Word I → Word J → Prop) (D C R : ℕ) where
  n : ℕ
  css : CSS S (Word (Fin n))
  additive : css.Additive
  checks : Checks css T T
  block : Physical.Block checks D C R
  test : Check (I ⊕ J) S
  col : Spread test D
  row : Spread (trans test) D
  words : ∀ x ∈ X, ∀ y ∈ Y, test (both x y) ∈ css.words
  shifts : ∀ x ∈ X₀, ∀ y ∈ Y₀, test (both x y) ∈ css.shifts
  accepts : ∀ x y, test (both x y) ∈ css.shifts ↔ goal x y

end FTQC.Cone
end
end

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Branch
open Cube Check Scalar.Cube Clock.Triangle Suspension Suspension.Axis
open scoped Classical BigOperators
variable {D Z K J R : Type} [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
    [Fintype (Faces T)] [DecidableEq (Faces T)] [Field K] [CharP K 2] [Algebra Bit K]
    {Q : Letters (Option D)} {W : Family Q} [Fintype (Faces W)] [DecidableEq (Faces W)]
    [Fintype J] [DecidableEq J] [Fintype Z] [Fintype R]
    {r d : ℕ}
    (B : K ≃ₗ[Bit] Word (Fin d)) (e : Tops T ≃ Z) (h : Tops W ≃ R × Z)
    (U U' : Code T Unit K) (S : Code W Unit K) (V V' : Code W J K)


variable [∀ i, Fintype (P.Letter i)] [∀ i, Fintype (Q.Letter i)]
    {G J₀ : Type} [Fintype G] [Group G] [Group J₀] [Group J]
    {A : D → Type} [∀ i, Fintype (A i)] {b : Scalar.Book K Z G A}
    {m n n' : D → ℕ}
    (a : Motion b) {s : Finset K} {k : ℕ} (σ : R ≃ ↥s) {l : R → J₀}
    (H : Plan (nodes σ) l k k) (g : R → G) (nz : ∀ u, (σ u).val ≠ 0) (π : G →* J)
    [Finite K]

abbrev Positions (r d : ℕ) :=
  S.system.Data r d ⊕ V.system.Data (r+1) d ⊕ V'.system.Data (r+1) d

def words (J : Type) :=
  Fibre.allRows J (LinearMap.ker (U.system.upMap B 2))

def shifts (J : Type) :=
  Fibre.allRows J (LinearMap.range (U.system.upMap B 1))

def placed (p : Plain e U b (m+n)) (p' : Plain e U' b (m+n'))
    (Y : J → space b n 2) (Y' : J → space b n' 2)
    (z : Word (Rows U J 2 d)) (z' : Word (Rows U' J 2 d)) :=
  ∃ x : space b m 0, cob b m 0 x = 0 ∧
    ClassOf Y (decodeList B e U p J 2 z) x ∧ ClassOf Y' (decodeList B e U' p' J 2 z') x


/-- The joint construction, with a physical output block and a
single shear on all input words. The tests do not depend on the
logical content of a register. -/
theorem recognize
    (piv : Universal (matrix (nodes σ) H.pick H.u) (labels g) H.pick) (pos : 0 < k)
    (p : Plain e U b (m+n)) (p' : Plain e U' b (m+n'))
    (source : Source a σ H g nz h S m)
    (first : Target a σ H g nz π h V (m+n)) (second : Target a σ H g nz π h V' (m+n'))
    (Y : J → space b n 2) (Y' : J → space b n' 2)
    (hy : ∀ w j, a.act n 2 w (Y j) = Y (π w * j))
    (hy' : ∀ w j, a.act n' 2 w (Y' j) = Y' (π w * j))
    (cy : ∀ j, Scalar.Cube.δ (Y j).val = 0) (cy' : ∀ j, Scalar.Cube.δ (Y' j).val = 0)
    {L L₀ F radius q C D₀ R₀ : ℕ}
    (u : U.system.Thin L₀) (u' : U'.system.Thin L₀) (s₀ : S.system.Thin L)
    (v : V.system.Thin L) (v' : V'.system.Thin L)
    (src : Around B S 0 (L*d*fan Q) F radius)
    (fst : Around B V 1 (L*d*fan Q) F radius)
    (snd : Around B V' 1 (L*d*fan Q) F radius)
    (room : loss (L*d*fan Q) F * q ≤ radius)
    (dist : 2*R₀ ≤ q) (small : price (L*d*fan Q) F ≤ C)
    (size : Fintype.card (Positions S V V' 2 d) ≤ C*(q+1))
    (col : cap P * under (Option D) (L*d) ≤ D₀)
    (row : cap Q * (Fintype.card J * under D (L₀*d)) ≤ D₀)
    (degree : width (L*d*fan Q) ≤ D₀) :
    Nonempty (Cone.Recognizer (Rows U J 2 d) (Rows U' J 2 d) (Positions S V V' 2 d)
      (Positions S V V' 3 d ⊕ Positions S V V' 1 d)
      (words B U J) (shifts B U J) (words B U' J) (shifts B U' J)
      (placed B e U U' p p' Y Y') D₀ C R₀) := by
  obtain ⟨f,f',a₁,a₂,q₀⟩ := assemble a σ H g nz π B h S V V' source first second
    Y Y' hy hy' cy cy' s₀ v v' src fst snd room
  obtain ⟨c⟩ := Cone.present q₀.mid
  have blk := Cone.protect c (q₀.mono degree le_rfl le_rfl) dist small size
  choose i ai using edge_all B e h U V a σ H g nz π p first
  choose j aj using edge_all B e h U' V' a σ H g nz π p' second
  have x := insert_class B e h U V H.t (ai 1) (ai 2) (ai 3)
  have y := insert_class B e h U' V' H.t (aj 1) (aj 2) (aj 3)
  have l := edge_cost B e h U V H.t u v (ai 2)
  have l' := edge_cost B e h U' V' H.t u' v' (aj 2)
  have t := Cone.feed_cost (M:=i 2) (N:=j 2) (D:=D₀) (S.system.Data 2 d)
    (fun z => (l.1 z).trans (Nat.mul_le_mul_right _ col))
    (fun z => (l'.1 z).trans (Nat.mul_le_mul_right _ col))
    (fun z => (l.2 z).trans (Nat.mul_le_mul_right _ row))
    (fun z => (l'.2 z).trans (Nat.mul_le_mul_right _ row))
  refine ⟨⟨c.n,c.css,c.add,Cone.checks c,blk,_,t.1,t.2,?_,?_,?_⟩⟩
  · intro z hz z' hz'
    have g := x.1 z hz
    have g' := y.1 z' hz'
    rw [Cone.fed,c.words,LinearMap.mem_ker,together,Clock.Triangle.applied,map_zero,map_zero,
      add_zero,Cone.ordinary,eq_zero,eq_zero]
    exact ⟨rfl,g,g'⟩
  · intro z hz z' hz'
    obtain ⟨w,b₁⟩ := x.2 z hz
    obtain ⟨w',b₂⟩ := y.2 z' hz'
    rw [Cone.fed,c.shifts,together,Cone.inject_boundary]
    exact ⟨0,map_zero _,both w w',by rw [map_zero,zero_add,Cone.ordinary,b₁,b₂]⟩
  intro z z'
  rw [Cone.fed,c.shifts]
  exact simultaneous a σ H g nz π B h S V V' piv pos source first second
    Y Y' hy hy' a₁ a₂ _ _
    ((ai 2 z).trans (edge_display B e U H.t p z))
    ((aj 2 z').trans (edge_display B e U' H.t p' z'))

end FTQC.Recovery.Branch
end
end
