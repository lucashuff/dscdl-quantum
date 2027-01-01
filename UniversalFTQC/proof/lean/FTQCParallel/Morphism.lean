module

public import FTQCParallel.Cone
public import FTQCParallel.Copies

/-! # Physical maps between two cochain presentations

The locality condition is tested on the actual tops. Every nonzero
entry in binary coordinates then joins faces of one top, even when
the two coefficient spaces have different dimensions.
-/

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Branch
open Cube Cube.System Check Copies
open scoped Classical BigOperators
variable {D K Z J I : Type} [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
  [Fintype (Faces T)] [∀ i, Fintype (P.Letter i)]
  [Field K] [CharP K 2] [Algebra Bit K]
  {A V : Type} [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]
  {C : System T A K} {W : System T V K}
  {r s d L : ℕ}

def atFace (C : System T A K) (r d : ℕ) (f : Faces T) :=
  Finset.univ.filter fun i : C.Data r d => C.face i.1.val = f

omit [Fintype D] [Fintype (Faces T)] [(i : D) → Fintype (P.Letter i)] [CharP K 2]
  [Algebra Bit K] [DecidableEq A] in
theorem quantity (h : C.Thin L) (r d : ℕ) (f : Faces T) :
    (atFace C r d f).card ≤ L*d := by
  have e : (atFace C r d f).card ≤ ((C.labels f) ×ˢ (Finset.univ : Finset (Fin d))).card := by
    refine Finset.card_le_card_of_injOn (fun a => (a.1.val,a.2)) ?_ ?_
    · intro i hi
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩,
        Finset.mem_univ _⟩
    intro x _ y _ v
    exact Prod.ext (Subtype.ext (Prod.mk.inj v).1) (Prod.mk.inj v).2
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at e
  exact e.trans (Nat.mul_le_mul_right _ (h f))

variable (M : Check (C.Data r d) (W.Data s d))

def SameTop : Prop :=
  ∀ i j, M (Pi.single i 1) j ≠ 0 →
    ∃ y, Under (C.face i.1.val) y ∧ Under (W.face j.1.val) y

omit [Fintype D] [Fintype (Faces T)] [(i : D) → Fintype (P.Letter i)] [CharP K 2] [Algebra Bit K] in
theorem mirror (m : SameTop M) : SameTop (trans M) := by
  intro i j e
  rw [← pair_single (trans M (Pi.single i 1)) j,Check.paired,pair_comm,pair_single] at e
  obtain ⟨y,u,v⟩ := m j i e
  exact ⟨y,v,u⟩

omit [CharP K 2] [Algebra Bit K] in
theorem cost (h : W.Thin L) (m : SameTop M) : Spread M (L*d*fan P) := by
  intro x
  classical
  let a := Finset.univ.filter fun i => x i ≠ 0
  let b := fun i : C.Data r d => (near (C.face i.1.val)).biUnion (atFace W s d)
  have ub (i) : (b i).card ≤ L*d*fan P := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (fun f _ => quantity h s d f)).trans
    rw [Finset.sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (near_bound _)
  have inc : (Finset.univ.filter fun j => M x j ≠ 0) ⊆ a.biUnion b := by
    intro j hj
    have e := (Finset.mem_filter.mp hj).2
    rw [← pair_single (M x) j,pair_comm,← Check.paired,pair] at e
    obtain ⟨i,_,p⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
    have u := left_ne_zero_of_mul p
    obtain ⟨y,v,w⟩ := mirror M m j i u
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,right_ne_zero_of_mul p⟩,
      Finset.mem_biUnion.mpr ⟨_,neighbor w v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩⟩
  apply ((Finset.card_le_card inc).trans Finset.card_biUnion_le).trans
  apply (Finset.sum_le_sum (fun i _ => ub i)).trans
  rw [Finset.sum_const,smul_eq_mul,mul_comm]
  exact le_rfl


section
open Cube.Code
variable [DecidableEq (Faces T)] [Fintype I] [Fintype J]
   (B : K ≃ₗ[Bit] Word (Fin d)) (e : Tops T ≃ Z)
   (U : Code T I K) (V : Code T J K)

abbrev Display (D Z K I : Type) := I → Scalar.Cube.Data D Z K

def view (r : ℕ) : Word (U.system.Data r d) →ₗ[Bit] Display D Z K I :=
  ((showAll e U).restrictScalars Bit).comp (restore B U.system r)

omit [(i : D) → Fintype (P.Letter i)] in
theorem injective (r : ℕ) : Function.Injective (view B e U r) := by
  intro x y h
  have g : restore B U.system r x = restore B U.system r y := (faithful e U) h
  simpa only [show_restore] using congrArg (showGrade B U.system r) g

def Holds (r : ℕ) (X : Display D Z K I) : Prop :=
  ∃ x ∈ U.system.grade r, showAll e U x = X

omit [(i : D) → Fintype (P.Letter i)] in
theorem available (r : ℕ) (x : Word (U.system.Data r d)) : Holds e U r (view B e U r x) :=
  ⟨_,restored B U.system r x,rfl⟩

omit [(i : D) → Fintype (P.Letter i)] in
theorem encode {X : Display D Z K I} (h : Holds e U r X) :
    ∃ x, view B e U r x = X := by
  obtain ⟨x,g,rfl⟩ := h
  refine ⟨showGrade B U.system r x,?_⟩
  change showAll e U (restore B U.system r (showGrade B U.system r x)) = _
  rw [restore_show,U.system.whole _ g]

def delta (X : Display D Z K I) := fun i => Scalar.Cube.δ (X i)

omit [(i : D) → Fintype (P.Letter i)] in
theorem arrow (r : ℕ) (x) :
    view B e U (r+1) (U.system.upMap B r x) = delta (view B e U r x) := by
  funext i
  change showAll e U (restore B U.system (r+1) _) i = _
  rw [up_read,Copies.chain]
  rfl

variable (F : Display D Z K I →ₗ[K] Display D Z K J)

def Acts (r s : ℕ) (f : Check (U.system.Data r d) (V.system.Data s d)) :=
  ∀ x, view B e V s (f x) = F (view B e U r x)

omit [(i : D) → Fintype (P.Letter i)] in
theorem implement (h : ∀ X, Holds e U r X → Holds e V s (F X)) :
    ∃ f, Acts B e U V F r s f := by
  choose f a using (fun x => encode B e V (h _ (available B e U r x)))
  refine ⟨⟨⟨f,?_⟩,?_⟩,a⟩
  · intro x y
    apply injective B e V s
    rw [a,map_add,map_add,map_add,a,a]
  intro c x
  apply injective B e V s
  change view B e V s (f (c • x)) = view B e V s (c • f x)
  rw [a,map_smul (view B e U r),map_smul (view B e V s),a]
  exact map_smul (F.restrictScalars Bit) _ _

omit [(i : D) → Fintype (P.Letter i)] in
theorem natural (h : ∀ X, F (delta X) = delta (F X))
    {f g} (p : Acts B e U V F r s f) (q : Acts B e U V F (r+1) (s+1) g) (x) :
    g (U.system.upMap B r x) = V.system.upMap B s (f x) := by
  apply injective B e V (s+1)
  rw [q _,arrow,arrow,p _,h]

def Pointwise : Prop :=
  ∀ X z, (∀ i I t, X i I t z = 0) → ∀ j I t, F X j I t z = 0

omit [(i : D) → Fintype (P.Letter i)] in
theorem same (h : Pointwise F) {f} (a : Acts B e U V F r s f) : SameTop f := by
  intro i j n
  by_contra no
  let x : Word (U.system.Data r d) := Pi.single i 1
  let y := restore B V.system s (f x)
  let v := j.1.val.1
  have zero : V.load y v = 0 := by
    funext b k
    change column k (V.load y) v b () = 0
    rw [← back_all e V y k,Format.split_at]
    split
    · rename_i u
      change view B e V s (f x) k v.1 (Cube.bits v) (e (Format.unpeak T b)) = 0
      rw [a x]
      apply h
      intro z S t
      let p := Format.unpeak T b
      let w := T.tile.face S t p
      have m : w ≠ i.1.val.1 := by
        intro m
        apply no
        refine ⟨b,?_,u.2⟩
        change Under i.1.val.1 b
        rw [← m]
        have g := at_peak (T:=T) p S t
        rw [show peak T p = b from Format.peak_of u.1] at g
        exact g
      have g : U.load (restore B U.system r x) w = 0 := by
        apply (U.load_zero _ _).mpr
        intro l
        rw [restore,LinearMap.coe_mk,AddHom.coe_mk]
        split
        · rename_i a
          have o : (fun t => x (⟨⟨w,l⟩,a⟩,t)) = 0 := by
            funext t
            exact Pi.single_eq_of_ne (fun e => m (congrArg
              (fun a : U.system.Data r d => a.1.val.1) e)) _
          rw [o,map_zero]
        rfl
      change U.load (restore B U.system r x) (T.tile.face S t (e.symm (e p))) (peak T (e.symm (e p))) z = 0
      rw [Equiv.symm_apply_apply,g]
      rfl
    rfl
  have t := (V.load_zero y v).mp zero j.1.val.2
  have m : B (y j.1.val) j.2 = 0 := by rw [show y j.1.val = 0 from t,map_zero]; rfl
  change showGrade B V.system s (restore B V.system s (f x)) j = 0 at m
  rw [show_restore] at m
  exact n m


/-- The off-diagonal arrows have degree two before the shift of
the target by one. Keep the equality to the actual top map. -/
theorem squares (h : ∀ r X, Holds e U r X → Holds e V (r+2) (F X))
    (locality : Pointwise F) (chain : ∀ X, F (delta X) = delta (F X))
    (a : U.system.Thin L) (b : V.system.Thin L) :
    ∃ f : ∀ t : ℕ, Check (U.system.Data t d) (V.system.Data (t+2) d),
      (∀ t, Acts B e U V F t (t+2) (f t)) ∧
      Cone.Cross (U.system.upMap B 0) (U.system.upMap B 1)
        (U.system.upMap B 2) (U.system.upMap B 3)
        (V.system.upMap B 1) (V.system.upMap B 2)
        (V.system.upMap B 3) (V.system.upMap B 4)
        (f 0) (f 1) (f 2) (f 3) (L*d*fan P) := by
  choose f p using (fun t => implement B e U V F (h t))
  have small (t) := same B e U V F locality (p t)
  exact ⟨f,p,natural B e U V F chain (p 0) (p 1),natural B e U V F chain (p 1) (p 2),
    natural B e U V F chain (p 2) (p 3),cost _ b (small 1),cost _ a (mirror _ (small 1)),
    cost _ b (small 2),cost _ a (mirror _ (small 2))⟩

end

end FTQC.Recovery.Branch
end
end

@[expose] public section
noncomputable section
namespace FTQC.Cone
open Check Clock.Triangle
open scoped Classical BigOperators

variable {A B I J U V E G W Y B' U' V' W' Y' : Type}
  {P : Check E A} {H : Check A I} {M : Check I J} {Q : Check J G}
  {L : Check W B} {K : Check B U} {N : Check U V} {R : Check V Y}
  {L' : Check W' B'} {K' : Check B' U'} {N' : Check U' V'} {R' : Check V' Y'}
  {p : Check E B} {t : Check A U} {g : Check I V} {q : Check J Y}
  {p' : Check E B'} {t' : Check A U'} {g' : Check I V'} {q' : Check J Y'}
  {D : ℕ}

def tuple (f : Check I U) (h : Check I U') : Check I (U ⊕ U') where
  toFun x := both (f x) (h x)
  map_add' x y := by rw [both_add,map_add,map_add]
  map_smul' a x := by rw [map_smul,map_smul]; funext i; cases i <;> rfl

theorem ordinary (K : Check B U) (K' : Check B' U') (x y) :
    step K K' 0 (both x y) = both (K x) (K' y) := by rw [applied,LinearMap.zero_apply,add_zero]

theorem diagonal (a : ∀ z, g (H z) = N (t z)) (b : ∀ z, g' (H z) = N' (t' z)) (z) :
    tuple g g' (H z) = step N N' 0 (tuple t t' z) := by
  change both (g (H z)) (g' (H z)) = step N N' 0 (both _ _)
  rw [ordinary,a,b]

variable [Fintype I] [DecidableEq I] [Fintype U] [Fintype U']

omit [DecidableEq I] in
theorem side {f : Check I U} {f' : Check I U'} (a : Spread (f : Check I U) D) (b : Spread (f' : Check I U') D) :
    Spread (tuple f f') (D+D) := by
  intro x
  change weight (both (f x) (f' x)) ≤ _
  rw [mass,add_mul]
  exact Nat.add_le_add (a x) (b x)

theorem dual_side {f : Check I U} {f' : Check I U'} (a : Spread (trans (f : Check I U)) D) (b : Spread (trans (f' : Check I U')) D) :
    Spread (trans (tuple f f')) (D+D) := by
  intro w
  obtain ⟨x,y,rfl⟩ := obtain_pair w
  have h : trans (tuple f f') (both x y) = trans f x + trans f' y := by
    apply pair_ext
    intro z
    rw [Check.paired,add_pair,Check.paired,Check.paired]
    exact dot x _ y _
  rw [h,mass,add_mul,mul_add]
  have := weight_add (trans f x) (trans f' y)
  have := a x
  have := b y
  omega

variable [Fintype V] [Fintype V'] [Fintype A] [DecidableEq A]

theorem combine (a : Cross P H M Q L K N R p t g q D)
    (b : Cross P H M Q L' K' N' R' p' t' g' q' D) :
    Cross P H M Q (step L L' 0) (step K K' 0) (step N N' 0) (step R R' 0)
      (tuple p p') (tuple t t') (tuple g g') (tuple q q') (D+D) :=
  ⟨diagonal a.low b.low,diagonal a.mid b.mid,diagonal a.high b.high,
    side a.pre b.pre,dual_side a.preT b.preT,side a.post b.post,dual_side a.postT b.postT⟩

end FTQC.Cone
end
end

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Branch
open Cube Check Clock.Triangle
open scoped Classical BigOperators
variable {D K Z J I J' : Type} [DecidableEq D] [Fintype D] {P : Letters D} {T : Family P}
  [Fintype (Faces T)] [DecidableEq (Faces T)] [Field K] [CharP K 2] [Algebra Bit K]
  [Fintype I] [Fintype J] [Fintype J'] {d : ℕ}
  {B : K ≃ₗ[Bit] Word (Fin d)} {e : Tops T ≃ Z}
  {U : Code T I K} {V : Code T J K} {W : Code T J' K}
  {F : Display D Z K I →ₗ[K] Display D Z K J} {G : Display D Z K I →ₗ[K] Display D Z K J'}

/-- A single source for both families. The two target correction
cochains need not agree. -/
def ImageTest (e : Tops T ≃ Z) (U : Code T I K) (V : Code T J K) (W : Code T J' K)
    (F : Display D Z K I →ₗ[K] Display D Z K J) (G : Display D Z K I →ₗ[K] Display D Z K J')
    (z : Display D Z K J) (z' : Display D Z K J') :=
  ∃ X, Holds e U 1 X ∧ delta X = 0 ∧
    (∃ Y, Holds e V 2 Y ∧ z = F X + delta Y) ∧
    (∃ Y, Holds e W 2 Y ∧ z' = G X + delta Y)

theorem exact_image {f g} (a : Acts B e U V F 1 3 f) (b : Acts B e U W G 1 3 g) (z z') :
    both 0 (both z z') ∈ LinearMap.range
      (step (U.system.upMap B 1) (step (V.system.upMap B 2) (W.system.upMap B 2) 0)
        (Cone.tuple f g)) ↔
      ImageTest e U V W F G (view B e V 3 z) (view B e W 3 z') := by
  rw [Cone.inject_boundary]
  constructor
  · rintro ⟨x,h,w,k⟩
    obtain ⟨y,t,rfl⟩ := obtain_pair w
    rw [Cone.ordinary] at k
    refine ⟨_,available B e U 1 x,by rw [← arrow,h,map_zero],
      ⟨_,available B e V 2 y,?_⟩,⟨_,available B e W 2 t,?_⟩⟩
    · have p : z = f x + V.system.upMap B 2 y := funext fun i => congrFun k (.inl i)
      rw [p,map_add,a _,arrow]
    have p : z' = g x + W.system.upMap B 2 t := funext fun i => congrFun k (.inr i)
    rw [p,map_add,b _,arrow]
  rintro ⟨X,hX,dX,⟨Y,hY,dY⟩,⟨T,hT,dT⟩⟩
  obtain ⟨x,rfl⟩ := encode B e U hX
  obtain ⟨y,rfl⟩ := encode B e V hY
  obtain ⟨t,rfl⟩ := encode B e W hT
  refine ⟨x,(injective B e U 2) (by rw [arrow,dX,map_zero]),both y t,?_⟩
  rw [Cone.ordinary]
  change both z z' = both (f x) (g x) + both _ _
  rw [both_add]
  exact congrArg₂ both ((injective B e V 3) (by rw [map_add,a _,arrow,dY]))
    ((injective B e W 3) (by rw [map_add,b _,arrow,dT]))

end FTQC.Recovery.Branch
end
end
