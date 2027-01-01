module

public import FTQCParallel.Survivor

/-! # Using and returning the product memory

A Fourier read erases the entire temporary label after its interaction.
The same sign graph realizes every byproduct and every external mask.
-/

@[expose] public section
noncomputable section
namespace FTQC.Physical

open Compiler Matrix Ports
open scoped BigOperators Kronecker Classical

variable {I J K P L A B C E Z Z' : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype P] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq P] [DecidableEq L]
    [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]
    {m n k w l v D C₀ R : ℕ} {g : Bank m n}

theorem retarget {s : Frame n A} {t : Frame n B} {e : A ≃ B}
    (to₁ : Change g.cap s t (wire e)) (from₁ : Change g.cap t s (wire e.symm))
    (margin : g.Margin) {F : B → Bit} (h : g.Signs t k F) :
    g.Signs s k (fun a => F (e a)) := by
  refine to₁.adapt from₁ h margin ?_
  intro _
  refine ⟨1,?_⟩
  rw [one_smul]
  ext x y
  rw [wire_left,wire_mul_entry]
  simp [diagonal]

namespace Bay.Signs
variable {s : Bay I A D C₀ R} {t : Bay J B D C₀ R} {p : Bay K C D C₀ R}
  {F : Z → A → Bit} {U : Z → A × B → Bit}

theorem select (h : s.Signs k w F) (e : Z' → Z) :
    s.Signs k w (fun z => F (e z)) := by
  intro m n P E _ _ _ _ u f r
  exact (h u f r).map fun _ _ a z => a (e z)

theorem of_inside (h :
    ∀ {m n : ℕ} {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
      (u : Bay P E D C₀ R) (f : (I ⊕ P) ↪ Fin n), w + u.area ≤ n →
      Menu D C₀ R k (fun g : Bank m n => ∀ z,
        g.Signs ((s.pair u).frame f) k (fun x => F z x.1))) :
    s.Signs k w F := by
  intro m n P E _ _ _ _ u f r
  refine (h u f r).map ?_
  intro g _ a z
  have e : diagonal (fun x => sgn (F z x)) ⊗ₖ (1 : Mat E) =
      diagonal (fun x : A × E => sgn (F z x.1)) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases h : x = y <;> simp [diagonal,Matrix.one_apply,h]
  rw [e]
  exact a z

theorem plus {G : Z → A → Bit} (h : s.Signs k w F) (a : s.Signs l v G) :
    s.Signs (k+l) (w+v) (fun z x => F z x + G z x) := by
  apply of_inside
  intro m n P E _ _ _ _ u f r
  exact ((h.inside u f (by omega)).both (a.inside u f (by omega))).map
    fun _ e j z => (j.1 z).seq (j.2 z) e.margin

theorem permute (h : s.Signs k w F) (t : Bay J B D C₀ R) (e : I ≃ J) (a : B ≃ A)
    (eq : ∀ x y, t.flat x y = s.flat (x ∘ e) (a y)) :
    t.Signs k w (fun z x => F z (a x)) := by
  apply of_inside
  intro m n P E _ _ _ _ u f r
  let π := Equiv.sumCongr e (Equiv.refl P)
  let σ := Equiv.prodCongr a (Equiv.refl E)
  refine (h.inside (m:=m) u (relabel f π) r).map ?_
  intro g q j z
  obtain ⟨d,d'⟩ := (t.pair u).reshape (s.pair u) f π σ (by
    intro x y
    rw [flat_pair,flat_pair,eq]
    rfl) q.room
  exact retarget (g:=g) (e:=σ) (F:=fun x : A × E => F z x.1) d d' q.margin (j z)

theorem flip (h : (s.pair t).Signs k w U) :
    (t.pair s).Signs k w (fun z x => U z (x.2,x.1)) :=
  h.permute (t.pair s) (Equiv.sumComm _ _) (Equiv.prodComm _ _)
    (by intro x y; rw [flat_pair,flat_pair,mul_comm]; rfl)

theorem widen (h : s.Signs k w F) (t : Bay J B D C₀ R) :
    (s.pair t).Signs k (w+t.area) (fun z x => F z x.1) := by
  apply of_inside
  intro m n P E _ _ _ _ u f r
  let e := (Equiv.sumAssoc I J P).symm
  let a := Equiv.prodAssoc A B E
  refine (h.inside (m:=m) (t.pair u) (relabel f e) (by rw [area_pair]; omega)).map ?_
  intro g q j z
  obtain ⟨d,d'⟩ := ((s.pair t).pair u).reshape (s.pair (t.pair u)) f e a (by
    intro x y
    rw [flat_pair,flat_pair,flat_pair,flat_pair,mul_assoc]
    rfl) q.room
  exact retarget (g:=g) (e:=a) (F:=fun x : A × B × E => F z x.1) d d' q.margin (j z)

theorem moveBack {H : Z → A × B → Bit} (h : (s.pair t).Signs k w H) (p : Bay K C D C₀ R) :
    (t.pair (p.pair s)).Signs k (w+p.area) (fun z x => H z (x.2.2,x.1)) := by
  let e : (I ⊕ J) ⊕ K ≃ J ⊕ K ⊕ I := (Equiv.sumAssoc _ _ _).trans (Equiv.sumComm _ _)
    |>.trans (Equiv.sumAssoc _ _ _)
  let a : B × C × A ≃ (A × B) × C := (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _)
    |>.trans (Equiv.prodAssoc _ _ _).symm
  have h' : ((s.pair t).pair p).Signs k (w+p.area) (fun z x => H z x.1) := widen h p
  have eq : ∀ x y, (t.pair (p.pair s)).flat x y = ((s.pair t).pair p).flat (x ∘ e) (a y) := by
    intro x y
    rw [flat_pair,flat_pair,flat_pair,flat_pair,← mul_assoc,mul_comm _ (s.flat _ _),mul_assoc (s.flat _ _)]
    rfl
  exact @permute ((I ⊕ J) ⊕ K) (J ⊕ K ⊕ I) ((A × B) × C) (B × C × A)
    Z _ _ _ _ _ _ _ _ k (w+p.area) D C₀ R ((s.pair t).pair p)
    (fun z x => H z x.1) (@h') (t.pair (p.pair s)) e a eq

end Bay.Signs


namespace Test

theorem returned (F : A → Word L) (H : Word L × A → Bit) (z : Word L) :
    (diagonal fun a => sgn (FTQC.pair z (F a))) *
      (CSS.measure true (Equiv.refl (Word L × A)) z *
        ((diagonal fun x => sgn (H x)) * wire fun a => (F a,a))) =
      amp (Fintype.card (Word L)) • (diagonal fun a => sgn (H (F a,a))) := by
  have e : (diagonal fun x => sgn (H x)) * wire (fun a => (F a,a)) =
      wire (fun a => (F a,a)) * diagonal (fun a => sgn (H (F a,a))) := by
    ext x a
    rw [diagonal_mul,mul_diagonal]
    by_cases h : x = (F a,a) <;> simp [wire,h]
  have k := erase_label F id z (fun a => FTQC.pair z (F a)) (fun _ => rfl)
  have i : wire (id : A → A) = 1 := by ext; simp [wire,Matrix.one_apply]
  have r : wire (Equiv.refl (Word L × A)) = 1 := by
    ext x y
    by_cases h : x = y <;> simp [wire,Matrix.one_apply,h]
  rw [i] at k
  simp only [← Matrix.mul_assoc,id_eq] at k
  simp only [e,CSS.measure,CSS.basis,↓reduceIte,r,Matrix.mul_one,← Matrix.mul_assoc]
  rw [k,Matrix.smul_mul,Matrix.one_mul]

theorem contract {j : ℕ} {s : Frame n A} {t : Frame n (Word L × A)}
    (F : A → Word L) (H : Word L × A → Bit) (m : g.Margin)
    (prep : g.Lift s t k (wire fun a => (F a,a)))
    (gate : g.Signs t j H)
    (erase : g.Paths t s 1 (CSS.measure true (Equiv.refl _)))
    (corr : ∀ z, g.Signs s l (fun a => FTQC.pair z (F a))) :
    g.Signs s (k+j+1+l) (fun a => H (F a,a)) := by
  have stage : g.Paths s s (k+j+1) (fun z : Word L =>
      CSS.measure true (Equiv.refl (Word L × A)) z *
        ((diagonal fun x => sgn (H x)) * wire fun a => (F a,a))) :=
    Bank.Paths.bind (prep.seq gate m) (W:=fun _ => CSS.measure true (Equiv.refl _))
      (fun _ => erase) m (fun _ _ => ⟨1,(one_smul _ _).symm⟩)
  exact Bank.Paths.bind stage
    (W:=fun z (_ : Unit) => diagonal fun a => sgn (FTQC.pair z (F a)))
    corr m (fun z _ => ⟨_,returned F H z⟩)

end Test

namespace Bay.Computes
variable {s : Bay I A D C₀ R} {t : Bay J B D C₀ R} {y : WordBlock K L D C₀ R}
    {F : A → Word L}

theorem widen (h : s.Computes y k w F) (t : Bay J B D C₀ R) :
    (s.pair t).Computes y k (w+t.area) (fun x => F x.1) := by
  intro m n P E _ _ _ _ u f r
  let e := (Equiv.sumAssoc I J P).symm
  let a := Equiv.prodAssoc A B E
  let π := Equiv.sumCongr (Equiv.refl K) e
  let σ := Equiv.prodCongr (Equiv.refl (Word L)) a
  refine (h (m:=m) (t.pair u) (relabel f π) (by rw [area_pair]; omega)).map ?_
  intro g q j
  have to₁ := (((s.pair t).pair u).reshape (s.pair (t.pair u)) (tailSites f) e a (by
    intro x z
    rw [flat_pair,flat_pair,flat_pair,flat_pair,mul_assoc]
    rfl) q.room).1
  have from₁ := ((y.bay.pair ((s.pair t).pair u)).reshape (y.bay.pair (s.pair (t.pair u))) f π σ (by
    intro x z
    rw [flat_pair,flat_pair,flat_pair,flat_pair,flat_pair,flat_pair,mul_assoc (s.flat _ _)]
    rfl) q.room).2
  exact to₁.adapt from₁ j q.margin (fun _ => ⟨1,by rw [one_smul,wire_mul,wire_mul]; rfl⟩)


abbrev price (D k j l : ℕ) := k+j+4*D+l+1
abbrev workspace (w w' v a b : ℕ) := w+w'+v+a+b

theorem around {j w' : ℕ} {G : Z → Word L × A → Bit}
    (h : s.Computes y k w F) (act : (y.bay.pair s).Signs j w' G)
    (fix : s.Signs l v (fun z => fun a => FTQC.pair z (F a))) :
    s.Signs (price D k j l) (workspace w w' v s.area y.area) (fun z a => G z (F a,a)) := by
  apply Signs.of_inside
  intro m n P E _ _ _ _ u f r
  unfold workspace WordBlock.area at r
  obtain ⟨e,he⟩ := extendSites (S:=K) f (by rw [Fintype.card_sum]; unfold area at r; omega)
  have a := h (m:=m) u e (by omega)
  have b := Signs.head (m:=m) act u e (by omega)
  have c := y.read (m:=m) (s.pair u) e (by rw [area_pair]; omega)
  have d := Signs.inside (m:=m) fix u f (by omega)
  refine ((((a.both b).both c).both d).more (Nat.le_add_right _ 1)).map ?_
  intro bank q p z
  have prep := p.1.1.1
  have read := p.1.2 true
  rw [he] at prep read
  have post := Test.contract (g:=bank) (fun x : A × E => F x.1) (fun x => G z (x.1,x.2.1))
    q.margin prep (p.1.1.2 z) read p.2
  exact Bank.Lift.weaken post (by unfold price; omega)


abbrev total (w w' v a b c : ℕ) := workspace (w+b) (w'+a) (v+b) (a+b) c

theorem triangle {j w' : ℕ} {G : Z → B × Word L → Bit}
    (h : s.Computes y k w F) (act : (t.pair y.bay).Signs j w' G)
    (fix : s.Signs l v (fun z => fun a => FTQC.pair z (F a))) :
    (t.pair s).Signs (price D k j l) (total w w' v s.area t.area y.area)
      (fun z a => G z (a.1,F a.2)) := by
  have a : (s.pair t).Computes y k (w+t.area) (fun x => F x.1) := widen h t
  have b : (y.bay.pair (s.pair t)).Signs j (w'+s.area)
      (fun z x => G z (x.2.2,x.1)) := Signs.moveBack act s
  have c : (s.pair t).Signs l (v+t.area) (fun z a => FTQC.pair z (F a.1)) :=
    Signs.widen fix t
  have result : (s.pair t).Signs (price D k j l)
      (workspace (w+t.area) (w'+s.area) (v+t.area) (s.pair t).area y.area)
      (fun z x => G z (x.2,F x.1)) :=
    around (s:=s.pair t) (y:=y) (F:=fun x => F x.1)
      (G:=fun z x => G z (x.2.2,x.1)) a b c
  rw [area_pair] at result
  exact @Signs.flip I J A B Z _ _ _ _ _ _ _ _ (price D k j l) (total w w' v s.area t.area y.area)
    D C₀ R s t (fun z x => G z (x.2,F x.1)) (@result)

end Bay.Computes

end FTQC.Physical
end
end

@[expose] public section
noncomputable section
namespace FTQC.Walking.Setting
open Geometry Geometry.Walk Lines Recovery Chambers Physical Scalar Scalar.Cube
open scoped Classical BigOperators
attribute [local instance] finite binary dirFin labelFin faceFin

variable {M ν : ℕ} {B : Base 5 2 M ν} {p : B.Stationary}
    {K : Type} [Field K] [CharP K 2] (s : Setting p K) (e g : ℕ)
    [Algebra Bit K] [NeZero e] [NeZero g]
    [∀ i, Fintype (B.model.Letter i)] [Fintype (p.Labels e g)]
    [∀ i, Nonempty (Letters B i)] {d : ℕ} (F : K ≃ₗ[Bit] Word (Fin d))


namespace Assembly
open Compiler Matrix
variable {s e g F} [Fintype (Fixed p)] [Fintype (H p e g)] {large : 18 ≤ ν}
    {I : Finset (Fin 4)} [Fintype (s.Tests large I)]
    {cut : Module.Dual Bit K} {D C R u : ℕ} (b : s.Assembly e g large I F cut D C R u)


abbrev argument := Word (Fin b.input.n)
abbrev capFee (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D : ℕ) :=
  4*D+l₃ (c₀ B) (r₀ s large I d)+1

abbrev pairFee (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D : ℕ) :=
  4*D+l₂ (c₀ B) (r₀ s large I d)+1

abbrev squareFee (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D : ℕ) :=
  4*D+l₁ (c₀ B) (r₀ s large I d)+1

abbrev writing := b.input.block.bay
abbrev closing := b.target.block.bay
abbrev joint := b.writing.pair b.closing
abbrev three := b.writing.pair b.inputsBay
abbrev over (x : b.argument × b.argument × b.argument) := b.pairWith (x.1,b.value x.2)
abbrev twice (x : b.argument × b.argument) := b.pairWith (x.1,b.value (x.2,x.2))

def recovery (v : Word (Fin b.target.n)) : Module.Dual Bit (s.Sections e g 16) where
  toFun z := FTQC.pair v (b.target.names.toWord z)
  map_add' z w := by rw [map_add,pair_add]
  map_smul' i z := by rw [map_smul,pair_comm,pair_smul,pair_comm]; rfl

theorem afterPair : b.inputsBay.Signs (pairFee s large I d D) b.inputsBay.area
    (fun z => fun x => FTQC.pair z (b.value x)) :=
  Bay.Signs.select b.coupling b.recovery

theorem afterSquare : b.writing.Signs (squareFee s large I d D) b.writing.area
    (fun z => fun x => FTQC.pair z (b.value (x,x))) :=
  Bay.Signs.select b.square b.recovery


open Bay.Computes

abbrev tridepth (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D : ℕ) :=
  Bay.Computes.price D (duration s large I d D) (capFee s large I d D) (pairFee s large I d D)

abbrev bidepth (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D : ℕ) :=
  Bay.Computes.price D (duration s large I d D) (capFee s large I d D) (squareFee s large I d D)

abbrev triArea :=
  Bay.Computes.total b.supplyArea b.joint.area b.inputsBay.area b.inputsBay.area b.writing.area b.closing.area

abbrev biArea :=
  Bay.Computes.total b.planeArea b.joint.area b.writing.area b.writing.area b.writing.area b.closing.area

variable [Fintype K] [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions]
    (big : 8 * Grid.Scale.mixing 5 ≤ M) (small : R < Fintype.card (H p e g))

include big small in
theorem triple : b.three.Signs (tridepth s large I d D) b.triArea
    (fun f : Module.Dual Bit (s.Sections e g 24) => fun x => f (b.over x)) :=
  @triangle (DualSites s e g large I d) (Sites s e g large I d) (s.Last e g large I 16 d)
    (Fin b.target.n) (b.argument × b.argument) b.argument (Module.Dual Bit (s.Sections e g 24))
    _ _ _ _ _ _ _ _ _ _ _ _ (duration s large I d D) b.supplyArea (pairFee s large I d D)
    b.inputsBay.area D C R b.inputsBay b.writing b.target.block b.value
    (capFee s large I d D) b.joint.area (fun f x => f (b.pairWith x))
    (b.keepProduct big small) b.finishing b.afterPair

include big small in
theorem mixed : b.inputsBay.Signs (bidepth s large I d D) b.biArea
    (fun f : Module.Dual Bit (s.Sections e g 24) => fun x => f (b.twice x)) :=
  @triangle (Sites s e g large I d) (Sites s e g large I d) (s.Last e g large I 16 d)
    (Fin b.target.n) b.argument b.argument (Module.Dual Bit (s.Sections e g 24))
    _ _ _ _ _ _ _ _ _ _ _ _ (duration s large I d D) b.planeArea (squareFee s large I d D)
    b.writing.area D C R b.writing b.writing b.target.block (fun x => b.value (x,x))
    (capFee s large I d D) b.joint.area (fun f x => f (b.pairWith x))
    (b.keepSquare big small) b.finishing b.afterSquare

end Assembly

end FTQC.Walking.Setting
end
end

@[expose] public section
noncomputable section
namespace FTQC.Physical

open Compiler Matrix Ports
open scoped BigOperators Kronecker Classical

variable {I J L M A B C E Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype M]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq M]
    [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]
    {k w D C₀ R : ℕ}

namespace Bay
variable {s : Bay I A D C₀ R} {t : Bay I B D C₀ R}
    {p : Bay J C D C₀ R} {q : Bay J E D C₀ R}
    {U : A → B → Prop} {V : C → E → Prop}

/-- The small encoding sits in the large one and every contributing
logical column obeys the relation. -/
def Within (s : Bay I A D C₀ R) (t : Bay I B D C₀ R) (U : A → B → Prop) : Prop :=
  ∃ N : Op A B, s.flat * N = t.flat ∧ ∀ a b, N a b ≠ 0 → U a b

omit [Fintype A] in
theorem flat_iso (s : Bay I A D C₀ R) : s.flatᴴ * s.flat = 1 :=
  iso_mul s.css.encode_isometry s.iso

theorem Within.refl (s : Bay I A D C₀ R) : s.Within s Eq := by
  refine ⟨1,Matrix.mul_one _,?_⟩
  intro a b h
  by_contra e
  exact h (Matrix.one_apply_ne e)

omit [Fintype B] [Fintype E] in
theorem Within.pair (a : s.Within t U) (b : p.Within q V) :
    (s.pair p).Within (t.pair q) (fun x y => U x.1 y.1 ∧ V x.2 y.2) := by
  obtain ⟨N,h,hN⟩ := a
  obtain ⟨P,g,hP⟩ := b
  refine ⟨N ⊗ₖ P,?_,fun x y hx => ⟨hN _ _ (left_ne_zero_of_mul hx),
    hP _ _ (right_ne_zero_of_mul hx)⟩⟩
  ext z y
  rw [Matrix.mul_apply,Fintype.sum_prod_type,flat_pair,← h,← g,Matrix.mul_apply,Matrix.mul_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [flat_pair,kronecker_apply]
  exact mul_mul_mul_comm _ _ _ _

theorem Within.transfer (a : s.Within t U) {F : Z → A → Bit} {G : Z → B → Bit}
    (act : s.Signs k w F) (h : ∀ z i j, U i j → F z i = G z j) :
    t.Signs k w G := by
  obtain ⟨N,p,r⟩ := a
  have e : Nᴴ * N = 1 := by
    have j := t.flat_iso
    rw [← p,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Nᴴ,s.flat_iso,Matrix.mul_one] at j
    exact j
  have sub : (s.sub N e).Signs k w G := by
    apply Family.sub (M:=N) act e
    intro z
    ext i j
    rw [diagonal_mul,mul_diagonal]
    by_cases u : N i j = 0
    · simp [u]
    rw [h z i j (r i j u),mul_comm]
  have eq : ∀ x y, t.flat x y = (s.sub N e).flat (x ∘ Equiv.refl I) (Equiv.refl B y) := by
    intro x y
    rw [← p,flat,Matrix.mul_assoc]
    rfl
  exact @Signs.permute I I B B Z _ _ _ _ _ _ _ _ k w D C₀ R (s.sub N e) G
    (@sub) t (Equiv.refl _) (Equiv.refl _) eq

end Bay


namespace WordBlock
variable (s : WordBlock I L D C₀ R) (t : WordBlock I M D C₀ R)

/-- The criterion uses only the two code inclusions. It applies to both
restriction of words and enlargement of the forgotten subspace. -/
theorem within {U : Word L → Word M → Prop} (words : t.code.words ≤ s.code.words)
    (shifts : s.code.shifts ≤ t.code.shifts)
    (meet : ∀ i j, s.code.rep i + t.code.rep j ∈ t.code.shifts → U i j) :
    s.bay.Within t.bay U := by
  let N : Op (Word L) (Word M) := Matrix.of fun i j => s.code.norm⁻¹ * t.code.encode (s.code.rep i) j
  have nz : s.code.norm ≠ 0 := by
    intro e
    have a := s.code.norm_sq
    simp [e] at a
  refine ⟨N,?_,?_⟩
  · rw [s.flat,t.flat]
    ext x j
    rw [Matrix.mul_apply]
    by_cases h : x ∈ s.code.words
    · rw [Finset.sum_eq_single (s.code.classOf x)]
      · have e := shifts (s.code.rep_class h)
        have a := t.code.encode_shift _ e x j
        rw [← add_assoc,twiceWord,zero_add] at a
        rw [show s.code.encode x (s.code.classOf x) = s.code.norm from
          ite_eq_left (s.code.rep_class h)]
        change s.code.norm * (s.code.norm⁻¹ * t.code.encode _ _) = _
        rw [a,← mul_assoc,mul_inv_cancel₀ nz,one_mul]
      · intro i _ ne
        have e : x + s.code.rep i ∉ s.code.shifts := fun j => ne (s.code.class_eq j).symm
        simp [CSS.encode,e]
      simp
    have a (i) : x + s.code.rep i ∉ s.code.shifts := fun e =>
      h ((s.code.words.add_mem_iff_left (s.code.word i)).mp (s.code.sub e))
    have b : x + t.code.rep j ∉ t.code.shifts := fun e =>
      h (words ((t.code.words.add_mem_iff_left (t.code.word j)).mp (t.code.sub e)))
    simp [CSS.encode,a,b]
  intro i j h
  apply meet i j
  by_contra e
  simp [N,CSS.encode,e] at h

end WordBlock

end FTQC.Physical
end
end


@[expose] public section
noncomputable section
namespace FTQC.Physical

open Compiler Matrix Ports
open scoped BigOperators Kronecker Classical

variable {I J L M A B C E Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype M]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq M]
    [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]
    {k w D C₀ R : ℕ}

namespace WordBlock
variable {s : WordBlock I L D C₀ R} {t : WordBlock I M D C₀ R}

/-- Recover the old binary label on a restriction which has changed
only the space of words. -/
def includeLabel (s : WordBlock I L D C₀ R) (t : WordBlock I M D C₀ R)
    (words : t.code.words ≤ s.code.words) (shifts : t.code.shifts = s.code.shifts) :
    Check M L where
  toFun x := s.code.classOf (t.code.rep x)
  map_add' x y := by
    have h := t.add x y
    rw [shifts] at h
    have a := s.add.class_shift h
    rw [s.add.class_add (words (t.code.word _))
      (s.code.words.add_mem (words (t.code.word _)) (words (t.code.word _))),
      s.add.class_add (words (t.code.word _)) (words (t.code.word _))] at a
    exact add_right_cancel (a.trans (twiceWord _).symm)
  map_smul' a x := by
    rcases (by decide : ∀ z : Bit, z = 0 ∨ z = 1) a with rfl|rfl
    · have h := t.add.zero
      rw [shifts] at h
      simp [s.add.class_shift h]
    simp

theorem include_class (words : t.code.words ≤ s.code.words) (shifts : t.code.shifts = s.code.shifts)
    {x} (h : x ∈ t.code.words) :
    includeLabel s t words shifts (t.code.classOf x) = s.code.classOf x := by
  have a := t.code.rep_class h
  rw [shifts] at a
  have e := s.add.class_shift a
  rw [s.add.class_add (words h) (words (t.code.word _))] at e
  exact (add_right_cancel (e.trans (twiceWord _).symm)).symm

theorem contained (words : t.code.words ≤ s.code.words) (shifts : t.code.shifts = s.code.shifts) :
    s.bay.Within t.bay (fun i j => i = includeLabel s t words shifts j) := by
  refine s.within t words shifts.ge ?_
  intro i j h
  rw [shifts,add_comm] at h
  exact (s.code.class_eq h).symm

end WordBlock

end FTQC.Physical
end
end

@[expose] public section
noncomputable section
namespace FTQC.Physical.FieldPlane
variable {L M : Type}
open Scalar
variable {K H : Type} [Field K] [CharP K 2] [Algebra Bit K] [Fintype H] [DecidableEq H]
    (cut : Module.Dual Bit K)

def frob (H : Type) : (H → K) →ₗ[Bit] (H → K) where
  toFun x i := x i * x i + x i
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    rw [add_mul,mul_add,mul_add,mul_comm (y i) (x i)]
    linear_combination CharTwo.add_self_eq_zero (x i*y i)
  map_smul' a x := by
    rcases (by decide : ∀ z : Bit, z = 0 ∨ z = 1) a with rfl|rfl <;> simp
    rfl

def inner (H : Type) [Fintype H] : (H → K) →ₗ[Bit] (H → K) →ₗ[Bit] Bit where
  toFun x := {
    toFun := fun y => ∑ i, cut (x i * y i)
    map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro a y
      rcases (by decide : ∀ z : Bit, z = 0 ∨ z = 1) a with rfl|rfl <;> simp }
  map_add' x y := by ext z; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    ext z
    rcases (by decide : ∀ z : Bit, z = 0 ∨ z = 1) a with rfl|rfl <;> simp

def contract (U : Word L →ₗ[Bit] (H → K)) (V : Word M →ₗ[Bit] (H → K)) :
    Word L →ₗ[Bit] Word M →ₗ[Bit] Bit where
  toFun x := (inner cut H (U x)).comp V
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp

variable (E₀ : Word L →ₗ[Bit] (H → K)) (one : cut 1 = 1) (onto : Function.Surjective E₀)

def Binary (x : H → K) : Prop := ∀ i, x i = 0 ∨ x i = 1

include one onto in
omit [DecidableEq H] in
theorem tested (x : Word L) :
    (∀ y, contract cut ((frob H).comp E₀) E₀ x y = 0) ↔ Binary (E₀ x) := by
  rw [Binary,← Plane.test cut one (E₀ x)]
  constructor
  · intro h y
    obtain ⟨v,rfl⟩ := onto y
    exact h v
  exact fun h y => h (E₀ y)

include one onto in
omit [CharP K 2] in
theorem seen (f : H → K) : (∀ y, inner cut H f (E₀ y) = 0) ↔ f = 0 := by
  constructor
  · intro h
    funext i
    change f i = 0
    by_contra e
    obtain ⟨w,hw⟩ := onto (Pi.single i (f i)⁻¹)
    have j := h w
    rw [hw] at j
    change (∑ a, cut (f a * (Pi.single i (f i)⁻¹ : H → K) a)) = 0 at j
    rw [Finset.sum_eq_single i] at j
    · rw [Pi.single_eq_same,mul_inv_cancel₀ e,one] at j
      exact one_ne_zero j
    · intro a _ ha
      simp [Pi.single_eq_of_ne ha]
    simp
  intro h y
  rw [h,map_zero]
  rfl

def lowered (V : Word M →ₗ[Bit] (H → K)) : Check M H where
  toFun x i := cut (V x i)
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp

include one in
omit [CharP K 2] [Fintype H] [DecidableEq H] in
theorem recover {x : H → K} (h : Binary x) (i : H) : x i = algebraMap Bit K (cut (x i)) := by
  rcases h i with e|e <;> simp [e,one]

include one in
omit [CharP K 2] in
theorem back (b : Bit) : cut (algebraMap Bit K b) = b := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,one,smul_eq_mul,mul_one]


open WordBlock

variable {I : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Fintype M] [DecidableEq M] {D C R k w j r a v : ℕ}
  {s : WordBlock I L D C R} {t : WordBlock I M D C R}

structure Shows (s : WordBlock I L D C R) (E : Word L →ₗ[Bit] (H → K))
    (p : WordBlock I H D C R) : Prop where
  room : p.area = s.area
  words : ∀ x, x ∈ p.code.words ↔ x ∈ s.code.words ∧ Binary (E (s.code.classOf x))
  shifts : ∀ x, x ∈ p.code.shifts ↔ x ∈ s.code.words ∧ E (s.code.classOf x) = 0
  value : ∀ x ∈ p.code.words, ∀ i, E (s.code.classOf x) i = algebraMap Bit K (p.code.classOf x i)

variable {E₀}

omit [CharP K 2] in
theorem Shows.inside {p : WordBlock I H D C R} (e : Shows s E₀ p) :
    s.bay.Within p.bay (fun x y => ∀ i, E₀ x i = algebraMap Bit K (y i)) := by
  have incl : p.code.words ≤ s.code.words := fun x h => ((e.words x).mp h).1
  refine s.within p incl (fun x h => (e.shifts x).mpr ⟨s.code.sub h,?_⟩) ?_
  · rw [s.add.class_shift h,map_zero]
  intro i j h
  have mem := (p.code.words.add_mem_iff_left (p.code.word j)).mp (p.code.sub h)
  have a := e.value _ mem
  rw [CSS.Additive.class_rep,p.code.class_eq h] at a
  exact a

def planeDepth (D k j a : ℕ) := testPrice D (testPrice D k k j) k a
def planeSpace (w r v : ℕ) := testSpace (testSpace w w r) w v

def liftWord (K : Type) [Field K] [Algebra Bit K] (x : Word H) : H → K :=
  fun i => algebraMap Bit K (x i)

omit [CharP K 2] [Fintype H] [DecidableEq H] in
theorem lifted (x : Word H) : Binary (liftWord K x) := by
  intro i
  rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (x i) with h|h <;> simp [liftWord,h]

include one onto in
theorem prepare (available : s.Available k w)
    (test : (s.bay.pair s.bay).Signs j r
      (fun _ : Unit => fun z => contract cut ((frob H).comp E₀) E₀ z.2 z.1))
    (prod : (s.bay.pair s.bay).Signs a v
      (fun _ : Unit => fun z => contract cut E₀ E₀ z.2 z.1)) :
    ∃ p : WordBlock I H D C R, Shows s E₀ p ∧
      p.Available (planeDepth D k j a) (planeSpace w r v) := by
  obtain ⟨m,t,room,av,rep,shift⟩ := impose (contract cut ((frob H).comp E₀) E₀)
    available available test
  have desc (x) : x ∈ t.code.words ↔ x ∈ s.code.words ∧ Binary (E₀ (s.code.classOf x)) := by
    rw [rep,tested cut E₀ one onto]
  have sub : t.code.words ≤ s.code.words := fun x h => ((desc _).mp h).1
  let V := E₀.comp (includeLabel s t sub shift)
  have agree {x} (h : x ∈ t.code.words) : V (t.code.classOf x) = E₀ (s.code.classOf x) :=
    congrArg E₀ (include_class sub shift h)
  have binary (x) : Binary (V x) := by
    have h := (desc _).mp (t.code.word x)
    have i := agree (t.code.word x)
    rw [CSS.Additive.class_rep] at i
    rw [i]
    exact h.2
  have all : Function.Surjective (lowered cut V) := by
    intro y
    obtain ⟨x,h⟩ := onto (liftWord K y)
    have hx : s.code.rep x ∈ t.code.words := (desc _).mpr
      ⟨s.code.word x,by rw [CSS.Additive.class_rep,h]; exact lifted y⟩
    refine ⟨t.code.classOf (s.code.rep x),?_⟩
    funext i
    change cut (V _ i) = _
    rw [agree hx,CSS.Additive.class_rep,h]
    exact back cut one _
  have separate (x) : lowered cut V x = 0 ↔ V x = 0 := by
    constructor
    · intro h
      funext i
      have hi : cut (V x i) = 0 := congrFun h i
      rw [recover cut one (binary x) i,hi,map_zero]; rfl
    intro h
    funext i
    change cut (V x i) = 0
    rw [h,Pi.zero_apply,map_zero]
  have sign : (s.bay.pair t.bay).Signs a v (fun _ : Unit => fun z => contract cut V E₀ z.2 z.1) := by
    have inc := (Bay.Within.refl s.bay).pair (contained sub shift)
    refine @Bay.Within.transfer (I ⊕ I) (Word L × Word L) (Word L × Word (Fin m))
      Unit _ _ _ _ _ _ a v D C R (s.bay.pair s.bay) (s.bay.pair t.bay) _ inc
      (fun _ z => contract cut E₀ E₀ z.2 z.1)
      (fun _ z => contract cut V E₀ z.2 z.1) (@prod) ?_
    rintro _ ⟨i,j⟩ ⟨l,u⟩ ⟨hi,hj⟩
    change i = l at hi
    change j = includeLabel s t sub shift u at hj
    subst i j
    rfl
  obtain ⟨p,area,ready,words,shifts,read⟩ := display (contract cut V E₀)
    av available (lowered cut V) all
    (fun x => (seen cut E₀ one onto (V x)).trans (separate x).symm) sign
  refine ⟨p,⟨area.trans room,fun x => by rw [words,desc],?_,?_⟩,ready⟩
  · intro x
    rw [shifts,separate]
    constructor
    · rintro ⟨h,j⟩
      exact ⟨sub h,(agree h).symm.trans j⟩
    rintro ⟨h,j⟩
    have hx : x ∈ t.code.words := (desc _).mpr ⟨h,by rw [j]; exact fun i => Or.inl rfl⟩
    exact ⟨hx,(agree hx).trans j⟩
  intro x hx i
  rw [words] at hx
  rw [read x hx,← agree hx]
  exact recover cut one (binary _) i



end FTQC.Physical.FieldPlane
end
end

@[expose] public section
noncomputable section
namespace FTQC.Walking.Setting
open Geometry Geometry.Walk Lines Recovery Chambers Physical Scalar Scalar.Cube
open scoped Classical BigOperators
attribute [local instance] finite binary dirFin labelFin faceFin

variable {M ν : ℕ} {B : Base 5 2 M ν} {p : B.Stationary}
    {K : Type} [Field K] [CharP K 2] (s : Setting p K) (e g : ℕ)
    [Algebra Bit K] [NeZero e] [NeZero g]
    [∀ i, Fintype (B.model.Letter i)] [Fintype (p.Labels e g)]
    [∀ i, Nonempty (Letters B i)] {d : ℕ} (F : K ≃ₗ[Bit] Word (Fin d))


namespace Assembly
open Compiler Matrix
variable {s e g F} [Fintype (Fixed p)] [Fintype (H p e g)] {large : 18 ≤ ν}
    {I : Finset (Fin 4)} [Fintype (s.Tests large I)]
    {cut : Module.Dual Bit K} {D C R u : ℕ} (b : s.Assembly e g large I F cut D C R u)


open FieldPlane
variable (z : Tops p)

def atInput : b.argument →ₗ[Bit] (H p e g → K) where
  toFun x i := (b.decode x).val (z,i)
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl

def atLast : Word (Fin b.target.n) →ₗ[Bit] (H p e g → K) where
  toFun x i := (b.result x).val (z,i)
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl

theorem linePair (x : b.argument × b.argument) :
    Plane.sum (s.upper e g).sheet 16 z cut (b.product x) =
      contract cut (b.atInput z) (b.atInput z) x.2 x.1 := by
  change (∑ i, cut (b.atInput z x.1 i * b.atInput z x.2 i)) =
    ∑ i, cut (b.atInput z x.2 i * b.atInput z x.1 i)
  exact Finset.sum_congr rfl fun _ _ => congrArg cut (mul_comm _ _)

theorem lineMixed (x : b.argument × b.argument) :
    Plane.sum (s.upper e g).sheet 24 z cut (b.twice x) +
      Plane.sum (s.upper e g).sheet 16 z cut (b.product x) =
      contract cut ((frob _).comp (b.atInput z)) (b.atInput z) x.2 x.1 := by
  have h : b.result (b.value (x.2,x.2)) = b.product (x.2,x.2) :=
    LinearEquiv.symm_apply_apply b.target.names.toWord _
  unfold twice pairWith
  rw [h]
  change (∑ i, cut (b.atInput z x.1 i * (b.atInput z x.2 i * b.atInput z x.2 i))) +
    (∑ i, cut (b.atInput z x.1 i * b.atInput z x.2 i)) =
    ∑ i, cut ((b.atInput z x.2 i * b.atInput z x.2 i + b.atInput z x.2 i) * b.atInput z x.1 i)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_add,← mul_add,mul_comm]

abbrev sumTime (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D : ℕ) :=
  bidepth s large I d D + pairFee s large I d D

abbrev planeTime (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D : ℕ) :=
  planeDepth D (WordBlock.charge D D) (sumTime s large I d D) (pairFee s large I d D)

abbrev volume := planeSpace (work e g p (Fintype.card (s.Index large I)) d u R)
    (b.biArea+b.inputsBay.area) b.inputsBay.area

theorem ordinary : b.inputsBay.Signs (pairFee s large I d D) b.inputsBay.area
    (fun _ : Unit => fun x => contract cut (b.atInput z) (b.atInput z) x.2 x.1) := by
  have act : b.inputsBay.Signs (pairFee s large I d D) b.inputsBay.area
      (fun _ : Unit => fun x => Plane.sum (s.upper e g).sheet 16 z cut (b.product x)) :=
    Bay.Signs.select b.coupling (fun _ => Plane.sum (s.upper e g).sheet 16 z cut)
  simp_rw [b.linePair z] at act
  exact @act

variable [Fintype K] [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions]
    (big : 8 * Grid.Scale.mixing 5 ≤ M) (small : R < Fintype.card (H p e g))

include big small in
theorem binaryCheck : b.inputsBay.Signs (sumTime s large I d D) (b.biArea+b.inputsBay.area)
    (fun _ : Unit => fun x => contract cut ((frob _).comp (b.atInput z)) (b.atInput z) x.2 x.1) := by
  have first : b.inputsBay.Signs (bidepth s large I d D) b.biArea
      (fun _ : Unit => fun x => Plane.sum (s.upper e g).sheet 24 z cut (b.twice x)) :=
    Bay.Signs.select (b.mixed big small) (fun _ => Plane.sum (s.upper e g).sheet 24 z cut)
  have second : b.inputsBay.Signs (pairFee s large I d D) b.inputsBay.area
      (fun _ : Unit => fun x => Plane.sum (s.upper e g).sheet 16 z cut (b.product x)) :=
    Bay.Signs.select b.coupling (fun _ => Plane.sum (s.upper e g).sheet 16 z cut)
  have act : b.inputsBay.Signs (sumTime s large I d D) (b.biArea+b.inputsBay.area)
      (fun _ : Unit => fun x => Plane.sum (s.upper e g).sheet 24 z cut (b.twice x) +
        Plane.sum (s.upper e g).sheet 16 z cut (b.product x)) :=
    Bay.Signs.plus (@first) (@second)
  simp_rw [b.lineMixed z] at act
  exact @act

abbrev BinaryBlock (s : Setting p K) (e g : ℕ) [NeZero e] [NeZero g] [Fintype (p.Labels e g)]
    [Fintype (H p e g)] [DecidableEq (H p e g)] (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D C R : ℕ) :=
  WordBlock (Sites s e g large I d) (H p e g) D C R

variable [DecidableEq (H p e g)]

include big small in
theorem plane (one : cut 1 = 1) (onto : Function.Surjective (b.atInput z)) :
    ∃ t : BinaryBlock s e g large I d D C R, Shows b.input.block (b.atInput z) t ∧
      t.Available (planeTime s large I d D) b.volume :=
  FieldPlane.prepare cut (E₀:=b.atInput z) one onto b.input.available
    (b.binaryCheck z big small) (b.ordinary z)


variable {t : BinaryBlock s e g large I d D C R}
    (showing : Shows b.input.block (b.atInput z) t) (one : cut 1 = 1)

omit [Fintype K] [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions] in
include showing one in
theorem pairMasks :
    (t.bay.pair t.bay).Signs (pairFee s large I d D) b.inputsBay.area
      (fun S : Finset (H p e g) => fun x => ∑ i ∈ S, x.1 i * x.2 i) := by
  have h := showing.inside
  have a := h.pair h
  have original : b.inputsBay.Signs (pairFee s large I d D) b.inputsBay.area
      (fun S : Finset (H p e g) => fun x => mask cut z id S (s.upper e g).sheet 16 (b.product x)) :=
    Bay.Signs.select b.coupling (fun S => mask cut z id S (s.upper e g).sheet 16)
  refine @Bay.Within.transfer (DualSites s e g large I d) (b.argument × b.argument)
    (Word (H p e g) × Word (H p e g)) (Finset (H p e g)) _ _ _ _ _ _
    (pairFee s large I d D) b.inputsBay.area D C R b.inputsBay (t.bay.pair t.bay) _ a
    (fun S x => mask cut z id S (s.upper e g).sheet 16 (b.product x))
    (fun S x => ∑ i ∈ S, x.1 i * x.2 i) (@original) ?_
  rintro S x y ⟨hx,hy⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  change cut (b.atInput z x.1 i * b.atInput z x.2 i) = _
  rw [hx,hy,← map_mul,FieldPlane.back cut one]

include showing one big small in
theorem tripleMasks :
    (t.bay.pair (t.bay.pair t.bay)).Signs (tridepth s large I d D) b.triArea
      (fun S : Finset (H p e g) => fun x => ∑ i ∈ S, x.1 i * (x.2.1 i * x.2.2 i)) := by
  have h := showing.inside
  have a := h.pair (h.pair h)
  have original : b.three.Signs (tridepth s large I d D) b.triArea
      (fun S : Finset (H p e g) => fun x => mask cut z id S (s.upper e g).sheet 24 (b.over x)) :=
    Bay.Signs.select (b.triple big small) (fun S => mask cut z id S (s.upper e g).sheet 24)
  refine @Bay.Within.transfer (Sites s e g large I d ⊕ DualSites s e g large I d)
    (b.argument × b.argument × b.argument)
    (Word (H p e g) × Word (H p e g) × Word (H p e g)) (Finset (H p e g)) _ _ _ _ _ _
    (tridepth s large I d D) b.triArea D C R b.three (t.bay.pair (t.bay.pair t.bay)) _ a
    (fun S x => mask cut z id S (s.upper e g).sheet 24 (b.over x))
    (fun S x => ∑ i ∈ S, x.1 i * (x.2.1 i * x.2.2 i)) (@original) ?_
  rintro S x y ⟨hx,hy,hz⟩
  have j : b.result (b.value x.2) = b.product x.2 :=
    LinearEquiv.symm_apply_apply b.target.names.toWord _
  unfold over pairWith
  rw [j]
  refine Finset.sum_congr rfl fun i _ => ?_
  change cut (b.atInput z x.1 i * (b.atInput z x.2.1 i * b.atInput z x.2.2 i)) = _
  rw [hx,hy,hz,← map_mul,← map_mul,FieldPlane.back cut one]


section Carrier
omit [Fintype K] [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions]

abbrev onLast := lowered cut (b.atLast z)

include one in
omit [DecidableEq (H p e g)] in
theorem last_onto (onto : Function.Surjective (b.atInput z)) : Function.Surjective (b.onLast z) := by
  intro y
  obtain ⟨x,a⟩ := onto (liftWord K y)
  refine ⟨b.value (x,x),?_⟩
  have e : b.result (b.value (x,x)) = b.product (x,x) :=
    LinearEquiv.symm_apply_apply b.target.names.toWord _
  funext i
  change cut ((b.result (b.value (x,x))).val (z,i)) = _
  rw [e]
  change cut (b.atInput z x i * b.atInput z x i) = _
  rw [a]
  change cut (algebraMap Bit K (y i) * algebraMap Bit K (y i)) = _
  rw [← map_mul,FieldPlane.back cut one]
  rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) (y i) with h|h <;> simp [h]

include showing in
theorem capPair :
    (t.bay.pair b.closing).Signs (capFee s large I d D) b.joint.area
      (fun S : Finset (H p e g) => fun x => ∑ i ∈ S, x.1 i * b.onLast z x.2 i) := by
  have a := showing.inside.pair (Bay.Within.refl b.closing)
  have original : b.joint.Signs (capFee s large I d D) b.joint.area
      (fun S : Finset (H p e g) => fun x => mask cut z id S (s.upper e g).sheet 24 (b.pairWith x)) :=
    Bay.Signs.select b.finishing (fun S => mask cut z id S (s.upper e g).sheet 24)
  refine @Bay.Within.transfer (Sites s e g large I d ⊕ s.Last e g large I 16 d)
    (b.argument × Word (Fin b.target.n)) (Word (H p e g) × Word (Fin b.target.n))
    (Finset (H p e g)) _ _ _ _ _ _ (capFee s large I d D) b.joint.area D C R
    b.joint (t.bay.pair b.closing) _ a
    (fun S x => mask cut z id S (s.upper e g).sheet 24 (b.pairWith x))
    (fun S x => ∑ i ∈ S, x.1 i * b.onLast z x.2 i) (@original) ?_
  rintro S x y ⟨hx,hy⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  change cut (b.atInput z x.1 i * b.atLast z x.2 i) = y.1 i * cut (b.atLast z y.2 i)
  rw [hx,hy,← Algebra.smul_def,map_smul,smul_eq_mul]

abbrev OutputBlock (s : Setting p K) (e g : ℕ) [NeZero e] [NeZero g] [Fintype (p.Labels e g)]
    [Fintype (H p e g)] [DecidableEq (H p e g)] (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D C R : ℕ) :=
  WordBlock (s.Last e g large I 16 d) (H p e g) D C R

structure Carries (c : OutputBlock s e g large I d D C R) : Prop where
  room : c.area = b.target.block.area
  words : c.code.words = b.target.block.code.words
  shifts : ∀ x, x ∈ c.code.shifts ↔ x ∈ b.target.block.code.words ∧
    b.onLast z (b.target.block.code.classOf x) = 0
  value : ∀ x ∈ b.target.block.code.words,
    c.code.classOf x = b.onLast z (b.target.block.code.classOf x)

abbrev importTime (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D : ℕ) :=
  WordBlock.testPrice D (WordBlock.charge D D) (planeTime s large I d D) (capFee s large I d D)

abbrev importArea := WordBlock.testSpace (work e g p (Fintype.card (s.Index large I)) d u R)
  b.volume b.joint.area

include showing one in
theorem carrier (ready : t.Available (planeTime s large I d D) b.volume)
    (onto : Function.Surjective (b.atInput z)) :
    ∃ c : OutputBlock s e g large I d D C R, b.Carries z c ∧
      c.Available (importTime s large I d D) b.importArea := by
  have test : (t.bay.pair b.closing).Signs (capFee s large I d D) b.joint.area
      (fun _ : Unit => fun x => FTQC.pair x.1 (b.onLast z x.2)) :=
    Bay.Signs.select (b.capPair z showing) (fun _ => Finset.univ)
  have h := b.target.available
  have time : WordBlock.charge D D ≤ importTime s large I d D := by
    unfold importTime WordBlock.testPrice; omega
  have room : work e g p (Fintype.card (s.Index large I)) d u R ≤ b.importArea := by
    unfold importArea WordBlock.testSpace; omega
  have prep : b.target.block.Uniform (importTime s large I d D) b.importArea
      (LinearMap.ker (b.onLast z)) :=
    WordBlock.via_pairing h ready (b.onLast z) (@test)
  obtain ⟨c,r,k,a,m,i⟩ := WordBlock.quotient (b.onLast z) (b.last_onto z one onto)
    (h.room.trans room) (WordBlock.Prepare.more _ h.plus time room) prep
  exact ⟨c,⟨r,a,m,i⟩,k⟩


variable {c : OutputBlock s e g large I d D C R} (any : b.Carries z c)

include any in
theorem exposed : b.closing.Within c.bay (fun x y => b.onLast z x = y) := by
  refine b.target.block.within c any.words.le ?_ ?_
  · intro x h
    exact (any.shifts x).mpr ⟨b.target.block.code.sub h,by
      rw [b.target.block.add.class_shift h,map_zero]⟩
  intro x y h
  have eq := any.value _ (b.target.block.code.word x)
  rw [CSS.Additive.class_rep,c.code.class_eq h] at eq
  exact eq.symm

include any showing in
theorem bridge :
    (t.bay.pair c.bay).Signs (capFee s large I d D) b.joint.area
      (fun S : Finset (H p e g) => fun x => ∑ i ∈ S, x.1 i * x.2 i) := by
  have a := (Bay.Within.refl t.bay).pair (b.exposed z any)
  refine @Bay.Within.transfer (Sites s e g large I d ⊕ s.Last e g large I 16 d)
    (Word (H p e g) × Word (Fin b.target.n)) (Word (H p e g) × Word (H p e g))
    (Finset (H p e g)) _ _ _ _ _ _ (capFee s large I d D) b.joint.area D C R
    (t.bay.pair b.closing) (t.bay.pair c.bay) _ a
    (fun S x => ∑ i ∈ S, x.1 i * b.onLast z x.2 i)
    (fun S x => ∑ i ∈ S, x.1 i * x.2 i) (b.capPair z showing) ?_
  rintro S x y ⟨hx,hy⟩
  rw [hx,hy]

omit [DecidableEq (H p e g)] in
theorem input_onto (onto : Function.Surjective (Scalar.Cube.fibre (s.upper e g) 8 z)) :
    Function.Surjective (b.atInput z) := by
  intro w
  obtain ⟨a,rfl⟩ := onto w
  refine ⟨b.input.names.toWord a,?_⟩
  funext i
  change (b.input.names.toWord.symm (b.input.names.toWord a)).val _ = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end Carrier


/-- Two quotient memories on the same geometric data. The incidence
parameters of their signs still refer to the original full assembly. -/
structure Registers (z : Tops p) where
  data : BinaryBlock s e g large I d D C R
  carry : OutputBlock s e g large I d D C R
  shows : Shows b.input.block (b.atInput z) data
  represents : b.Carries z carry
  available : data.Available (planeTime s large I d D) b.volume
  prepared : carry.Available (importTime s large I d D) b.importArea

include big small one in
theorem registers (onto : Function.Surjective (Scalar.Cube.fibre (s.upper e g) 8 z)) :
    Nonempty (b.Registers z) := by
  have h := b.input_onto z onto
  obtain ⟨t,showing,ready⟩ := b.plane z big small one h
  obtain ⟨c,a,d⟩ := b.carrier z showing one ready h
  exact ⟨⟨t,c,showing,a,ready,d⟩⟩


section Areas
omit [Fintype K] [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions] [DecidableEq (H p e g)]

abbrev rawSize := Fintype.card (b.V.positions ⊕ b.V'.positions)

abbrev storage :=
  b.volume + b.importArea + b.inputsBay.area + b.triArea + b.joint.area + b.rawSize

abbrev areaFactor (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d u : ℕ) :=
  let T := Fintype.card (s.Tests large I)
  64 * (Cost.sites p (Fintype.card (s.Index large I)) d +
    (T+T+2)*Fintype.card (Marks.Index (Letters B) d)) * u

theorem cutSpace :
    b.rawSize ≤ 2 * (Fintype.card (p.Labels e g) * Fintype.card (Marks.Index (Letters B) d)) := by
  unfold rawSize
  rw [Fintype.card_sum,two_mul]
  exact Nat.add_le_add
    (Marks.count (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g) b.V)
    (Marks.count (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g) b.V')

theorem storage_le (fit : Enough (p:=p) e g (Fintype.card (s.Index large I)) d D C R u) :
    b.storage ≤ areaFactor s large I d u * (2*R+1) := by
  let P := Fintype.card (p.Labels e g)
  let T := Fintype.card (s.Tests large I)
  let J := Fintype.card (Marks.Index (Letters B) d)
  let j := Fintype.card (s.Index large I)
  let m := work e g p j d u R
  have h₁ : b.writing.area ≤ m := b.input.available.room
  have h₂ : b.closing.area ≤ m := b.target.available.room
  have sum : Fintype.card b.testBits + b.rawSize ≤ (T+T+2)*(P*J) := by
    rw [add_mul]
    exact Nat.add_le_add b.scanSpace b.cutSpace
  have bound : b.storage ≤ 64 * (m + (T+T+2)*(P*J)) := by
    unfold storage importArea volume FieldPlane.planeSpace WordBlock.testSpace
      biArea triArea Bay.Computes.total Bay.Computes.workspace planeArea supplyArea
      joint inputsBay WordBlock.area writing closing
    simp only [Bay.area_pair]
    unfold writing at h₁
    unfold closing at h₂
    unfold m j at *
    omega
  have top : P ≤ u * (2*R+1) := fit.top₀
  apply bound.trans
  apply le_trans (Nat.mul_le_mul_left 64
    (Nat.add_le_add_left (Nat.mul_le_mul_left (T+T+2) (Nat.mul_le_mul_right J top)) m))
  unfold m
  rw [Cost.area]
  change _ ≤ 64 * (Cost.sites p j d + (T+T+2)*J) * u * (2*R+1)
  exact le_of_eq (by ring)

end Areas

end Assembly

section Actual
variable [Fintype K] [Fintype (Fixed p)]
    [Fintype (Jets.Deck p.x.k e)] [Fintype (Jets.Deck p.y.k g)]
    [Fintype (p.Labels (e+1) (g+1))] (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (cut : Module.Dual Bit K) {D C R u : ℕ}

omit [NeZero e] [NeZero g] [Fintype (p.Labels e g)] [Fintype (Fixed p)] in
theorem point :
    ∃ z : Tops p, Function.Surjective (Scalar.Cube.fibre (s.book e g) 8 z) := by
  obtain ⟨z,hz⟩ := (s.anchor e g).2
  obtain ⟨_,_,_,supply⟩ := s.transfer e g
  refine ⟨z,?_⟩
  intro y
  obtain ⟨x,w,k⟩ := supply z hz y
  exact ⟨⟨x,w⟩,funext k⟩

omit [NeZero e] [NeZero g] [Fintype (p.Labels e g)] in
theorem installedRegisters (plan : s.Plan) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (w : Enough (p:=p) (e+1) (g+1) (Fintype.card (s.Index large I)) d D C R u)
    (unit : cut 1 = 1) (two : I.card = 2) (small : R < Fintype.card (H p (e+1) (g+1))) :
    ∃ (b : s.Assembly (e+1) (g+1) large I F cut D C R u) (z : Tops p),
      Function.Surjective (Scalar.Cube.fibre (s.book e g) 8 z) ∧ Nonempty (b.Registers z) := by
  obtain ⟨b⟩ := s.assemble e g F large I cut plan big w unit two
  obtain ⟨z,h⟩ := s.point e g
  exact ⟨b,z,h,b.registers z big small unit h⟩

end Actual


end FTQC.Walking.Setting
end
end
