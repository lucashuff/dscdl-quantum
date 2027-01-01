module

public import FTQCParallel.Controls

/-! # Raw admission on the selected geometric fibre

The input check, top evaluation and multiplication into the complementary
memory are charged on their actual physical bases. Only differences of
origins lie in the kernel, where compatibility is proved on representatives.
-/

@[expose] public section
noncomputable section
namespace FTQC.Access

open scoped Classical BigOperators

variable {I J L Z T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype L] [Fintype Z] [Fintype T] {a b c u D : ℕ}

/-- The selected fibre has one bit at each of its top labels. -/
def fibreAt (L : Type) (z : Z) : Access L (Z × L) :=
  ⟨fun i p => p = (z,i)⟩

theorem fibre_cost (z : Z) : (fibreAt L z).Cost 1 1 := by
  constructor
  · intro i
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact Eq.trans (show x = (z,i) from (Finset.mem_filter.mp hx).2)
      (show y = (z,i) from (Finset.mem_filter.mp hy).2).symm
  intro p
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact congrArg Prod.snd (Eq.trans (show p = (z,i) from (Finset.mem_filter.mp hi).2).symm
    (show p = (z,j) from (Finset.mem_filter.mp hj).2))

theorem paid (S : Access I T) (W : Access J T) {M : Check I J}
    (h : S.Carries W M) (l : S.Cost a b) (r : W.Cost c u) (first : a*u ≤ D) (back : c*b ≤ D) :
    Check.Spread M D ∧ Check.Spread (Check.trans M) D :=
  ⟨fun x => (S.transport W h l r x).trans (Nat.mul_le_mul_right _ first),
    fun y => (W.transport S (S.dual W h) r l y).trans (Nat.mul_le_mul_right _ back)⟩

/-- Logical labels can be counted in physical bits even for a
subquotient of an installed CSS memory. -/
theorem fit (s : CSS I (Word L)) : Fintype.card L ≤ Fintype.card I := by
  have inj : Function.Injective s.rep := fun x y h =>
    s.distinct _ _ (by rw [h,twiceWord]; exact s.shifts.zero_mem)
  have n := Fintype.card_le_of_injective s.rep inj
  simp only [Word,Fintype.card_fun,Bit,ZMod.card] at n
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp n

end FTQC.Access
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



/-- Raw repair acts on the single chart, before any multiplication
into the physical carrier. -/
theorem vertex_answer (large : 18 ≤ ν) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (q : Layout (s.upper e g) ((s.upper e g).scalar 16) 0 F)
    (t : Layout (s.upper e g) ((s.upper e g).scalar 16) 1 F) :
    ∃ answer, ∀ bad radius, Check.Reliable (matrix q t) answer bad radius
      (feedbackBound B d) 1 (feedbackBound B d) := by
  have desc : Format.Describes (labelsAt (p:=p) e g) (s.memory e g (weight 16))
      (s.upper e g) ((s.upper e g).scalar 16) := by
    rw [← s.scalar_degrees e g 16]
    exact Recovery.Walking.describes s.r (levels B (weight 16)) (actual p e g)
      (labelsAt (p:=p) e g) (matchRight p e g) (s.grade (weight 16))
  have h := s.recovered e g (weight 16) large big (sections (j:=16) large (by decide) (by decide))
  exact Check.nearest _ (Format.Describes.filling (r:=s.marks) (T:=actual p e g) desc q t
    (h.raw F (s.memory e g (weight 16)).thin (by decide)).1)

namespace Assembly
open Compiler Matrix
variable {s e g F} [Fintype (Fixed p)] [Fintype (H p e g)] {large : 18 ≤ ν}
    {I : Finset (Fin 4)} [Fintype (s.Tests large I)]
    {cut : Module.Dual Bit K} {D C R u : ℕ} (b : s.Assembly e g large I F cut D C R u)


/-- Use the whole raw cochain on a nonzero syndrome. This map
requires no choice of an extension from the closed subspace. -/
def chart : Word b.V.positions →ₗ[Bit] space (s.upper e g) (levels B (weight 16)) 0 where
  toFun x := ⟨(b.V.words.symm x).val,by
    rw [s.scalar_degrees e g]
    exact (b.V.words.symm x).property⟩
  map_add' x y := by
    have h := congrArg Subtype.val (map_add b.V.words.symm x y)
    exact Subtype.ext h
  map_smul' a x := by
    have h := congrArg Subtype.val (map_smul b.V.words.symm a x)
    exact Subtype.ext h

def pour : Check b.V.positions (s.Last e g large I 16 d) :=
  let y := Book.start (2^ν) I
  let f := s.fields e g (weight 16) y (s.Index large I) d F
  let scan := LinearEquiv.ofBijective f
    (Branch.hits F (labelsAt (p:=p) e g) (s.memory e g (weight 16+y))
      (s.plain e g (weight 16) y) (s.Index large I) 2)
  scan.symm.toLinearMap.comp
    (((Motion.place b.a.V (levels B (weight 16)) 0).restrictScalars Bit).comp b.chart)

theorem pour_entry (x : Word b.V.positions) (j : s.Index large I) :
    (s.fields e g (weight 16) (Book.start (2^ν) I) (s.Index large I) d F (b.pour x) j).val =
      cup (b.V.words.symm x).val (b.a.V j).val := by
  let y := Book.start (2^ν) I
  have h := (LinearEquiv.ofBijective (s.fields e g (weight 16) y (s.Index large I) d F)
    (Branch.hits F (labelsAt (p:=p) e g) (s.memory e g (weight 16+y))
      (s.plain e g (weight 16) y) (s.Index large I) 2)).apply_symm_apply
        (Motion.place b.a.V (levels B (weight 16)) 0 (b.chart x))
  exact congrArg Subtype.val (congrFun h j)

theorem closed_pour (x : s.Sections e g 16) :
    b.pour (send b.V x) = b.a.dual F 16 x := by
  have eq : b.chart (send b.V x) = s.sectionIn e g 16 x := by
    apply Subtype.ext
    change (b.V.words.symm (b.V.words (liftSection (s.upper e g) 16 x))).val = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [pour,LinearMap.comp_apply,LinearMap.comp_apply,eq]
  rfl


abbrev rawAccess :=
  Marks.access (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g) b.V

abbrev carryAccess (s : Setting p K) (e g : ℕ) [NeZero e] [NeZero g] [Fintype (p.Labels e g)]
    (large : 18 ≤ ν) (I : Finset (Fin 4)) [Fintype (s.Tests large I)] (d : ℕ) := s.watch e g (Book.start (2^ν) I) 16 (s.Index large I) d

variable [DecidableEq b.V.positions]

theorem silent_vertex (i : b.V.positions) (z : Tops p × H p e g)
    (h : ¬ b.rawAccess.line i z) :
    Agrees z (b.V.words.symm (Pi.single i 1)).val 0 := by
  have k (j : b.V.positions) (v : b.rawAccess.line j z) :
      (Pi.single i 1 : Word b.V.positions) j = 0 :=
    Pi.single_eq_of_ne (show j ≠ i from fun eq => h (eq ▸ v)) _
  have a := Marks.access_at (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g)
    b.V (Pi.single i 1) 0 z k
  rw [map_zero] at a
  exact a

theorem evaluation (z : Tops p) :
    b.rawAccess.Carries (Access.fibreAt (H p e g) z) (Entrance.Raw.plane cut (place b.V z)) := by
  intro i j nz
  refine ⟨(z,j),?_,rfl⟩
  by_contra h
  change cut ((b.V.words.symm (Pi.single i 1)).val ∅ (fun _ => false) (z,j)) ≠ 0 at nz
  exact nz ((congrArg cut (b.silent_vertex i (z,j) h ∅ (fun _ => false))).trans (map_zero cut))

/-- Every nonzero output coefficient of the raw multiplication
can be detected at one of the top labels accessible to its input. -/
theorem contact : b.rawAccess.Carries (carryAccess s e g large I d) b.pour := by
  rintro i ⟨j,k⟩ nz
  let y := Book.start (2^ν) I
  let U := s.memory e g (weight 16 + y)
  let x : Word b.V.positions := Pi.single i 1
  obtain ⟨z,h,⟨⟩,S,a,v⟩ := Branch.detects F (labelsAt (p:=p) e g) U
    (Fibre.row j (b.pour x)) k nz
  refine ⟨z,?_,h⟩
  by_contra no
  have off := (b.silent_vertex i z no).product
    (show Agrees z (b.a.V j).val (b.a.V j).val from fun _ _ => rfl)
  rw [map_zero,LinearMap.zero_apply] at off
  change (s.fields e g (weight 16) y (s.Index large I) d F (b.pour x) j).val S a z ≠ 0 at v
  rw [b.pour_entry] at v
  exact v (off S a)


variable [DecidableEq (H p e g)] (z : Tops p)
    (onto : Function.Surjective (Scalar.Cube.fibre (s.upper e g) 8 z))
    (one : cut 1 = 1) (w : b.Registers z)

omit [DecidableEq b.V.positions] in
/-- Both decoder labels are fixed by the same installed section:
the physical CSS quotient reads exactly the bit of the vertex chart. -/
theorem agree :
    Pump.Compatible (entrance b.V b.V' z onto cut one) b.pour w.carry.code := by
  intro x closed
  obtain ⟨u,rfl⟩ := (show x ∈ LinearMap.range (send b.V) by
    rw [full b.V b.V']
    exact closed)
  change b.pour (send b.V u) + w.carry.code.rep
    (Entrance.Raw.plane cut (place b.V z) (send b.V u)) ∈ w.carry.code.shifts
  rw [b.closed_pour]
  let a := b.a.dual F 16 u
  have name : a + b.target.block.code.rep (b.target.names.toWord u) ∈
      b.target.block.code.shifts := by
    rw [b.target.names.agrees,show a = b.a.dual F 16 u from rfl,twiceWord]
    exact b.target.block.code.shifts.zero_mem
  have word : a ∈ b.target.block.code.words :=
    (b.target.block.code.words.add_mem_iff_left (b.target.block.code.word _)).mp
      (b.target.block.code.sub name)
  have vw : a ∈ w.carry.code.words := by rw [w.represents.words]; exact word
  have key : w.carry.code.classOf a = Entrance.Raw.plane cut (place b.V z) (send b.V u) := by
    rw [w.represents.value a word,b.target.block.code.class_eq name]
    funext i
    change cut ((b.target.names.toWord.symm (b.target.names.toWord u)).val (z,i)) = _
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg cut (eval_send b.V z u i).symm
  rw [← key]
  exact w.carry.code.rep_class vw

omit [DecidableEq b.V.positions] in
theorem space_enough :
    w.carry.area + Fintype.card (b.V.positions ⊕ b.V'.positions ⊕ H p e g) ≤ 2*b.storage := by
  have a := w.prepared.room
  have h : Fintype.card (H p e g) ≤ w.carry.area :=
    (Access.fit w.carry.code).trans (Nat.le_add_right _ _)
  rw [Fintype.card_sum,Fintype.card_sum]
  unfold storage rawSize
  rw [Fintype.card_sum]
  omega

abbrev intakeDegree (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d : ℕ) :=
  Marks.cost (Letters B) d + Marks.reach (Letters B) +
  Catalogue.paying B (Fintype.card (s.Index large I)) d +
  Recovery.cap (directions B) * Marks.cost (Letters B) d

theorem support :
    Check.Spread (matrix b.V b.V') (intakeDegree s large I d) ∧
    Check.Spread (Check.trans (matrix b.V b.V')) (intakeDegree s large I d) ∧
    Check.Spread (Entrance.Raw.plane cut (place b.V z)) (intakeDegree s large I d) ∧
    Check.Spread (Check.trans (Entrance.Raw.plane cut (place b.V z))) (intakeDegree s large I d) ∧
    Check.Spread b.pour (intakeDegree s large I d) ∧
    Check.Spread (Check.trans b.pour) (intakeDegree s large I d) := by
  have h := Marks.differential (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g) b.V b.V'
  have δ := Marks.spread b.V b.V' h
  have δ' := Marks.spread b.V' b.V (Marks.backwards b.V b.V' h)
  have q : b.rawAccess.Cost (Marks.reach (Letters B)) (Marks.cost (Letters B) d) :=
    Marks.access_cost (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g) b.V
  have r := s.watch_cost e g (J:=s.Index large I) (d:=d) (Book.start (2^ν) I) 16
  have low : Marks.cost (Letters B) d ≤ intakeDegree s large I d := by
    unfold intakeDegree; omega
  have ev := Access.paid _ _ (b.evaluation z) q (Access.fibre_cost z)
    (D:=intakeDegree s large I d) (by rw [mul_one]; unfold intakeDegree; omega)
      (by rw [one_mul]; exact low)
  refine ⟨fun x => (δ x).trans (Nat.mul_le_mul_right _ low),
    fun x => (δ' x).trans (Nat.mul_le_mul_right _ low),ev.1,ev.2,?_⟩
  exact Access.paid _ _ b.contact q r (by unfold intakeDegree Catalogue.paying; omega)
    (by unfold intakeDegree; omega)

abbrev intakePrice (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D : ℕ) :=
  Pump.price D (intakeDegree s large I d) (feedbackBound B d) d

include onto one in
theorem raw_at (big : 8 * Grid.Scale.mixing 5 ≤ M)
    {j : ℕ} (level : j = 2 ∨ j = 3) :
    Phase.Admit w.carry j (intakePrice s large I d D) (2*b.storage) := by
  obtain ⟨answer,h⟩ := s.vertex_answer e g F large big b.V b.V'
  obtain ⟨p,q,r,a,l,k⟩ := b.support z
  exact Pump.supply (entrance b.V b.V' z onto cut one) b.pour w.carry level
    (b.agree z onto one w) (h R R) p q r a l k (b.space_enough z w)

end Assembly

theorem raw : RawSupply := by
  intro M ν B p K _ _ _ _ _ _ _ s d F large I _ _ cut big one _
  refine ⟨Assembly.intakePrice s large I d (s.spreadBound (d:=d) large I),?_⟩
  intro e g _ _ _ _ _ R _ b _ z onto w j level
  exact b.raw_at z onto one w big level

/-- Universal parallel fault tolerance for exact, adaptive Clifford+T
layers, with the logarithmic width-depth tradeoff and global coherent
fault budget. -/
theorem optimal : Flagship.Target .cliffordT := from_raw raw
end FTQC.Walking.Setting
end
end
