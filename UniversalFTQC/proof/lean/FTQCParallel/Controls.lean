module

public import FTQCParallel.Unresolved

/-! # Physical controlled sweeps on the installed binary data

Conjunctions and displaced controls are computed from the real
operations. At each step only the lower masked phase is used.
-/

@[expose] public section
noncomputable section
namespace FTQC.Physical.Phase

open Compiler Matrix Ports Entrance Grouped
open scoped Classical Kronecker BigOperators
variable {I L Z : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {j k l w v D C R : ℕ} {s : WordBlock I L D C R}

theorem zeroed (a : s.Available k w) :
    s.Prepare k w (fun A _ _ => adjoin (zero L) A) := by
  intro m n P E _ _ _ _ u f r
  have p := a.zero (m:=m) u f r
  simp only [blank_seed] at p
  exact p

abbrev Pair (L : Type) := Word L × Word L

def product (L : Type) (z : Word L × Pair L) := (z.1+z.2.1*z.2.2,z.2)

def basis (L : Type) [Fintype L] [DecidableEq L] := fourier L ⊗ₖ (1 : Mat (Pair L))

theorem toggle :
    basis L * ((diagonal fun z : Word L × Pair L =>
      sgn (FTQC.pair z.1 (z.2.1*z.2.2))) * basis L) = wire (product L) := by
  have h : (diagonal fun z : Word L × Pair L =>
        sgn (FTQC.pair z.1 (z.2.1*z.2.2))) * basis L = basis L * wire (product L) := by
    ext ⟨x,a,b⟩ ⟨y,c,d⟩
    rw [diagonal_mul,wire_mul_entry]
    by_cases eq : (a,b) = (c,d)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp only [basis,product,kronecker_apply,Matrix.one_apply_eq,mul_one,
        fourier,of_apply,pair_add,sgn_add]
      ring
    simp [basis,product,Matrix.one_apply_ne eq]
  rw [h,← Matrix.mul_assoc,basis,← mul_kronecker_mul,fourier_sq,Matrix.one_mul,
    one_kronecker_one,Matrix.one_mul]

variable [Group L]

abbrev computeTime (k : ℕ) := k+k+k

theorem conjunction (a : Actions s k w) :
    (s.bay.pair (s.bay.pair s.bay)).Family (computeTime k) (3*w)
      (fun _ : Unit => wire (product L)) := by
  have h : (s.bay.pair (s.bay.pair s.bay)).Family k (w+(s.bay.pair s.bay).area)
      (fun _ : Unit => basis L) := Bay.Family.left a.transform _
  have t : (s.bay.pair (s.bay.pair s.bay)).Signs k w
      (fun _ : Unit => fun z => FTQC.pair z.1 (z.2.1*z.2.2)) :=
    Bay.Signs.select a.triple (fun _ : Unit => Finset.univ)
  intro m n P E _ _ _ _ u f r
  simp_rw [← toggle]
  refine Bay.Family.more (k':=computeTime k) (w':=3*w)
    (Bay.Family.seq (Bay.Family.seq h t) h) le_rfl ?_ u f r
  have := a.ready.room
  rw [Bay.area_pair]
  unfold WordBlock.area at *
  omega

def joint (j : ℕ) (S : Finset L) :=
  diagonal fun z : Pair L => wave j (part S z.1 * z.2)

omit [Group L] in
theorem sandwich_eq (j : ℕ) (S : Finset L) :
    wire (product L) * ((rotation j S ⊗ₖ (1 : Mat (Pair L))) * wire (product L)) *
        adjoin (zero L) (Pair L) = adjoin (zero L) (Pair L) * joint j S := by
  have m : ∀ u v : Word L, part S (u*v) = part S u * v := by
    intro u v
    funext i
    simp [ite_mul]
  have c : adjoin (zero L) (Pair L) = wire (fun x => (0,x)) := by
    rw [adjoin,zero,wire_tensor,insert,wire_mul]
    rfl
  have q : (rotation j S ⊗ₖ (1 : Mat (Pair L))) *
      wire (fun x : Pair L => (x.1*x.2,x)) =
      wire (fun x : Pair L => (x.1*x.2,x)) * joint j S := by
    ext ⟨y,z⟩ x
    rw [wire_mul_entry,kronecker_apply,joint,mul_diagonal]
    by_cases h : y = x.1*x.2
    · subst y
      simp [rotation,wire,Matrix.one_apply,diagonal,m,mul_ite]
    simp [rotation,wire,Matrix.one_apply,diagonal,h]
  rw [c,Matrix.mul_assoc,Matrix.mul_assoc,wire_mul,
    show product L ∘ (fun x => (0,x)) = (fun x : Pair L => (x.1*x.2,x)) by
      funext x; simp [product],q,← Matrix.mul_assoc,wire_mul]
  have e : product L ∘ (fun x : Pair L => (x.1*x.2,x)) = (fun x => ((0 : Word L),x)) := by
    funext x
    simp [product,twiceWord]
  rw [e]

abbrev jointTime (D k l : ℕ) := cost D k (computeTime k + l + computeTime k)

theorem coupledGate (a : Actions s k w) (r : Rotations s j l v) :
    (s.bay.pair s.bay).Family (jointTime D k l) (8*w+v) (joint (L:=L) j) := by
  have cc : (s.bay.pair (s.bay.pair s.bay)).Family (computeTime k) (3*w)
      (fun _ : Finset L => wire (product L)) :=
    Bay.Family.pick (conjunction a) (fun _ : Finset L => ())
  have h := a.ready.room
  intro m n P E _ _ _ _ u f room
  refine Bay.Family.more (k':=jointTime D k l) (w':=8*w+v)
    (around (s:=s) (u:=s.bay.pair s.bay) (χ:=zero L) (zeroed a.ready)
      (Bay.Family.seq (Bay.Family.seq cc (Bay.Family.left r (s.bay.pair s.bay))) cc)
        (joint j) (sandwich_eq j)) le_rfl ?_ u f room
  rw [Bay.area_pair]
  unfold WordBlock.area at *
  omega

/-- A change of names on a whole control word. -/
def push (p : Equiv.Perm L) : Equiv.Perm (Word L) where
  toFun := moved p
  invFun := moved p.symm
  left_inv x := funext fun i => by simp [moved]
  right_inv x := funext fun i => by simp [moved]

def shift (a : L) := Equiv.mulLeft a

omit [Fintype L] [DecidableEq L] in
theorem shift_inv (a : L) : (shift a).symm = shift a⁻¹ := by ext; rfl

theorem movedAdd (a : Actions s k w) (b : L) :
    (s.bay.pair s.bay).Family k w (fun _ : Unit => shear (push (shift b))) := by
  have e : ⇑(Flagship.Passage.term (fun i => b⁻¹*i) (1 : Word L)) = push (shift b) := by
    funext x i
    change (1 : Bit) * x (b⁻¹*i) = x (b⁻¹*i)
    rw [one_mul]
  rw [← e]
  intro m n P E _ _ _ _ u f r
  exact Bay.Family.pick (a.move b) (fun _ : Unit => 1) u f r

theorem permuteEq (b : L) :
    wire (Equiv.prodComm (Word L) (Word L)) *
      (shear (push (shift b⁻¹)) * reverseShear (push (shift b))) *
        adjoin (zero L) (Word L) =
      adjoin (zero L) (Word L) * wire (push (shift b)) := by
  rw [← shift_inv,adjoin,zero,insert,wire_tensor,wire_mul,shear,reverseShear,wire_mul,wire_mul,wire_mul,wire_mul]
  congr 1
  funext x
  change (x + (push (shift b)).symm (0+push (shift b) x),0+push (shift b) x) =
    (0,push (shift b) x)
  rw [zero_add,Equiv.symm_apply_apply,twiceWord]

abbrev moveCost (D k : ℕ) := cost D k (k+k+3*(4*D+3+1))
theorem permute (a : Actions s k w) (b : L) :
    s.bay.Family (moveCost D k) (5*w) (fun _ : Unit => wire (push (shift b))) := by
  have rev : (s.bay.pair s.bay).Family k w (fun _ : Unit => reverseShear (push (shift b))) :=
    WordBlock.reverse (s:=s) (t:=s) (F:=fun _ : Unit => push (shift b)) (movedAdd a b)
  intro m n P E _ _ _ _ u f r
  refine Bay.Family.more (k':=moveCost D k) (w':=5*w)
    (around (s:=s) (u:=s.bay) (χ:=zero L) (zeroed a.ready)
      (Bay.Family.seq (Bay.Family.seq rev (movedAdd a b⁻¹)) s.exchange)
      _ (fun _ => permuteEq b)) le_rfl ?_ u f r
  rw [Bay.area_pair]
  have := a.ready.room
  unfold WordBlock.area at *
  omega


def flag (S : Finset L) : Word L := fun i => if i ∈ S then 1 else 0

omit [Group L] in
omit [Fintype L] in
theorem flag_apply (S : Finset L) (x : Word L) : flag S * x = part S x := by
  funext i
  simp [flag,ite_mul]

omit [Group L] in
theorem first (s : WordBlock I L D C R) :
    Rotations s 1 (4*D+10) s.area := by
  have eq : rotation (L:=L) 1 =
      fun S : Finset L => diagonal (fun x => sgn (FTQC.pair (flag S) x)) := by
    funext S
    unfold rotation
    simp only [← first_level,flag_apply]
  unfold Rotations
  rw [eq]
  intro m n P E _ _ _ _ u f r
  exact Bay.Signs.select (s.dot (LinearMap.id : Check L L)) flag u f r

theorem addMasked (a : Actions s k w) :
    (s.bay.pair s.bay).Family k w (fun S : Finset L => shear (part S)) := by
  have eq (S : Finset L) : Flagship.Passage.term (fun i : L => (1 : L)⁻¹*i) (flag S) = part S := by
    ext x i
    simp [Flagship.Passage.term,flag,ite_mul]
  simp_rw [← eq]
  intro m n P E _ _ _ _ u f r
  exact Bay.Family.pick (a.move 1) flag u f r

omit [Group L] in
omit [DecidableEq L] in
theorem control_translate (f : Word L → Word L) :
    control (fun c => pauli (f c,0)) = shear f := by
  ext ⟨c,x⟩ ⟨d,y⟩
  by_cases e : c = d
  · subst d
    have h : y = x + f c ↔ x = y + f c := ⟨fun h => by rw [h,add_twice],
      fun h => by rw [h,add_twice]⟩
    simp [control,pauli,shear,wire,addPair,h]
  simp [control,shear,wire,addPair,e]

omit [Group L] in
omit [DecidableEq L] in
theorem control_diag (f : Word L → Word L → ℂ) :
    control (fun c => diagonal (f c)) = diagonal (fun z : Pair L => f z.1 z.2) := by
  ext ⟨c,x⟩ ⟨d,y⟩
  by_cases e : c = d <;> simp [control,diagonal,e]

abbrev forwardCost (D k l : ℕ) := jointTime D k l + k

theorem launch (a : Actions s k w) (r : Rotations s j l v) :
    (s.bay.pair s.bay).Family (forwardCost D k l) (8*w+v)
      (fun S : Finset L => control fun c => Entrance.forward j (part S c)) := by
  have eq (S : Finset L) : control (fun c => Entrance.forward j (part S c)) =
      shear (part S) * joint j S := by
    rw [← control_translate, joint, ← control_diag (fun c x => wave j (part S c*x)), times]
    rfl
  simp_rw [eq]
  apply Bay.Family.more (Bay.Family.seq (coupledGate a r) (addMasked a))
  · exact le_rfl
  omega


omit [Group L] in
theorem full (c : Word L) : part Finset.univ c = c := by ext; simp

omit [Group L] in
omit [DecidableEq L] in
theorem tripleInverse (j : ℕ) (level : j = 1 ∨ j = 2) (x : Word L) :
    wave j x * (wave j x * wave j x) = (wave j x)⁻¹ := by
  rcases level with rfl|rfl
  · have h : (wave 1 x) * wave 1 x = 1 := by
      have e := first_level (1 : Word L) x
      rw [one_mul] at e
      rw [e,← sgn_add,CharTwo.add_self_eq_zero,sgn_zero]
    rw [h,mul_one]
    exact eq_inv_of_mul_eq_one_left h
  rw [inverse_lower,pow_succ,pow_two,mul_assoc]

abbrev reverseCost (D k l : ℕ) :=
  k+jointTime D k l+jointTime D k l+jointTime D k l

theorem retreat (a : Actions s k w) (r : Rotations s j l v) (level : j = 1 ∨ j = 2) :
    (s.bay.pair s.bay).Family (reverseCost D k l) (8*w+v)
      (fun _ : Unit => control (Entrance.back (I:=L) j)) := by
  let M := joint (L:=L) j Finset.univ
  have eq : control (Entrance.back (I:=L) j) = M * (M * (M * shear id)) := by
    have h : M * (M * M) = control (fun c : Word L => diagonal fun x => (wave j (c*x))⁻¹) := by
      rw [control_diag]
      unfold M joint
      rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
      simp_rw [full,tripleInverse j level]
    rw [← Matrix.mul_assoc M M (shear id),← Matrix.mul_assoc M (M*M),h,
      ← control_translate,times]
    rfl
  have diag : (s.bay.pair s.bay).Family (jointTime D k l) (8*w+v) (fun _ : Unit => M) :=
    Bay.Family.pick (coupledGate a r) (fun _ : Unit => Finset.univ)
  have add : (s.bay.pair s.bay).Family k w (fun _ : Unit => shear (id : Word L → Word L)) := by
    rw [show (id : Word L → Word L) = part Finset.univ from (funext full).symm]
    intro m n P E _ _ _ _ u f r
    exact Bay.Family.pick (addMasked a) (fun _ : Unit => Finset.univ) u f r
  rw [eq]
  apply Bay.Family.more (Bay.Family.seq (Bay.Family.seq (Bay.Family.seq add diag) diag) diag)
  · exact le_rfl
  omega


abbrev pulseCost (D k l : ℕ) :=
  forwardCost D k l + (moveCost D k + reverseCost D k l + moveCost D k)

theorem compareOne (a : Actions s k w) (r : Rotations s j l v) (level : j = 1 ∨ j = 2) (b : L) :
    (s.bay.pair s.bay).Family (pulseCost D k l) (8*w+v)
      (fun _ : Unit => control (pulse j (shift b))) := by
  have go : (s.bay.pair s.bay).Family (forwardCost D k l) (8*w+v)
      (fun _ : Unit => control (Entrance.forward (I:=L) j)) := by
    have e : (fun c : Word L => Entrance.forward j (part Finset.univ c)) =
        Entrance.forward j := by simp_rw [full]
    rw [← e]
    intro m n P E _ _ _ _ u f room
    exact Bay.Family.pick (launch a r) (fun _ : Unit => Finset.univ) u f room
  let p := push (shift b)
  have move : (s.bay.pair s.bay).Family (moveCost D k) (5*w+s.bay.area)
      (fun _ : Unit => wire p ⊗ₖ (1 : Mat (Word L))) :=
    Bay.Family.left (Phase.permute a b) _
  have undo : (s.bay.pair s.bay).Family (moveCost D k) (5*w+s.bay.area)
      (fun _ : Unit => wire p.symm ⊗ₖ (1 : Mat (Word L))) := by
    have e : p.symm = push (shift b⁻¹) := by rw [← shift_inv]; rfl
    rw [e]
    intro m n P E _ _ _ _ u f room
    exact Bay.Family.left (Phase.permute a b⁻¹) _ u f room
  have eq : control (pulse j (shift b)) =
      ((wire p.symm ⊗ₖ (1 : Mat (Word L))) * (control (Entrance.back j) *
        (wire p ⊗ₖ (1 : Mat (Word L))))) * control (Entrance.forward j) := by
    rw [change_control,times]
    rfl
  rw [eq]
  apply Bay.Family.more
    (Bay.Family.seq go (Bay.Family.seq (Bay.Family.seq move (retreat a r level)) undo))
  · exact le_rfl
  have h : s.bay.area ≤ w := a.ready.room
  omega

variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
    {t : WordBlock J L D C R} {a b : ℕ}

abbrev stageCost (D count k a l : ℕ) :=
  let testing := cost D k (pulseCost D k l)
  cost D (fee D k a (compareCost D count testing)) (forwardCost D k l)

/-- At a given level the physical raw input is the only use of the
higher angle. The controls see the lower angle at every position. -/
theorem raiseLevel (op : Actions s k w) (link : Link s t k w)
    (p : T → L) (o : L) (spans : Network.Spans (fun i => shift (p i)) o)
    (small : 2*R < Fintype.card L)
    (r : Rotations s j l v) (level : j = 1 ∨ j = 2) (raw : Admit t (j+1) a b) :
    Rotations s (j+1) (stageCost D (Fintype.card T) k a l) (25*w+b+2*v) := by
  have test : Probes (fun i => shift (p i)) s j (cost D k (pulseCost D k l))
      (w+(8*w+v)+s.area+s.area) :=
    checked _ op.ready (fun i => compareOne op r level (p i))
  have fixed : Filter s (j+1) (compareCost D (Fintype.card T) (cost D k (pulseCost D k l)))
      (w+(8*w+v)+s.area+s.area+s.area) := purify _ o spans test small
  have room := op.ready.room
  apply Bay.Family.more (imprint (supply op.ready link raw fixed) (launch op r))
  · exact le_rfl
  omega

abbrev phaseCost (D count k a : ℕ) :=
  stageCost D count k a (stageCost D count k a (4*D+10))

theorem complete (op : Actions s k w) (link : Link s t k w)
    (p : T → L) (o : L) (spans : Network.Spans (fun i => shift (p i)) o)
    (small : 2*R < Fintype.card L)
    (second : Admit t 2 a b) (top : Admit t 3 a b) :
    Rotates s (phaseCost D (Fintype.card T) k a) (79*w+3*b) := by
  have low : Rotations s 2 (stageCost D (Fintype.card T) k a (4*D+10)) (25*w+b+2*s.area) :=
    raiseLevel op link p o spans small (first s) (Or.inl rfl) second
  have room := op.ready.room
  apply Bay.Family.more (third (raiseLevel op link p o spans small low (Or.inr rfl) top))
  · exact le_rfl
  omega


open Flagship

theorem generates {G : Type} [Group G] {m c : ℕ} {x : G ≃ Fin m} {X : Moves m c} {o : Fin m}
    (reg : Room.Regular x X) (connected : Vertical.Connected X o) :
    ∃ (p : Fin c → G) (y : G), Network.Spans (fun i => shift (p i)) y := by
  choose p h using reg.2
  refine ⟨p,x.symm o,?_⟩
  intro Q h₀ step y
  have a := connected.all (fun i => Q (x.symm i)) h₀ (by
    intro r i v
    rw [h]
    exact step r _ v) (x y)
  exact (x.symm_apply_apply y) ▸ a

theorem product_generates {G H : Type} [Group G] [Group H] {m c : ℕ}
    (x : ∃ (p : Fin m → G) (y : G), Network.Spans (fun i => shift (p i)) y)
    (y : ∃ (p : Fin c → H) (y : H), Network.Spans (fun i => shift (p i)) y) :
    ∃ (p : Fin m ⊕ Fin c → G × H) (o : G × H), Network.Spans (fun i => shift (p i)) o := by
  obtain ⟨u,i,h⟩ := x
  obtain ⟨v,j,k⟩ := y
  refine ⟨Sum.elim (fun r => (u r,1)) (fun r => (1,v r)),(i,j),?_⟩
  rintro Q h₀ step ⟨a,b⟩
  have t := h (fun z => Q (z,j)) h₀ (by
    intro r z hz
    have w := step (.inl r) (z,j) hz
    change Q (u r * z,1*j) at w
    rwa [one_mul] at w) a
  apply k (fun z => Q (a,z)) t _ b
  intro r z hz
  have w := step (.inr r) (a,z) hz
  change Q (1*a,v r * z) at w
  rwa [one_mul] at w

end FTQC.Physical.Phase
end
end

@[expose] public section
noncomputable section
namespace FTQC.Walking.Setting
open Geometry Geometry.Walk Lines Recovery Chambers Physical Scalar Scalar.Cube
open scoped Classical BigOperators
attribute [local instance] finite binary dirFin labelFin faceFin

open JetGroup JetGroup.Trunc Flagship
variable {M ν : ℕ} {B : Base 5 2 M ν} {p : B.Stationary}
    {K : Type} [Field K] [CharP K 2] [Algebra Bit K] [Fintype K]
    [∀ i, Fintype (B.model.Letter i)] [∀ i, Nonempty (Letters B i)]
    [Fintype (Fixed p)] (s : Setting p K) {d : ℕ} (F : K ≃ₗ[Bit] Word (Fin d))
    (large : 18 ≤ ν) (I : Finset (Fin 4)) [Fintype (s.Tests large I)]
    [DecidableEq (s.Tests large I)] (cut : Module.Dual Bit K)

/-- A bounded raw interval into a blank carrier. All later protected
operations, including comparison, have already been constructed. -/
def Imports (D C u a : ℕ) : Prop :=
  ∀ (e g : ℕ) [NeZero e] [NeZero g] [Fintype (p.Labels e g)] [Fintype (H p e g)]
    [DecidableEq (H p e g)] (R : ℕ) (_ : 2*R < Fintype.card (H p e g))
    (b : s.Assembly e g large I F cut D C R u) [DecidableEq b.U.positions]
    (z : Tops p) (_ : Function.Surjective (Scalar.Cube.fibre (s.upper e g) 8 z))
    (w : b.Registers z), ∀ j : ℕ, j = 2 ∨ j = 3 →
      Phase.Admit w.carry j a (2*b.storage)

abbrev colors (p : B.Stationary) := (12*p.x.width+7) + (12*p.y.width+7)

theorem pulses {D C u a : ℕ} (big : 8 * Grid.Scale.mixing 5 ≤ M) (one : cut 1 = 1)
    (raw : s.Imports F large I cut D C u a) :
    s.Pulses F large I cut D C u
      (Phase.phaseCost D (colors p) (Assembly.dataTime s large I d D) a) 243 := by
  intro e g _ _ _ _ _ R small b _ z onto w
  have low : R < Fintype.card (H p e g) := by omega
  obtain ⟨act,bridge⟩ := b.operating z big low one w
  obtain ⟨p₀,o,h⟩ := Phase.product_generates
    (Phase.generates (Room.regular (primary p.x).bits e) (Deck.vertical e (primary p.x).bits))
    (Phase.generates (Room.regular (primary p.y).bits g) (Deck.vertical g (primary p.y).bits))
  have lower : Phase.Admit w.carry 2 a (2*b.storage) := raw e g R small b z onto w 2 (Or.inl rfl)
  have top : Phase.Admit w.carry 3 a (2*b.storage) := raw e g R small b z onto w 3 (Or.inr rfl)
  apply Bay.Family.more (Phase.complete act bridge p₀ o h small lower top)
  · rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

def RawSupply : Prop :=
  ∀ {M ν : ℕ} {B : Base 5 2 M ν} {p : B.Stationary}
    {K : Type} [Field K] [CharP K 2] [Algebra Bit K] [Fintype K]
    [∀ i, Fintype (B.model.Letter i)] [∀ i, Nonempty (Letters B i)]
    [Fintype (Fixed p)] (s : Setting p K) {d : ℕ} (F : K ≃ₗ[Bit] Word (Fin d))
    (large : 18 ≤ ν) (I : Finset (Fin 4)) [Fintype (s.Tests large I)]
    [DecidableEq (s.Tests large I)] (cut : Module.Dual Bit K),
    8 * Grid.Scale.mixing 5 ≤ M → cut 1 = 1 → I.card = 2 →
    ∃ a, s.Imports F large I cut (s.spreadBound (d:=d) large I) (s.recoveryBound (d:=d) large I)
      (s.reserve (d:=d) large I) a

theorem phases_of_raw (raw : RawSupply) : PhaseSupply := by
  intro M ν B p K _ _ _ _ _ _ _ s d F large I _ _ cut big one two
  obtain ⟨a,law⟩ := raw s F large I cut big one two
  exact ⟨_,_,s.pulses F large I cut big one law⟩

theorem from_raw (raw : RawSupply) : Target .cliffordT :=
  from_phases (phases_of_raw raw)

end FTQC.Walking.Setting
end
end
@[expose] public section
noncomputable section
namespace FTQC.Physical.Pump
open Compiler Matrix Ports Clock.Triangle Entrance
open scoped Classical BigOperators Kronecker
variable {I V J L T A : Type} [Fintype I] [Fintype V] [Fintype J] [Fintype L] [Fintype T]
    [DecidableEq I] [DecidableEq V] [DecidableEq J] [DecidableEq L] [DecidableEq T]
    {d j D C R k U : ℕ}

/-- A row of physical T gates on disjoint sites. -/
theorem row (G : Hardware I) : realizes G 1 (diagonal (wave 3)) := by
  let f := Gate.rot (I:=I) 3
  have e (l : List I) (h : l.Nodup) :
      gatesOp (l.map f) = diagonal (fun x => ∏ i ∈ l.toFinset, omegaPhase 3 ^ (x i).val) := by
    induction l with
    | nil => simp [gatesOp]
    | cons i l ih =>
      obtain ⟨out,distinct⟩ := List.nodup_cons.mp h
      rw [List.map_cons,gatesOp,ih distinct,List.toFinset_cons]
      change _ * (diagonal fun x : Word I => if x i = 0 then 1 else omegaPhase 3) = _
      rw [diagonal_mul_diagonal]
      congr 1
      funext x
      rw [Finset.prod_insert (by simpa using out),mul_comm]
      rcases (show ∀ b : Bit, b=0 ∨ b=1 by decide) (x i) with h|h <;> simp [h]
  have a := realizes.singleton G Finset.univ.toList (Finset.nodup_toList _) f
    (fun _ => rfl) (fun _ => Or.inl rfl)
  rw [e _ (Finset.nodup_toList _),Finset.toList_toFinset] at a
  exact a

theorem run (G : Hardware I) (level : j = 2 ∨ j = 3) :
    realizes G 8 (states j I) := by
  have turn : realizes G 7 (diagonal (fun x : Word I => (wave j x)⁻¹)) := by
    rcases level with rfl|rfl
    · have a := ((row G).pow 6).relax (show 6*1 ≤ 7 by decide)
      rw [diagonal_pow] at a
      have e : (wave 3 (I:=I)) ^ 6 = fun x => (wave 2 x)⁻¹ := by
        funext x
        have y : wave 3 x ^ 2 = wave 2 x := by
          rw [wave,← Finset.prod_pow,wave]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_mul,mul_comm,pow_mul,Grouped.lower 2]
        rw [Pi.pow_apply,show 6=2*3 from rfl,pow_mul,y,inverse_lower]
      rwa [e] at a
    have a := (row G).pow 7
    rw [diagonal_pow] at a
    simp_rw [inverse_physical]
    exact a
  exact turn.mul (realizes.all G)

def collect (M : Check V J) (E : Check V L) : Check V (J ⊕ L) where
  toFun z := both (M z) (E z)
  map_add' x y := by rw [map_add,map_add,both_add]
  map_smul' c x := by rw [map_smul,map_smul]; ext i; cases i <;> rfl

omit [DecidableEq V] [DecidableEq J] [DecidableEq L] in
theorem spread {M : Check V J} {E : Check V L}
    (a : Check.Spread M D) (b : Check.Spread E D) : Check.Spread (collect M E) (D+D) := by
  intro x
  rw [add_mul]
  exact (mass (M x) (E x)).le.trans (Nat.add_le_add (a x) (b x))

omit [DecidableEq J] [DecidableEq L] in
theorem reverse {M : Check V J} {E : Check V L}
    (a : Check.Spread (Check.trans M) D) (b : Check.Spread (Check.trans E) D) :
    Check.Spread (Check.trans (collect M E)) (D+D) := by
  intro x
  obtain ⟨p,q,rfl⟩ := obtain_pair x
  have e : Check.trans (collect M E) (both p q) = Check.trans M p + Check.trans E q := by
    refine pair_ext (fun u => ?_)
    rw [add_pair,Check.paired,Check.paired,Check.paired,pair,Fintype.sum_sum_type]
    rfl
  rw [e,mass,add_mul,mul_add]
  exact (weight_add _ _).trans ((Nat.add_le_add (a p) (b q)).trans (by omega))

/-- The physical word is a carrier, a raw vertex assignment, a
syndrome buffer and the unprotected array. -/
abbrev Line (T V J L : Type) := T ⊕ V ⊕ J ⊕ L

def rightmost (T V J L : Type) : Ports (Line T V J L) L (T ⊕ V ⊕ J) :=
  ⟨((Equiv.sumCongr (Equiv.refl T) (Equiv.sumAssoc V J L).symm).trans
    (Equiv.sumAssoc T (V ⊕ J) L).symm).trans (Equiv.sumComm _ _)⟩

def implant (T V J L : Type) [Fintype T] [Fintype V] [Fintype J] [Fintype L]
    [DecidableEq T] [DecidableEq V] [DecidableEq J] [DecidableEq L] (j : ℕ) :=
  (rightmost T V J L).embed (states j L ⊗ₖ (1 : Mat (Word (T ⊕ V ⊕ J))))

def connect (T V J L : Type) : Ports (Line T V J L) (V ⊕ T) (J ⊕ L) :=
  ⟨(Equiv.sumAssoc T V _).symm.trans
    (Equiv.sumCongr (Equiv.sumComm T V) (Equiv.refl _))⟩

def swing (J L : Type) [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L] (M : Check V T) :=
  (connect T V J L).embed ((plain V T).embed (shear M) ⊗ₖ (1 : Mat (Word (J ⊕ L))))

variable (t : Raw.Tests L V J d) (M : Check V T)

def circuit (j : ℕ) :=
  Scan.wave V (J ⊕ L) T * (swing J L M *
    (Scan.write T (collect t.δ t.e) * (implant T V J L j * Scan.wave V (J ⊕ L) T)))

abbrev depth (D : ℕ) := 1 + ((2*D+1) + ((2*(D+D)+1) + (8+1)))

theorem pattern (level : j = 2 ∨ j = 3)
    (δ : Check.Spread t.δ D) (δ' : Check.Spread (Check.trans t.δ) D)
    (e : Check.Spread t.e D) (e' : Check.Spread (Check.trans t.e) D)
    (m : Check.Spread M D) (m' : Check.Spread (Check.trans M) D) :
    Pattern (depth D) (fun _ : Unit => circuit t M j) := by
  have p : Pattern 8 (fun _ : Unit => implant T V J L j) :=
    (Pattern.free (T:=Unit) (fun G _ => run G level)).beside (rightmost T V J L)
  have h : Pattern 1 (fun _ : Unit => Scan.wave V (J ⊕ L) T) :=
    (Pattern.free (T:=Unit) (fun G _ => (plain V (J ⊕ L)).fourier_data G)).beside
      (Scan.array V (J ⊕ L) T)
  exact h.chain (((Pattern.shear_all (plain V T) m m').beside (connect T V J L)).chain
    (((Pattern.shear_all (plain V (J ⊕ L)) (spread δ e) (reverse δ' e')).beside
      (Scan.array V (J ⊕ L) T)).chain (p.chain h)))


omit [Fintype T] [Fintype V] [Fintype J] [Fintype L] [DecidableEq T]
    [DecidableEq V] [DecidableEq J] [DecidableEq L] in
theorem last (x : Word T) (z : Word V) (σ : Word J) (b : Word L) :
    (rightmost T V J L).insert (both x (both z σ)) b = both x (both z (both σ b)) := by
  funext i
  rcases i with _|_|_|_ <;> rfl

theorem prepared (j : ℕ) (N : Op (Word T) A)
    (x : Word T) (z : Word V) (σ : Word J) (b : Word L) (a : A) :
    (implant T V J L j * (Scan.wave V (J ⊕ L) T *
      ((plain T (V ⊕ J ⊕ L)).port 0 * N))) (both x (both z (both σ b))) a =
      if σ = 0 then states j L b 0 * (fourier V z 0 * N x a) else 0 := by
  rw [← last,implant,along]
  simp_rw [last,Scan.launch,eq_zero]
  by_cases h : σ = 0 <;> simp [h]

omit [Fintype T] [Fintype V] [Fintype J] [Fintype L] [DecidableEq T]
    [DecidableEq V] [DecidableEq J] [DecidableEq L] in
theorem pos (x : Word T) (z : Word V) (y : Word (J ⊕ L)) :
    (connect T V J L).insert y (both z x) = both x (both z y) := by
  funext i
  rcases i with _|_|_ <;> rfl

theorem acted (N : Op (Word (Line T V J L)) A)
    (x : Word T) (z : Word V) (y : Word (J ⊕ L)) (a : A) :
    (swing J L M * N) (both x (both z y)) a =
      N (both (x+M z) (both z y)) a := by
  rw [← pos,swing,along,← Equiv.sum_comp (plain V T).split.symm]
  change ∑ w, (plain V T).embed (shear M) ((plain V T).insert x z) ((plain V T).split.symm w) *
    N ((connect T V J L).insert y ((plain V T).split.symm w)) a = _
  simp only [at_embed,Ports.insert,Equiv.apply_symm_apply,shear,wire,of_apply,ite_mul,one_mul,
    zero_mul,← (addPair M).symm_apply_eq,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact congrArg (fun q => N q a) (pos (x+M z) z y)

abbrev data (T V J L : Type) := plain T (V ⊕ J ⊕ L)

def read (j : ℕ) (N : Op (Word T) Unit) (h : Word V) (σ : Word J) (b : Word L) :=
  ((data T V J L).port (both h (both σ b)))ᴴ *
    (circuit t M j * ((data T V J L).port 0 * N))

def preimage (M : Check V T) (N : Op (Word T) Unit) (z : Word V) (x : Word T) :=
  N (x+M z) ()

theorem branch (j : ℕ) (N : Op (Word T) Unit) (h : Word V) (σ : Word J) (b : Word L) :
    read t M j N h σ b = t.transfer (preimage M N) σ b h * Phase.pure j L := by
  ext x ⟨⟩
  rw [read,take]
  change (circuit t M j * ((plain T (V ⊕ J ⊕ L)).port 0 * N))
    (both x (both h (both σ b))) () = _
  rw [circuit,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
    Scan.wave_at,Matrix.mul_apply]
  simp only [Raw.Tests.transfer,of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [acted,Scan.write_at,show collect t.δ t.e z = both (t.δ z) (t.e z) from rfl,
    both_add,prepared,Finset.sum_eq_single (b+t.e z)]
  · have δ : σ + t.δ z = 0 ↔ t.δ z = σ :=
      ⟨fun e => by rw [← add_twice σ (t.δ z),e,zero_add],fun e => by rw [e,twiceWord]⟩
    simp only [δ,add_twice,and_true,Phase.entry,preimage]
    split <;> ring
  · intro y _ ne
    have bad : y+t.e z ≠ b := fun e => ne (by rw [← e,add_twice])
    simp [bad]
  simp


variable {c : CSS T (Word L)}

def Compatible (c : CSS T (Word L)) : Prop :=
  ∀ z, t.δ z = 0 → M z + c.rep (t.e z) ∈ c.shifts

theorem transfer (j : ℕ) (add : c.Additive) (agree : Compatible t M c)
    (h o : Word V) (b : Word L) :
    read t M j (c.encode * Phase.zero L) h (t.δ o) b =
      (pauli (M o,0) * c.encode * t.raw h o b) * Phase.pure j L := by
  rw [branch,t.after _ _ _ _ o rfl (pauli (M o,0) * c.encode)]
  intro z hz x
  rw [preimage,Phase.zero,wire_mul_entry,pauli_apply,zero_pair,sgn_zero,one_mul]
  have e : x + M z + c.rep 0 ∈ c.shifts ↔ x + M o + c.rep (t.e (z+o)) ∈ c.shifts := by
    apply c.same_shift
    rw [add_add_add_comm,add_add_add_comm x,twiceWord,zero_add,← map_add,add_left_comm]
    exact c.shifts.add_mem add.zero (agree _ (by rw [map_add,hz,twiceWord]))
  simp only [CSS.encode,of_apply,e]

theorem absent (j : ℕ) (N : Op (Word T) Unit) (h : Word V) (σ : Word J) (b : Word L)
    (empty : ¬∃ z, t.δ z = σ) : read t M j N h σ b = 0 := by
  have e : t.transfer (preimage M N) σ b h = 0 := by
    ext x u
    simp [Raw.Tests.transfer,not_exists.mp empty]
  rw [branch,e,Matrix.zero_mul]

omit [DecidableEq I] in
theorem shift (x : Word I) : pauli (x,0) = wire (fun y => y+x) := by
  ext i j
  have a : j = i + x ↔ i = j + x :=
    ⟨fun v => by rw [v,add_twice],fun v => by rw [v,add_twice]⟩
  simp [pauli,wire,a]

theorem lift (add : c.Additive) :
    ∃ f : Error L → Error T, ∀ q, pauli (f q) * c.encode = c.encode * pauli q := by
  choose z hz using fun v : Word L => Ready.character_witness add
    (WordBlock.functional (LinearMap.id : Check L L) v)
  refine ⟨fun q => (c.rep q.1,z q.2),?_⟩
  rintro ⟨u,v⟩
  have split {B : Type} [Fintype B] [DecidableEq B] (x y : Word B) : pauli (x,y) = pauli (x,0) * pauli (0,y) := by
    rw [pauli_mul,pair_zero,sgn_zero,one_smul]
    simp
  have diag : diagonal (fun x => sgn (WordBlock.functional (LinearMap.id : Check L L) v x)) =
      pauli (0,v) := by
    ext x y
    by_cases h : x = y
    · simp [pauli,h,WordBlock.functional]
    simp [pauli,h,Ne.symm h]
  change pauli (c.rep u,z v) * c.encode = c.encode * pauli (u,v)
  rw [split,split u,Matrix.mul_assoc,hz,diag,← Matrix.mul_assoc,shift,add.translate,
    Matrix.mul_assoc,shift]


def reported (r : L ↪ ℕ) (answer : Word J → Word V) (f : Error L → Error T)
    (u : Unit × Word (V ⊕ J ⊕ L)) : Error T :=
  let a := u.2 ∘ Sum.inl
  let guess := answer (u.2 ∘ Sum.inr ∘ Sum.inl)
  let b := u.2 ∘ Sum.inr ∘ Sum.inr
  f (b+t.e guess,t.decision r a)

def undo (L : Type) (answer : Word J → Word V) (u : Unit × Word (V ⊕ J ⊕ L)) : Error T :=
  (M (answer (u.2 ∘ Sum.inr ∘ Sum.inl)),0)

def patch (r : L ↪ ℕ) (answer : Word J → Word V) (f : Error L → Error T)
    (u : Unit × Word (V ⊕ J ⊕ L)) :=
  pauli (reported t r answer f u) * pauli (undo M L answer u)

omit [Fintype J] [DecidableEq V] [DecidableEq J] in
theorem finalStep (r : L ↪ ℕ) (answer : Word J → Word V) (f : Error L → Error T) :
    Pattern 20 (patch t M r answer f) :=
  (Pattern.pauli_all (reported t r answer f)).chain (Pattern.pauli_all (undo M L answer))

theorem correct (j : ℕ) (add : c.Additive) (agree : Compatible t M c)
    (r : L ↪ ℕ) {f : Error L → Error T}
    (hf : ∀ q, pauli (f q) * c.encode = c.encode * pauli q)
    (h o a guess : Word V) (b bits : Word L) (p : Error L) (α : ℂ)
    (law : t.correction r a guess bits * t.raw h o b = α • pauli p) :
    ∃ β : ℂ, (pauli (f (bits+t.e guess,t.decision r a)) * pauli (M guess,0)) *
        read t M j (c.encode * Phase.zero L) h (t.δ o) b =
      β • (pauli (M (guess+o),0) * (c.encode * (pauli p * Phase.pure j L))) := by
  let q : Error L := (bits+t.e guess,t.decision r a)
  change pauli q * t.raw h o b = _ at law
  obtain ⟨γ,swap⟩ := Ports.interchange (f q) (M (guess+o),0)
  refine ⟨γ * α,?_⟩
  have join : pauli (M guess,0) * pauli (M o,0) = pauli (M (guess+o),0) := by
    rw [pauli_mul,zero_pair,sgn_zero,one_smul,map_add]
    simp
  rw [transfer t M j add agree,Matrix.mul_assoc,Matrix.mul_assoc (pauli (M o,0)),
    Matrix.mul_assoc (pauli (M o,0)),← Matrix.mul_assoc (pauli (M guess,0)),join,
    ← Matrix.mul_assoc,swap,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (pauli (f q)),hf,Matrix.mul_assoc,← Matrix.mul_assoc (pauli q),law,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,smul_smul]

abbrev damage (D U d : ℕ) := 1 + D*U + 2*d


theorem options (j : ℕ) (add : c.Additive) (agree : Compatible t M c)
    (r : L ↪ ℕ) {f : Error L → Error T}
    (hf : ∀ q, pauli (f q) * c.encode = c.encode * pauli q)
    {answer : Word J → Word V} {B X Y i : ℕ} (repair : Check.Reliable t.δ answer R B U X Y)
    (sp : Check.Spread t.e D) (sm : Check.Spread M D)
    (small : damage D U d * i ≤ R) (u : Unit) :
    (data T V J L).Alternatives (c.encode * Phase.zero L) (circuit t M j)
      (data T V J L) (fun p : Ball L R => c.encode * Phase.noisy j p)
      (fun z => patch t M r answer f (u,z)) i (damage D U d * i) := by
  intro obs z close
  obtain ⟨a,w,rfl⟩ := obtain_pair obs
  obtain ⟨σ,bits,rfl⟩ := obtain_pair w
  obtain ⟨h,y,rfl⟩ := obtain_pair z
  obtain ⟨τ,b,rfl⟩ := obtain_pair y
  rw [both_add,both_add,mass,mass] at close
  change ∃ p : Ball L R, (pauli (f (bits+t.e (answer σ),t.decision r a)) *
    pauli (M (answer σ),0)) * read t M j (c.encode * Phase.zero L) h τ b ∈
    offsets (c.encode * Phase.noisy j p) (damage D U d * i)
  by_cases hit : ∃ v, t.δ v = τ
  · obtain ⟨v,rfl⟩ := hit
    have eq : damage D U d * i = i + D*(U*i) + 2*(i*d) := by unfold damage; ring
    have low : i ≤ R := by omega
    obtain ⟨o,p,α,truth,near,bound,law⟩ :=
      t.entrance (a:=i) (f:=i) r repair sp low σ a bits v h b (by omega) (by omega) (by omega)
    obtain ⟨β,act⟩ := correct t M j add agree r hf h o a (answer σ) b bits p α law
    refine ⟨⟨p,by omega⟩,?_⟩
    rw [← truth,act]
    apply Submodule.smul_mem
    apply offsets.error
    refine (wt_le_parts _).trans ?_
    change weight (M (answer σ + o)) + weight (0 : Word T) ≤ _
    rw [show weight (0 : Word T) = 0 by simp [weight],add_zero]
    exact ((sm _).trans (Nat.mul_le_mul_left D near)).trans (by omega)
  refine ⟨⟨0,by simp⟩,?_⟩
  rw [absent _ _ _ _ _ _ _ hit,Matrix.mul_zero]
  exact Submodule.zero_mem _


abbrev price (A D U d : ℕ) := 4*A + Allows.response (depth D) 20 (damage D U d)

/-- The same physical maps work for the two state levels. The raw
interval is measured once, with feed-forward driven entirely by its
observed report. The carrier need agree with the vertex chart only
on differences of true origins. -/
theorem supply {A w : ℕ} (s : WordBlock T L A C R)
    (level : j = 2 ∨ j = 3) (agree : Compatible t M s.code)
    {answer : Word J → Word V} {B X Y : ℕ} (repair : Check.Reliable t.δ answer R B U X Y)
    (δ : Check.Spread t.δ D) (δ' : Check.Spread (Check.trans t.δ) D)
    (e : Check.Spread t.e D) (e' : Check.Spread (Check.trans t.e) D)
    (m : Check.Spread M D) (m' : Check.Spread (Check.trans M) D)
    (room : s.area + Fintype.card (V ⊕ J ⊕ L) ≤ w) :
    Phase.Admit s j (price A D U d) w := by
  intro l n P E _ _ _ _ z g size
  obtain ⟨f,hf⟩ := lift s.add
  let r : L ↪ ℕ := ⟨fun i => (Fintype.equivFin L i).val,
    fun _ _ eq => (Fintype.equivFin L).injective (Fin.ext eq)⟩
  have a : (Phase.blank s).flat = s.code.encode * Phase.zero L := by
    rw [← s.flat,Bay.flat,Bay.flat,Matrix.mul_assoc]
    rfl
  refine ((Phase.blank s).beside_alternatives s.bay z (data T V J L) g
    (Nat.le_trans (Nat.add_le_add_right room _) size)
    (pattern t M level δ δ' e e' m m') (finalStep t M r answer f)
    (fun _ (p : Ball L R) => Phase.noisy j p) (k:=damage D U d) (m:=l) ?_).map
    (fun _ _ a => a ())
  intro u i hi
  rw [a,s.flat]
  exact options t M j s.add agree r hf repair e m hi u

end FTQC.Physical.Pump
end
end
