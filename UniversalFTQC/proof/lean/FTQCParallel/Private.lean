module

public import FTQCParallel.Bath
public import FTQCParallel.Intake

/-! # Private optimal parallel Clifford+T computation

Use the same horizontal and vertical covers, storage, raw admissions
and recovery constants as the public construction. The controller is
changed to dispose of the separated register without a read.
-/

@[expose] public section
noncomputable section
namespace FTQC.Flagship.Room

open JetGroup JetGroup.Trunc Physical
open scoped Classical

variable {I L : Type} [Fintype I] [DecidableEq I] [Group L] [Fintype L] [DecidableEq L]
    {m s k c q w j v R D C r : ℕ} {X : Moves m k} {Y : Moves s c} {t : WordBlock I L D C R}

theorem private_install (p : Positions L X Y 3 (c+1) r) (root : Fin s)
    (act : Actions t q w) (rot : Rotates t j v) {W U B : ℕ}
    (fit : w ≤ W * Fintype.card L) (extra : v ≤ W * Fintype.card L)
    (large : Fintype.card L ≤ U*(m*s)) (small : m*s ≤ B*R) :
    Nonempty (PrivatePlant (budget k c D C r q j W U B) X Y root) := by
  let a := 183*W*U+1
  let n := a*(m*s)
  let d := Positions.charge r D q
  let rate := Allows.lossRate D C (Operations.fee 3 k c D d j)
  let loss := rate * a * B + 1
  let start : Fin (c+1) × Fin s := (0,root)
  have space : 183*(W*Fintype.card L) ≤ n := by
    unfold n a
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_left _ large).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))
  have enough : rate * n ≤ R * loss := by
    unfold n loss
    rw [← mul_assoc, mul_comm R,add_mul,one_mul,mul_assoc (rate*a)]
    exact (Nat.mul_le_mul_left _ small).trans (Nat.le_add_right _ _)
  exact (p.table inputRows start act).private_plant (A:=a) (n:=n) (loss:=loss)
    (p.phases inputRows start rot) (by omega) (by omega)
    (Nat.le_mul_of_pos_left _ (by unfold a; omega)) le_rfl (by unfold loss; omega) enough

variable {K F : Type} [Field K] [CharP K 2] [Field F] [CharP F 2] {i z : ℕ}
   (x : Binary K i) (y : Binary F z) (e g : ℕ) [NeZero e] [NeZero g]
   [NeZero (g+4)]

variable [Fintype (Shaped K F e g)] [DecidableEq (Shaped K F e g)]

theorem private_deck {t : WordBlock I (Shaped K F e g) D C R} (pos : 1 ≤ z)
    (act : Actions t q w) (rot : Rotates t j v) {W B : ℕ}
    (fit : w ≤ W * Fintype.card (Shaped K F e g)) (extra : v ≤ W * Fintype.card (Shaped K F e g))
    (small : Fintype.card (Shaped K F e g) ≤ B*R) :
    Nonempty (PrivatePlant (constant i z D C q j W B) (Deck.moves e x) (Deck.moves g y) (Deck.root g y)) := by
  have sz := count x y e g
  obtain ⟨p⟩ := rectangle x y e g pos
  refine private_install p _ act rot fit extra sz.le ?_
  rw [sz] at small
  exact (Nat.le_mul_of_pos_left _ (show 0 < capacity z from pow_pos (by decide) _)).trans small

end FTQC.Flagship.Room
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

section Factory
open Assembly
variable {s large I F cut} {D C u j v a : ℕ}

theorem private_at (plan : s.Plan) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (one : cut 1 = 1) (two : I.card = 2)
    (rot : s.Pulses F large I cut D C u j v)
    (e g : ℕ) [NeZero g] [Fintype (Jets.Deck p.x.k e)] [Fintype (Jets.Deck p.y.k (g+3))]
    [Fintype (p.Labels (e+1) (g+4))]
    {R : ℕ} (small : 2*R < Fintype.card (H p (e+1) (g+4)))
    (hi : Fintype.card (H p (e+1) (g+4)) ≤ (2*a)*R)
    (fit : Enough (p:=p) (e+1) (g+4) (Fintype.card (s.Index large I)) d D C R u) :
    Nonempty (PrivatePlant (outlay s large I d D C u j v a)
      (Deck.moves (e+1) (primary p.x).bits) (Deck.moves g (primary p.y).bits)
      (Deck.root g (primary p.y).bits)) := by
  have low : R < Fintype.card (H p (e+1) (g+4)) := by omega
  obtain ⟨b,z,onto,⟨w⟩⟩ := s.installedRegisters e (g+3) F large I cut plan big fit one two low
  have act := (b.operating z big low one w).1
  have power : Rotates w.data j (v*b.storage) := rot _ _ R small b z onto w
  have work := b.storage_le fit
  let N := Fintype.card (H p (e+1) (g+4))
  have bound : (3+v)*b.storage ≤ (3+v) * areaFactor s large I d u * 3 * N := by
    rw [mul_assoc _ 3 N, mul_assoc (3+v)]
    exact Nat.mul_le_mul_left _ (work.trans (Nat.mul_le_mul_left _ (by unfold N; omega)))
  rw [add_mul] at bound
  exact Room.private_deck (primary p.x).bits (primary p.y).bits (e+1) g (primary p.y).pos
    act power (by exact (Nat.le_add_right _ _).trans bound)
    (by exact (Nat.le_add_left _ _).trans bound) hi

end Factory


theorem private_family (plan : s.Plan) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (one : cut 1 = 1) (two : I.card = 2)
    (rot : s.Angles F large I cut) : ∃ k f, PrivateFamily k (primary p.x) (primary p.y) f 0 := by
  obtain ⟨j,v,h⟩ := rot
  let a := s.ratio (d:=d) large I
  let u := s.reserve (d:=d) large I
  let D := s.spreadBound (d:=d) large I
  let C := s.recoveryBound (d:=d) large I
  refine ⟨outlay s large I d D C u j v a,a,?_⟩
  intro e g _ _ he _
  cases e with
  | zero => omega
  | succ e =>
    let : Fintype (Jets.Deck p.x.k e) := Fintype.ofEquiv _ (encode (e+1) (primary p.x).bits)
    let : Fintype (Jets.Deck p.y.k (g+3)) := Fintype.ofEquiv _ (encode (g+4) (primary p.y).bits)
    let : Fintype (p.Labels (e+1) (g+4)) := Fintype.ofEquiv _ (split p (e+1) (g+4)).symm
    have hn : a ≤ Fintype.card (H p (e+1) (g+4)) := by
      rw [Fintype.card_prod,Fintype.card_eq_nat_card,Trunc.card _ (primary p.x).bits]
      exact ((Nat.le_of_lt_succ he).trans (grows e _ (primary p.x).pos)).trans
        (Nat.le_mul_of_pos_right _ Fintype.card_pos)
    obtain ⟨R,small,lo,top,hi⟩ := radius (by unfold a ratio; omega) hn
    have low : Cost.slope p (Fintype.card (s.Index large I)) d * R ≤
        Fintype.card (H p (e+1) (g+4)) := by
      unfold a ratio at lo
      rwa [Nat.add_sub_cancel] at lo
    exact private_at plan big one two h e g small hi
      (Cost.enough (p:=p) (e+1) (g+4) low top le_rfl le_rfl)


/-- Keep all ordinary reports and the final adversary memory. The
only inaccessible outputs here are private Kraus indices, in particular
the bath receiving the old logical values at a physical reset. -/
theorem private_optimal : Joint.Target .cliffordT := by
  have phase : PhaseSupply := phases_of_raw raw
  let M := 2*(8 * Grid.Scale.mixing 5 + 5)+1
  let ν := JetWalk.Return.cutoff (2+5) + 18
  have big : 8 * Grid.Scale.mixing 5 ≤ M := by unfold M; omega
  have large : 18 ≤ ν := Nat.le_add_left _ _
  have enough : JetWalk.Return.cutoff (2+5) ≤ 2^ν :=
    (Nat.le_add_right _ _).trans (Nat.lt_two_pow_self (n:=ν)).le
  obtain ⟨B,⟨p⟩⟩ := Base.Stationary.possible 5 M ν (by unfold M; omega) (by omega) enough
  let : ∀ i, Fintype (B.model.Letter i) := fun _ => @Fintype.ofFinite _ (letterFinite B.w B.unique)
  let : ∀ i, Nonempty (Letters B i) := fun i => ⟨B.model.letter (keep i) none⟩
  let : Fintype (Fixed p) := Fintype.ofFinite _
  obtain ⟨d,nd,s,⟨plan⟩⟩ := common p (show Odd M from ⟨_,rfl⟩)
  let : Fintype (GaloisField 2 d) := Fintype.ofFinite _
  let F := (Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 d)
    (GaloisField.finrank 2 (NeZero.ne d))).equivFun
  obtain ⟨cut,one⟩ := Module.Projective.exists_dual_eq_one Bit
    (one_ne_zero : (1 : GaloisField 2 d) ≠ 0)
  let I : Finset (Fin 4) := {0,1}
  have two : I.card = 2 := by decide
  let : Fintype (s.Tests large I) := Fintype.ofFinite _
  obtain ⟨_,_,works⟩ := s.private_family F large I cut plan big one two
    (phase s F large I cut big one two)
  exact from_private works


end FTQC.Walking.Setting
end
end
@[expose] public section
noncomputable section
namespace FTQC.Flagship.Converse

open Matrix
open scoped Classical

variable {l n r C d B : ℕ} {m : Installation l n} {row : Row}

theorem empty_cut (h : First m row 0) (u : Request l) (hu : u.layer.logical row) :
    m.strategy.cutAt m.strategy.start (path u) = .done true := by
  have length := (h u hu).2.1
  rw [test,Strategy.compile] at length
  rw [path,Strategy.cutAt]
  cases e : m.strategy.step m.strategy.start u.layer with
  | done v =>
    have a : v.1 = 0 := (Physical.silent 0 v.1).symm.trans (Physical.silent 0 0)
    simp [Program.bind,a,Strategy.cutAt]
  | ask a k =>
    rw [e,Program.bind,Program.depth] at length
    omega

/-- Even a single wire separates the empty instruction from H.
At depth zero the encoder and output map would give identical actions. -/
theorem positive (h : First m row d) (hl : 1 ≤ l) : 1 ≤ d := by
  by_contra! hd
  have zero : d = 0 := by omega
  subst d
  let i : Fin l := ⟨0,hl⟩
  let e : Request l := ⟨[],List.Pairwise.nil⟩
  let a : Request l := ⟨[.had i],by simp⟩
  have he : e.layer.logical row := fun _ hw => by cases hw
  have ha : a.layer.logical row := by
    intro w hw
    have e : w = .had i := List.mem_singleton.mp hw
    subst w
    trivial
  let ρ : Mat (Bits l) := Matrix.single (0 : Bits l) 0 (1 : ℂ)
  have eq : act (gatesOp e.ops) ρ = act (gatesOp a.ops) ρ := by
    have p := marg m e (h e he).2.2 ρ
    have q := marg m a (h a ha).2.2 ρ
    rw [empty_cut h e he] at p
    rw [empty_cut h a ha] at q
    exact p.symm.trans q
  change act 1 ρ = act (1 * hadK i) ρ at eq
  rw [Matrix.one_mul] at eq
  have ne : (0 : Bits l) ≠ Pi.single i 1 := fun z => by
    have t := congrFun z i
    simp at t
  have val : hadK i 0 0 = rootHalf := by
    simp [hadK,pauli,ne,pair]
  have t := congrArg (fun M : Mat (Bits l) => M 0 0) eq
  dsimp only [ρ] at t
  rw [on_unit,on_unit,Matrix.one_apply_eq,val,mul_comm rootHalf,rootHalf_sq] at t
  norm_num at t

theorem lower_all (bd : m.graph.bounded C) (h : First m row d) (hl : 1 ≤ l) :
    1 ≤ d ∧ l * digits l ≤ 10 * price C * n * d := by
  by_cases wide : 32 ≤ l
  · exact lower bd h wide
  have p := positive h hl
  have a : Nat.log 2 l < 5 := Nat.log_lt_of_lt_pow (by omega : l ≠ 0) (by omega)
  refine ⟨p,?_⟩
  calc
    _ ≤ n * 10 := Nat.mul_le_mul (width m) (by unfold digits; omega)
    _ = 10 * n := mul_comm _ _
    _ ≤ 10 * price C * n := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by unfold price; omega))
    _ ≤ _ := Nat.le_mul_of_pos_right _ p

theorem order (bd : m.graph.bounded C) (h : First m row d)
    (hl : 1 ≤ l) (hr : 1 ≤ r) (space : n ≤ B*l*r) :
    1 ≤ d ∧ stages l r ≤ 10*price C*B*d := by
  obtain ⟨p,w⟩ := lower_all bd h hl
  refine ⟨p,(divUp_le hr).mpr ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < l by omega)
  calc
    _ ≤ _ := w
    _ ≤ 10 * price C * (B*l*r) * d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ space)
    _ = _ := by ring


def instruction (u : Layer (Fin l)) : Program (Fin l) Unit := .ask u fun _ => .done ()

def time (m : Installation l n) (u : Layer (Fin l)) : ℕ :=
  (m.strategy.compile m.strategy.start (instruction u)).depth

/-- Attainment concerns every legal layer, including overlapping
reset, gate and read sets. The implementation may use a different
number of steps depending on the report. -/
def Peak (m : Installation l n) (row : Row) (d : ℕ) : Prop :=
  (∀ u, Layer.logical row u → time m u ≤ d) ∧
    ∃ u, Layer.logical row u ∧ time m u = d

theorem peak {k : ℕ} (sim : m.Simulates row C k) :
    ∃ d, Peak m row d ∧ First m row d ∧ d ≤ C*2*k := by
  have costBound (u : Layer (Fin l)) (hu : u.logical row) : time m u ≤ C*2*k := by
    have h := (sim.2 (instruction u) ⟨hu,fun _ => trivial⟩).2.1
    have len : (instruction u).depth ≤ 1 := Nat.succ_le_succ (Finset.sup_le (fun _ _ => le_rfl))
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left len 1)))
  let depths := (Finset.range (C*2*k+1)).filter fun e =>
    ∃ u : Layer (Fin l), u.logical row ∧ time m u = e
  have hit (u : Layer (Fin l)) (hu : u.logical row) : time m u ∈ depths :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (costBound u hu)),u,hu,rfl⟩
  let v : Request l := ⟨[],List.Pairwise.nil⟩
  have ne : depths.Nonempty := ⟨_,hit v.layer (fun _ hw => by cases hw)⟩
  have top := Finset.mem_filter.mp (Finset.max'_mem depths ne)
  have bound : ∀ u : Layer (Fin l), u.logical row → time m u ≤ depths.max' ne :=
    fun u hu => Finset.le_max' _ _ (hit u hu)
  refine ⟨depths.max' ne,⟨bound,top.2⟩,?_,Nat.le_of_lt_succ (Finset.mem_range.mp top.1)⟩
  intro u hu
  obtain ⟨hw,_,eq⟩ := first sim u hu
  exact ⟨hw,bound u.layer hu,eq⟩

end FTQC.Flagship.Converse
end
end
@[expose] public section
noncomputable section
namespace FTQC.Flagship

open Converse

/-- Exact adaptive public instruments and private output channels on
one installed Clifford+T processor. The maximum time over all single
layers lies between explicit multiples of the same integer stage count. -/
theorem optimal_parallel :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ l r : ℕ, 1 ≤ l → 1 ≤ r →
      ∃ n, 1 ≤ n ∧ l*r ≤ C*n ∧ n ≤ C*l*r ∧
        ∃ m : Installation l n, m.Simulates .cliffordT C (stages l r) ∧
          Joint.Extra m .cliffordT C ∧
          ∃ d, Peak m .cliffordT d ∧ 1 ≤ d ∧
            stages l r ≤ 10*price C*C*d ∧ d ≤ C*2*stages l r := by
  obtain ⟨C,pos,all⟩ := Walking.Setting.private_optimal
  refine ⟨C,pos,fun l r hl hr => ?_⟩
  obtain ⟨n,hn,low,high,m,sim,joint⟩ := all l r hl hr
  obtain ⟨d,p,h,cost⟩ := peak sim
  obtain ⟨paid,lb⟩ := order sim.1 h hl hr high
  exact ⟨n,hn,low,high,m,sim,joint,d,p,paid,lb,cost⟩

end FTQC.Flagship
end
end
