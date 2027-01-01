module

public import FTQCParallel
public import FTQCParallel.JetGroup

@[expose] public section
noncomputable section
namespace FTQC.Flagship
open Matrix Compiler Grouped
open scoped BigOperators Kronecker ComplexConjugate

/-! # Parallel fault tolerance with logarithmic routing

One fixed installation for each width.  The integer time parameter
uses the binary digit length, including the small case L = 1.
The adversarial denominator in Simulates is the same constant as
the degree, width and time bounds.
-/

def digits (l : ℕ) := Nat.log 2 l + 1

def stages (l r : ℕ) := divUp (digits l) r

def Target (row : Row) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ l r : ℕ, 1 ≤ l → 1 ≤ r → Fits row C l r (stages l r)

theorem stages_pos (l : ℕ) {r : ℕ} (hr : 1 ≤ r) : 1 ≤ stages l r := by
  by_contra! h
  have e := (divUp_le hr).mp (show divUp (digits l) r ≤ 0 by exact Nat.le_of_lt_succ h)
  simp [digits] at e

theorem stages_cover (l : ℕ) {r : ℕ} (hr : 1 ≤ r) : digits l ≤ stages l r * r :=
  (divUp_le hr).mp le_rfl

theorem one_stage {l r : ℕ} (h : digits l ≤ r) : stages l r = 1 := by
  have hr : 1 ≤ r := le_trans (Nat.succ_pos _) h
  exact le_antisymm ((divUp_le hr).mpr (by simpa using h)) (stages_pos _ hr)

theorem linear (l : ℕ) : stages l 1 = digits l := by simp [stages,divUp]

/-- Every old power-law endpoint follows on the same installations. -/
theorem Target.installed {row : Row} (ht : Target row) : Installed row := by
  obtain ⟨C,hC,ht⟩ := ht
  intro m hm
  refine ⟨C*m,Nat.mul_pos hC (by omega),?_⟩
  intro l r hl hr
  obtain ⟨_,lo,_⟩ := Scale.root hm hl
  have d : digits l ≤ m*rootScale m l ^ 2 := by
    apply Nat.succ_le_of_lt
    apply Nat.log_lt_of_lt_pow (by omega : l ≠ 0)
    rw [mul_comm m,pow_mul]
    exact lo.trans_lt (Nat.pow_lt_pow_left
      ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt (Nat.lt_two_pow_self)) (by omega))
  apply (ht l r hl hr).enlarge (Nat.le_mul_of_pos_right _ (by omega))
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  apply (divUp_le hr).mpr
  rw [mul_assoc]
  exact d.trans (Nat.mul_le_mul_left _ ((divUp_le hr).mp le_rfl))

theorem Target.parallel {row : Row} (ht : Target row) : Parallel row :=
  parallel_of_installed ht.installed

/-! A local step is an invertible linear map on all live roles.
The masks and the sequence of steps are free to change, while the
translation list is installed in advance. -/

abbrev Tape (a m : ℕ) := Word (Fin a × Fin m)
abbrev Step (a m : ℕ) := Tape a m ≃ₗ[Bit] Tape a m
abbrev Moves (m k : ℕ) := Fin k → Equiv.Perm (Fin m)

variable {a m k s n l r K : ℕ}

def Local (moves : Moves m k) (A : Step a m) : Prop :=
  ∃ c : Fin a → Fin a → Fin k → Fin m → Bit, ∀ x i u,
    A x (i,u) = ∑ j, ∑ b, c i j b u * x (j,(moves b).symm u)

def product : List (Step a m) → Step a m
  | [] => LinearEquiv.refl Bit _
  | b :: bs => b.trans (product bs)

theorem product_append (u v : List (Step a m)) : product (u ++ v) =
    (product u).trans (product v) := by
  induction u with
  | nil => rfl
  | cons b bs h => rw [List.cons_append,product,h,product]; rfl

/-- One bounded protected call at the true installed width.
All temporary values on the live roles survive an artificial cut. -/
def Piece (g : Bank m n) (t : Frame n (Tape a m)) (moves : Moves m k) (s : ℕ) : Prop :=
  ∀ u : List (Step a m), (∀ A ∈ u, Local moves A) → u.length ≤ s →
    g.Map t t 1 (wire (product u))

namespace Piece
variable {g : Bank m n} {t : Frame n (Tape a m)} {moves : Moves m k}

theorem execute (h : Piece g t moves s) (u : List (Step a m))
    (ok : ∀ A ∈ u, Local moves A) {d : ℕ} (cap : u.length ≤ d*s) :
    g.Map t t d (wire (product u)) := by
  induction d generalizing u with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (show u.length = 0 by simpa using cap)
    subst u
    have e₀ : wire (product ([] : List (Step a m))) = 1 := by
      ext i j
      change (if i = j then (1:ℂ) else 0) = _
      rw [Matrix.one_apply]
    rw [e₀]; exact Bank.Map.unit _ _
  | succ d ih =>
    have first := h (u.take s) (fun A ha => ok A (List.mem_of_mem_take ha))
      (by simp)
    have last := ih (u.drop s) (fun A ha => ok A (List.mem_of_mem_drop ha))
      (by rw [List.length_drop]; rw [Nat.succ_mul] at cap; omega)
    have z := first.seq last
    rw [wire_mul,add_comm] at z
    have eq := product_append (u.take s) (u.drop s)
    rw [List.take_append_drop] at eq
    rw [eq]; exact z

/-- A genuine nonempty final piece, including a final piece of one
step. The same price and error contract hold for the whole program. -/
theorem last_batch (h : Piece g t moves s) (u : List (Step a m))
    (ok : ∀ A ∈ u, Local moves A) {q b : ℕ} (len : u.length = q*s + b)
    (hb : 0 < b) (short : b < s) :
    divUp u.length s = q+1 ∧ g.Map t t (q+1) (wire (product u)) := by
  have hs : 0 < s := by omega
  have cap : u.length ≤ (q+1)*s := by rw [Nat.succ_mul]; omega
  refine ⟨le_antisymm ((divUp_le hs).mpr cap) ?_,h.execute u ok cap⟩
  by_contra! e
  have := (divUp_le hs).mp (show divUp u.length s ≤ q by omega)
  omega

theorem bound (h : Piece g t moves s) (u : List (Step a m))
    (ok : ∀ A ∈ u, Local moves A) (len : u.length ≤ K*digits l)
    (hr : 1 ≤ r) (size : r ≤ s) :
    g.Map t t (K*stages l r) (wire (product u)) := by
  apply h.execute u ok
  rw [mul_assoc]
  exact len.trans (Nat.mul_le_mul_left _
    ((stages_cover l hr).trans (Nat.mul_le_mul_left _ size)))

end Piece

/-! ## Two changing partners and one aligned nonlinear call -/

/-- Three specified logical roles. All others are live across cuts
and are returned to zero only at the end of a whole route. -/
structure Lanes (a : ℕ) where
  key : Fin 3 ↪ Fin a

namespace Lanes
variable (b : Lanes a)

def pad (x y z : Bits m) : Tape a m := fun p =>
  if p.1 = b.key 0 then x p.2 else
  if p.1 = b.key 1 then y p.2 else
  if p.1 = b.key 2 then z p.2 else 0

def read (i : Fin 3) (w : Tape a m) : Bits m := fun u => w (b.key i,u)

def fork (x : Bits m) := b.pad x x x

@[simp] theorem read_pad (x y z : Bits m) :
    b.read 0 (b.pad x y z) = x ∧ b.read 1 (b.pad x y z) = y ∧
    b.read 2 (b.pad x y z) = z := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> simp [read,pad,b.key.injective.eq_iff]

def Route (moves : Moves m k) (limit : ℕ) :=
  ∀ π σ : Equiv.Perm (Fin m), ∃ u : List (Step a m),
    (∀ A ∈ u, Local moves A) ∧ u.length ≤ limit ∧
    ∀ x y z, product u (b.pad x y z) = b.pad x (y ∘ π) (z ∘ σ)

def rot (S : Finset (Fin m)) (w : Tape a m) :=
  omegaPhase 3 ^ Mix.power S (b.read 0 w)

def pair (S : Finset (Fin m)) (w : Tape a m) :=
  sgn (∑ i ∈ S, b.read 0 w i * b.read 1 w i)

def triple (S : Finset (Fin m)) (w : Tape a m) :=
  sgn (∑ i ∈ S, b.read 0 w i * (b.read 1 w i * b.read 2 w i))

def pulse (v : Mix (Fin m)) (w : Tape a m) :=
  v.pulse (b.read 0 w) (b.read 1 w) (b.read 2 w)

/-- Equality on the loaded subspace. The return path can be a
different routed program from the forward one. -/
theorem erase (us : List (Gate (Fin m)))
    (dis : us.Pairwise fun u v => Disjoint u.onSites v.onSites)
    (hw : ∀ u ∈ us, u.allowed .cliffordT false)
    (U V : Step a m) (f : ∀ x y z,
      U (b.pad x y z) = b.pad x (y ∘ (Mix.compile us).first) (z ∘ (Mix.compile us).next))
    (g : ∀ x y z, V (b.pad x y z) = b.pad x
        (y ∘ (Mix.compile us).first.symm) (z ∘ (Mix.compile us).next.symm)) :
    wire V * (diagonal (b.pulse (Mix.compile us)) * (wire U * wire (b.fork (m:=m)))) =
      wire (b.fork (m:=m)) * diagonal (chord us) := by
  ext w x
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,wire_mul_entry,wire_mul_entry,
    mul_diagonal,mul_diagonal]
  have undo : V (U (b.fork x)) = b.fork x := by
    rw [fork,f,g]
    simp [Function.comp_def]
  have phase : b.pulse (Mix.compile us) (U (b.fork x)) = chord us x := by
    rw [fork,f,pulse,(b.read_pad _ _ _).1,(b.read_pad _ _ _).2.1,
      (b.read_pad _ _ _).2.2,Mix.phased,Mix.pack us dis hw]
  simp only [wire,of_apply,phase,undo]

end Lanes

/-- A physical array with fixed graph, price and error accounting.
The separate routing input concerns only binary linear maps. The
nonlinear primitive is aligned and has no permutation parameter. -/
structure Array (g : Bank m n) (a k s limit : ℕ) where
  lanes : Lanes a
  moves : Moves m k
  route : lanes.Route moves limit
  tape : Frame n (Tape a m)
  piece : Piece g tape moves s
  load : g.Map g.port tape 1 (wire lanes.fork)
  release : Process (Tape a m) (Bits m)
  drop : g.Do tape g.port 1 release
  undo : release.comp (act (wire lanes.fork)) = LinearMap.id
  io : g.Pair g.port 1
  phase : ∀ S, g.Map tape tape 1 (diagonal (lanes.rot S))
  pair : ∀ S, g.Map tape tape 1 (diagonal (lanes.pair S))
  cubic : ∀ S, g.Map tape tape 1 (diagonal (lanes.triple S))

def calls (K d : ℕ) := 25 + (1 + K*d + 5 + K*d + 1)

namespace Array
variable {g : Bank m n} {limit : ℕ} (A : Array g a k s limit)

theorem pulse (v : Mix (Fin m)) :
    g.Map A.tape A.tape 5 (diagonal (A.lanes.pulse v)) := by
  have small := (A.phase (v.picks .s)).together (A.phase (v.picks .s))
  have h₀ : (fun w : Tape a m => A.lanes.rot (v.picks .s) w * A.lanes.rot (v.picks .s) w) =
      fun w => omegaPhase 2 ^ Mix.power (v.picks .s) (A.lanes.read 0 w) := by
    funext w
    rw [Lanes.rot,← sq,← pow_mul,mul_comm,pow_mul,lower 2]
  rw [h₀] at small
  exact ((small.together (A.phase (v.picks .t))).together (A.pair (v.picks .cz))).together
    (A.cubic (v.picks .ccz))

include A in
theorem run (us : List (Gate (Fin m)))
    (dis : us.Pairwise fun u v => Disjoint u.onSites v.onSites)
    (hw : ∀ u ∈ us, u.allowed .cliffordT false)
    (len : limit ≤ K*digits l) (hr : 1 ≤ r) (size : r ≤ s) :
    g.Map g.port g.port (1 + K*stages l r + 5 + K*stages l r + 1)
      (diagonal (chord us)) := by
  let v := Mix.compile us
  obtain ⟨u,ok,small,h⟩ := A.route v.first v.next
  obtain ⟨w,ok',small',h'⟩ := A.route v.first.symm v.next.symm
  have f := A.piece.bound u ok (small.trans len) hr size
  have b := A.piece.bound w ok' (small'.trans len) hr size
  have q := Bank.Do.seq (((A.load.seq f).seq (A.pulse v)).seq b) A.drop
  rw [A.lanes.erase us dis hw _ _ h h'] at q
  have cancel : A.release.comp (act (wire A.lanes.fork * diagonal (chord us))) =
      act (diagonal (chord us)) := by
    have z : act (wire A.lanes.fork * diagonal (chord us)) =
        (act (wire A.lanes.fork)).comp (act (diagonal (chord us))) :=
      LinearMap.ext fun ρ => (act_mul _ _ ρ).symm
    rw [z,← LinearMap.comp_assoc,A.undo,LinearMap.id_comp]
  rw [cancel] at q
  exact q

include A in
theorem compile (len : limit ≤ K*digits l) (hr : 1 ≤ r) (size : r ≤ s)
    (x : Layer (Fin m)) (hx : x.logical .cliffordT) :
    g.Can g.port g.port (calls K (stages l r)) x.ideal.branch :=
  A.io.layer x (A.run _ x.disjoint hx len hr size)

end Array

/-- K is fixed before both size parameters. A call costs at most K
physical layers. The price and the denominator are independent of the
number of calls. The capacity is compared with all n physical sites. -/
structure Board (K l r : ℕ) where
  m : ℕ
  s : ℕ
  n : ℕ
  a : ℕ
  k : ℕ
  room : l ≤ m
  slack : r ≤ s
  columns : m ≤ K*l
  rows : s ≤ K*r
  roles : a ≤ K
  moves : k ≤ K
  lower : m*s ≤ K*n
  upper : n ≤ K*(m*s)
  bank : Bank m n
  array : Array bank a k s (K*digits l)
  degree : bank.layout.graph.bounded K
  price : bank.price ≤ K
  correct : bank.layout.code.Corrects bank.cap
  retained : 1 ≤ bank.b
  slots : 1 ≤ bank.slots
  loss : ℕ
  cap : n < (bank.cap+1)*loss
  denom : (bank.b+1)*bank.slots*loss ≤ bank.denom
  bound : bank.denom ≤ K

def allowance (K : ℕ) := K + K*(K*K) + (32+2*K)*K

namespace Board
variable (b : Board K l r)

theorem safe (hr : 1 ≤ r) :
    b.bank.Safe (calls K (stages l r)) (allowance K) (stages l r) := by
  have h : K ≤ allowance K := by unfold allowance; omega
  refine ⟨b.retained,b.slots,fun i => (b.degree i).trans h,b.correct,
    fun _ hp => Compiler.margin b.cap b.denom hp,?_,b.bound.trans h⟩
  have u : calls K (stages l r) ≤ (32+2*K)*stages l r := by
    rw [add_mul,mul_assoc]; unfold calls
    have := stages_pos l hr
    omega
  calc
    _ ≤ (32+2*K)*stages l r*K := Nat.mul_le_mul u b.price
    _ = (32+2*K)*K*stages l r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

include b in
theorem fits (hl : 1 ≤ l) (hr : 1 ≤ r) : Fits .cliffordT (allowance K) l r (stages l r) := by
  obtain ⟨M,_,_,ok⟩ := Bank.install (b.safe hr) (b.array.compile le_rfl hr b.slack)
  have lo := (Nat.mul_le_mul b.room b.slack).trans b.lower
  have hn : 1 ≤ b.n := by
    by_contra! h
    rw [show b.n = 0 by omega,mul_zero] at lo
    exact (Nat.mul_pos hl hr).not_ge lo
  refine ⟨b.n,hn,lo.trans (Nat.mul_le_mul_right _ (by unfold allowance; omega)),b.upper.trans ?_,
    _,Installation.restricted (Fin.castLEEmb b.room) M ok⟩
  calc
    _ ≤ K*(K*l*(K*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul b.columns b.rows)
    _ = K*(K*K)*l*r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold allowance; omega))

end Board

def Supply : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ l r : ℕ, 1 ≤ l → 1 ≤ r → Nonempty (Board K l r)

/-- Conditional logarithmic compiler, with the original prefix, noise,
graph, fixed decoder and adaptive execution definitions. -/
theorem from_arrays (h : Supply) : Target .cliffordT := by
  obtain ⟨K,hK,boards⟩ := h
  refine ⟨allowance K,by unfold allowance; omega,?_⟩
  intro l r hl hr
  obtain ⟨b⟩ := boards l r hl hr
  exact b.fits hl hr

namespace Piece
variable {g : Bank m n} {t : Frame n (Tape a m)} {moves : Moves m k}

/-- An installed left translation on all roles. -/
def shift (π : Equiv.Perm (Fin m)) : Step a m :=
  LinearEquiv.funCongrLeft Bit Bit ((Equiv.refl (Fin a)).prodCongr π.symm)

theorem allowed (v : Fin k) : Local moves (shift (a:=a) (moves v)) := by
  refine ⟨fun i j b _ => if j = i ∧ b = v then 1 else 0,?_⟩
  intro x i u
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single v]
    · simp only [ite_true,and_self,one_mul]; rfl
    · intro b _ h; simp [h]
    · simp
  · intro j _ h; simp [h]
  · simp

/-- The first s rotations of the whole bank survive a cut, and the
last installed translation has its own nonempty piece. At s = 1
these are two full pieces. -/
theorem partial_test (h : Piece g t moves s) (v w : Fin k) (hs : 1 ≤ s) :
    let u := List.replicate s (shift (a:=a) (moves v)) ++ [shift (moves w)]
    divUp u.length s = 2 ∧ g.Map t t 2 (wire (product u)) ∧
      (∀ x i y, product u x (i,y) =
        product (List.replicate s (shift (moves v))) x (i,(moves w).symm y)) := by
  intro u
  have ok : ∀ A ∈ u, Local moves A := by
    intro A ha
    rcases List.mem_append.mp ha with p|p
    · rw [(List.mem_replicate.mp p).2]; exact allowed v
    rw [List.mem_singleton.mp p]; exact allowed w
  have len : u.length = 1*s+1 := by simp [u]
  have parts : divUp u.length s = 2 ∧ g.Map t t 2 (wire (product u)) := by
    rcases eq_or_lt_of_le hs with e|e
    · refine ⟨by rw [len,← e]; decide,h.execute u ok (by omega)⟩
    exact h.last_batch u ok len (by decide) e
  refine ⟨parts.1,parts.2,?_⟩
  intro x i y
  unfold u; rw [product_append]; rfl

end Piece

/-! ## A full adaptive regression on the selected board -/
namespace Partners
open Regression

def challenge : Program Ten Unit :=
  .ask fstLayer fun w =>
    .ask (sndLayer (w ⟨5,rfl⟩)) fun _ => .done ()

def firstCut (z : Bit) : Past Ten := [⟨fstLayer,pub z⟩]

def finalCut (z u v : Bit) : Past Ten :=
  [⟨fstLayer,pub z⟩,⟨sndLayer z,response u v⟩]

theorem legal : challenge.Every (Layer.logical .cliffordT) :=
  ⟨allowed.1,fun _ => ⟨allowed.2 _,fun _ => trivial⟩⟩

theorem reached (z u v : Bit) :
    challenge.Reaches (firstCut z) ∧ challenge.Reaches (finalCut z u v) :=
  ⟨.step _ _ _ _ (.stop _),.step _ _ _ _ (.step _ _ _ _ (.stop _))⟩

theorem desired (z u v : Bit) : requested (finalCut z u v) = kraus (answer z u v) := by
  simpa only [finalCut,requested,LinearMap.id_comp] using two_branches z u v

/-- The first report controls the next partition. The two output
reports are retained and the reset bath is summed at the same earlier
value on the two sides of the density matrix. -/
theorem exercise (b : Board K 10 r) (hr : 1 ≤ r) :
    ∃ M : Installation 10 b.n, M.graph = b.bank.layout.graph ∧
      M.Simulates .cliffordT (allowance K) (stages 10 r) ∧
      (M.strategy.compile M.strategy.start challenge).depth ≤
        allowance K * 3 * stages 10 r ∧
      ∀ p, p*allowance K ≤ b.n →
      ∀ (E R : Type) [Fintype E] [DecidableEq E] [Nonempty E] [Fintype R] [Nonempty R]
        (F : Fault (Fin b.n) E p) (D : Program.Noise (Fin b.n) E p) (z u v : Bit),
        M.CorrectAt (firstCut z) F D R ∧
        withRef R (M.output.comp ((discard E).comp (M.physicalMap (finalCut z u v) F D))) =
          withRef R ((kraus (answer z u v)).comp (discard E)) := by
  obtain ⟨N,e,_,h⟩ := Bank.install (b.safe hr) (b.array.compile le_rfl hr b.slack)
  let M := Installation.restrict (Fin.castLEEmb b.room) N
  have ok := Installation.restricted (Fin.castLEEmb b.room) N h
  obtain ⟨_,cost,exactly⟩ := ok.2 challenge legal
  refine ⟨M,e,ok,cost.trans ?_,?_⟩
  · have d : challenge.depth ≤ 2 := by
      unfold challenge
      simp only [Program.depth]
      apply Nat.succ_le_succ
      apply Finset.sup_le
      intro w _
      apply Nat.succ_le_succ
      exact Finset.sup_le (fun _ _ => le_rfl)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  intro p hp E R _ _ _ _ _ F D z u v
  obtain ⟨g,j⟩ := reached z u v
  refine ⟨exactly _ g p hp E R F D,?_⟩
  rw [← desired]
  exact exactly _ j p hp E R F D

end Partners

/-! ## Converse for a fixed installed graph, encoder and terminal decoder

All private reset values and measurement reports are retained in a
description of one physical branch. A local stamp has bounded size even
when the input language permits arbitrary new partner assignments.
-/
namespace Converse
open scoped Classical

variable {C d h : ℕ} {row : Row} {G : Hardware (Fin n)}

abbrev Stamp (n C : ℕ) := Fin n × Fin 4 × Fin (C+1) × Fin (C+1)
abbrev Tile (n C : ℕ) := Finset (Stamp n C) × Mask (Fin n) × Bits n × Mask (Fin n) × Bits n

/-- Enumerate neighbours once for the installed graph. -/
def numbering (G : Hardware (Fin n)) (bound : G.bounded C) (i : Fin n) :
    Fin n → Fin (C+1) := fun j =>
  let t := Finset.univ.filter (fun z => G.adj i z)
  if h : j ∈ t then
    Fin.castLE (le_trans (Fintype.card_coe t).le ((bound i).trans (Nat.le_succ _)))
      (Fintype.equivFin t ⟨j,h⟩)
  else 0

theorem faithful (bd : G.bounded C) (i j k : Fin n) (u : G.adj i j) (v : G.adj i k)
    (e : numbering G bd i j = numbering G bd i k) : j = k := by
  let t := Finset.univ.filter (fun z => G.adj i z)
  have a : j ∈ t := by simp [t,u]
  have b : k ∈ t := by simp [t,v]
  unfold numbering at e
  dsimp only at e
  rw [dite_eq_left a,dite_eq_left b] at e
  have q : (Fintype.equivFin t ⟨j,a⟩).val = (Fintype.equivFin t ⟨k,b⟩).val :=
    congrArg (@Fin.val (C+1)) e
  exact congrArg Subtype.val ((Fintype.equivFin t).injective (Fin.ext q))

def stamp (bd : G.bounded C) : Gate (Fin n) → Stamp n C
  | .had i => (i,0,0,0)
  | .rot _ i => (i,1,0,0)
  | .cx i j _ => (i,2,numbering G bd i j,0)
  | .ccx i j k .. => (i,3,numbering G bd i j,numbering G bd i k)

theorem stamp_eq (bd : G.bounded C) (u v : Gate (Fin n)) (hu : u.allowed row true ∧ u.local G)
    (hv : v.allowed row true ∧ v.local G) (e : stamp bd u = stamp bd v) : u = v := by
  cases u <;> cases v <;> simp [stamp] at e
  · exact congrArg _ e
  · rename_i k i l j
    subst j
    have a : k = l := by
      have h₁ := hu.1
      have h₂ := hv.1
      cases row <;> simp [Gate.allowed] at h₁ h₂ <;> omega
    subst l
    rfl
  · rename_i i j ne x y nx
    obtain ⟨rfl,h⟩ := e
    have a := faithful bd i j y (hu.2 i (by simp [Gate.onSites]) j (by simp [Gate.onSites]) ne)
      (hv.2 i (by simp [Gate.onSites]) y (by simp [Gate.onSites]) nx) h
    subst y
    rfl
  · rename_i i j k ij ik jk x y z xy xz yz
    obtain ⟨rfl,h,f⟩ := e
    have a := faithful bd i j y (hu.2 i (by simp [Gate.onSites]) j (by simp [Gate.onSites]) ij)
      (hv.2 i (by simp [Gate.onSites]) y (by simp [Gate.onSites]) xy) h
    have b := faithful bd i k z (hu.2 i (by simp [Gate.onSites]) k (by simp [Gate.onSites]) ik)
      (hv.2 i (by simp [Gate.onSites]) z (by simp [Gate.onSites]) xz) f
    subst y; subst z
    rfl

def description (bd : G.bounded C) (u : Layer (Fin n)) (z : Report u.observe)
    (t : Report u.reset) : Tile n C :=
  ((u.gates.map (stamp bd)).toFinset,u.reset,fill _ t,u.observe,fill _ z)

theorem gates_same (bd : G.bounded C) {u v : Layer (Fin n)}
    (hu : u.physical row G) (hv : v.physical row G)
    (e : (u.gates.map (stamp bd)).toFinset = (v.gates.map (stamp bd)).toFinset) :
    gatesOp u.gates = gatesOp v.gates := by
  have sub (x y : Layer (Fin n)) (hx : x.physical row G) (hy : y.physical row G)
      (eq : (x.gates.map (stamp bd)).toFinset = (y.gates.map (stamp bd)).toFinset) :
      ∀ b ∈ x.gates, b ∈ y.gates := by
    intro b hb
    have h : stamp bd b ∈ (y.gates.map (stamp bd)).toFinset := by
      rw [← eq]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hb)
    obtain ⟨c,hc,f⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    rwa [← stamp_eq bd c b (hy c hc) (hx b hb) f]
  have same (x) : x ∈ u.gates ↔ x ∈ v.gates := ⟨sub u v hu hv e x,sub v u hv hu e.symm x⟩
  have nd (l : Layer (Fin n)) : l.gates.Nodup := by
    refine l.disjoint.imp ?_
    intro x y h f
    subst y
    exact Finset.disjoint_left.mp h (docked x) (docked x)
  have p := (List.perm_ext_iff_of_nodup (nd u) (nd v)).mpr same
  have w (s : Gate (Fin n) → Finset (Fin n)) : light s u.gates = light s v.gates := by
    ext i; simp only [lit,same]
  have k : chord u.gates = chord v.gates := funext fun x =>
    (p.map (fun b => phase b x)).prod_eq
  rw [grouped _ u.disjoint,grouped _ v.disjoint,w target,w solo,k]

def branch (u : Layer (Fin n)) (z : Report u.observe) (t : Report u.reset) : Mat (Bits n) :=
  readK u.observe z * (gatesOp u.gates * resetK u.reset t)

theorem describe_unique (bd : G.bounded C)
    {u v : Layer (Fin n)} (hu : u.physical row G) (hv : v.physical row G)
    (z : Report u.observe) (t : Report u.reset) (z' : Report v.observe) (t' : Report v.reset)
    (e : description bd u z t = description bd v z' t') :
    branch u z t = branch v z' t' := by
  rcases u with ⟨r,b,p,o⟩
  rcases v with ⟨r',b',p',o'⟩
  have g := gates_same bd hu hv (congrArg Prod.fst e)
  simp only [description,Prod.mk.injEq] at e
  obtain ⟨_,rfl,h,rfl,k⟩ := e
  have b₁ := (Function.LeftInverse.injective (project_fill _) h)
  have b₂ := (Function.LeftInverse.injective (project_fill _) k)
  change gatesOp b = gatesOp b' at g
  simp only [branch,b₁,b₂,g]

def Claim (row : Row) (bd : G.bounded C) (a : Tile n C) (M : Mat (Bits n)) :=
  ∃ u : Layer (Fin n), u.physical row G ∧ ∃ (z : Report u.observe) (t : Report u.reset),
    description bd u z t = a ∧ branch u z t = M

def symbol (row : Row) (bd : G.bounded C) (a : Option (Tile n C)) : Mat (Bits n) :=
  match a with
  | none => 1
  | some b => if h : ∃ M, Claim row bd b M then h.choose else 0

theorem symbol_ok (bd : G.bounded C) {u : Layer (Fin n)} (hu : u.physical row G)
    (z : Report u.observe) (t : Report u.reset) :
    symbol row bd (some (description bd u z t)) = branch u z t := by
  have h : ∃ M, Claim row bd (description bd u z t) M := ⟨_,u,hu,z,t,rfl,rfl⟩
  simp only [symbol,dite_eq_left h]
  obtain ⟨v,hv,w,b,e,k⟩ := h.choose_spec
  exact k.symm.trans (describe_unique bd hv hu _ _ _ _ e)

abbrev Code (n C d : ℕ) := Fin d → Option (Tile n C)

def decode (row : Row) (bd : G.bounded C) :
    ∀ d, Code n C d → Mat (Bits n)
  | 0, _ => 1
  | d+1, f => decode row bd d (fun i => f i.succ) * symbol row bd (f 0)

theorem silent (row : Row) (bd : G.bounded C) (d : ℕ) :
    decode row bd d (fun _ => none) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [decode,ih]; exact Matrix.mul_one _

def clean (n : ℕ) : Fault (Fin n) Unit 0 where
  index := Unit
  K _ := 1
  tp := by simp [Complete]
  small _ := by
    let v : Ball (Fin n) 0 := ⟨0,by simp [wt,sites]⟩
    refine ⟨fun x => if x = v then 1 else 0,?_⟩
    rw [Finset.sum_eq_single v]
    · simp [v]
    · intro y _ h; simp [h]
    simp

def quiet (n : ℕ) : Program.Noise (Fin n) Unit 0 := fun _ _ => clean n

theorem encoded {Z : Type} [Fintype Z] (bd : G.bounded C) (π : Program (Fin n) Z)
    (hw : π.Every (Layer.physical row G)) (cost : π.depth ≤ d) (past : Past (Fin n))
    (z : Z) (i : (π.execute (quiet n) past).priv z)
    (nz : (π.execute (quiet n) past).K z i ≠ 0) :
    ∃ c : Code n C d, (π.execute (quiet n) past).K z i = decode row bd d c ⊗ₖ (1 : Mat Unit) := by
  induction π generalizing d past with
  | done y =>
    refine ⟨fun _ => none,?_⟩
    rw [silent,one_kronecker_one]
    change (if z = y then (1 : Mat (Bits n × Unit)) else 0) = _
    split
    · rfl
    · rename_i h
      exact (nz (ite_eq_right h)).elim
  | ask u next ih =>
    cases d with
    | zero => simp [Program.depth] at cost
    | succ d =>
      rcases i with ⟨w,⟨b,c⟩,i⟩
      let j : Past (Fin n) := ⟨u,w⟩ :: past
      let P := (next w).execute (quiet n) j
      have k : (u.actual (quiet n past u)).K w (b,c) =
          branch u w b ⊗ₖ (1 : Mat Unit) := by
        rw [Layer.actual_eq]
        change _ * ((1 : Mat (Bits n × Unit)) * _) = _
        rw [Matrix.one_mul,← mul_kronecker_mul,Matrix.one_mul]; rfl
      change P.K z i * (u.actual (quiet n past u)).K w (b,c) ≠ 0 at nz
      have small : (next w).depth ≤ d :=
        (Finset.le_sup (f:=fun y => (next y).depth) (Finset.mem_univ w)).trans
          (Nat.le_of_succ_le_succ cost)
      obtain ⟨rest,e⟩ := ih w (hw.2 w) small j i
        (by intro a; exact nz (by change P.K z i = 0 at a; rw [a,Matrix.zero_mul]))
      refine ⟨Fin.cons (some (description bd u w b)) rest,?_⟩
      change P.K z i * (u.actual (quiet n past u)).K w (b,c) = _
      change P.K z i = _ at e
      rw [k,e,← mul_kronecker_mul,Matrix.one_mul,decode]
      simp [symbol_ok bd hw.1]


/-- The only comparison programs needed in the converse are single
layers of disjoint gates.  No gate may pick a new alphabet or graph. -/
abbrev Request (l : ℕ) := Physical.Slice (Fin l)
def test (u : Request l) : Program (Fin l) Unit := .ask u.layer fun _ => .done ()
def path (u : Request l) : Past (Fin l) := [⟨u.layer,0⟩]

theorem relabel {Z : Type} (P : Layer (Fin n) → Prop) (π : Program (Fin n) Z)
    (f : Z → Program (Fin n) Bool) (b : ∀ z, ∃ y, f z = .done y) :
    (π.bind f).depth = (π.bind fun _ => .done ()).depth ∧
    ((π.bind fun _ => .done ()).Every P → (π.bind f).Every P) := by
  induction π with
  | done z => obtain ⟨y,k⟩ := b z; simp [Program.bind,k,Program.Every,Program.depth]
  | ask u next ih =>
    constructor
    · simp only [Program.bind,Program.depth,fun z => (ih z).1]
    · intro h
      exact ⟨h.1,fun z => (ih z).2 (h.2 z)⟩

/-- An initial one-layer bound on the actual compiled strategy,
together with noiseless correctness restricted to the same instances. -/
def First (m : Installation l n) (row : Row) (d : ℕ) : Prop :=
  ∀ u : Request l, u.layer.logical row →
    let π := m.strategy.compile m.strategy.start (test u)
    π.Every (Layer.physical row m.graph) ∧ π.depth ≤ d ∧
    m.CorrectAt (path u) (clean n) (quiet n) Unit

theorem first {m : Installation l n} {a : ℕ} (h : m.Simulates row C a) :
    First m row (C * 2 * a) := by
  intro u hu
  obtain ⟨legal,length,exactness⟩ := h.2 (test u) ⟨hu,fun _ => trivial⟩
  have short : (test u).depth ≤ 1 := Nat.succ_le_succ (Finset.sup_le (fun _ _ => le_rfl))
  exact ⟨legal,length.trans (Nat.mul_le_mul_right a
    (Nat.mul_le_mul_left C (Nat.add_le_add_left short 1))),
    exactness (path u) (.step _ _ _ _ (.stop _)) 0 (by simp) Unit Unit (clean n) (quiet n)⟩

theorem first_cut {m : Installation l n} (h : First m row d)
    (u : Request l) (hu : u.layer.logical row) :
    let π := m.strategy.cutAt m.strategy.start (path u)
    π.Every (Layer.physical row m.graph) ∧ π.depth ≤ d ∧
    m.CorrectAt (path u) (clean n) (quiet n) Unit := by
  obtain ⟨legal,cost,ok⟩ := h u hu
  have go (f : Report u.layer.observe × m.strategy.State → Program (Fin n) Bool)
      (b : ∀ z, ∃ y, f z = .done y) :
      ((m.strategy.step m.strategy.start u.layer).bind f).Every (Layer.physical row m.graph) ∧
      ((m.strategy.step m.strategy.start u.layer).bind f).depth ≤ d := by
    have k := relabel (Layer.physical row m.graph) (m.strategy.step m.strategy.start u.layer) f b
    exact ⟨k.2 legal,k.1.le.trans cost⟩
  dsimp only
  refine ⟨?_,?_,ok⟩
  · rw [path,Strategy.cutAt]
    refine (go _ ?_).1
    intro x; dsimp only; split <;> exact ⟨_,rfl⟩
  · rw [path,Strategy.cutAt]
    refine (go _ ?_).2
    intro x; dsimp only; split <;> exact ⟨_,rfl⟩

theorem test_map (u : Request l) :
    requested (path u) = act (gatesOp u.ops) := by
  have uniq (x : Report (Physical.blank (Fin l))) : x = 0 := by
    funext i
    have h := i.property
    simp [Physical.blank] at h
  apply LinearMap.ext
  intro ρ
  rw [path,requested,requested,LinearMap.comp_apply,LinearMap.id_apply,Instrument.branch,kraus_apply]
  change (∑ t : Report (Physical.blank (Fin l)), act (readK (Physical.blank _) 0 *
    (gatesOp u.ops * resetK (Physical.blank _) t)) ρ) = _
  rw [Finset.sum_eq_single 0]
  · rw [Physical.no_read,Physical.no_reset,Matrix.one_mul,Matrix.mul_one]
  · intro z _ h; exact (h (uniq z)).elim
  simp

/-- Decoder alternatives are not counted as report symbols. The whole
family is fixed and is available after *every* encoded execution. -/
abbrev Ends (m : Installation l n) := m.decoder.index × Bits m.work

def post (m : Installation l n) (j : Ends m) : Op (Bits l) (Bits n × Unit) :=
  m.decoder.K j.1 * ((attach (Bits m.k) j.2)ᴴ *
    (wire m.splitPorts * (attach (Bits n) ())ᴴ))

def pre (m : Installation l n) : Op (Bits n × Unit) (Bits l) :=
  (m.input ⊗ₖ (1 : Mat Unit)) * attach (Bits l) ()

def decoded (m : Installation l n) (K : Mat (Bits n × Unit)) (j : Ends m) :=
  post m j * (K * pre m)

theorem after (m : Installation l n) (ρ : Mat (Bits n × Unit)) :
    m.output (discard Unit ρ) = ∑ j : Ends m, act (post m j) ρ := by
  rw [Installation.output,LinearMap.comp_apply,LinearMap.comp_apply,Channel.run,
    discard_is_sum,discard_is_sum,Fintype.sum_prod_type]
  simp only [post,kraus_apply,Fintype.sum_unique,map_sum,act_mul]
  rw [Finset.sum_comm]

theorem before (m : Installation l n) (ρ : Mat (Bits l)) :
    (clean n).run (act (m.input ⊗ₖ (1 : Mat Unit)) (act (attach (Bits l) ()) ρ)) =
      act (pre m) ρ := by
  rw [Channel.run,kraus_apply]
  change (∑ _ : Unit, act (1 : Mat (Bits n × Unit)) _) = _
  rw [Fintype.sum_unique,act_mul,act_mul,Matrix.one_mul]
  rfl

theorem marg (m : Installation l n) (u : Request l)
    (ok : m.CorrectAt (path u) (clean n) (quiet n) Unit) (ρ : Mat (Bits l)) :
    let I := (m.strategy.cutAt m.strategy.start (path u)).execute (quiet n) []
    (∑ i : I.priv true × Ends m, act (decoded m (I.K true i.1) i.2) ρ) =
      act (gatesOp u.ops) ρ := by
  have e := DFunLike.congr_fun (strip_ref ok) (act (attach (Bits l) ()) ρ)
  have k : discard Unit (act (attach (Bits l) ()) ρ) = ρ := by
    rw [discard_is_sum,kraus_apply,Fintype.sum_unique,act_mul]
    have iso : (attach (Bits l) ())ᴴ * attach (Bits l) () = 1 :=
      wire_isometry (fun _ _ h => congrArg Prod.fst h)
    simp [iso,act_apply]
  simp only [Installation.physicalMap,LinearMap.comp_apply,k,test_map,before] at e
  rw [Instrument.branch,kraus_apply,map_sum,map_sum] at e

  dsimp only
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [after]
  simp only [decoded,act_mul]


theorem pure_branch {Z : Type} [Fintype Z] (U : Z → Mat (Bits l)) (f : Bits l → Bits l)
    (h : ∀ ρ, ∑ z, act (U z) ρ = act (wire f) ρ) :
    (∀ z, ∃ b : ℂ, U z = b • wire f) ∧ ∃ z, U z ≠ 0 := by
  have h' (i j : Bits l × Bits l) :
      ∑ z, U z i.1 i.2 * star (U z j.1 j.2) = wire f i.1 i.2 * star (wire f j.1 j.2) := by
    have a := congrArg (fun A : Mat (Bits l) => A i.1 j.1) (h (Matrix.single i.2 j.2 1))
    simpa only [Matrix.sum_apply,on_unit] using a
  constructor
  · intro z
    obtain ⟨b,hb⟩ := rank_one (fun z (i : Bits l × Bits l) => U z i.1 i.2)
      (fun i => wire f i.1 i.2) h' z
    exact ⟨b, Matrix.ext (fun x y => hb (x,y))⟩
  · by_contra! hn
    have a := h' (f 0,0) (f 0,0)
    simp [hn,wire] at a

def Explains (m : Installation l n) (bd : m.graph.bounded C) (row : Row)
    (c : Code n C d) (f : Bits l → Bits l) : Prop :=
  let U := decoded m (decode row bd d c ⊗ₖ (1 : Mat Unit))
  (∀ j, ∃ z : ℂ, U j = z • wire f) ∧ ∃ j, U j ≠ 0

theorem extract {m : Installation l n} (bd : m.graph.bounded C) (h : First m row d)
    (u : Request l) (hu : u.layer.logical row) (f : Bits l → Bits l) (hf : gatesOp u.ops = wire f) :
    ∃ c : Code n C d, Explains m bd row c f := by
  obtain ⟨hw,cost,ok⟩ := first_cut h u hu
  let π := m.strategy.cutAt m.strategy.start (path u)
  let I := π.execute (quiet n) []
  obtain ⟨only,⟨⟨i,j⟩,nz⟩⟩ := pure_branch
    (fun a : I.priv true × Ends m => decoded m (I.K true a.1) a.2) f
    (by intro ρ; rw [← hf]; exact marg m u ok ρ)
  change decoded m (I.K true i) j ≠ 0 at nz
  have nonzero : I.K true i ≠ 0 := by
    intro a
    exact nz (by rw [decoded,a,Matrix.zero_mul,Matrix.mul_zero])
  obtain ⟨c,e⟩ := encoded bd π hw cost [] true i nonzero
  change I.K true i = _ at e
  refine ⟨c,?_⟩
  unfold Explains
  rw [← e]
  exact ⟨fun k => only (i,k),j,nz⟩

theorem unique {m : Installation l n} {bd : m.graph.bounded C} {c : Code n C d}
    {f g : Bits l → Bits l} (a : Explains m bd row c f) (b : Explains m bd row c g) : f = g := by
  obtain ⟨j,hj⟩ := a.2
  obtain ⟨v,hv⟩ := a.1 j
  obtain ⟨w,hw⟩ := b.1 j
  have hn : v ≠ 0 := fun e => hj (by rw [hv,e,zero_smul])
  funext x
  by_contra ne
  have e := congrArg (fun M : Mat (Bits l) => M (f x) x) (hv.symm.trans hw)
  simp [wire,ne,hn] at e


/-! The matching alphabet is logical. Different permutations give different
unitary channels already on one-hot inputs. -/
namespace Matching
def left (room : 2*h ≤ l) (i : Fin h) : Fin l := ⟨i.val,by omega⟩
def right (room : 2*h ≤ l) (i : Fin h) : Fin l := ⟨h + i.val,by omega⟩

variable (room : 2*h ≤ l)

theorem away (i j : Fin h) : left room i ≠ right room j := by
  intro e; have := congrArg Fin.val e; simp [left,right] at this; omega
theorem left_inj : Function.Injective (left room) := fun _ _ e => Fin.ext (congrArg (@Fin.val l) e)
theorem right_inj : Function.Injective (right room) := by
  intro i j e
  exact Fin.ext (Nat.add_left_cancel (show h+i.val = h+j.val from congrArg Fin.val e))

variable (σ : Equiv.Perm (Fin h))

def gate (i : Fin h) : Gate (Fin l) := .cx (left room i) (right room (σ i)) (away room _ _)

def ask : Request l where
  ops := (List.finRange h).map (gate room σ)
  disjoint := by
    apply List.pairwise_map.mpr
    refine (List.nodup_finRange h).imp ?_
    intro i j ne
    have a := (left_inj room).ne ne
    have b := (right_inj room).ne (σ.injective.ne ne)
    simp [gate,Gate.onSites,a.symm,b.symm,away room,(away room i (σ j)).symm]

theorem legal (row : Row) : (ask room σ).layer.logical row := by
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  trivial

def permute : List (Fin h) → Bits l → Bits l
  | [] => id
  | i::t => permute t ∘ controller (right room (σ i)) (fun x => x (left room i))

theorem represents (t : List (Fin h)) :
    gatesOp (t.map (gate room σ)) = wire (permute room σ t) := by
  induction t with
  | nil => ext x y; by_cases e : x = y <;> simp [gatesOp,permute,wire,e]
  | cons i t ih =>
    rw [List.map_cons,gatesOp,ih,permute,← wire_mul]; rfl

theorem readout (t : List (Fin h)) (nd : t.Nodup) (x : Bits l) (j : Fin h) :
    permute room σ t x (right room (σ j)) =
      x (right room (σ j)) + if j ∈ t then x (left room j) else 0 := by
  induction t generalizing x with
  | nil => simp [permute]
  | cons i t ih =>
    obtain ⟨absent,ok⟩ := List.nodup_cons.mp nd
    rw [permute,Function.comp_apply,ih ok]
    by_cases e : j = i
    · subst j; simp [controller,absent]
    have ne := (right_inj room).ne (σ.injective.ne e)
    simp [controller,ne,e,away room]

theorem separates :
    Function.Injective (fun τ => permute room τ (List.finRange h)) := by
  intro α β he
  apply Equiv.ext
  intro i
  let x : Bits l := Pi.single (left room i) 1
  let j := β.symm (α i)
  have w (π : Equiv.Perm (Fin h)) (k : Fin h) :
      permute room π (List.finRange h) x (right room (π k)) = x (left room k) := by
    rw [readout _ _ _ (List.nodup_finRange h)]
    simp [x,(away room i (π k)).symm]
  have a := w α i
  change permute room α _ = permute room β _ at he
  rw [he,← show β j = α i from β.apply_symm_apply _,w] at a
  have e : j = i := by
    by_contra ne
    simp [x,(left_inj room).ne ne] at a
  exact (β.apply_symm_apply (α i)).symm.trans (congrArg β e)

end Matching

theorem inject {m : Installation l n} (bd : m.graph.bounded C)
    (q : First m row d) (room : 2*h ≤ l) :
    Nat.factorial h ≤ Fintype.card (Code n C d) := by
  have w (σ : Equiv.Perm (Fin h)) := extract bd q (Matching.ask room σ)
    (Matching.legal room σ row) _ (Matching.represents room σ (List.finRange h))
  have k : Function.Injective (fun σ => (w σ).choose) := by
    intro α β e
    change (w α).choose = (w β).choose at e
    have a := (w α).choose_spec
    rw [e] at a
    exact Matching.separates room (unique a (w β).choose_spec)
  simpa only [Fintype.card_perm,Fintype.card_fin] using Fintype.card_le_of_injective _ k

def price (C : ℕ) : ℕ := 4*(C+1)^2+5

theorem count (C d : ℕ) (hn : 1 ≤ n) :
    Fintype.card (Code n C d) ≤ 2 ^ (price C * n * d) := by
  have a : Fintype.card (Tile n C) = 2 ^ ((4*(C+1)^2+4)*n) := by
    simp only [Tile,Stamp,Mask,Bits,Word,Bit,Fintype.card_prod,Fintype.card_finset,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,ZMod.card,← pow_add]
    congr 1
    ring
  unfold Code
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,a,pow_mul 2 (price C*n) d]
  apply Nat.pow_le_pow_left
  have e : (4*(C+1)^2+4)*n + 1 ≤ price C*n := by
    unfold price; rw [Nat.add_mul,Nat.add_mul]; omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) e)
  rw [pow_succ 2 ((4*(C+1)^2+4)*n)]; have : 0 < 2 ^ ((4*(C+1)^2+4)*n) := by positivity
  omega


theorem width (m : Installation l n) : l ≤ n := by
  have inj : Function.Injective m.code.rep := by
    intro x y e
    apply m.code.distinct
    rw [e,twiceWord]
    exact m.code.shifts.zero_mem
  have a := Fintype.card_le_of_injective _ inj
  simp only [Bits,Word,Bit,Fintype.card_fun,Fintype.card_fin,ZMod.card] at a
  have e := Fintype.card_congr m.ports
  simp only [Fintype.card_sum,Fintype.card_fin] at e
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a).trans (by omega)

theorem factorial {m : Installation l n} (bd : m.graph.bounded C)
    (q : First m row d) (hl : 1 ≤ l) :
    Nat.factorial (l/2) ≤ 2 ^ (price C * n * d) :=
  (inject bd q (by omega : 2*(l/2) ≤ l)).trans (count _ _ (hl.trans (width m)))

theorem growth (hl : 32 ≤ l) :
    2 ^ ((Nat.log 2 l - 2) * (l/4)) ≤ Nat.factorial (l/2) := by
  have h : 5 ≤ Nat.log 2 l :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : l ≠ 0)).mpr hl
  have e := Nat.pow_log_le_self 2 (by omega : l ≠ 0)
  have w : 2 ^ (Nat.log 2 l - 2) ≤ l/4 + 1 := by
    have t : 2 ^ (Nat.log 2 l - 2) * 4 ≤ l := by
      rw [show 4 = 2^2 from rfl,← pow_add,Nat.sub_add_cancel (by omega)]
      exact e
    omega
  rw [pow_mul]
  calc
    _ ≤ (l/4+1)^(l/4) := Nat.pow_le_pow_left w _
    _ ≤ Nat.factorial (l/4)*(l/4+1)^(l/4) :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ Nat.factorial (l/4+l/4) := Nat.factorial_mul_pow_le_factorial
    _ ≤ _ := Nat.factorial_le (by omega)


/-- Quantum width times worst single-request depth.  Correctness at
zero faults on the initial one-layer experiments already suffices. -/
theorem lower {m : Installation l n} (bd : m.graph.bounded C)
    (q : First m row d) (hl : 32 ≤ l) :
    1 ≤ d ∧ l * digits l ≤ 10 * price C * n * d := by
  have a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((growth hl).trans (factorial bd q (by omega)))
  have w : 5 ≤ Nat.log 2 l :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : l ≠ 0)).mpr hl
  have b : l * digits l ≤ 10 * price C * n * d := by
    calc
      _ ≤ (5*(l/4)) * (2*(Nat.log 2 l-2)) :=
        Nat.mul_le_mul (by omega) (by unfold digits; omega)
      _ = 10 * ((Nat.log 2 l-2)*(l/4)) := by ring
      _ ≤ 10 * (price C * n * d) := Nat.mul_le_mul_left _ a
      _ = _ := by ring
  refine ⟨?_,b⟩
  by_contra! e
  have p : 0 < l * digits l := Nat.mul_pos (by omega) (Nat.succ_pos _)
  rw [show d = 0 by omega,mul_zero] at b
  omega

/-- The depth is that of a particular compiled instruction, including
startup. A bound on time charged to the controller is unnecessary. -/
def cost (m : Installation l n) (u : Request l) : ℕ :=
  (m.strategy.compile m.strategy.start (test u)).depth

theorem worst {m : Installation l n} {a : ℕ}
    (ok : m.Simulates row C a) (hl : 32 ≤ l) :
    ∃ u : Request l, u.layer.logical row ∧ 1 ≤ cost m u ∧
      l * digits l ≤ 10 * price C * n * cost m u := by
  let D := C*2*a
  let U := (Finset.range (D+1)).filter fun t =>
    ∃ u : Request l, u.layer.logical row ∧ cost m u = t
  have hit (u : Request l) (hu : u.layer.logical row) : cost m u ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((first ok u hu).2.1)),
      u,hu,rfl⟩
  let v : Request l := ⟨[],List.Pairwise.nil⟩
  have ne : U.Nonempty := ⟨_,hit v (fun g hg => by cases hg)⟩
  have q : First m row (U.max' ne) := by
    intro u hu
    obtain ⟨hw,_,e⟩ := first ok u hu
    exact ⟨hw,Finset.le_max' _ _ (hit u hu),e⟩
  obtain ⟨u,hu,e⟩ := (Finset.mem_filter.mp (Finset.max'_mem U ne)).2
  exact ⟨u,hu,by rw [e]; exact lower ok.1 q hl⟩

theorem optimal {m : Installation l n} {a B : ℕ} (ok : m.Simulates row C a)
    (hl : 32 ≤ l) (hr : 1 ≤ r) (space : n ≤ B*l*r) :
    ∃ u : Request l, u.layer.logical row ∧ 1 ≤ cost m u ∧
      stages l r ≤ 10 * price C * B * cost m u := by
  obtain ⟨u,hu,p,w⟩ := worst ok hl
  refine ⟨u,hu,p,(divUp_le hr).mpr ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < l by omega)
  calc
    _ ≤ _ := w
    _ ≤ 10 * price C * (B*l*r) * cost m u :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ space)
    _ = _ := by ring

end Converse


/-! ## Passage through a measured triangular test

Retain the actual input during the test. A plus register y satisfies
T y + B x = report. Translate y by the solution at zero input. For
invertible T the remaining trajectory is unique. This removes a second
graph preparation and injection. The only inverse used by the quantum
program is in the classical computation of the Pauli corrections.
-/

namespace Passage
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

abbrev Space (I J : Type) := Word I × Word J

def test (T : Check J J) (B : Check I J) (v : Space I J) : Space I J × Word J :=
  (v, T v.2 + B v.1)

def shift (I : Type) (d : Word J) : Equiv.Perm (Space I J) :=
  Equiv.addRight (0,d)

def solve (T : Word J ≃ₗ[Bit] Word J) (B : Check I J) : Check I J :=
  T.symm.toLinearMap.comp B

def trajectory (R : Check I J) (x : Word I) : Space I J := (x,R x)

theorem restored (T : Word J ≃ₗ[Bit] Word J) (B : Check I J) (z : Word J) :
    wire (shift I (T.symm z)) * ((attach (Space I J) z)ᴴ *
      (wire (test T.toLinearMap B) * Register.plus (Word I) J)) =
      amp (Fintype.card (Word J)) • wire (trajectory (solve T B)) := by
  ext ⟨u,v⟩ x
  rw [wire_left,attach_contract,Register.plus,← Matrix.mul_assoc (wire _),attach,wire_mul_entry,
    Matrix.smul_apply,smul_eq_mul]
  have sub : (shift I (T.symm z)).symm (u,v) = (u,v + T.symm z) := by
    apply (shift I (T.symm z)).injective
    rw [Equiv.apply_symm_apply]
    change (u,v) = (u+0,v + T.symm z + T.symm z)
    rw [add_zero,add_twice]
  rw [sub,Matrix.mul_apply,Finset.sum_eq_single (u,v + T.symm z)]
  · rw [kronecker_apply,Matrix.one_apply]
    have e : z = T (v + T.symm z) + B u ↔ v = solve T B u := by
      rw [map_add,LinearEquiv.apply_symm_apply,add_comm (T v),add_assoc,
        left_eq_add,sum_zero_iff]
      exact (T.eq_symm_apply).symm
    by_cases a : u = x
    · subst x
      have k : z = T v + z + B u ↔ v = solve T B u := by simpa using e
      simp [wire,test,trajectory,fourier,pair_zero,k]
    simp [wire,trajectory,a]
  · intro y _ h
    simp [test,wire,show (u,v+T.symm z) ≠ y from Ne.symm h]
  simp

/-- Copy just the final port to a fresh word. -/
def output (H : Check J I) (v : Space I J) := (v,H v.2)

/-- Destructive Fourier read of the old input and trajectory. -/
def free (z : Space I J) : Op (Word I) (Space I J × Word I) :=
  Matrix.of fun y w =>
    (1 : Mat (Word I)) y w.2 * (fourier I z.1 w.1.1 * fourier J z.2 w.1.2)

def sign (w : Word I) : Mat (Word I) := diagonal fun x => sgn (pair w x)

def pull (P : Word I ≃ₗ[Bit] Word I) (R : Check I J) (z : Space I J) : Word I :=
  Check.trans P.symm.toLinearMap (z.1 + Check.trans R z.2)

theorem finish (P : Word I ≃ₗ[Bit] Word I) (R : Check I J) (H : Check J I)
    (endpoints : ∀ x, H (R x) = P x) (z : Space I J) :
    sign (pull P R z) * (free z * (wire (output H) * wire (trajectory R))) =
    (amp (Fintype.card (Word I)) * amp (Fintype.card (Word J))) • wire P := by
  have b (x : Word I) : pair (pull P R z) (P x) = pair z.1 x + pair z.2 (R x) := by
    rw [pull,Check.paired,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      pair_comm,pair_add,pair_comm x z.1,pair_comm x,Check.paired]
  ext y x
  rw [sign,diagonal_mul,wire_mul,wire_mul_entry,Matrix.smul_apply,smul_eq_mul]
  by_cases e : y = P x
  · subst y
    simp only [free,trajectory,output,Function.comp_apply,of_apply,endpoints,b,
      wire,Matrix.one_apply,ite_true,fourier,one_mul,mul_one]
    have t (v : Bit) : sgn v * sgn v = 1 := by
      rw [← sgn_add,CharTwo.add_self_eq_zero,sgn_zero]
    rw [sgn_add]
    linear_combination
      (amp (Fintype.card (Word I)) * amp (Fintype.card (Word J)) *
        sgn (pair z.2 (R x)) ^ 2) * t (pair z.1 x) +
      (amp (Fintype.card (Word I)) * amp (Fintype.card (Word J))) * t (pair z.2 (R x))
  simp [free,trajectory,output,endpoints,Matrix.one_apply,wire,e]

section Chain

variable {A B D Z : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype Z]
  {g : Bank m n} {s₀ : Frame n A} {s₁ : Frame n B} {s₂ : Frame n D}
  {p q : ℕ} {U : Op B A} {V : Z → Op D B}

omit [Fintype A] in
theorem thenRead (a : g.Lift s₀ s₁ p U) (b : g.Paths s₁ s₂ q V) (w : g.Margin) :
    g.Paths s₀ s₂ (p+q) (fun z => V z * U) :=
  Bank.Paths.bind a (W:=fun _ => V) (fun _ => b) w (fun _ _ => ⟨1,(one_smul _ _).symm⟩)

omit [Fintype A] in
theorem correct {V : Z → Op B A} (a : g.Paths s₀ s₁ p V)
    (W : Z → Op D B) (b : ∀ z, g.Lift s₁ s₂ q (W z)) (w : g.Margin)
    {U : Op D A} (e : ∀ z, ∃ α : ℂ, W z * V z = α • U) :
    g.Lift s₀ s₂ (p+q) U :=
  Bank.Paths.bind a (W:=fun z _ => W z) b w (fun z _ => e z)

end Chain

/-- The fixed spaces for a test, its computational read and the final
Fourier reads. No endpoint transformation is part of this interface. -/
structure Bench (g : Bank m n) (t : Frame n (Word I)) (J : Type) [Fintype J] [DecidableEq J]
    (q : ℕ) where
  work : Frame n (Space I J)
  check : Frame n (Space I J × Word J)
  target : Frame n (Space I J × Word I)
  plus : g.Lift t work q (Register.plus (Word I) J)
  read : g.Paths check work q (fun z : Word J => (attach (Space I J) z)ᴴ)
  adjust : ∀ d : Word J, g.Lift work work q (wire (shift I d))
  erase : g.Paths target t q free
  phase : ∀ w, g.Lift t t q (sign w)

variable {g : Bank m n} {t : Frame n (Word I)} {p q : ℕ}

theorem through (b : Bench g t J q) (w : g.Margin)
    (T : Word J ≃ₗ[Bit] Word J) (B : Check I J) (H : Check J I)
    (probe : g.Lift b.work b.check p (wire (test T.toLinearMap B)))
    (copy : g.Lift b.work b.target q (wire (output H)))
    (P : Word I ≃ₗ[Bit] Word I) (endpoint : ∀ x, H (solve T B x) = P x) :
    g.Lift t t (p+6*q) (wire P) := by
  have e : g.Lift t b.work (q+p+q+q) (wire (trajectory (solve T B))) :=
    correct (thenRead (b.plus.seq probe w) b.read w)
      (fun z => wire (shift I (T.symm z))) (fun z => b.adjust (T.symm z)) w
      (fun z => ⟨_,restored T B z⟩)
  exact (correct (thenRead (e.seq copy w) b.erase w)
    (fun z => sign (pull P (solve T B) z)) (fun z => b.phase _) w
    (fun z => ⟨_,finish P (solve T B) H endpoint z⟩)).weaken (by omega)

/-! A masked addition has one fixed displacement. The source
can depend on the installed template but cannot depend on the request.
Multiple displacements may coincide. -/

def term (τ : J → J) (c : Word J) : Check J J where
  toFun y j := c j * y (τ j)
  map_add' y z := by ext; simp [mul_add]
  map_smul' b y := by ext; simp [mul_left_comm]

def plusAt (I : Type) (A : Check J J) (v : Space I J × Word J) :
    Space I J × Word J := (v.1,v.2 + A v.1.2)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem more (A A' : Check J J) (B : Check I J) :
    plusAt I A' ∘ test A B = test (A + A') B := by
  funext x
  simp [plusAt,test,add_right_comm]

variable {D : Type} [Fintype D]

/-- Form the test by adding at most one masked translate for every
installed displacement. The initial copy includes the diagonal term. -/
theorem probe (b : Bench g t J q) (w : g.Margin) (B : Check I J)
    (beginning : g.Lift b.work b.check q (wire (test LinearMap.id B)))
    (τ : D → J → J) (mask : ∀ d c, g.Lift b.check b.check q
      (wire (plusAt I (term (τ d) c)))) (c : D → Word J) :
    g.Lift b.work b.check (q + Fintype.card D*q)
      (wire (test (LinearMap.id + ∑ d, term (τ d) (c d)) B)) := by
  classical
  suffices h : ∀ S : Finset D, g.Lift b.work b.check (q + S.card*q)
      (wire (test (LinearMap.id + ∑ d ∈ S, term (τ d) (c d)) B)) from h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using beginning
  | @insert d S hd ih =>
    have a := ih.seq (mask d (c d)) w
    rw [wire_mul,more] at a
    rw [Finset.card_insert_of_notMem hd,Nat.succ_mul,← add_assoc,Finset.sum_insert hd,
      add_comm (term (τ d) _),← add_assoc]
    exact a

/-! ## Bounded displacements along the vertical walk -/

abbrev Cell (a m h s : ℕ) := (Fin h × Fin s) × (Fin a × Fin m)
abbrev Key (a k h c : ℕ) := (Fin a × Fin k) × (Fin h × Fin c)

variable {h c : ℕ}

structure Tour (V : Moves s c) (h q : ℕ) where
  length : s ≤ q
  pos : Fin (q+1) ↪ Fin h × Fin s
  closed : (pos 0).2 = (pos (Fin.last q)).2
  next : Fin q → Fin c
  step : ∀ i, V (next i) (pos i.castSucc).2 = (pos i.succ).2

def source (X : Moves m k) (V : Moves s c) (d : Key a k h c)
    (u : Cell a m h s) : Cell a m h s :=
  ((d.2.1,(V d.2.2).symm u.1.2),(d.1.1,(X d.1.2).symm u.2.2))

variable {X : Moves m k} {V : Moves s c} (b : Tour V h q)

def port (a m : ℕ) (v : Fin h × Fin s) : Check (Cell a m h s) (Fin a × Fin m) where
  toFun y := fun i => y (v,i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def start (a m : ℕ) (v : Fin h × Fin s) : Check (Fin a × Fin m) (Cell a m h s) where
  toFun x := fun i => if i.1 = v then x i.2 else 0
  map_add' x y := by ext i; by_cases e : i.1 = v <;> simp [e]
  map_smul' c x := by ext i; by_cases e : i.1 = v <;> simp [e]

namespace Tour

/-- No predecessor at unused positions or at time zero. -/
def index (v : Fin h × Fin s) : Option (Fin q) :=
  if e : ∃ i : Fin q, b.pos i.succ = v then some e.choose else none

theorem index_eq (v : Fin h × Fin s) (i : Fin q) :
    b.index v = some i ↔ b.pos i.succ = v := by
  unfold index
  split
  · rename_i e
    rw [Option.some.injEq]
    exact ⟨fun f => f ▸ e.choose_spec,
      fun f => Fin.succ_inj.mp (b.pos.injective (e.choose_spec.trans f.symm))⟩
  · rename_i e
    simp [show b.pos i.succ ≠ v from fun f => e ⟨i,f⟩]

theorem initial : b.index (b.pos 0) = none := by
  simp [index,b.pos.injective.eq_iff]

/-- One binary coefficient per ordered role pair, displacement and
destination. All time dependence is inside these fixed-size mask lists. -/
abbrev Coeff (a m k q : ℕ) := Fin q → Fin a → Fin a → Fin k → Fin m → Bit

def weights (C : Coeff a m k q) (d : Key a k h c) (u : Cell a m h s) : Bit :=
  match b.index u.1 with
  | none => 0
  | some t =>
    if (b.pos t.castSucc).1 = d.2.1 ∧ b.next t = d.2.2
    then C t u.2.1 d.1.1 d.1.2 u.2.2 else 0

def sweep (X : Moves m k) (C : Coeff a m k q) : Check (Cell a m h s) (Cell a m h s) :=
  LinearMap.id + ∑ d, term (source X V d) (b.weights C d)

theorem outside (C : Coeff a m k q) (y : Word (Cell a m h s))
    (u : Cell a m h s) (e : b.index u.1 = none) :
    b.sweep X C y u = y u := by
  simp [sweep,LinearMap.sum_apply,Finset.sum_apply,term,weights,e]

theorem atStep (C : Coeff a m k q) (y : Word (Cell a m h s)) (i : Fin q)
    (j : Fin a) (g : Fin m) :
    b.sweep X C y (b.pos i.succ,j,g) = y (b.pos i.succ,j,g) +
      ∑ r, ∑ α, C i j r α g * y (b.pos i.castSucc,r,(X α).symm g) := by
  have e := (b.index_eq _ i).mpr rfl
  have jump : (V (b.next i)).symm (b.pos i.succ).2 = (b.pos i.castSucc).2 :=
    (V (b.next i)).symm_apply_eq.mpr (b.step i).symm
  simp only [sweep,LinearMap.add_apply,LinearMap.id_apply,Pi.add_apply,LinearMap.sum_apply,
    Finset.sum_apply,Fintype.sum_prod_type,term,LinearMap.coe_mk,AddHom.coe_mk,weights,e]
  simp [source,ite_and,ite_mul,Finset.sum_ite_irrel,jump]


def Rows (X : Moves m k) (C : Coeff a m k q) (A : Fin q → Step a m) : Prop :=
  ∀ t x i u, A t x (i,u) = ∑ j, ∑ d, C t i j d u * x (j,(X d).symm u)

variable {A : Fin q → Step a m} {C : Coeff a m k q}

theorem read_step (hw : Rows X C A) (y : Word (Cell a m h s)) (i : Fin q) :
    port a m (b.pos i.succ) (b.sweep X C y) =
    port a m (b.pos i.succ) y + A i (port a m (b.pos i.castSucc) y) := by
  funext ⟨j,g⟩
  rw [Pi.add_apply,hw]
  exact b.atStep C y i j g

theorem read_initial (y : Word (Cell a m h s)) :
    port a m (b.pos 0) (b.sweep X C y) = port a m (b.pos 0) y := by
  funext j
  exact b.outside C y (b.pos 0,j) b.initial

theorem triangular (hw : Rows X C A) : Function.Bijective (b.sweep X C) := by
  apply (Finite.injective_iff_bijective).mp
  intro x y eq
  have e (t : Fin (q+1)) : port a m (b.pos t) x = port a m (b.pos t) y := by
    induction t using Fin.induction with
    | zero => rw [← b.read_initial (X:=X) (C:=C) x,eq,b.read_initial]
    | succ i ih =>
      have f := congrArg (port a m (b.pos i.succ)) eq
      rw [b.read_step hw,b.read_step hw,ih] at f
      exact add_right_cancel f
  funext u
  cases hi : b.index u.1 with
  | none => rw [← b.outside (X:=X) C x u hi,eq,b.outside C y u hi]
  | some i =>
    have v := (b.index_eq _ i).mp hi
    have f := congrFun (e i.succ) u.2
    rw [v] at f
    exact f

def whole (hw : Rows X C A) : Word (Cell a m h s) ≃ₗ[Bit] Word (Cell a m h s) :=
  LinearEquiv.ofBijective _ (b.triangular hw)

theorem endpoints (hw : Rows X C A)
    (x : Tape a m) (u : Fin (q+1) → Tape a m) (initial : u 0 = x)
    (step : ∀ i : Fin q, u i.succ = A i (u i.castSucc)) (t : Fin (q+1)) :
    port a m (b.pos t) (solve (b.whole hw) (start a m (b.pos 0)) x) = u t := by
  let y := solve (b.whole hw) (start a m (b.pos 0)) x
  have f : b.sweep X C y = start a m (b.pos 0) x := (b.whole hw).apply_symm_apply _
  change port _ _ _ y = _
  induction t using Fin.induction with
  | zero =>
    rw [← b.read_initial (X:=X) (C:=C) y,f,initial]
    funext j
    simp [port,start]
  | succ i ih =>
    have e := b.read_step hw y i
    rw [f,ih] at e
    have a₀ : port a m (b.pos i.succ) (start a m (b.pos 0) x) = 0 := by
      funext j
      simp [port,start,b.pos.injective.eq_iff]
    rw [a₀] at e
    rw [step]
    exact (sum_zero_iff _ _).mp e.symm

end Tour


/-- Pad by identities on every live role, including on temporary lanes. -/
def idle (a m : ℕ) : Step a m := LinearEquiv.refl Bit _

theorem idle_ok (base : ∃ j, X j = Equiv.refl _) : Local X (idle a m) := by
  obtain ⟨j,hj⟩ := base
  refine ⟨fun i r b _ => if r = i ∧ b = j then 1 else 0,?_⟩
  intro x i u
  simp [idle,ite_and,ite_mul,Finset.sum_ite_irrel,hj]

theorem pad (base : ∃ j, X j = Equiv.refl _) (u : List (Step a m))
    (locality : ∀ A ∈ u, Local X A) (bound : u.length ≤ q) :
    ∃ A : Fin q → Step a m, ∃ C, Tour.Rows X C A ∧
      ∀ x, ∃ y : Fin (q+1) → Tape a m, y 0 = x ∧
        (∀ i : Fin q, y i.succ = A i (y i.castSucc)) ∧ y (Fin.last q) = product u x := by
  let v := u ++ List.replicate (q-u.length) (idle a m)
  have len : v.length = q := by simp [v,Nat.add_sub_of_le bound]
  have eq (x : Tape a m) : product v x = product u x := by
    have h (d : ℕ) (y : Tape a m) : product (List.replicate d (idle a m)) y = y := by
      induction d with
      | zero => rfl
      | succ d e => rw [List.replicate_succ,product]; exact e
    unfold v
    rw [product_append]
    exact h _ _
  have idx (i : Fin q) : i.val < v.length := by rw [len]; exact i.isLt
  let A (i : Fin q) := v[i.val]'(idx i)
  have loc (i : Fin q) : Local X (A i) := by
    have z : A i ∈ v := List.getElem_mem (idx i)
    rcases List.mem_append.mp z with h|h
    · exact locality _ h
    obtain ⟨_,e⟩ := List.mem_replicate.mp h
    rw [e]
    exact idle_ok base
  unfold Local at loc
  choose C hc using loc
  refine ⟨A,C,hc,fun x => ⟨fun i => product (v.take i.val) x,?_,?_,?_⟩⟩
  · rfl
  · intro i
    change product (v.take (i.val+1)) x = A i (product (v.take i.val) x)
    rw [List.take_succ_eq_append_getElem (idx i),product_append]
    rfl
  · change product (v.take q) x = product u x
    rw [List.take_of_length_le len.le,eq]

end Passage

/-- A common physical price for a bounded series of primitive calls.
Fault cap, per-interval margin, occupied sites and layout are unchanged. -/
def budget (g : Bank m n) (j : ℕ) : Bank m n := {g with price := j*g.price}

theorem budget_can {Z A B : Type} [Fintype A] [Fintype B] [Fintype Z]
    {g : Bank m n} {u : Frame n A} {v : Frame n B} {p j : ℕ}
    {V : Z → Process A B} (h : g.Can u v p V) (b : p ≤ j) :
    (budget g j).Can u v 1 V := by
  obtain ⟨π,hw,ht,hv⟩ := h
  exact ⟨π,hw,by rw [one_mul]; exact ht.trans (Nat.mul_le_mul_right _ b),hv⟩

namespace Passage

variable {h c p q : ℕ} {X : Moves m k} {V : Moves s c}
  {g : Bank m n} {t : Frame n (Tape a m)}

/-- The entry is a diagonal copy and the injection of the initial
slice. The exit copies out the last occurrence at the same vertex.
Masks range over the full logical array. -/
structure Rectangle (g : Bank m n) (t : Frame n (Tape a m))
    (X : Moves m k) (V : Moves s c) (b : Tour V h q) (p : ℕ) where
  base : ∃ j, X j = Equiv.refl _
  margin : g.Margin
  protectedTape : Address.Protected g t
  bench : Bench g t (Cell a m h s) p
  entry : g.Lift bench.work bench.check p
    (wire (test LinearMap.id (start a m (b.pos 0))))
  masks : ∀ (d : Key a k h c) (z : Word (Cell a m h s)),
    g.Lift bench.check bench.check p (wire (plusAt (Fin a × Fin m) (term (source X V d) z)))
  exit : g.Lift bench.work bench.target p
    (wire (output (port a m (b.pos (Fin.last q)))))

def price (a k h c p : ℕ) := p + a*k*(h*c)*p + 6*p

theorem piece {b : Tour V h q} (r : Rectangle g t X V b p) {j : ℕ}
    (le : price a k h c p ≤ j) : Piece (budget g j) t X s := by
  intro u ok small
  obtain ⟨A,C,hw,run⟩ := pad r.base u ok (small.trans b.length)
  have testable := probe r.bench r.margin _ r.entry (source X V) r.masks (b.weights C)
  have last (x : Tape a m) :
      port a m (b.pos (Fin.last q)) (solve (b.whole hw) (start a m (b.pos 0)) x) =
      product u x := by
    obtain ⟨y,ini,steps,f⟩ := run x
    exact (b.endpoints hw x y ini steps _).trans f
  have ready := through r.bench r.margin (b.whole hw) _ _ testable r.exit (product u) last
  have h := ready.map r.margin r.protectedTape (wire_isometry (product u).injective)
  apply budget_can h
  simpa only [Key,Fintype.card_prod,Fintype.card_fin,price] using le

end Passage

/-! A closed walk is built by splicing a two-edge excursion whenever
a new vertex can be reached. The identity loop handles one row. A
departure is labelled by its generator. Distinct directed edges give
distinct cells, with one extra label for the final root. -/

namespace Vertical
open Passage

variable {s c : ℕ} {V : Moves s c} {o x : Fin s}

structure Connected (V : Moves s c) (o : Fin s) : Prop where
  loop : ∃ i, V i o = o
  back : ∀ i y, ∃ j, V j (V i y) = y
  all : ∀ P : Fin s → Prop, P o → (∀ i y, P y → P (V i y)) → ∀ y, P y

abbrev Edge (s c : ℕ) := Fin c × Fin s

def Walk (V : Moves s c) (o : Fin s) : Fin s → List (Edge s c) → Prop
  | x, [] => x = o
  | x, e::l => x = e.2 ∧ Walk V o (V e.1 e.2) l

variable {u : List (Edge s c)}

theorem leaves (w : Walk V o x u) : x = o ∨ ∃ i, (i,x) ∈ u := by
  cases u with
  | nil => exact .inl w
  | cons e u => exact .inr ⟨e.1,by rw [w.1]; exact List.mem_cons_self⟩

theorem arrives (w : Walk V o x u) {i : Fin c} {y : Fin s} (e : (i,y) ∈ u) :
    V i y = o ∨ ∃ j, (j,V i y) ∈ u := by
  induction u generalizing x with
  | nil => cases e
  | cons d u ih =>
    rcases List.mem_cons.mp e with a|a
    · subst d
      exact (leaves w.2).imp_right fun ⟨j,h⟩ => ⟨j,List.mem_cons_of_mem _ h⟩
    exact (ih w.2 a).imp_right fun ⟨j,h⟩ => ⟨j,List.mem_cons_of_mem _ h⟩

theorem splice (w : Walk V o x u) {d i j : Fin c} {y : Fin s} (e : (d,y) ∈ u)
    (back : V j (V i y) = y) :
    ∃ v, Walk V o x v ∧ v.Perm ((i,y)::(j,V i y)::u) := by
  induction u generalizing x with
  | nil => cases e
  | cons f u ih =>
    rcases List.mem_cons.mp e with a|a
    · subst f
      exact ⟨(i,y)::(j,V i y)::(d,y)::u,⟨w.1,rfl,by
        change Walk V o (V j (V i y)) ((d,y)::u)
        rw [back]; exact ⟨rfl,w.2⟩⟩,List.Perm.refl _⟩
    obtain ⟨v,h,p⟩ := ih w.2 a
    exact ⟨f::v,⟨w.1,h⟩,(p.cons f).trans
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))⟩

theorem closed (h : Connected V o) :
    ∃ u : List (Edge s c), Walk V o o u ∧ u.Nodup ∧ s ≤ u.length := by
  classical
  let M := (Finset.range (Fintype.card (Edge s c)+1)).filter fun n =>
    ∃ u : List (Edge s c), Walk V o o u ∧ u.Nodup ∧ u.length = n
  have hit (v : List (Edge s c)) (w : Walk V o o v) (e : v.Nodup) : v.length ∈ M :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le e.length_le_card),v,w,e,rfl⟩
  obtain ⟨i,k⟩ := h.loop
  have unit : 1 ∈ M := hit [(i,o)] ⟨rfl,k⟩ (by simp)
  have ne : M.Nonempty := ⟨_,unit⟩
  obtain ⟨u,w,nd,len⟩ := (Finset.mem_filter.mp (Finset.max'_mem M ne)).2
  let P (y : Fin s) := ∃ i, (i,y) ∈ u
  have r : P o := by
    have pos := Finset.le_max' _ _ unit
    cases u with
    | nil => simp at len; omega
    | cons d u => exact ⟨d.1,by rw [w.1]; exact List.mem_cons_self⟩
  have full : ∀ y, P y := by
    apply h.all P r
    intro i y hy
    by_contra bad
    obtain ⟨j,back⟩ := h.back i y
    have unused : (i,y) ∉ u := fun e => bad ((arrives w e).elim (fun a => a.symm ▸ r) id)
    have away : y ≠ V i y := fun f => bad (f ▸ hy)
    have fresh : (j,V i y) ∉ u := fun e => bad ⟨_,e⟩
    obtain ⟨v,hv,p⟩ := splice w hy.choose_spec back
    have dn := p.nodup_iff.mpr (by simp [away,unused,fresh,nd])
    have bound := Finset.le_max' _ _ (hit _ hv dn)
    have e := p.length_eq
    simp only [List.length_cons] at e
    omega
  refine ⟨u,w,nd,?_⟩
  have e : Finset.univ ⊆ (u.map Prod.snd).toFinset := by
    intro y _
    obtain ⟨j,a⟩ := full y
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,a,rfl⟩)
  simpa using (Finset.card_le_card e).trans (List.toFinset_card_le _)


def visit (u : List (Edge s c)) (o : Fin s) (i : ℕ) : Fin s :=
  (u[i]?.map Prod.snd).getD o

theorem first (w : Walk V o x u) : visit u o 0 = x := by
  cases u with
  | nil => exact (show x = o from w).symm
  | cons d u => exact w.1.symm

theorem next (w : Walk V o x u) (j : Fin u.length) :
    V (u.get j).1 (u.get j).2 = visit u o (j.val+1) := by
  induction u generalizing x with
  | nil => exact Fin.elim0 j
  | cons d u ih =>
    induction j using Fin.cases with
    | zero => exact (first w.2).symm
    | succ i => exact ih w.2 i

def pos (u : List (Edge s c)) (o : Fin s) : Fin (u.length+1) → Fin (c+1) × Fin s :=
  Fin.lastCases (Fin.last c,o) (fun i => ((u.get i).1.castSucc,(u.get i).2))

theorem visited (i : Fin (u.length+1)) : (pos u o i).2 = visit u o i.val := by
  induction i using Fin.lastCases with
  | last => simp [pos,visit]
  | cast i => simp [pos,visit]

theorem separate (nd : u.Nodup) : Function.Injective (pos u o) := by
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      simp only [pos,Fin.lastCases_last,Fin.lastCases_castSucc,Prod.mk.injEq]
      exact fun e => ((Fin.castSucc_ne_last _).symm e.1).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [pos]
    | cast j =>
      simp only [pos,Fin.lastCases_castSucc,Prod.mk.injEq,Fin.castSucc_inj]
      exact fun a => nd.get_inj_iff.mp (Prod.ext a.1 a.2)

/-- All that the vertical coordinate needs is a bounded fixed
symmetric list connecting the chosen root. No routing on Y is assumed. -/
theorem tour (h : Connected V o) :
    ∃ q, ∃ b : Tour V (c+1) q, (b.pos 0).2 = o ∧ q ≤ c*s := by
  obtain ⟨u,w,nd,len⟩ := closed h
  have e : (pos u o 0).2 = o := (visited _).trans (first w)
  have f (j : Fin u.length) : V (u.get j).1 (pos u o j.castSucc).2 = (pos u o j.succ).2 := by
    rw [visited (o:=o) (u:=u) j.succ,Fin.val_succ]
    simpa only [pos,Fin.lastCases_castSucc] using next w j
  exact ⟨u.length,⟨len,⟨pos u o,separate nd⟩,e.trans (by simp [pos]),
    fun j => (u.get j).1,f⟩,e,by simpa [Edge] using nd.length_le_card⟩

end Vertical


/-! ## Connecting the rectangle to the adaptive compiler -/

/-- The aligned gates and the ordinary data ports remain on the
same installation as the rectangular check. -/
structure Aligned (g : Bank m n) (t : Frame n (Tape a m)) (b : Lanes a) (p : ℕ) where
  load : g.Map g.port t p (wire b.fork)
  release : Process (Tape a m) (Bits m)
  drop : g.Do t g.port p release
  undo : release.comp (act (wire b.fork)) = LinearMap.id
  io : g.Pair g.port p
  phase : ∀ S, g.Map t t p (diagonal (b.rot S))
  pair : ∀ S, g.Map t t p (diagonal (b.pair S))
  cubic : ∀ S, g.Map t t p (diagonal (b.triple S))

namespace Aligned
variable {g : Bank m n} {p j : ℕ} {b : Lanes a} {t : Frame n (Tape a m)}
  {X : Moves m k} {c h q D : ℕ} {V : Moves s c}

/-- All depth conversions use this one change of units. -/
def array (z : Aligned g t b p) (r : b.Route X D)
    {u : Passage.Tour V h q} (e : Passage.Rectangle g t X V u p)
    (price : Passage.price a k h c p ≤ j) :
    Array (budget g j) a k s D :=
  have bound : p ≤ j := by unfold Passage.price at price; omega
  { lanes := b, moves := X, tape := t, route := r
    piece := Passage.piece e price
    load := budget_can z.load bound
    release := z.release
    drop := budget_can z.drop bound
    undo := z.undo
    io := {
      space := z.io.space, blank := budget_can z.io.blank bound
      drop := budget_can z.io.drop bound, read := budget_can z.io.read bound
      flip := budget_can z.io.flip bound
      add := fun S => budget_can (z.io.add S) bound
      reverse := fun S => budget_can (z.io.reverse S) bound }
    phase := fun S => budget_can (z.phase S) bound
    pair := fun S => budget_can (z.pair S) bound
    cubic := fun S => budget_can (z.cubic S) bound }

end Aligned


/-! ## Routing by changes of factor order

For a filtered group with three nonexpanding factors, moving an
initial segment of a factorization to the end is a commutator. The
displacement improves agreement by one level. Hence every intermediate
position in its three-factor realization is a permutation. This avoids
rounding paths or allocating lanes for fractional congestion.
-/
namespace Reorder

variable {G : Type} [Group G] {d : ℕ}

structure Tower (G : Type) [Group G] (d : ℕ) where
  Q : ℕ → Type
  [group : ∀ i, Group (Q i)]
  view : ∀ i, G →* Q i
  first : ∀ x y, view 0 x = view 0 y
  last : Function.Injective (view d)
  central : ∀ i, i < d → ∀ x y, view i x = view i y →
    ∀ z, Commute (view (i+1) (x * y⁻¹)) (view (i+1) z)

attribute [instance] Tower.group

variable (T : Tower G d)

def Stable (f : G → G) : Prop :=
  ∀ i x y, T.view i x = T.view i y → T.view i (f x) = T.view i (f y)

def Strict (f : G → G) : Prop :=
  ∀ i, i < d → ∀ x y, T.view i x = T.view i y → T.view (i+1) (f x) = T.view (i+1) (f y)

theorem Stable.mul {T : Tower G d} {f g : G → G} (a : Stable T f) (b : Stable T g) :
    Stable T (fun x => f x * g x) := by
  intro i x y e
  rw [map_mul,map_mul,a _ _ _ e,b _ _ _ e]

theorem Strict.post {T : Tower G d} {f g : G → G} (a : Strict T f) (b : Stable T g) :
    Strict T (fun x => g (f x)) := fun i h x y e => b _ _ _ (a i h x y e)

theorem faithful {T : Tower G d} {f : G → G} (a : Strict T f) :
    Function.Injective (fun x => f x * x) := by
  intro x y e
  have step (i : ℕ) (le : i ≤ d) : T.view i x = T.view i y := by
    induction i with
    | zero => exact T.first _ _
    | succ i ih =>
      have w := congrArg (T.view (i+1)) e
      simp only [map_mul,a i le x y (ih (by omega))] at w
      exact mul_left_cancel w
  exact T.last (step d le_rfl)

def twist (x y : G) := x*y*x⁻¹*y⁻¹


theorem left (a b z : G) (k : Commute z b) :
    twist (a*z) b = twist a b := by
  rw [twist,twist,mul_assoc a z,k.eq,_root_.mul_inv_rev]
  simp [mul_assoc]

theorem right (a b z : G) (k : Commute z a) :
    twist a (b*z) = twist a b := by
  rw [twist,twist,_root_.mul_inv_rev]
  rw [mul_assoc a (b*z) a⁻¹,mul_assoc b,k.inv_right.eq]
  simp [mul_assoc]

theorem strict_twist {T : Tower G d} {f g : G → G} (a : Stable T f) (b : Stable T g) :
    Strict T (fun x => twist (f x) (g x)) := by
  intro i h x y e
  let v := T.view (i+1)
  have delta (u w : G) (p : T.view i u = T.view i w) : v u = v w * v (u * w⁻¹) := by
    have k : Commute (v (u*w⁻¹)) (v w) := T.central i h u w p w
    rw [← k.eq,← map_mul,inv_mul_cancel_right]
  have k := T.central i h _ _ (a i x y e) (g x)
  have j := T.central i h _ _ (b i x y e) (f y)
  have eq (p q : G) : v (twist p q) = twist (v p) (v q) := by simp [twist]
  change v (twist (f x) (g x)) = v (twist (f y) (g y))
  rw [eq,eq,delta _ _ (a i x y e),left _ _ _ k,delta _ _ (b i x y e),right _ _ _ j]

/-- Nonexpanding ordered components with no assumption of commutativity
between different components. -/
structure Split (T : Tower G d) where
  u : G → G
  l : G → G
  v : G → G
  upper : Stable T u
  lower : Stable T l
  third : Stable T v
  prod : ∀ x, u x * l x * v x = x

variable {T} (s : Split T)
variable [Fintype G]

/-- A permutation contained in the indicated cosets. The displacement
is recorded as the value of a particular coordinate projection. -/
def Within (f : G → G) (p : Equiv.Perm G) : Prop :=
  ∀ x, ∃ g, p x = f g * x

def displace (F : G → G) (h : Strict T F) : Equiv.Perm G :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (faithful h))

theorem route (F : G → G) (h : Strict T F) :
    ∃ p q r : Equiv.Perm G, Within s.v p ∧ Within s.l q ∧ Within s.u r ∧
      ∀ x, r (q (p x)) = F x * x := by
  let p := displace _ (h.post s.third)
  let z := displace _ (h.post (s.lower.mul s.third))
  let f := displace F h
  refine ⟨p,p.symm.trans z,z.symm.trans f,fun x => ⟨F x,rfl⟩,?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := p.surjective y
    refine ⟨F x,?_⟩
    rw [Equiv.trans_apply,p.symm_apply_apply]
    exact mul_assoc _ _ _
  · intro y
    obtain ⟨x,rfl⟩ := z.surjective y
    refine ⟨F x,?_⟩
    rw [Equiv.trans_apply,z.symm_apply_apply]
    change F x * x = s.u (F x) * (s.l (F x) * s.v (F x) * x)
    rw [← mul_assoc,← mul_assoc,s.prod]
  · intro x
    rw [Equiv.trans_apply,Equiv.trans_apply,p.symm_apply_apply,z.symm_apply_apply]
    rfl

def Cycle (s : Split T) (f : G → G) : Prop :=
  ∃ p q r : Equiv.Perm G, Within s.v p ∧ Within s.l q ∧ Within s.u r ∧
    ∀ x, r (q (p x)) = f x

theorem change (a b : G → G) (ha : Stable T a) (hb : Stable T b)
    (order : ∀ x, a x * b x = x) : Cycle s (fun x => b x * a x) := by
  obtain ⟨p,q,r,hp,hq,hr,e⟩ := route s _ (strict_twist hb ha)
  refine ⟨p,q,r,hp,hq,hr,fun x => ?_⟩
  rw [e,twist]
  calc
    _ = b x * a x * (a x * b x)⁻¹ * x := by rw [_root_.mul_inv_rev,← mul_assoc]
    _ = _ := by rw [order,inv_mul_cancel_right]

theorem rotations :
    Cycle s (fun x => s.l x * s.v x * s.u x) ∧
    Cycle s (fun x => s.v x * (s.u x * s.l x)) :=
  ⟨change s _ _ s.upper (s.lower.mul s.third) (fun x => by rw [← mul_assoc,s.prod]),
   change s _ _ (s.upper.mul s.lower) s.third s.prod⟩

end Reorder

/-! ## Symmetric switches with moving coordinates

A round is a bijection whose individual moves all use one fixed
symmetric relation. The relation will be realized by the same installed
list of translations as the measured trajectory. -/

namespace Network

variable {G X Y Z : Type} {R : G → G → Prop} {p q : Equiv.Perm G} {b d : ℕ}

structure Links (R : G → G → Prop) : Prop where
  refl : ∀ x, R x x
  sym : ∀ x y, R x y → R y x

def Run (R : G → G → Prop) (p : Equiv.Perm G) (b : ℕ) : Prop :=
  ∃ w : List (Equiv.Perm G), w.prod = p ∧ w.length ≤ b ∧ ∀ a ∈ w, ∀ x, R x (a x)

theorem single (h : ∀ x, R x (p x)) : Run R p 1 :=
  ⟨[p],by simp,le_rfl,fun a ha => (List.mem_singleton.mp ha).symm ▸ h⟩

theorem empty (R : G → G → Prop) (b : ℕ) : Run R 1 b :=
  ⟨[],rfl,Nat.zero_le _,by simp⟩

theorem Run.weaken (u : Run R p b) (h : b ≤ d) : Run R p d := by
  obtain ⟨w,hp,hb,hw⟩ := u
  exact ⟨w,hp,hb.trans h,hw⟩

theorem Run.mul (u : Run R p b) (v : Run R q d) : Run R (p*q) (b+d) := by
  obtain ⟨w,hp,hb,hw⟩ := u
  obtain ⟨t,hq,hd,ht⟩ := v
  refine ⟨w++t,by rw [List.prod_append,hp,hq],by rw [List.length_append]; exact Nat.add_le_add hb hd,?_⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (hw a) (ht a)

theorem Run.inv (u : Run R p b) (r : Links R) : Run R p⁻¹ b := by
  obtain ⟨w,rfl,len,hw⟩ := u
  induction w generalizing b with
  | nil => simpa using empty R b
  | cons a w ih =>
    have x : Run R a⁻¹ 1 := single fun y => by
      have z := r.sym _ _ (hw a (by simp) (a.symm y))
      rw [a.apply_symm_apply] at z
      exact z
    rw [List.prod_cons,_root_.mul_inv_rev]
    exact ((ih le_rfl (fun u h => hw _ (List.mem_cons_of_mem _ h))).mul x).weaken len

theorem Run.conj (u : Run R p b) (v : Run R (p*q*p⁻¹) d) (r : Links R) :
    Run R q (b+d+b) := by
  have e : p⁻¹ * (p*q*p⁻¹) * p = q := by simp [mul_assoc]
  rw [← e]
  exact ((u.inv r).mul v).mul u

section Binary

variable {ν : ℕ} [Fintype G] [Fintype Y] [DecidableEq G] [DecidableEq Y]
  (e : G ≃ Bits ν × Y)

def Fixed (J : List (Fin ν)) (p : Equiv.Perm G) :=
  (∀ x, (e (p x)).2 = (e x).2) ∧ ∀ x i, i ∉ J → (e (p x)).1 i = (e x).1 i

def Line (i : Fin ν) (p : Equiv.Perm G) := Fixed e [i] p

/-- Fixed installation of a frame at each bit. The displacement between
two consecutive frames uses just one round, possibly the identity. -/
def Schedule (e : G ≃ Bits ν × Y) (R : G → G → Prop) :
    Equiv.Perm G → List (Fin ν) → Prop
  | _, [] => True
  | a, i::t => ∃ f : Equiv.Perm G, Run R (f*a⁻¹) 1 ∧
      (∀ x y, (e x).2 = (e y).2 →
        (∀ j, j ≠ i → (e x).1 j = (e y).1 j) → R (f x) (f y)) ∧ Schedule e R f t

theorem separate (i : Fin ν) (t : List (Fin ν)) (p : Equiv.Perm G)
    (ok : Fixed e (i::t) p) :
    ∃ a b c : Equiv.Perm G, Line e i a ∧ Fixed e t b ∧ Line e i c ∧ a*b*c = p := by
  let split := Equiv.piSplitAt i (fun _ : Fin ν => Bit)
  let z := (e.trans (split.prodCongr (Equiv.refl Y))).trans (Equiv.prodAssoc _ _ _)
  obtain ⟨a,b,h⟩ := Routing.split z p
  have same (x) := h x
  have a₁ (x) : (e (a x)).2 = (e x).2 := by
    have y := congrArg Prod.snd (same x).1
    exact y
  have b₁ (x) : (e (b x)).2 = (e (p x)).2 := by
    have y := congrArg Prod.snd (same x).2.1
    exact y
  have a₂ (x) (j : Fin ν) (k : j ≠ i) : (e (a x)).1 j = (e x).1 j :=
    congrFun (congrArg Prod.fst (same x).1) ⟨j,k⟩
  have b₂ (x) (j : Fin ν) (k : j ≠ i) : (e (b x)).1 j = (e (p x)).1 j :=
    congrFun (congrArg Prod.fst (same x).2.1) ⟨j,k⟩
  have a₃ (x) : (e (a x)).1 i = (e (b x)).1 i := (same x).2.2
  have cancel (q : Equiv.Perm G) (x : G) : q⁻¹ (q x) = x := q.symm_apply_apply x
  refine ⟨p*b⁻¹,b*a⁻¹,a,⟨?_,?_⟩,⟨?_,?_⟩,⟨a₁,fun x j hj => a₂ x j (by simpa using hj)⟩,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := b.surjective y
    rw [Equiv.Perm.mul_apply,cancel,b₁]
  · intro y j hj
    obtain ⟨x,rfl⟩ := b.surjective y
    rw [Equiv.Perm.mul_apply,cancel,b₂ x j (by simpa using hj)]
  · intro y
    obtain ⟨x,rfl⟩ := a.surjective y
    rw [Equiv.Perm.mul_apply,cancel,b₁,a₁,ok.1]
  · intro y j hj
    obtain ⟨x,rfl⟩ := a.surjective y
    rw [Equiv.Perm.mul_apply,cancel]
    by_cases k : j = i
    · subst j; exact (a₃ x).symm
    rw [a₂ x j k,b₂ x j k,ok.2 x j (by simp [hj,k])]
  simp [mul_assoc]

theorem ordered {J : List (Fin ν)} {a : Equiv.Perm G} (r : Links R)
    (s : Schedule e R a J) (ok : Fixed e J p) :
    Run R (a*p*a⁻¹) (4*J.length) := by
  induction J generalizing a p with
  | nil =>
    have idp : p = 1 := by
      apply Equiv.ext
      intro x
      exact e.injective (Prod.ext (funext fun i => ok.2 x i (List.not_mem_nil)) (ok.1 x))
    rw [idp,mul_one,mul_inv_cancel]
    exact empty _ _
  | cons i t ih =>
    obtain ⟨f,move,pos,h⟩ := s
    obtain ⟨u,v,w,hu,hv,hw,rfl⟩ := separate e i t p ok
    have line (z : Equiv.Perm G) (hz : Line e i z) : Run R (f*z*f⁻¹) 1 := by
      apply single
      intro y
      obtain ⟨x,rfl⟩ := f.surjective y
      simp only [Equiv.Perm.mul_apply,show f⁻¹ (f x) = x from f.symm_apply_apply _]
      exact pos _ _ (hz.1 x).symm (fun j hj => (hz.2 x j (by simp [hj])).symm)
    have core := ((line _ hu).mul (ih h hv)).mul (line _ hw)
    have a₀ : (f*u*f⁻¹)*(f*v*f⁻¹)*(f*w*f⁻¹) =
        (f*a⁻¹)*(a*(u*v*w)*a⁻¹)*(f*a⁻¹)⁻¹ := by simp [mul_assoc]
    rw [a₀] at core
    exact (move.conj core r).weaken (by rw [List.length_cons]; omega)

theorem binary (r : Links R) (J : List (Fin ν)) (all : ∀ i, i ∈ J)
    (s : Schedule e R 1 J) (h : ∀ x, (e (p x)).2 = (e x).2) :
    Run R p (4*J.length) := by
  have ok : Fixed e J p := ⟨h,fun _ i hi => (hi (all i)).elim⟩
  simpa using ordered e r s ok

end Binary

open Reorder

variable [Group G]
def Supports (R : G → G → Prop) (f : G → G) (d : ℕ) : Prop :=
  ∀ p : Equiv.Perm G, Within f p → Run R p d

/-- A factor chart in binary coordinates and the preinstalled moving
frames. Only one bit is allowed to vary in each switch round. -/
structure Axis (R : G → G → Prop) (f : G → G) (n : ℕ) where
  Y : Type
  [finite : Fintype Y]
  chart : G ≃ Bits n × Y
  fixed : ∀ x g, (chart (f g * x)).2 = (chart x).2
  order : List (Fin n)
  length : order.length = n
  all : ∀ i, i ∈ order
  stages : Schedule chart R 1 order

attribute [instance] Axis.finite

variable [Fintype G] {f : G → G}

theorem Axis.supports (a : Axis R f n) (r : Links R) : Supports R f (4*n) := by
  classical
  intro p hp
  have h (x) : (a.chart (p x)).2 = (a.chart x).2 := by
    obtain ⟨g,e⟩ := hp x
    rw [e,a.fixed]
  exact (binary a.chart r a.order a.all a.stages h).weaken (by rw [a.length])

variable {T : Tower G d} {S : Split T} {x y z : ℕ}

omit [Fintype G] in
theorem cost (A : Supports R S.u x) (B : Supports R S.l y) (C : Supports R S.v z)
    (k : Cycle S f) : ∃ w : Equiv.Perm G, (∀ g, w g = f g) ∧ Run R w (x+y+z) := by
  obtain ⟨p,q,r,hp,hq,hr,e⟩ := k
  exact ⟨r*q*p,e,((A r hr).mul (B q hq)).mul (C p hp)⟩

/-- These conditions only concern the original coordinates. The changes
of order are consequences, even for noncommuting factors. -/
structure Chart (s : Split T) where
  X : Type
  Y : Type
  Z : Type
  [finX : Fintype X]
  [finY : Fintype Y]
  [finZ : Fintype Z]
  label : G ≃ X × Y × Z
  u : ∀ a b, (label a).1 = (label b).1 → s.u a = s.u b
  l : ∀ a b, (label a).2.1 = (label b).2.1 → s.l a = s.l b
  v : ∀ a b, (label a).2.2 = (label b).2.2 → s.v a = s.v b
  subU : ∀ a b, ∃ g, s.u g = s.u a * (s.u b)⁻¹
  subL : ∀ a b, ∃ g, s.l g = s.l a * (s.l b)⁻¹
  subV : ∀ a b, ∃ g, s.v g = s.v a * (s.v b)⁻¹

attribute [instance] Chart.finX Chart.finY Chart.finZ

namespace Chart

variable (a : Chart S)

def Up (p : Equiv.Perm G) := ∀ x, (a.label (p x)).2 = (a.label x).2
def Low (p : Equiv.Perm G) := ∀ x,
  (a.label (p x)).1 = (a.label x).1 ∧ (a.label (p x)).2.2 = (a.label x).2.2
def Third (p : Equiv.Perm G) := ∀ x,
  (a.label (p x)).1 = (a.label x).1 ∧ (a.label (p x)).2.1 = (a.label x).2.1

omit [Fintype G] in
theorem upper (A : Supports R S.u x) (h : a.Up p) : Run R p x := by
  apply A
  intro j
  obtain ⟨v,e⟩ := a.subU (p j) j
  refine ⟨v,?_⟩
  have l := a.l _ _ (congrArg Prod.fst (h j))
  have w := a.v _ _ (congrArg Prod.snd (h j))
  calc
    _ = S.u (p j) * S.l (p j) * S.v (p j) := (S.prod _).symm
    _ = S.u v * (S.u j * S.l j * S.v j) := by rw [l,w,e]; simp [mul_assoc]
    _ = _ := by rw [S.prod]

theorem lower (r : Links R) (A : Supports R S.u x) (B : Supports R S.l y)
    (C : Supports R S.v z) (h : a.Low p) :
    Run R p ((x+y+z)+y+(x+y+z)) := by
  obtain ⟨w,e,k⟩ := cost A B C (rotations S).1
  apply k.conj _ r
  apply B
  intro i
  obtain ⟨j,rfl⟩ := w.surjective i
  obtain ⟨v,f⟩ := a.subL (p j) j
  refine ⟨v,?_⟩
  simp only [Equiv.Perm.mul_apply,show w⁻¹ (w j) = j from w.symm_apply_apply _]
  rw [e,e,f,a.u _ _ (h j).1,a.v _ _ (h j).2]
  simp [mul_assoc]

theorem third (r : Links R) (A : Supports R S.u x) (B : Supports R S.l y)
    (C : Supports R S.v z) (h : a.Third p) :
    Run R p ((x+y+z)+z+(x+y+z)) := by
  obtain ⟨w,e,k⟩ := cost A B C (rotations S).2
  apply k.conj _ r
  apply C
  intro i
  obtain ⟨j,rfl⟩ := w.surjective i
  obtain ⟨v,f⟩ := a.subV (p j) j
  refine ⟨v,?_⟩
  simp only [Equiv.Perm.mul_apply,show w⁻¹ (w j) = j from w.symm_apply_apply _]
  rw [e,e,f,a.u _ _ (h j).1,a.l _ _ (h j).2]
  simp [mul_assoc]

omit [Group G] in
/-- Route through complementary fibres. The middle permutation fixes
the selected coordinate and preserves all the previously fixed ones. -/
theorem split [Fintype X] [Fintype Y] (e : G ≃ X × Y) (p : Equiv.Perm G) :
    ∃ A B C : Equiv.Perm G,
      (∀ g, (e (A g)).2 = (e g).2) ∧ (∀ g, (e (B g)).1 = (e g).1) ∧
      (∀ g, (e (C g)).2 = (e g).2) ∧ A*B*C = p := by
  classical
  obtain ⟨A,B,h⟩ := Routing.split e p
  refine ⟨p*B⁻¹,B*A⁻¹,A,?_,?_,fun g => (h g).1,?_⟩
  · intro z
    obtain ⟨g,rfl⟩ := B.surjective z
    rw [Equiv.Perm.mul_apply,show B⁻¹ (B g) = g from B.symm_apply_apply _]
    exact (h g).2.1.symm
  · intro z
    obtain ⟨g,rfl⟩ := A.surjective z
    rw [Equiv.Perm.mul_apply,show A⁻¹ (A g) = g from A.symm_apply_apply _]
    exact (h g).2.2.symm
  simp [mul_assoc]

def turn : G ≃ a.Y × (a.X × a.Z) where
  toFun x := ((a.label x).2.1,(a.label x).1,(a.label x).2.2)
  invFun x := a.label.symm (x.2.1,x.1,x.2.2)
  left_inv x := a.label.symm_apply_apply _
  right_inv x := by simp

theorem middle (p : Equiv.Perm G) (h : ∀ x, (a.label (p x)).1 = (a.label x).1) :
    ∃ b c d : Equiv.Perm G, a.Low b ∧ a.Third c ∧ a.Low d ∧ b*c*d = p := by
  obtain ⟨b,c,d,u,v,w,rfl⟩ := split a.turn p
  have l {f : Equiv.Perm G} (k : ∀ x, (a.turn (f x)).2 = (a.turn x).2) :
      a.Low f := by
    intro x
    have e := k x
    change ((a.label (f x)).1,(a.label (f x)).2.2) = ((a.label x).1,(a.label x).2.2) at e
    exact Prod.mk.inj e
  refine ⟨b,c,d,l u,fun t => ⟨?_,v t⟩,l w,rfl⟩
  obtain ⟨i,rfl⟩ := d.surjective t
  have e := h i
  simp only [Equiv.Perm.mul_apply] at e
  rw [(l u _).1] at e
  rw [e,(l w _).1]

/-- Any permutation in at most eight times the sum of the three
within-factor bounds. -/
theorem run (a : Chart S) (r : Links R) (A : Supports R S.u x) (B : Supports R S.l y)
    (C : Supports R S.v z) (p : Equiv.Perm G) :
    Run R p (8*(x+y+z)) := by
  obtain ⟨b,c,d,u,v,w,rfl⟩ := split a.label p
  obtain ⟨i,j,k,hi,hj,hk,rfl⟩ := a.middle c v
  have m := ((a.lower r A B C hi).mul (a.third r A B C hj)).mul (a.lower r A B C hk)
  exact (((a.upper A u).mul m).mul (a.upper A w)).weaken (by omega)

theorem via_axes (a : Chart S) (r : Links R) (A : Axis R S.u x) (B : Axis R S.l y)
    (C : Axis R S.v z) (p : Equiv.Perm G) :
    Run R p (32*(x+y+z)) :=
  (a.run r (A.supports r) (B.supports r) (C.supports r) p).weaken (by omega)

end Chart


end Network

namespace Network
variable {G : Type} {R : G → G → Prop} {p : Equiv.Perm G}
  {X : Moves m k} {d : ℕ}

/-- One installed source for every move, with port names fixed
before the request. -/
def Realizes (e : G ≃ Fin m) (R : G → G → Prop) (X : Moves m k) : Prop :=
  ∀ x y, R x y → ∃ i, (X i).symm (e x) = e y

def atRole (i : Fin a) (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin a × Fin m) where
  toFun u := (u.1,if u.1 = i then p u.2 else u.2)
  invFun u := (u.1,if u.1 = i then p.symm u.2 else u.2)
  left_inv u := by rcases u with ⟨j,x⟩; by_cases h : j = i <;> simp [h]
  right_inv u := by rcases u with ⟨j,x⟩; by_cases h : j = i <;> simp [h]

def onRole (i : Fin a) (e : G ≃ Fin m) (p : Equiv.Perm G) : Step a m :=
  LinearEquiv.funCongrLeft Bit Bit (atRole i ((e.symm.trans p).trans e))

theorem step (i : Fin a) (e : G ≃ Fin m) (w : Tape a m) (j : Fin a) (x : Fin m) :
    onRole i e p w (j,x) = w (j,if j = i then e (p (e.symm x)) else x) := rfl

theorem allowed (i : Fin a) {e : G ≃ Fin m} (r : Links R) (install : Realizes e R X)
    (h : ∀ x, R x (p x)) : Local X (onRole i e p) := by
  have wireAt (j : Fin a) (x : Fin m) : ∃ v,
      (X v).symm x = if j = i then e (p (e.symm x)) else x := by
    by_cases a : j = i
    · simpa only [a,ite_true,Equiv.apply_symm_apply] using install _ _ (h (e.symm x))
    simpa only [ite_eq_right a,Equiv.apply_symm_apply] using install _ _ (r.refl (e.symm x))
  choose f hf using wireAt
  refine ⟨fun j u b x => if u = j ∧ b = f j x then 1 else 0,?_⟩
  intro w j x
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single (f j x)]
    · simp only [ite_true,and_self,one_mul,hf,step]
    · intro b _ h; simp [h]
    · simp
  · intro u _ h; simp [h]
  · simp

theorem routed (i : Fin a) (e : G ≃ Fin m) (w : List (Equiv.Perm G))
    (u : Tape a m) (j : Fin a) (x : Fin m) :
    product (w.map (onRole i e)) u (j,x) =
      u (j,if j = i then e (w.prod (e.symm x)) else x) := by
  induction w generalizing u with
  | nil => simp [product]
  | cons f t ih =>
    rw [List.map_cons,product,LinearEquiv.trans_apply,ih,step]
    by_cases h : j = i <;> simp [h]

theorem one_role (i : Fin a) {e : G ≃ Fin m} (r : Links R)
    (install : Realizes e R X) (all : ∀ z, Run R z d) (π : Equiv.Perm (Fin m)) :
    ∃ w : List (Step a m), (∀ A ∈ w, Local X A) ∧ w.length ≤ d ∧
      ∀ u j x, product w u (j,x) = u (j,if j = i then π x else x) := by
  obtain ⟨w,g,b,k⟩ := all ((e.trans π).trans e.symm)
  refine ⟨w.map (onRole i e),?_,by simpa using b,?_⟩
  · intro A h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact allowed i r install (k z hz)
  · intro u j x
    rw [routed,g]
    simp

theorem partners (b : Lanes a) {e : G ≃ Fin m} (r : Links R)
    (install : Realizes e R X) (all : ∀ z, Run R z d) :
    b.Route X (2*d) := by
  intro π σ
  obtain ⟨u,ou,lu,hu⟩ := one_role (b.key 1) r install all π
  obtain ⟨v,ov,lv,hv⟩ := one_role (b.key 2) r install all σ
  refine ⟨u++v,fun A h => (List.mem_append.mp h).elim (ou A) (ov A),
    by rw [List.length_append]; omega,?_⟩
  intro x y z
  rw [product_append,LinearEquiv.trans_apply]
  funext ⟨i,g⟩
  rw [hv,hu]
  by_cases h : i = b.key 1
  · simp [Lanes.pad,h,b.key.injective.eq_iff]
  by_cases k : i = b.key 2
  · simp [Lanes.pad,k,b.key.injective.eq_iff]
  simp [Lanes.pad,h,k]

end Network


namespace Network
open Reorder

variable {G : Type} [Group G] [Fintype G] {R : G → G → Prop} {f : G → G}
  {d : ℕ} {T : Tower G d} {S : Split T} {x y z : ℕ} {X : Moves m k}

omit [Fintype G] in
theorem Axis.size (e : G ≃ Fin m) (u : Axis R f x) : x ≤ Nat.log 2 m := by
  have a : 2 ^ x ≤ m := by
    have n := Fintype.card_le_of_injective
      (fun b : Bits x => e (u.chart.symm (b,(u.chart 1).2)))
      (fun _ _ h => congrArg Prod.fst (u.chart.symm.injective (e.injective h)))
    simpa only [Bits,Word,Bit,Fintype.card_fun,Fintype.card_fin,ZMod.card] using n
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by have := (e 1).isLt; omega : m ≠ 0)).mpr a

theorem height (size : m ≤ K*l) : Nat.log 2 m ≤ (K+1)*digits l := by
  by_cases hz : m = 0
  · simp [hz]
  have p := Nat.pow_log_le_self 2 hz
  have k : K < 2 ^ K := Nat.lt_two_pow_self
  have h : m < 2^(K+digits l) := by
    rw [pow_add]
    apply lt_of_le_of_lt (size.trans (Nat.mul_le_mul_right _ k.le))
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) l) (by positivity)
  have t : Nat.log 2 m < K + digits l :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (p.trans_lt h)
  unfold digits at *
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

/-- Horizontal routing on two independently changing partner lists
with no temporary lanes and at most 192 (K+1) digit rounds. -/
theorem route (e : G ≃ Fin m) (r : Links R) (install : Realizes e R X)
    (bounds : m ≤ K*l) (coord : Chart S)
    (A : Axis R S.u x) (B : Axis R S.l y) (C : Axis R S.v z) (b : Lanes a) :
    b.Route X (192*(K+1)*digits l) := by
  intro π σ
  obtain ⟨w,ok,cost,h⟩ := partners b r install (coord.via_axes r A B C) π σ
  refine ⟨w,ok,cost.trans ?_,h⟩
  have i := (Axis.size e A).trans (height bounds)
  have j := (Axis.size e B).trans (height bounds)
  have k := (Axis.size e C).trans (height bounds)
  rw [mul_assoc 192]
  omega

end Network


namespace Network

variable {G : Type} [Group G] {R : G → G → Prop} {f : G → G}

/-- A binary subgroup and one aligned frame per basis direction.
The physical edges are only the consecutive frame shifts and switches,
independently of the number of directions. -/
structure Ladder (R : G → G → Prop) (f : G → G) (n : ℕ) where
  code : Bits n → G
  inj : Function.Injective code
  add : ∀ x y, code (x+y) = code x * code y
  onto : ∀ x, ∃ v, f x = code v
  frame : ℕ → G
  start : frame 0 = 1
  slide : ∀ i : Fin n, ∀ x, R (frame i.val * x) (frame (i.val+1) * x)
  edge : ∀ i : Fin n, ∀ x,
    R (frame (i.val+1) * x) (frame (i.val+1) * (code (Pi.single i 1) * x))

namespace Ladder

variable (a : Ladder R f n)

theorem zero : a.code 0 = 1 := by
  have e := a.add 0 0
  rw [zero_add] at e
  exact mul_left_cancel (by rw [mul_one]; exact e.symm : a.code 0 * a.code 0 = a.code 0 * 1)

def orbit (x : G) : Set G := Set.range fun v => a.code v * x

theorem same (x : G) (v : Bits n) : a.orbit (a.code v * x) = a.orbit x := by
  ext y
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w+v,by dsimp only; rw [a.add,mul_assoc]⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w+v,by dsimp only; rw [← mul_assoc,← a.add,add_twice]⟩

def point (x : G) : a.orbit x :=
  Classical.choice (show Nonempty (a.orbit x) from ⟨⟨x,0,by dsimp only; rw [a.zero,one_mul]⟩⟩)

def origin (x : G) : G := a.point x

theorem origin_mul (x : G) (v : Bits n) : a.origin (a.code v * x) = a.origin x := by
  let pick (S : Set G) (h : Nonempty S) : G := (Classical.choice h : S).val
  have he (S T : Set G) (h : Nonempty S) (t : Nonempty T) (e : S = T) :
      pick S h = pick T t := by subst T; rfl
  exact he _ _ ⟨a.point _⟩ ⟨a.point _⟩ (a.same x v)

theorem fixed (x : G) : a.origin (a.origin x) = a.origin x := by
  obtain ⟨v,e⟩ := (a.point x).property
  change a.code v * x = a.origin x at e
  exact (congrArg a.origin e.symm).trans (a.origin_mul x v)

theorem rep (x : G) : ∃ v, a.code v * a.origin x = x := by
  obtain ⟨v,e⟩ := (a.point x).property
  change a.code v * x = a.origin x at e
  exact ⟨v,by rw [← e,← mul_assoc,← a.add,twiceWord,a.zero,one_mul]⟩

def coords : G ≃ Bits n × {x : G // a.origin x = x} where
  toFun x := ((a.rep x).choose,⟨a.origin x,a.fixed x⟩)
  invFun y := a.code y.1 * y.2.val
  left_inv x := (a.rep x).choose_spec
  right_inv y := by
    let z := a.code y.1 * y.2.val
    have h : a.origin z = y.2.val := (a.origin_mul _ _).trans y.2.property
    refine Prod.ext ?_ (Subtype.ext h)
    have e := (a.rep z).choose_spec
    have q : a.code (a.rep z).choose * y.2.val = a.code y.1 * y.2.val :=
      (congrArg (a.code (a.rep z).choose * ·) h.symm).trans e
    exact a.inj (mul_right_cancel q)


theorem flip (r : Links R) (i : Fin n) (x y : G)
    (h : (a.coords x).2 = (a.coords y).2)
    (e : ∀ j, j ≠ i → (a.coords x).1 j = (a.coords y).1 j) :
    R (a.frame (i.val+1) * x) (a.frame (i.val+1) * y) := by
  let w := (a.coords x).1 + (a.coords y).1
  have p : w = Pi.single i (w i) := by
    funext j
    by_cases ne : j = i
    · rw [ne,Pi.single_eq_same]
    rw [Pi.single_eq_of_ne ne]
    change (a.coords x).1 j + (a.coords y).1 j = 0
    rw [e j ne,CharTwo.add_self_eq_zero]
  have eq : a.code w * x = y := by
    have l (g : G) : a.code (a.coords g).1 * (a.coords g).2.val = g :=
      a.coords.symm_apply_apply g
    calc
      _ = a.code w * (a.code (a.coords x).1 * (a.coords x).2.val) := congrArg _ (l x).symm
      _ = _ := by
        rw [← mul_assoc,← a.add,h,show w + (a.coords x).1 = (a.coords y).1 from
          by unfold w; rw [add_comm (a.coords x).1,add_twice],l]
  have bit (b : Bit) : b = 0 ∨ b = 1 := by fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  rw [← eq,p]
  rcases bit (w i) with z|z
  · rw [z,Pi.single_zero,a.zero,one_mul]
    exact r.refl _
  rw [z]
  exact a.edge _ _

theorem order (r : Links R) :
    Schedule a.coords R 1 (List.finRange n) := by
  let F (j) : Equiv.Perm G := Equiv.mulLeft (a.frame j)
  have path (u : List (Fin n)) (j : ℕ)
      (seq : ∀ i : Fin u.length, (u.get i).val = j + i.val) :
      Schedule a.coords R (F j) u := by
    induction u generalizing j with
    | nil => trivial
    | cons i u ih =>
      have eq : i.val = j := seq ⟨0,Nat.succ_pos _⟩
      subst j
      refine ⟨F (i.val+1),single ?_,a.flip r i,ih (i.val+1) ?_⟩
      · intro y
        obtain ⟨x,rfl⟩ := (F i.val).surjective y
        rw [Equiv.Perm.mul_apply, show (F i.val)⁻¹ (F i.val x) = x from
          (F i.val).symm_apply_apply _]
        exact a.slide i x
      · intro t
        have k : (u.get t).val = i.val + (t.val+1) := seq t.succ
        omega
  have h : F 0 = 1 := by
    apply Equiv.ext
    intro x
    change a.frame 0 * x = x
    rw [a.start,one_mul]
  rw [← h]
  exact path _ _ (fun i => by simp)

def axis [Fintype G] (a : Ladder R f n) (r : Links R) : Axis R f n := by
  classical
  exact {
    Y := {x : G // a.origin x = x}
    chart := a.coords
    fixed := by
      intro x g
      obtain ⟨v,h⟩ := a.onto g
      rw [h]
      exact Subtype.ext (a.origin_mul _ _)
    order := List.finRange n
    length := by simp
    all := fun i => List.mem_finRange i
    stages := a.order r }

end Ladder
end Network


/-! One horizontal group, one labelling and one fixed list of moves.
The logical routing claim is derived, not supplied. -/

open Reorder Network

structure Horizontal (X : Moves m k) where
  G : Type
  [group : Group G]
  [finite : Fintype G]
  name : G ≃ Fin m
  links : G → G → Prop
  sym : Links links
  available : Realizes name links X
  depth : ℕ
  tower : Tower G depth
  split : Split tower
  coord : Chart split
  x : ℕ
  y : ℕ
  z : ℕ
  U : Ladder links split.u x
  L : Ladder links split.l y
  V : Ladder links split.v z

attribute [instance] Horizontal.group Horizontal.finite

namespace Horizontal
variable {X : Moves m k}

theorem route (h : Horizontal X) (le : m ≤ K*l) (b : Lanes a) :
    b.Route X (192*(K+1)*digits l) :=
  Network.route h.name h.sym h.available le h.coord
    (h.U.axis h.sym) (h.L.axis h.sym) (h.V.axis h.sym) b

end Horizontal

/-- A single reduced set of supply obligations, with the real physical
price including every masked shear of the entire rectangular test. -/
structure Plant (K : ℕ) {m k s c : ℕ} (X : Moves m k) (Y : Moves s c) (root : Fin s) where
  n : ℕ
  a : ℕ
  p : ℕ
  roles : a ≤ K
  lower : m*s ≤ K*n
  upper : n ≤ K*(m*s)
  bank : Bank m n
  tape : Frame n (Tape a m)
  lanes : Lanes a
  align : Aligned bank tape lanes p
  checks : ∀ q (walk : Passage.Tour Y (c+1) q), (walk.pos 0).2 = root → q ≤ c*s →
    Nonempty (Passage.Rectangle bank tape X Y walk p)
  degree : bank.layout.graph.bounded K
  price : Passage.price a k (c+1) c p * bank.price ≤ K
  correct : bank.layout.code.Corrects bank.cap
  retained : 1 ≤ bank.b
  slots : 1 ≤ bank.slots
  loss : ℕ
  cap : n < (bank.cap+1)*loss
  denom : (bank.b+1)*bank.slots*loss ≤ bank.denom
  bound : bank.denom ≤ K

structure Site (K l r : ℕ) where
  m : ℕ
  s : ℕ
  k : ℕ
  c : ℕ
  room : l ≤ m
  slack : r ≤ s
  columns : m ≤ K*l
  rows : s ≤ K*r
  horizontal : k ≤ K
  vertical : c ≤ K
  X : Moves m k
  Y : Moves s c
  H : Horizontal X
  root : Fin s
  link : Vertical.Connected Y root
  cost : ℕ
  le : cost ≤ K
  plant : Plant cost X Y root

namespace Site
def enlargement (K : ℕ) := 192*(K+1)

theorem board (u : Site K l r) : Nonempty (Board (enlargement K) l r) := by
  have h : K ≤ enlargement K := by unfold enlargement; omega
  let v := u.plant
  have hp := u.le.trans h
  obtain ⟨q,z,e,d⟩ := Vertical.tour u.link
  obtain ⟨w⟩ := v.checks q z e d
  have array := v.align.array (u.H.route u.columns v.lanes) w le_rfl
  exact ⟨{
    m := u.m, s := u.s, n := v.n, a := v.a, k := u.k
    room := u.room, slack := u.slack
    columns := u.columns.trans (Nat.mul_le_mul_right _ h)
    rows := u.rows.trans (Nat.mul_le_mul_right _ h)
    roles := v.roles.trans hp, moves := u.horizontal.trans h
    lower := v.lower.trans (Nat.mul_le_mul_right _ hp)
    upper := v.upper.trans (Nat.mul_le_mul_right _ hp)
    bank := budget v.bank (Passage.price v.a u.k (u.c+1) u.c v.p)
    array := array
    degree := fun i => (v.degree i).trans hp
    price := v.price.trans hp, correct := v.correct
    retained := v.retained, slots := v.slots, loss := v.loss
    cap := v.cap, denom := v.denom, bound := v.bound.trans hp }⟩

end Site

def Sites : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ l r : ℕ, 1 ≤ l → 1 ≤ r → Nonempty (Site K l r)

theorem from_sites (h : Sites) : Target .cliffordT := by
  obtain ⟨K,_,given⟩ := h
  apply from_arrays
  refine ⟨Site.enlargement K,by unfold Site.enlargement; omega,?_⟩
  intro l r hl hr
  obtain ⟨u⟩ := given l r hl hr
  exact u.board

/-! Both stationary lists on the same projective covers. -/
namespace Deck

open JetGroup JetGroup.Trunc
variable {F : Type} [Field F] [CharP F 2] {j : ℕ} (e : ℕ) [NeZero e] (b : Binary F j)
local notation "DeckG" => Kernel (τ F e)

def towers (F : Type) [Field F] (e : ℕ) : Tower (Kernel (τ F e)) e where
  Q i := Project (A F e) ⧸ sub (τ F e) (i+1)
  view := stage _
  first := JetGroup.first
  last := JetGroup.last (nil F e)
  central := fun _ _ => JetGroup.central

def decompose (F : Type) [Field F] [CharP F 2] (e : ℕ) [NeZero e] : Split (towers F e) where
  u := (data F e).top
  l := (data F e).bottom
  v := (data F e).last
  upper := fun _ _ _ h => ((data F e).congruent h).1
  lower := fun _ _ _ h => ((data F e).congruent h).2.1
  third := fun _ _ _ h => ((data F e).congruent h).2.2
  prod := (data F e).prod

def numbering (b : Binary F j) : DeckG ≃ Fin (size e j) := by
  letI := Fintype.ofEquiv _ (encode e b)
  exact Fintype.equivFinOfCardEq (by rw [Fintype.card_eq_nat_card,Trunc.card e b])

def index (j : ℕ) : Letter j ≃ Fin (12*j+7) := Fintype.equivFinOfCardEq (letters j)

def moves (b : Binary F j) : Moves (size e j) (12*j+7) := fun i =>
  ((numbering e b).symm.trans (Equiv.mulLeft (letter e b ((index j).symm i)))).trans (numbering e b)

theorem translates (i : Letter j) (x : DeckG) :
    moves e b (index j i) (numbering e b x) = numbering e b (letter e b i * x) := by
  simp [moves]

theorem links : Links (Link e b) := ⟨loop e b, fun _ _ => symmetric e b⟩

theorem installed : Realizes (numbering e b) (Link e b) (moves e b) := by
  intro x y h
  obtain ⟨i,h⟩ := symmetric e b h
  exact ⟨index j i,(Equiv.symm_apply_eq _).mpr (by rw [translates,h])⟩

theorem letter_add (d : Fin 3) {w : ℕ} (x y : Label (w*j)) :
    word e b (rail e d) (x-y) =
    word e b (rail e d) x * (word e b (rail e d) y)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq,← word_add,sub_add_cancel]

def chart (b : Binary F j) : Chart (decompose F e) where
  X := Label (wide e j)
  Y := Label (wide e j)
  Z := Label (thin e j)
  label := (encode e b).symm
  u := by
    intro x y h
    exact (decoded e b x).1.trans ((congrArg _ h).trans (decoded e b y).1.symm)
  l := by
    intro x y h
    exact (decoded e b x).2.1.trans ((congrArg _ h).trans (decoded e b y).2.1.symm)
  v := by
    intro x y h
    exact (decoded e b x).2.2.trans ((congrArg _ h).trans (decoded e b y).2.2.symm)
  subU := by
    intro x y
    let v : Labels e j := (encode e b).symm x - (encode e b).symm y
    refine ⟨encode e b v,?_⟩
    change (data F e).top _ = (data F e).top _ * ((data F e).top _)⁻¹
    rw [(decoded e b _).1,(decoded e b x).1,(decoded e b y).1,Equiv.symm_apply_apply]
    exact letter_add e b 0 _ _
  subL := by
    intro x y
    let v := (encode e b).symm x - (encode e b).symm y
    refine ⟨encode e b v,?_⟩
    change (data F e).bottom _ = (data F e).bottom _ * ((data F e).bottom _)⁻¹
    rw [(decoded e b _).2.1,(decoded e b x).2.1,(decoded e b y).2.1,Equiv.symm_apply_apply]
    exact letter_add e b 1 _ _
  subV := by
    intro x y
    let v := (encode e b).symm x - (encode e b).symm y
    refine ⟨encode e b v,?_⟩
    change (data F e).last _ = (data F e).last _ * ((data F e).last _)⁻¹
    rw [(decoded e b _).2.2,(decoded e b x).2.2,(decoded e b y).2.2,Equiv.symm_apply_apply]
    exact letter_add e b 2 _ _

def axis (d : Fin 3) (w : ℕ) (f : DeckG → DeckG)
    (inj : Function.Injective (word (n:=w) e b (rail e d)))
    (onto : ∀ x, ∃ v : Label (w*j), f x = word e b (rail e d) v) :
    Ladder (Link e b) f (w*j) where
  code := word e b (rail e d)
  inj := inj
  add := word_add e b _
  onto := onto
  frame := Trunc.frame e (rail e d) j
  start := initial e _
  slide := slide e b d
  edge := edge e b d

def horizontal : Horizontal (moves e b) where
  G := DeckG
  finite := Fintype.ofEquiv _ (encode e b)
  name := numbering e b
  links := Link e b
  sym := links e b
  available := installed e b
  depth := e
  tower := towers F e
  split := decompose F e
  coord := chart e b
  x := wide e j
  y := wide e j
  z := thin e j
  U := axis e b 0 _ _ (faithful e b).1 (fun x => ⟨_,(decoded e b x).1⟩)
  L := axis e b 1 _ _ (faithful e b).2.1 (fun x => ⟨_,(decoded e b x).2.1⟩)
  V := axis e b 2 _ _ (faithful e b).2.2 (fun x => ⟨_,(decoded e b x).2.2⟩)

theorem reaches {H : Type} {R : H → H → Prop} {p : Equiv.Perm H}
    {w : ℕ} (h : Run R p w) (P : H → Prop) (step : ∀ x y, R x y → P x → P y)
    (x : H) (hx : P x) : P (p x) := by
  obtain ⟨u,rfl,len,a⟩ := h
  clear len
  induction u with
  | nil => exact hx
  | cons q u ih =>
    rw [List.prod_cons,Equiv.Perm.mul_apply]
    exact step _ _ (a q (by simp) _) (ih fun g hg => a g (by simp [hg]))

def root (b : Binary F j) : Fin (size e j) := numbering e b 1

theorem vertical : Vertical.Connected (moves e b) (root e b) where
  loop := ⟨index j none,by unfold root; rw [translates,letter,one_mul]⟩
  back := by
    intro i y
    obtain ⟨l,rfl⟩ := (index j).surjective i
    obtain ⟨x,rfl⟩ := (numbering e b).surjective y
    obtain ⟨z,h⟩ := letter_inv e b l
    exact ⟨index j z,by rw [translates,translates,h,inv_mul_cancel_left]⟩
  all := by
    classical
    intro P h s y
    obtain ⟨x,rfl⟩ := (numbering e b).surjective y
    let u := horizontal e b
    have ok := u.coord.via_axes u.sym (u.U.axis u.sym) (u.L.axis u.sym)
      (u.V.axis u.sym) (Equiv.swap 1 x)
    have step : ∀ a c, Link e b a c → P (numbering e b a) → P (numbering e b c) := by
      rintro a _ ⟨i,rfl⟩ ha
      rw [← translates]
      exact s _ _ ha
    have z := reaches ok (fun a => P (numbering e b a)) step 1 h
    erw [Equiv.swap_apply_left] at z
    exact z

end Deck

open JetGroup.Trunc

/-- One fixed residue field and one fixed binary labelling per direction. -/
structure Residue where
  F : Type
  [field : Field F]
  [characteristic : CharP F 2]
  degree : ℕ
  pos : 1 ≤ degree
  bits : Binary F degree

attribute [instance] Residue.field Residue.characteristic

def standard (j : ℕ) [NeZero j] : Residue where
  F := GaloisField 2 j
  degree := j
  pos := NeZero.pos j
  bits := binary j

/-- No routing, connectivity, scale choices or depth assumptions remain.
These are the physical specifications on one joint cover, for every
allowed pair of depths. -/
def Protected (K : ℕ) (x y : Residue) (d f : ℕ) : Prop :=
  ∀ (e g : ℕ) [NeZero e] [NeZero g], d < e → f < g →
    Nonempty (Plant K (Deck.moves e x.bits) (Deck.moves g y.bits) (Deck.root g y.bits))

theorem sites_of_protected {x y : Residue} {d f : ℕ} (h : Protected K x y d f) :
    Sites := by
  let C := K + JetGroup.Trunc.factor x.degree d + JetGroup.Trunc.factor y.degree f + (12*x.degree+7) + (12*y.degree+7)
  refine ⟨C,by unfold C; omega,?_⟩
  intro l r hl hr
  obtain ⟨e,g,he,hg,room,columns,slack,rows⟩ :=
    cover _ _ d f l r x.pos y.pos hl hr
  let : NeZero e := ⟨by omega⟩
  let : NeZero g := ⟨by omega⟩
  obtain ⟨p⟩ := h e g he hg
  refine ⟨{
    m := size e x.degree, s := size g y.degree
    k := 12*x.degree+7, c := 12*y.degree+7
    room := room, slack := slack
    columns := columns.trans (Nat.mul_le_mul_right _ (by unfold C; omega))
    rows := rows.trans (Nat.mul_le_mul_right _ (by unfold C; omega))
    horizontal := by unfold C; omega
    vertical := by unfold C; omega
    X := Deck.moves e x.bits, Y := Deck.moves g y.bits
    H := Deck.horizontal e x.bits
    root := Deck.root g y.bits
    link := Deck.vertical g y.bits
    cost := K, le := by unfold C; omega
    plant := p }⟩

theorem from_protected {x y : Residue} {d f : ℕ} (h : Protected K x y d f) :
    Target .cliffordT :=
  from_sites (sites_of_protected h)
