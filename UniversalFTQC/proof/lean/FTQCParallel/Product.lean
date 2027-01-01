module

public import FTQCParallel
public import FTQCParallel.JetFlags

/-! # A protected product on sections

Use the same local vanishing section in the existence and uniqueness
proofs for the noisy linear equations. Only a fixed-residue detection
lemma is needed on cohomology. No ranks of growing test spans enter.
-/

@[expose] public section
noncomputable section
namespace FTQC.Scalar

open JetFlags Matrix
open scoped BigOperators Classical

variable {K Z H A I J V : Type} [Field K] [Algebra Bit K] [Fintype H]
  {m n d : ℕ}

abbrev Space {T : Type} (S : Sheet K T) (n : ℕ) :=
  ↥((S.space n).restrictScalars Bit)

section Multiplication
variable {T : Type} {S : Sheet K T}

def tensor {m n : ℕ} : Space S m →ₗ[Bit] Space S n →ₗ[Bit] Space S (m+n) where
  toFun x :=
    { toFun := fun y => ⟨_, S.mul x.property y.property⟩
      map_add' := by
        intro y z
        apply Subtype.ext
        exact funext fun t => mul_add (x.val t) (y.val t) (z.val t)
      map_smul' := by
        intro c y
        apply Subtype.ext
        exact funext fun t => mul_smul_comm c (x.val t) (y.val t) }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact funext fun t => add_mul (x.val t) (y.val t) (z.val t)
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    exact funext fun t => smul_mul_assoc c (x.val t) (y.val t)

abbrev times (x : Space S m) (y : Space S n) := tensor (S:=S) (m:=m) (n:=n) x y

theorem at_site (x : Space S m) (y : Space S n) (t : T) :
    (times x y).val t = x.val t * y.val t := rfl

/-- Domain only for products in the tested degree range. -/
def Domain (S : Sheet K T) : Prop :=
  ∀ {m n : ℕ}, m+n ≤ 40 → ∀ (x : Space S m) (y : Space S n),
    x ≠ 0 → y ≠ 0 → times x y ≠ 0

theorem cancel (domain : Domain S) (le : m+n ≤ 40) (x : Space S m) (hx : x ≠ 0) :
    Function.Injective (tensor (S:=S) (m:=m) (n:=n) x) := by
  intro y z h
  by_contra hy
  exact domain le x (y-z) hx (sub_ne_zero.mpr hy) (by rw [times,map_sub,h,sub_self])

end Multiplication

variable {S : Sheet K (Z × H)}

/-- The array is a single whole joint fibre. A is the fixed
index of pairs of primal and dual tests on the residue cover. -/
structure Probe (S : Sheet K (Z × H)) (A : Type) [Fintype H] where
  domain : Domain S
  anchor : Space S 8
  nonzero : anchor ≠ 0
  interpolate : ∀ z h, anchor.val (z,h) ≠ 0 →
    ∀ v : H → K, ∃ x : Space S 8, ∀ i, x.val (z,i) = v i
  read : A → (Z → K) →ₗ[Bit] Bit
  detect : ∀ f : Space S 40, Sheet.total K Z H f.val ≠ 0 →
    ∃ a, read a (Sheet.total K Z H f.val) ≠ 0

namespace Probe

variable (p : Probe S A)

def test (a : A) : Space S 40 →ₗ[Bit] Bit :=
  (p.read a).comp (((Sheet.total K Z H).restrictScalars Bit).comp
    ((S.space 40).restrictScalars Bit).subtype)

theorem good : ∃ z h, p.anchor.val (z,h) ≠ 0 := by
  by_contra! e
  exact p.nonzero (Subtype.ext (funext fun ⟨z,h⟩ => e z h))

theorem separate {x : Space S 32} (hx : x ≠ 0) :
    ∃ (a : A) (m : Space S 8), p.test a (times m x) ≠ 0 := by
  have h := p.domain (show 8+32 ≤ 40 by decide) _ _ p.nonzero hx
  have step : ∃ z i, p.anchor.val (z,i) * x.val (z,i) ≠ 0 := by
    by_contra! no
    exact h (Subtype.ext (funext fun ⟨z,i⟩ => no z i))
  obtain ⟨z,i,hi⟩ := step
  obtain ⟨nz,ne⟩ := mul_ne_zero_iff.mp hi
  obtain ⟨v,hv⟩ := p.interpolate z i nz (Pi.single i 1)
  have e : Sheet.total K Z H (times v x).val ≠ 0 := by
    intro eq
    have hz := congrFun eq z
    change ∑ j, v.val (z,j) * x.val (z,j) = 0 at hz
    simp [hv,Pi.single_apply,ite_mul,ne] at hz
  obtain ⟨a,ha⟩ := p.detect _ e
  exact ⟨a,v,ha⟩

include p in
theorem fibre : ∃ z, Function.Surjective (fun x : Space S 8 => fun i => x.val (z,i)) := by
  obtain ⟨z,i,h⟩ := p.good
  refine ⟨z,fun v => ?_⟩
  obtain ⟨x,hx⟩ := p.interpolate z i h v
  exact ⟨x,funext hx⟩

end Probe

def combine {q : ℕ} (eq : m+n = q) :
    Space S m →ₗ[Bit] Space S n →ₗ[Bit] Space S q :=
  eq ▸ tensor (S:=S) (m:=m) (n:=n)

omit [Fintype H] in
theorem value {q : ℕ} (eq : m+n = q) (v : Space S m) (x : Space S n) (z : Z × H) :
    (combine (S:=S) eq v x).val z = v.val z * x.val z := by
  subst q
  rfl

namespace Probe
variable [Fintype A] (p : Probe S A)

section
variable {U V : Type} [AddCommGroup U] [Module Bit U] [AddCommGroup V] [Module Bit V]
    (B : A → U →ₗ[Bit] V →ₗ[Bit] Bit)

def collect : (A → U) →ₗ[Bit] V →ₗ[Bit] Bit :=
  ∑ i, (B i).comp (LinearMap.proj i)

theorem collect_one (a : A) (v : U) (x : V) :
    collect B (Pi.single a v) x = B a v x := by
  simp only [collect,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro i _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

theorem collect_all [FiniteDimensional Bit V]
    (find : ∀ x : V, x ≠ 0 → ∃ i v, collect B (Pi.single i v) x ≠ 0) :
    Function.Surjective (collect B) := by
  apply LinearMap.flip_injective_iff₂.mp
  rw [← LinearMap.ker_eq_bot]
  apply bot_unique
  intro x hit
  change x = 0
  by_contra hx
  obtain ⟨i,v,ne⟩ := find x hx
  have zero : (collect B).flip x = 0 := hit
  apply ne
  change (collect B).flip x (Pi.single i v) = 0
  rw [zero,LinearMap.zero_apply]

end

/-- The same fixed list with arbitrary section coefficients
acts on every label at the complementary weight. -/
def family (e : m+n = 40) :
    (A → Space S m) →ₗ[Bit] Space S n →ₗ[Bit] Bit :=
  collect (fun i => ((LinearMap.llcomp Bit _ _ _ (p.test i)).comp (combine (S:=S) e)))

theorem single (e : m+n = 40) (a : A) (v : Space S m) (x : Space S n) :
    p.family e (Pi.single a v) x = p.test a (combine (S:=S) e v x) :=
  collect_one (fun i => (LinearMap.llcomp Bit _ _ _ (p.test i)).comp (combine (S:=S) e)) a v x

theorem padding {u : ℕ} (eq : m+n = 40) (h : u+n = 32)
    (a : Space S u) (ha : a ≠ 0) {x : Space S n} (hx : x ≠ 0) :
    ∃ i v, p.family eq (Pi.single i v) x ≠ 0 := by
  have ny : combine (S:=S) h a x ≠ 0 := by
    have nz := p.domain (show u+n ≤ 40 by omega) a x ha hx
    intro he
    apply nz
    apply Subtype.ext
    funext t
    have k := congrArg (fun z : Space S 32 => z.val t) he
    change (combine (S:=S) h a x).val t = 0 at k
    rw [value] at k
    exact k
  obtain ⟨i,b,nb⟩ := p.separate ny
  refine ⟨i,combine (S:=S) (show 8+u=m by omega) b a,?_⟩
  rw [single]
  convert nb using 2
  apply Subtype.ext
  funext t
  simp only [value,at_site,mul_assoc]

theorem onto [Finite Z] [Finite K] {u : ℕ} (e : m+n = 40) (h : u+n = 32)
    (a : Space S u) (ha : a ≠ 0) :
    Function.Surjective (p.family e) := by
  apply collect_all
  exact fun _ hx => p.padding e h a ha hx

def erase := p.family (show 24+16=40 from rfl)
def cap := p.family (show 16+24=40 from rfl)

theorem onto_erase [Finite Z] [Finite K] : Function.Surjective p.erase :=
  p.onto _ rfl (times p.anchor p.anchor) (p.domain (by decide) _ _ p.nonzero p.nonzero)

theorem onto_cap [Finite Z] [Finite K] : Function.Surjective p.cap :=
  p.onto _ rfl p.anchor p.nonzero

end Probe

/-- One entry in a tuple of raw components. -/
def entry (a : A) (p l r : Space S 8) : A → Space S 24 :=
  Pi.single a (times p (times l r))

/-- Raw addresses are binary coordinates. The local view
bounds how much information about one section can be needed
to kill the contribution at a single position. -/
structure Charts (S : Sheet K (Z × H)) (A I J : Type) (d : ℕ) where
  send : (A → Space S 24) →ₗ[Bit] Word I
  δ : Check I J
  full : LinearMap.range send = LinearMap.ker δ
  view : I → Space S 8 →ₗ[Bit] Word (Fin d)
  localize : ∀ i w, view i w = 0 → ∀ a l r, send (entry a w l r) i = 0

namespace Charts
variable [Fintype A] [Fintype I] (t : Charts S A I J d) (p : Probe S A)

def Bad (e : Word I) := Finset.univ.filter fun i => e i ≠ 0

omit [Fintype A] in
include p in
theorem vanishing [Fintype Z] [Fintype K] (e : Word I)
    (few : weight e*d < Fintype.card H) :
    ∃ w : Space S 8, w ≠ 0 ∧ ∀ i, e i ≠ 0 → t.view i w = 0 := by
  obtain ⟨z,sur⟩ := p.fibre
  let f (w : Space S 8) : Word (↥(Bad e) × Fin d) :=
    fun a => t.view a.1 w a.2
  have larger : Fintype.card (Word (↥(Bad e) × Fin d)) < Fintype.card (Space S 8) := by
    apply lt_of_lt_of_le _ (Fintype.card_le_of_surjective _ sur)
    simp only [Word,Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
      Bit,ZMod.card,Bad]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) few)
      (Nat.pow_le_pow_left Fintype.one_lt_card _)
  have no : ¬Function.Injective f := fun h =>
    larger.not_ge (Fintype.card_le_of_injective f h)
  unfold Function.Injective at no
  push Not at no
  obtain ⟨x,y,eq,ne⟩ := no
  refine ⟨x-y,sub_ne_zero.mpr ne,fun i hi => ?_⟩
  rw [map_sub,sub_eq_zero]
  exact funext fun j => congrFun eq (⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩,j)

omit [Fintype A] [Fintype H] in
theorem suppress {e : Word I} {w : Space S 8} (h : ∀ i, e i ≠ 0 → t.view i w = 0)
    (a : A) (l r : Space S 8) : pair e (t.send (entry a w l r)) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : e i = 0
  · rw [hi,zero_mul]
  rw [t.localize i w (h i hi),mul_zero]

omit [Fintype A] [Fintype H] in
theorem swap_entry (a : A) (w l r : Space S 8) : entry a w l r = entry a l w r := by
  unfold entry
  congr 1
  apply Subtype.ext
  funext z
  simp only [at_site,mul_left_comm]

def Reads (h : Word I) (x : Space S 16) : Prop :=
  ∀ R, pair h (t.send R) = p.erase R x

def Equations (h : Word I) (w : Space S 8) (y : Space S 24) : Prop :=
  ∀ (a : A) (l r : Space S 8),
    pair h (t.send (entry a w l r)) = p.test a (times r (times l y))

theorem table {h : Word I} {x : Space S 16} (ok : t.Reads p h x)
    (a : A) (w l r : Space S 8) :
    pair h (t.send (entry a w l r)) =
      p.test a (times r (times l (times w x))) := by
  rw [ok,Probe.erase,entry,p.single]
  apply congrArg
  apply Subtype.ext
  funext z
  simp only [value,at_site]
  ac_rfl

/-- First use of a vanishing locator. -/
theorem possible {h report : Word I} {x : Space S 16} (ok : t.Reads p h x)
    {w : Space S 8} (zeros : ∀ i, (report+h) i ≠ 0 → t.view i w = 0) :
    t.Equations p report w (times w x) := by
  intro a l r
  have hz := t.suppress zeros a l r
  rw [add_pair,bit_add_zero] at hz
  rw [hz,t.table p ok]

/-- Reuse it as the middle test against an arbitrary solution,
including a solution that does not vanish on any damaged chart. -/
theorem determine {h report : Word I} {x : Space S 16} (ok : t.Reads p h x)
    {w : Space S 8} (ne : w ≠ 0)
    (zeros : ∀ i, (report+h) i ≠ 0 → t.view i w = 0)
    {v : Space S 8} {y : Space S 24} (eq : t.Equations p report v y) :
    y = times v x := by
  apply cancel p.domain (show 8+24 ≤ 40 by decide) w ne
  apply sub_eq_zero.mp
  by_contra diff
  obtain ⟨a,r,nz⟩ := p.separate diff
  have hz := t.suppress zeros a v r
  rw [add_pair,bit_add_zero,swap_entry] at hz
  rw [eq,t.table p ok] at hz
  simp only [times,map_sub] at nz hz
  exact nz (by rw [hz,sub_self])


def row (h : Word I) (a : A) (l r : Space S 8) : Space S 8 × Space S 24 →ₗ[Bit] Bit where
  toFun v := pair h (t.send (entry a v.1 l r)) - p.test a (times r (times l v.2))
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,entry,times,map_add,LinearMap.add_apply,Pi.single_add,
      pair_add]
    abel
  map_smul' := by
    intro c x
    have eq : c = 0 ∨ c = 1 := by revert c; decide
    rcases eq with rfl|rfl
    · simp [entry,times]
    rw [one_smul,RingHom.id_apply,one_smul]

omit [Fintype A] in
theorem basis_tests {ι : Type} (B : Module.Basis ι Bit (Space S 8))
    (h : Word I) (w : Space S 8) (y : Space S 24) :
    t.Equations p h w y ↔ ∀ a i j, t.row p h a (B i) (B j) (w,y) = 0 := by
  change (∀ a l r, _) ↔ ∀ a i j,
    pair h (t.send (entry a w (B i) (B j))) - p.test a (times (B j) (times (B i) y)) = 0
  simp only [sub_eq_zero]
  refine ⟨fun eq a i j => eq a _ _,?_⟩
  intro given a l r
  have start (i) : pair h (t.send (entry a w (B i) r)) = p.test a (times r (times (B i) y)) := by
    have hr : r ∈ Submodule.span Bit (Set.range B) := by rw [B.span_eq]; trivial
    induction hr using Submodule.span_induction with
    | mem z hz => obtain ⟨j,rfl⟩ := hz; exact given a i j
    | zero => simp [entry,times]
    | add x y _ _ hx hy =>
      simp only [entry,times,map_add,LinearMap.add_apply,Pi.single_add,pair_add] at *
      rw [hx,hy]
    | smul c x _ hx =>
      have eq : c = 0 ∨ c = 1 := by revert c; decide
      rcases eq with rfl|rfl
      · simp [entry,times]
      rw [one_smul]; exact hx
  have hl : l ∈ Submodule.span Bit (Set.range B) := by rw [B.span_eq]; trivial
  induction hl using Submodule.span_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; exact start i
  | zero => simp [entry,times]
  | add x y _ _ hx hy =>
    simp only [entry,times,map_add,LinearMap.add_apply,Pi.single_add,pair_add] at *
    rw [hx,hy]
  | smul c x _ hx =>
    have eq : c = 0 ∨ c = 1 := by revert c; decide
    rcases eq with rfl|rfl
    · simp [entry,times]
    rw [one_smul]; exact hx

def Solution (h : Word I) (v : Space S 8 × Space S 24) : Prop :=
  v.1 ≠ 0 ∧ t.Equations p h v.1 v.2

def choose (h : Word I) :=
  if e : ∃ v, t.Solution p h v then e.choose else 0

def decode (h : Word I) : Space S 16 :=
  let v := t.choose p h
  Function.invFun (tensor (S:=S) (n:=16) (m:=8) v.1) v.2

theorem decode_eq [Fintype Z] [Fintype K] {h report : Word I} {x : Space S 16}
    (ok : t.Reads p h x) (few : weight (report+h)*d < Fintype.card H) :
    t.decode p report = x := by
  obtain ⟨w,ne,zeros⟩ := t.vanishing p _ few
  have e : ∃ v, t.Solution p report v :=
    ⟨(w,times w x),ne,t.possible p ok zeros⟩
  have sol : t.Solution p report (t.choose p report) := by
    rw [choose,dite_eq_left e]
    exact e.choose_spec
  have right := t.determine p ok ne zeros sol.2
  let v := t.choose p report
  let g := tensor (S:=S) (n:=16) (m:=8) v.1
  have inj : Function.Injective g := cancel p.domain (show 8+16 ≤ 40 by decide) _ sol.1
  exact (congrArg (Function.invFun g) right).trans (Function.leftInverse_invFun inj x)

end Charts


/-- W is the whole register at the middle profile. The shifts
are those of its dual orientation. The origin addition addRaw is
defined on all raw words. Compatibility with the quotient and the
pairing are required only on genuine sections. -/
structure Register [Fintype A] (t : Charts S A I J d) (p : Probe S A) (V : Type)
    [Fintype V] where
  shifts : Submodule Bit (Word V)
  place : Space S 16 →ₗ[Bit] Word V
  addRaw : Check I V
  descends : ∀ z, t.δ z = 0 → kills shifts (addRaw z)
  pairing : ∀ R x, pair (place x) (addRaw (t.send R)) = p.erase R x

namespace Register
variable [Fintype A] [Fintype V] {t : Charts S A I J d} {p : Probe S A}
  (r : Register t p V)

omit [Fintype H] [Fintype A] in
theorem coded (R : A → Space S 24) : t.δ (t.send R) = 0 := by
  rw [← LinearMap.mem_ker,← t.full]
  exact LinearMap.mem_range_self _ _

theorem zero_of_mem (x : Space S 16) (hx : r.place x ∈ r.shifts) : x = 0 := by
  by_contra hn
  obtain ⟨a,b,ne⟩ := p.padding (show 24+16=40 from rfl) (show 16+16=32 from rfl)
    (times p.anchor p.anchor) (p.domain (by decide) _ _ p.nonzero p.nonzero) hn
  apply ne
  change p.erase _ _ = 0
  rw [← r.pairing,pair_comm]
  exact r.descends _ (coded _) _ hx

def code [CharP K 2] : CSS V (Space S 16) where
  words := r.shifts ⊔ LinearMap.range r.place
  shifts := r.shifts
  sub := le_sup_left
  rep := r.place
  word x := Submodule.mem_sup_right (LinearMap.mem_range_self _ x)
  distinct x y h := by
    have eq := r.zero_of_mem (x+y) (by rw [map_add]; exact h)
    apply Subtype.ext
    funext i
    apply CharTwo.add_eq_zero.mp
    exact congrArg (fun w : Space S 16 => w.val i) eq
  onto v hv := by
    obtain ⟨w,hw,_,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨x,by rw [add_twice]; exact hw⟩


variable [CharP K 2] [Fintype I] [DecidableEq I] [DecidableEq V]

/-- Prepare the uniform image by the suspended test, then use
the Fourier transform on the entire physical register. -/
def image : Op (Word V) Unit := Matrix.of fun y _ =>
  if y ∈ r.code.words then amp (Fintype.card r.code.words) else 0

def start := fourier V * r.image

def translated (z : Word I) := pauli (r.addRaw z,0) * r.start

omit [Fintype I] [DecidableEq I] in
theorem dual (z : Word I) (y : Word V) :
    (fourier V * r.translated z) y () = sgn (pair y (r.addRaw z)) * r.image y () := by
  rw [translated,← Matrix.mul_assoc,fourier_pauli,start]
  simp only [zero_pair,sgn_zero,one_smul,Prod.swap_prod_mk,Matrix.mul_assoc,
    ← Matrix.mul_assoc (fourier V) (fourier V),fourier_sq,Matrix.one_mul,pauli_apply,add_zero]
  rw [pair_comm]

/-- Joint computational and Fourier reads with true origin o.
The affine terms have been removed here. Column x is the
survivor on a fixed product x of the retained inputs. -/
def branch (h o : Word I) : Op (Word V) (Space S 16) :=
  Matrix.of fun y x => ∑ z, if t.δ z = t.δ o then
    (fourier I h z * fourier I z 0 * sgn (pair (r.place x) (r.addRaw (z+o)))) *
      r.translated (z+o) y () else 0

def signTest (h : Word I) (x : Space S 16) (y : Word V) : Word I :=
  h + Check.trans r.addRaw (r.place x+y)

theorem sum (h o : Word I) (x : Space S 16) (y : Word V) :
    (fourier V * r.branch h o) y x =
      (amp (Fintype.card (Word I))^2 * sgn (pair h o) * r.image y ()) *
        ∑ z : LinearMap.ker t.δ, sgn (pair (r.signTest h x y) z.val) := by
  rw [Matrix.mul_apply]
  simp only [branch,of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite,mul_zero,← Finset.ite_sum_zero]
  rw [sum_fibre t.δ _ o]
  apply Finset.sum_congr rfl
  intro z _
  rw [add_twice]
  let c := fourier I h (z.val+o) * fourier I (z.val+o) 0 *
    sgn (pair (r.place x) (r.addRaw z.val))
  calc
    _ = c * (fourier V * r.translated z.val) y () := by
      rw [Matrix.mul_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [dual,signTest,add_pair,Check.paired,add_pair]
      simp only [c,fourier,of_apply,pair_zero,sgn_zero,pair_add,sgn_add]
      ring

omit [DecidableEq V] [CharP K 2] in
theorem report {h : Word I} {x x' : Space S 16} {y : Word V} (a : y + r.place x' ∈ r.shifts) :
    kills (LinearMap.ker t.δ) (r.signTest h x y) ↔ t.Reads p h (x+x') := by
  have test (R : A → Space S 24) :
      pair (r.signTest h x y) (t.send R) = pair h (t.send R) + p.erase R (x+x') := by
    have same : pair y (r.addRaw (t.send R)) = pair (r.place x') (r.addRaw (t.send R)) := by
      rw [← bit_add_zero,← add_pair,pair_comm]
      exact r.descends _ (coded R) _ a
    rw [signTest,add_pair,Check.paired,add_pair,same,r.pairing,r.pairing,map_add]
  constructor
  · intro f R
    have b := f _ (show t.send R ∈ LinearMap.ker t.δ from coded _)
    rwa [test,bit_add_zero] at b
  intro f v hv
  rw [← t.full] at hv
  obtain ⟨u,rfl⟩ := hv
  rw [test,bit_add_zero]
  exact f _

variable [Fintype Z] [Fintype K]

omit [DecidableEq V] in
theorem condition (h obs : Word I) (x : Space S 16) (y : Word V)
    (few : weight (obs+h)*d < Fintype.card H) :
    y ∈ r.code.words ∧ kills (LinearMap.ker t.δ) (r.signTest h x y) ↔
    (∃ u, t.Reads p h u) ∧ y + r.place (x+t.decode p obs) ∈ r.shifts := by
  have twice (x u : Space S 16) : x+(x+u) = u := by
    apply Subtype.ext
    funext i
    change x.val i + (x.val i + u.val i) = u.val i
    rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  constructor
  · rintro ⟨hy,hk⟩
    obtain ⟨u,hu⟩ := r.code.onto _ hy
    have f := (r.report (x':=u) hu).mp hk
    exact ⟨⟨_,f⟩,by rw [t.decode_eq p f few,twice]; exact hu⟩
  rintro ⟨⟨u,hu⟩,eq⟩
  rw [t.decode_eq p hu few] at eq
  refine ⟨?_,(r.report eq).mpr ?_⟩
  · have inCode := r.code.words.add_mem (r.code.sub eq) (r.code.word (x+u))
    rw [show r.code.rep (x+u) = r.place (x+u) from rfl,add_twice] at inCode
    exact inCode
  rw [twice]
  exact hu

def coeff (h o : Word I) : ℂ :=
  if ∃ u, t.Reads p h u then
    (amp (Fintype.card (Word I))^2 * sgn (pair h o) * amp (Fintype.card r.code.words)) *
      (Fintype.card (LinearMap.ker t.δ) : ℂ) / r.code.norm
  else 0

def post (obs : Word I) := pauli (r.place (t.decode p obs),0) * fourier V

/-- One unnormalized equality on all columns, including
impossible reports. No division by a branch probability. -/
theorem output (h o obs : Word I) (few : weight (obs+h)*d < Fintype.card H) :
    r.post obs * r.branch h o = r.coeff h o • r.code.encode := by
  ext y x
  let w := y+r.place (t.decode p obs)
  have eq := r.condition h obs x (y+r.place (t.decode p obs)) few
  rw [map_add,← add_assoc (y+_),add_right_comm y,add_twice] at eq
  rw [post,Matrix.mul_assoc,pauli_apply,zero_pair,sgn_zero,one_mul,r.sum,character_sum,
    Matrix.smul_apply,smul_eq_mul,coeff,CSS.encode,of_apply,image,of_apply]
  change (_ * (if w ∈ r.code.words then _ else (0:ℂ))) *
      (if kills _ (r.signTest h x w) then _ else _) = _ *
      (if y+r.place x ∈ r.shifts then _ else _)
  by_cases k : w ∈ r.code.words ∧ kills (LinearMap.ker t.δ) (r.signTest h x w)
  · obtain ⟨u,v⟩ := eq.mp k
    rw [ite_eq_left k.1,ite_eq_left k.2,ite_eq_left u,ite_eq_left v,
      div_mul_cancel₀ _ r.code.norm_ne]
  have no := mt eq.mpr k
  have vanish : (if w ∈ r.code.words then amp (Fintype.card r.code.words) else 0) *
      (if kills (LinearMap.ker t.δ) (r.signTest h x w) then
        (Fintype.card (LinearMap.ker t.δ) : ℂ) else 0) = 0 := by
    split_ifs with a b
    · exact (k ⟨a,b⟩).elim
    all_goals simp
  rw [mul_assoc,vanish,mul_zero]
  split_ifs with a b
  · exact (no ⟨a,b⟩).elim
  all_goals simp

/-- Match the character of a full Fourier read before restricting
the two inputs to the preferred array. -/
def measure (y : Word V) : Space S 16 →ₗ[Bit] Bit where
  toFun x := pair y (r.place x)
  map_add' := by intro x z; rw [map_add,pair_add]
  map_smul' := by intro c x; rw [map_smul,pair_comm,pair_smul,pair_comm]; rfl

omit [DecidableEq I] [Fintype I] [Fintype Z] [Fintype K] in
theorem read (y : Word V) (x : Space S 16) :
    (fourier V * r.code.encode) y x =
      (fourier V * r.code.encode) y 0 * sgn (r.measure y x) := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.addRight (r.place x)) _ _ ?_
  intro z
  simp only [fourier,CSS.encode,of_apply,show r.code.rep = r.place from rfl,
    map_zero,add_zero,Equiv.coe_addRight,add_twice,pair_add,sgn_add,measure,
    LinearMap.coe_mk,AddHom.coe_mk]
  ring

def eraseWith (y : Word V) := (p.onto_erase (r.measure y)).choose

def capWith (p : Probe S A) (l : Space S 24 →ₗ[Bit] Bit) := (p.onto_cap l).choose

omit [DecidableEq I] [Fintype I] in
theorem erase (y : Word V) (x : Space S 16) :
    sgn (p.erase (r.eraseWith y) x) * (fourier V * r.code.encode) y x =
      (fourier V * r.code.encode) y 0 := by
  rw [eraseWith,(p.onto_erase (r.measure y)).choose_spec,read,
    mul_left_comm,← sgn_add,CharTwo.add_self_eq_zero,sgn_zero,mul_one]

theorem product (h o obs : Word I) (few : weight (obs+h)*d < Fintype.card H)
    (l : Space S 24 →ₗ[Bit] Bit) (y : Word V) (x : Space S 16) (z : Space S 8) :
    sgn (p.cap (capWith p l) (times x z)) * sgn (p.erase (r.eraseWith y) x) *
      (fourier V * (r.post obs * r.branch h o)) y x =
    r.coeff h o * (fourier V * r.code.encode) y 0 * sgn (l (times x z)) := by
  rw [r.output _ _ _ few,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,capWith,
    (p.onto_cap l).choose_spec,← r.erase y x]
  ring

end Register

/-! The selected top and all active addresses are external to
the lifts. In particular the positions off a root slice may hold
arbitrary field elements. -/
section Array

variable {T : Type} (cut : K →ₗ[Bit] Bit) (z : Z) (u : T → H) (s : Finset T)

def mask (S : Sheet K (Z × H)) (n : ℕ) : Space S n →ₗ[Bit] Bit where
  toFun x := ∑ i ∈ s, cut (x.val (z,u i))
  map_add' := by
    intro x y
    simp only [Submodule.coe_add,Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    change ∑ i ∈ s, cut (c • x.val (z,u i)) = c • ∑ i ∈ s, cut (x.val (z,u i))
    simp only [map_smul,Finset.smul_sum]

def Represents (x : Space S 8) (a : Word T) := ∀ i ∈ s, x.val (z,u i) = algebraMap Bit K (a i)

omit [Fintype H] in
theorem dot (unit : cut 1 = 1)
    {x y : Space S 8} {a b : Word T}
    (hx : Represents z u s x a) (hy : Represents z u s y b) :
    mask cut z u s S 16 (times x y) = ∑ i ∈ s, a i * b i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [at_site,hx i hi,hy i hi,← map_mul,Algebra.algebraMap_eq_smul_one,map_smul,unit,smul_eq_mul,
    mul_one]

omit [Fintype H] in
theorem cubic (unit : cut 1 = 1)
    {x y w : Space S 8} {a b c : Word T}
    (hx : Represents z u s x a) (hy : Represents z u s y b) (hw : Represents z u s w c) :
    mask cut z u s S 24 (times (times x y) w) = ∑ i ∈ s, a i * (b i * c i) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [at_site,at_site,hx i hi,hy i hi,hw i hi,← map_mul,← map_mul,
    Algebra.algebraMap_eq_smul_one,map_smul,unit,smul_eq_mul,mul_one,mul_assoc]

variable [Fintype A] [Fintype V] [CharP K 2] [Fintype I] [DecidableEq I]
    [DecidableEq V] [Fintype Z] [Fintype K] {t : Charts S A I J d} {p : Probe S A}
    (r : Register t p V)

omit [Fintype V] [DecidableEq V] [CharP K 2] [DecidableEq I] [Fintype I] in
theorem bilinear (p : Probe S A) (unit : cut 1 = 1) :
    ∃ R, ∀ (x y : Space S 8) (a b : Word T), Represents z u s x a → Represents z u s y b →
      p.erase R (times x y) = ∑ i ∈ s, a i * b i := by
  obtain ⟨R,hR⟩ := p.onto_erase (mask cut z u s S 16)
  exact ⟨R,fun _ _ _ _ hx hy => by rw [hR]; exact dot _ _ _ _ unit hx hy⟩

/-- A single precomputed cap, any full erasure report, and any
three independent lifts at the selected addresses. -/
theorem masked (unit : cut 1 = 1) (h o obs : Word I) (few : weight (obs+h)*d < Fintype.card H)
    (e : Word V) {x y w : Space S 8} {a b c : Word T}
    (hx : Represents z u s x a) (hy : Represents z u s y b) (hw : Represents z u s w c) :
    sgn (p.cap (Register.capWith p (mask cut z u s S 24)) (times (times x y) w)) *
      sgn (p.erase (r.eraseWith e) (times x y)) *
      (fourier V * (r.post obs * r.branch h o)) e (times x y) =
    r.coeff h o * (fourier V * r.code.encode) e 0 *
      sgn (∑ i ∈ s, a i * (b i * c i)) := by
  rw [r.product _ _ _ few,cubic _ _ _ _ unit hx hy hw]

end Array

namespace Register
variable [Fintype A] [Fintype V] {t : Charts S A I J d} {p : Probe S A}
    (r : Register t p V) [CharP K 2] [Fintype I] [DecidableEq I] [DecidableEq V]

/-- g is the physical bilinear phase evaluated on a pair of
computational coordinates. It is linear in the raw word even
outside the section space. -/
def live (g : Word I →ₗ[Bit] Bit) (h : Word I) (s : Word J) : Op (Word V) Unit :=
  Matrix.of fun v _ => ∑ z, if t.δ z = s then
    (fourier I h z * fourier I z 0 * sgn (g z)) * r.translated z v () else 0

def corrected (g : Word I →ₗ[Bit] Bit) (h : Word I) (s : Word J) (guess : Word I) :=
  sgn (g guess) • (pauli (r.addRaw guess,0) * r.live g h s)

omit [DecidableEq I] [Fintype I] in
theorem translate (x z : Word I) (v : Word V) :
    r.translated z (v+r.addRaw x) () = r.translated (z+x) v () := by
  rw [translated,translated,map_add,pauli_apply,pauli_apply]
  simp only [zero_pair,sgn_zero,one_mul]
  rw [add_comm (r.addRaw z),add_assoc]

theorem center {g : Word I →ₗ[Bit] Bit} {x : Space S 16}
    (matchOn : ∀ R, g (t.send R) = p.erase R x)
    (h o : Word I) (v : Word V) :
    r.corrected g h (t.δ o) o v () = r.branch h o v x := by
  rw [corrected,Matrix.smul_apply,smul_eq_mul,pauli_apply,zero_pair,sgn_zero,one_mul,
    live,of_apply,branch,of_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases k : t.δ z = t.δ o
  · have mem : z+o ∈ LinearMap.range t.send := by
      rw [t.full,LinearMap.mem_ker,map_add,k,twiceWord]
    obtain ⟨R,hR⟩ := mem
    have f : pair (r.place x) (r.addRaw (z+o)) = g z+g o := by
      rw [← hR,r.pairing,← matchOn,hR,map_add]
    rw [ite_eq_left k,ite_eq_left k,r.translate,f,sgn_add]
    ring
  simp only [k,ite_false,mul_zero]

theorem retry (g : Word I →ₗ[Bit] Bit) (h : Word I) (s : Word J) (o u : Word I) :
    r.corrected g h s (o+u) =
      sgn (g u) • (pauli (r.addRaw u,0) * r.corrected g h s o) := by
  rw [corrected,corrected,Matrix.mul_smul,← Matrix.mul_assoc,pauli_mul]
  simp only [zero_pair,sgn_zero,one_smul,map_add,sgn_add,smul_smul,Prod.mk_add_mk,
    add_zero]
  rw [add_comm (r.addRaw u),mul_comm (sgn (g u))]

variable [Fintype Z] [Fintype K] [Fintype J]

/-- The processor uses s and obs. It never learns the true
origin o or the true Fourier read h. The final phase and
displacement depend only on the short difference u. -/
theorem actual
    {answer : Word J → Word I} {bad radius U B C : ℕ}
    (repair : Check.Reliable t.δ answer bad radius U B C)
    (h obs v : Word I) (s : Word J)
    (few : weight (obs+h)*d < Fintype.card H) (small : weight (s+t.δ v) ≤ bad) :
    ∃ o u, t.δ o = t.δ v ∧ answer s = o+u ∧ weight u ≤ U*weight (s+t.δ v) ∧
      ∀ (g : Word I →ₗ[Bit] Bit) (x : Space S 16),
      (∀ R, g (t.send R) = p.erase R x) → ∀ y, (r.post obs * r.corrected g h (t.δ v) (answer s)) y () =
        sgn (g u) * sgn (pair (r.addRaw u) (r.place (t.decode p obs))) *
        r.coeff h o * (pauli (0,r.addRaw u) * r.code.encode) y x := by
  obtain ⟨u,hu,wu,_⟩ := repair v (s+t.δ v) small
  rw [add_comm (t.δ v),add_twice] at hu
  let o := answer s+u
  have eq : t.δ o = t.δ v := by rw [show o = _ from rfl,map_add,hu,add_twice]
  have chosen : answer s = o+u := (add_twice _ _).symm
  refine ⟨o,u,eq,chosen,wu,fun g x matchOn y => ?_⟩
  rw [chosen,r.retry,← eq,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,post,
    Matrix.mul_assoc,← Matrix.mul_assoc (fourier V),fourier_pauli]
  simp only [zero_pair,sgn_zero,one_smul,Prod.swap_prod_mk,Matrix.mul_assoc,pauli_apply,add_zero]
  have rel (z : Word V) :
      (fourier V * r.corrected g h (t.δ o) o) z () = (fourier V * r.branch h o) z x := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => by rw [r.center matchOn]
  have good := congrArg (fun M : Op (Word V) (Space S 16) => M y x) (r.output h o obs few)
  simp only [post,Matrix.mul_assoc,pauli_apply,zero_pair,sgn_zero,one_mul,Matrix.smul_apply,
    smul_eq_mul] at good
  rw [rel,good,pair_add,sgn_add]
  ring

end Register

namespace Fourier
variable {T : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]

def localTo (s : Finset T) (f : Word T → ℂ) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

def coefficient (f : Word T → ℂ) (v : Word T) : ℂ :=
  (amp (Fintype.card (Word T)))^2 * ∑ x, f x * sgn (pair v x)

theorem expand (f : Word T → ℂ) (x : Word T) :
    f x = ∑ v, coefficient f v * sgn (pair v x) := by
  symm
  let a := amp (Fintype.card (Word T))
  calc
    _ = ∑ y, (a^2*f y) * ∑ v, sgn (pair (y+x) v) := by
      simp only [coefficient,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
      rw [add_pair,pair_comm y,pair_comm x,sgn_add]
      unfold a
      ring
    _ = f x := by
      simp only [walsh_sum,sum_zero_iff,mul_ite,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rw [pow_two,mul_right_comm,show a * a * (Fintype.card (Word T) : ℂ) = 1 from
        amp_norm Fintype.card_pos,one_mul]

theorem supported {f : Word T → ℂ} {s : Finset T} (onS : localTo s f) {v : Word T}
    (cv : coefficient f v ≠ 0) : weight v ≤ s.card := by
  apply Finset.card_le_card
  intro i hi
  by_contra off
  have bit := (Finset.mem_filter.mp hi).2
  apply cv
  suffices z : ∑ x, f x * sgn (pair v x) = 0 by rw [coefficient,z,mul_zero]
  apply sign_cancel _ (Equiv.addRight (Pi.single i 1))
  intro x
  have eq : f (x+Pi.single i 1) = f x := by
    apply onS
    intro j hj
    have ne : j ≠ i := by rintro rfl; exact off hj
    rw [Pi.add_apply,Pi.single_eq_of_ne ne,add_zero]
  rw [Equiv.coe_addRight,eq,pair_add,pair_single,sgn_add,
    show sgn (v i) = -1 by simp [sgn,bit]]
  ring

/-- For each raw control, the union of supports on the two
continuing input registers. No linearity in those registers. -/
structure Touch (g : Word T → Word I →ₗ[Bit] Bit) (D : ℕ) where
  support : I → Finset T
  bound : ∀ i, (support i).card ≤ D
  same : ∀ i x y, (∀ a ∈ support i, x a = y a) →
    g x (Pi.single i 1) = g y (Pi.single i 1)

variable {g : Word T → Word I →ₗ[Bit] Bit} {D : ℕ}

def effect (g : Word T → Word I →ₗ[Bit] Bit) (u : Word I) (x : Word T) := sgn (g x u)

theorem spread (b : Touch g D) (u : Word I) (v : Word T)
    (nz : coefficient (effect g u) v ≠ 0) : weight v ≤ D*weight u := by
  let s := Finset.univ.filter fun i => u i ≠ 0
  have loc : localTo (s.biUnion b.support) (effect g u) := by
    intro x y agree
    unfold effect
    congr 1
    rw [← pair_dual (g x),← pair_dual (g y)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : u i = 0
    · simp [hi]
    have mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    exact congrArg (· * u i) (b.same i x y fun a ha => agree a (Finset.mem_biUnion.mpr ⟨i,mem,ha⟩))
  refine (supported loc nz).trans (Finset.card_biUnion_le.trans ?_)
  simpa [s,weight,mul_comm] using Finset.sum_le_sum (s:=s) (fun i _ => b.bound i)

end Fourier

namespace Register
open scoped Kronecker
open Fourier

variable {T L : Type} [Fintype A] [Fintype V] {t : Charts S A I J d} {p : Probe S A}
    (r : Register t p V) [CharP K 2] [Fintype I] [DecidableEq I] [DecidableEq V]
    [Fintype Z] [Fintype K] [Fintype J] [Fintype T] [DecidableEq T]

/-- Keep all coordinates of both input tuples. Their coefficients
may include spectators and arbitrary logical amplitudes. -/
def goal (C : Op (Word T) L) (X : L → Space S 16) : Op (Word T × Word V) L :=
  Matrix.of fun q l => C q.1 l * r.code.encode q.2 (X l)

def run (C : Op (Word T) L) (g : Word T → Word I →ₗ[Bit] Bit)
    (h obs : Word I) (σ s : Word J) (guess : Word J → Word I) : Op (Word T × Word V) L :=
  Matrix.of fun q l =>
    C q.1 l * (r.post obs * r.corrected (g q.1) h σ (guess s)) q.2 ()

omit [Fintype Z] [Fintype K] [Fintype I] [Fintype J] [DecidableEq I] in
theorem hold (C : Op (Word T) L) (X : L → Space S 16) (v : Word T) (u : Word V)
    (x : Word T) (y : Word V) (l : L) :
    ((pauli (0,v) ⊗ₖ pauli (0,u)) * r.goal C X) (x,y) l =
    sgn (pair v x) * C x l * (pauli (0,u) * r.code.encode) y (X l) := by
  rw [pauli_apply,add_zero,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [goal,kroneckerMap_apply,pauli,of_apply,add_zero,ite_mul,mul_ite,mul_zero,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

/-- The outside coefficients and the short offset are chosen
before the logical amplitudes. The two reports used by the
controller are shared by all terms in a physical expansion. -/
theorem expansion {D U C B radius bad : ℕ} {answer : Word J → Word I}
    (repair : Check.Reliable t.δ answer bad radius U C B) (sp : Check.Spread r.addRaw D)
    (g : Word T → Word I →ₗ[Bit] Bit) (touch : Touch g D)
    (h obs v : Word I) (s : Word J)
    (few : weight (obs+h)*d < Fintype.card H) (small : weight (s+t.δ v) ≤ bad) :
    ∃ (q : Word V) (f : Word T → ℂ),
      (∀ a, f a ≠ 0 → weight a + weight q ≤ (D+D)*(U*weight (s+t.δ v))) ∧
      ∀ (L : Type) (C : Op (Word T) L) (X : L → Space S 16),
        (∀ x l, C x l ≠ 0 → ∀ R, g x (t.send R) = p.erase R (X l)) →
        r.run C g h obs (t.δ v) s answer =
          ∑ a, f a • ((pauli (0,a) ⊗ₖ pauli (0,q)) * r.goal C X) := by
  obtain ⟨o,u,_,_,wu,eq⟩ := r.actual repair h obs v s few small
  let b := sgn (pair (r.addRaw u) (r.place (t.decode p obs))) * r.coeff h o
  refine ⟨r.addRaw u,fun a => coefficient (effect g u) a * b,?_,?_⟩
  · intro a ha
    exact (Nat.add_le_add (Fourier.spread touch u _ (left_ne_zero_of_mul ha)) (sp _)).trans
      (by rw [← add_mul]; exact Nat.mul_le_mul_left _ wu)
  intro L C X good
  ext ⟨x,y⟩ l
  rw [run,of_apply,Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,r.hold]
  by_cases nz : C x l = 0
  · simp [nz]
  rw [eq (g x) (X l) (good x l nz),show sgn (g x u) = _ from Fourier.expand (effect g u) x]
  simp only [b,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Register

namespace Register
open scoped Kronecker
open Fourier
variable {T : Type} [Fintype A] [Fintype V] {t : Charts S A I J d} {p : Probe S A}
    (r : Register t p V) [CharP K 2] [Fintype I] [DecidableEq I] [DecidableEq V]
    [Fintype Z] [Fintype K] [Fintype J] [Fintype T] [DecidableEq T]

/-- Concentration in a single tuple, with a common pair of observed
strings. Each contribution may have its own true report and logical
labels. The outside coefficients enter only after the error expansion. -/
theorem concentrated [Nonempty H] {D U C B radius bad a N k loss denom : ℕ}
    {answer : Word J → Word I}
    (repair : Check.Reliable t.δ answer bad radius U C B) (sp : Check.Spread r.addRaw D)
    (g : Word T → Word I →ₗ[Bit] Bit) (touch : Touch g D)
    (wide : N ≤ k*Fintype.card H) (room : N < (bad+1)*loss)
    (safe : a*loss ≤ denom) (gap : a*d*k < denom)
    (b : ℕ) (budget : b*denom ≤ N) (obs : Word I) (s : Word J)
    {Q : Type} [Fintype Q] (h v : Q → Word I)
    (bits : ∀ i, weight (obs+h i) ≤ a*b) (syn : ∀ i, weight (s+t.δ (v i)) ≤ a*b) :
    ∃ (q : Q → Word V) (f : Q → Word T → ℂ),
      (∀ i x, f i x ≠ 0 → weight x + weight (q i) ≤ (D+D)*(U*(a*b))) ∧
      ∀ (L : Type) (C : Q → Op (Word T) L) (X : Q → L → Space S 16),
        (∀ i x l, C i x l ≠ 0 → ∀ R, g x (t.send R) = p.erase R (X i l)) →
        ∑ i, r.run (C i) g (h i) obs (t.δ (v i)) s answer =
          ∑ i, ∑ x, f i x • ((pauli (0,x) ⊗ₖ pauli (0,q i)) * r.goal (C i) (X i)) := by
  have ok : a*b ≤ bad := by
    by_contra! high
    exact room.not_ge (calc
      (bad+1)*loss ≤ a*b*loss := Nat.mul_le_mul_right _ high
      _ = b*(a*loss) := by ring
      _ ≤ N := (Nat.mul_le_mul_left b safe).trans budget)
  have few : a*b*d < Fintype.card H := by
    by_cases hz : b = 0
    · simpa [hz] using (Fintype.card_pos (α:=H))
    by_contra! hle
    exact (Nat.mul_lt_mul_of_pos_left gap (Nat.pos_of_ne_zero hz)).not_ge (calc
      b*denom ≤ k*Fintype.card H := budget.trans wide
      _ ≤ k*(a*b*d) := Nat.mul_le_mul_left _ hle
      _ = b*(a*d*k) := by ring)
  choose q f bound eq using fun i => r.expansion repair sp g touch (h i) obs (v i) s
    ((Nat.mul_le_mul_right d (bits i)).trans_lt few) ((syn i).trans ok)
  refine ⟨q,f,fun i x hx => (bound i x hx).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (syn i))),?_⟩
  intro L C X good
  exact Finset.sum_congr rfl fun i _ => eq i L (C i) (X i) (good i)

end Register

/-- Take the empty pair for the anchor and the joint lift only
over its nonzero locus. The trace word need not be supported there. -/
def Probe.ofPair [Nonempty H] (domain : Domain S)
    (a : Z → K) (ha : (fun w : Z × H => a w.1) ∈ S.space 1) (nz : ∃ z, a z ≠ 0)
    (lift : ∀ z, a z ≠ 0 → ∀ v : H → K, ∃ f ∈ S.space 8, ∀ i, f (z,i) = v i)
    (read : A → (Z → K) →ₗ[Bit] Bit)
    (detect : ∀ f : Space S 40, Sheet.total K Z H f.val ≠ 0 →
      ∃ i, read i (Sheet.total K Z H f.val) ≠ 0) : Probe S A := by
  let x : Space S 1 := ⟨_,ha⟩
  let y : Space S 2 := times x x
  let z : Space S 4 := times y y
  have exactVal (i : Z) (u : H) : (times z z).val (i,u) = a i ^ 8 := by
    simp only [z,y,x,at_site]
    ring
  refine ⟨domain,times z z,?_,?_,read,detect⟩
  · obtain ⟨i,hi⟩ := nz
    obtain ⟨u⟩ := ‹Nonempty H›
    intro zero
    have he := exactVal i u
    rw [zero] at he
    exact pow_ne_zero 8 hi he.symm
  intro i u h v
  rw [exactVal] at h
  obtain ⟨f,hf,eq⟩ := lift i (fun hi => h (by rw [hi]; norm_num)) v
  exact ⟨⟨f,hf⟩,eq⟩

end FTQC.Scalar
end
end
