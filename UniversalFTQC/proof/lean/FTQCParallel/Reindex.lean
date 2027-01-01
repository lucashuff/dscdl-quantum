module

public import FTQCParallel.Binary
public import FTQCParallel.Cells

/-! # Local changes of binary coordinates

An arbitrary field basis is convenient for recovery. The locator
instead needs physical positions chosen from the bits of top samples.
The two changes of basis and their two transposes act face by face.
-/

@[expose] public section
noncomputable section
namespace FTQC.Fibre
open scoped Classical BigOperators

variable {I J H A S : Type} {e : I → S} {f : J → S}
    {N : Check I J} {D C R b : ℕ}

/-- Only inputs in the fibre of a given output can affect it. -/
def Tracks (e : I → S) (f : J → S) (N : Check I J) : Prop :=
  ∀ x j, N x j ≠ 0 → ∃ i, x i ≠ 0 ∧ e i = f j

def mask (e : I → S) (s : S) (x : Word I) : Word I :=
  fun i => if e i = s then x i else 0

theorem Tracks.commutes (a : Tracks e f N) (s : S) (x : Word I) :
    N (mask e s x) = mask f s (N x) := by
  funext j
  by_cases h : f j = s
  · rw [mask,ite_eq_left h,← sub_eq_zero,← Pi.sub_apply,← map_sub]
    by_contra u
    obtain ⟨i,v,w⟩ := a _ _ u
    exact v (by simp [mask,w,h])
  rw [mask,ite_eq_right h]
  by_contra u
  obtain ⟨i,v,w⟩ := a _ _ u
  exact v (by simp [mask,w,h])

theorem of_commutes (h : ∀ s x, N (mask e s x) = mask f s (N x)) : Tracks e f N := by
  intro x j nz
  by_contra! u
  have z : mask e (f j) x = 0 := by
    funext i
    by_cases p : x i = 0
    · simp [mask,p]
    simp [mask,u i p]
  have a := congrFun (h (f j) x) j
  rw [z,map_zero] at a
  exact nz (by simpa [mask] using a.symm)

theorem Tracks.back {l : Word I ≃ₗ[Bit] Word J} (h : Tracks e f l.toLinearMap) :
    Tracks f e l.symm.toLinearMap := by
  apply of_commutes
  intro s x
  apply l.injective
  change l (l.symm (mask f s x)) = l (mask e s (l.symm x))
  rw [l.apply_symm_apply,show l (mask e s (l.symm x)) = _ from h.commutes s (l.symm x)]
  simp

variable [Fintype I] [Fintype J] [Fintype H] [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] [Fintype I] in
theorem Tracks.transpose (a : Tracks e f N) : Tracks f e (Check.trans N) := by
  intro x i h
  change (∑ j, x j * N (Pi.single i 1) j) ≠ 0 at h
  obtain ⟨j,_,v⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨k,p,r⟩ := a _ _ (right_ne_zero_of_mul v)
  have q : k = i := by by_contra u; exact p (Pi.single_eq_of_ne u _)
  exact ⟨j,left_ne_zero_of_mul v,by rw [← q,r]⟩

def Few (f : J → S) (b : ℕ) : Prop :=
  ∀ s, (Finset.univ.filter (fun j => f j = s)).card ≤ b

omit [DecidableEq I] [DecidableEq J] in
theorem Tracks.spread (a : Tracks e f N) (v : Few f b) : Check.Spread N b := by
  intro x
  let u := fun i => Finset.univ.filter fun j => f j = e i
  have h : (Finset.univ.filter fun j => N x j ≠ 0) ⊆
      (Finset.univ.filter (fun i => x i ≠ 0)).biUnion u := by
    intro j hj
    obtain ⟨i,p,q⟩ := a _ _ (Finset.mem_filter.mp hj).2
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,q.symm⟩⟩
  refine ((Finset.card_le_card h).trans Finset.card_biUnion_le).trans ?_
  apply (Finset.sum_le_sum (fun i _ => v (e i))).trans
  rw [Finset.sum_const,smul_eq_mul,mul_comm]
  exact le_rfl


variable (u : Word I ≃ₗ[Bit] Word J)

def recode (c : CSS I A) : CSS J A where
  words := c.words.comap u.symm.toLinearMap
  shifts := c.shifts.comap u.symm.toLinearMap
  sub := fun _ h => c.sub h
  rep x := u (c.rep x)
  word x := by
    change u.symm (u (c.rep x)) ∈ c.words
    rw [u.symm_apply_apply]; exact c.word x
  distinct x y h := by
    apply c.distinct
    change u.symm (u (c.rep x) + u (c.rep y)) ∈ c.shifts at h
    rwa [map_add,u.symm_apply_apply,u.symm_apply_apply] at h
  onto x hx := by
    obtain ⟨i,h⟩ := c.onto (u.symm x) hx
    exact ⟨i,show u.symm (x + u (c.rep i)) ∈ c.shifts by
      rwa [map_add,u.symm_apply_apply]⟩

omit [Fintype I] [Fintype J] [Fintype H] [DecidableEq I] [DecidableEq J] in
theorem additive {c : CSS I (Word H)} (h : c.Additive) : (recode u c).Additive := by
  intro x y
  change u.symm (u (c.rep (x+y)) + (u (c.rep x) + u (c.rep y))) ∈ c.shifts
  rw [map_add,map_add,u.symm_apply_apply,u.symm_apply_apply,u.symm_apply_apply]
  exact h x y

omit [DecidableEq J] in
theorem shift (U : Submodule Bit (Word I)) (z : Word J) :
    kills (U.comap u.symm.toLinearMap) z ↔ kills U (Check.trans u.toLinearMap z) := by
  constructor
  · intro p x h
    rw [Check.paired]
    exact p _ (show u.symm (u x) ∈ U by rwa [u.symm_apply_apply])
  intro p x h
  have g := p (u.symm x) h
  rwa [Check.paired,LinearEquiv.coe_coe,u.apply_symm_apply] at g

variable {c : CSS I A}

def checks (M : Checks c H H) : Checks (recode u c) H H where
  bit := M.bit.comp u.symm.toLinearMap
  phase := M.phase.comp (Check.trans u.toLinearMap)
  bit_ker _ := M.bit_ker _
  phase_ker z := (M.phase_ker _).trans (shift u c.shifts z).symm

theorem dual_comp (M : Check J H) (L : Check I J) :
    Check.trans (M.comp L) = (Check.trans L).comp (Check.trans M) := by
  apply LinearMap.ext
  intro x
  apply pair_ext
  intro y
  rw [LinearMap.comp_apply,Check.paired,Check.paired,Check.paired]
  rfl

omit [DecidableEq I] [DecidableEq J] in
theorem increase {L : Check J H} (a : Check.Spread L D) (w : Check.Spread N b) :
    Check.Spread (L.comp N) (D*b) :=
  fun x => (a _).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (w x))

omit [DecidableEq I] [DecidableEq J] in
theorem fills {L : Check I H} {M : Check J I} {N : Check I J}
    (h : Check.Fills L C) (g : Check.Spread N b) (eq : ∀ x, M (N x) = x) :
    Check.Fills (L.comp M) (b*C) := by
  intro y
  obtain ⟨x,e,d⟩ := h (M y)
  refine ⟨N x,by rw [LinearMap.comp_apply,eq,e]; rfl,(g x).trans ?_⟩
  rw [mul_assoc]; exact Nat.mul_le_mul_left _ d


theorem inverse_trans (z : Word I) :
    Check.trans u.toLinearMap (Check.trans u.symm.toLinearMap z) = z := by
  apply pair_ext
  intro x
  rw [Check.paired,Check.paired,LinearEquiv.coe_coe,LinearEquiv.coe_coe,u.symm_apply_apply]

theorem preserve {M : Checks c H H} {r : ℕ} (h : Physical.Block M D C R)
    (a : Tracks e f u.toLinearMap) (s : Few e b) (t : Few f b) (small : b*r ≤ R) :
    Physical.Block (checks u M) (b*D) (b*C) r := by
  have p := a.back
  have l := a.spread t
  have m := p.spread s
  have n := a.transpose.spread s
  have w := p.transpose.spread t
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_comm]
    exact increase h.bitCol m
  · change Check.Spread (Check.trans (M.bit.comp u.symm.toLinearMap)) _
    rw [dual_comp]
    exact increase w h.bitRow
  · rw [mul_comm]
    exact increase h.phaseCol n
  · change Check.Spread (Check.trans (M.phase.comp (Check.trans u.toLinearMap))) _
    rw [dual_comp,Check.trans_trans]
    exact increase l h.phaseRow
  · exact fills h.bitFill l u.symm_apply_apply
  · exact fills h.phaseFill w (inverse_trans u)
  · intro x hx bnd
    apply h.dist.1 (u.symm x) hx
    exact (m x).trans ((Nat.mul_le_mul_left b bnd).trans (by
      rw [mul_left_comm]; exact Nat.mul_le_mul_left 2 small))
  intro z hz bnd
  apply (shift u c.words z).mpr
  apply h.dist.2 _ ((shift u c.shifts z).mp hz)
  exact (n z).trans ((Nat.mul_le_mul_left b bnd).trans (by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left 2 small))

omit [DecidableEq I] [DecidableEq J] in
/-- A new check matrix with both source and syndrome coordinates
changed. An extension on just the image suffices at the syndrome end. -/
theorem transfer {K : Type} [Fintype K] (M : Check I H) (N : Check J K)
    (a : Check.Fills M C) (s : Check.Spread u.toLinearMap b)
    (same : ∀ x y, M x = M y → N (u x) = N (u y))
    (t : ∀ x, weight (M x) ≤ D * weight (N (u x))) :
    Check.Fills N (b*C*D) := by
  intro y
  obtain ⟨x,rfl⟩ := u.surjective y
  obtain ⟨v,e,q⟩ := a x
  refine ⟨u v,same _ _ e,(s _).trans ?_⟩
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (q.trans (Nat.mul_le_mul_left _ (t x)))

end FTQC.Fibre
end
end

/-! ## The field and sample bases -/

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Format.Describes
open Chambers Cube Scalar.Cube Fibre
open scoped Classical BigOperators

variable {D K Z : Type} [DecidableEq D] {P : Letters D} {T : Family P}
    [Fintype D] [Field K] [CharP K 2] [Algebra Bit K]
    [Fintype (Faces T)] [DecidableEq (Faces T)] [Fintype T.Group]
    [∀ i, Fintype (P.Letter i)] [∀ i, Nonempty (P.Letter i)]
    {e : Tops T ≃ Z} {A : Code T Unit K} {r : Marks K P.Letter} {m : D → ℕ} {k d : ℕ}
    {B : K ≃ₗ[Bit] Word (Fin d)}
    (h : Describes e A (r.book T.tile e) m)
    (q : Layout (r.book T.tile e) m k B)

def expand (h : Describes e A (r.book T.tile e) m)
    (B : K ≃ₗ[Bit] Word (Fin d)) (k : ℕ) :
    Word (A.system.Data k d) →ₗ[Bit] Bin (r.book T.tile e) m k where
  toFun x := ⟨showData e A (A.system.restore B k x), (h.realizes _ _).mpr
    ⟨_,A.system.restored B _ _,rfl⟩⟩
  map_add' := by intros; apply Subtype.ext; simp
  map_smul' c x := by
    apply Subtype.ext
    simp only [map_smul,Submodule.coe_smul_of_tower]
    exact map_smul ((showData e A).restrictScalars Bit) c _

theorem bijection : Function.Bijective (h.expand B k) := by
  constructor
  · intro x y g
    have eq : A.system.restore B k x = A.system.restore B k y :=
      faithful e A (congrArg Subtype.val g)
    have s := congrArg (A.system.showGrade B k) eq
    rwa [System.show_restore,System.show_restore] at s
  intro y
  obtain ⟨x,hx,v⟩ := (h.realizes k y.val).mp y.property
  refine ⟨A.system.showGrade B k x,Subtype.ext ?_⟩
  change showData e A (A.system.restore B k (A.system.showGrade B k x)) = _
  rw [System.restore_show,A.system.whole k hx,v]

def matchBits (h : Describes e A (r.book T.tile e) m)
    (q : Layout (r.book T.tile e) m k B) :
    Word (A.system.Data k d) ≃ₗ[Bit] Word q.positions :=
  (LinearEquiv.ofBijective _ (h.bijection (B:=B) (k:=k))).trans q.words

theorem measured (x : Word (A.system.Data k d)) :
    (q.words.symm (h.matchBits q x)).val = showData e A (A.system.restore B k x) := by
  change (q.words.symm (q.words (h.expand B k x))).val = _
  rw [q.words.symm_apply_apply]
  rfl

def label (A : Code T Unit K) (k d : ℕ) (i : A.system.Data k d) : Faces T := i.1.val.1

theorem local_basis : Tracks (label A k d) (Marks.block q) (h.matchBits q).toLinearMap := by
  intro x i n
  by_contra! v
  let f : Faces T := Marks.block q i
  have g : A.load (A.system.restore B k x) f = 0 := by
    apply (A.load_zero _ f).mpr
    intro j
    simp only [System.restore,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · rename_i a
      rw [show (fun u => x (⟨⟨f,j⟩,a⟩,u)) = 0 by
        funext u
        exact of_not_not fun bad => v (⟨⟨f,j⟩,a⟩,u) bad rfl, map_zero]
    rfl
  apply n
  change h.matchBits q x i = 0
  rw [Marks.probe q (h.matchBits q x) i,h.measured]
  change B (A.load (A.system.restore B k x) f _ ()) _ = 0
  rw [g]
  exact congrFun (map_zero B) _


theorem via {I S Y : Type} [Fintype I] (f : I → S) (g : I → Y)
    (R : S → Finset Y) {b : ℕ} (size : ∀ s, (R s).card ≤ b)
    (p : ∀ i, g i ∈ R (f i)) (a : ∀ i j, g i = g j → f i = f j → i = j) : Few f b := by
  intro s
  apply le_trans _ (size s)
  apply Finset.card_le_card_of_injOn g
  · intro i h; rw [← (Finset.mem_filter.mp h).2]; exact p i
  exact fun i hi j hj e => a i j e ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)

def width (P : Letters D) [∀ i, Fintype (P.Letter i)] (d : ℕ) :=
  cap P*d + Fintype.card (Marks.Index P.Letter d)

omit [∀ i, Nonempty (P.Letter i)] [Algebra Bit K] [Fintype T.Group] in
theorem local_count (A : Code T Unit K) (k d : ℕ) :
    Few (label A k d) (width P d) := by
  let R := fun f => Finset.univ.image (fun v : A.Rank f × Fin d => ((⟨f,v.1⟩ : A.Label),v.2))
  apply via _ (fun v => (v.1.val,v.2)) R
  · intro f
    apply (Finset.card_image_le.trans_eq Finset.card_univ).trans
    rw [Fintype.card_prod,Fintype.card_fin d]
    exact (Nat.mul_le_mul_right d (A.rank f)).trans (by simp [width])
  · rintro ⟨⟨⟨f,i⟩,a⟩,j⟩
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  exact fun _ _ g _ => Prod.ext (Subtype.ext (Prod.mk.inj g).1) (Prod.mk.inj g).2

omit [CharP K 2] [∀ i, Nonempty (P.Letter i)] [Fintype (Faces T)] [DecidableEq (Faces T)] in
theorem top_count : Few (Marks.block q) (width P d) := by
  refine via _ (Marks.number q) (fun _ => Finset.univ) ?_ (fun _ => Finset.mem_univ _) ?_
  · intro f; rw [Finset.card_univ]; exact Nat.le_add_left _ _
  intro i j c e
  exact Marks.unique q c (congrArg (fun v => v.2.val.level) e)

variable (s : Layout (r.book T.tile e) m (k+1) B)

theorem commutes (x : Word (A.system.Data k d)) :
    matrix q s (h.matchBits q x) = h.matchBits s
      (A.system.showGrade B (k+1) (A.system.diff (A.system.restore B k x))) := by
  apply s.words.symm.injective
  apply Subtype.ext
  rw [h.measured, System.restore_show,
    A.system.whole _ (A.system.moves (System.restored _ _ _ _)),Format.chain]
  rw [matrix,LinearMap.comp_apply,LinearEquiv.coe_coe,s.words.symm_apply_apply]
  exact congrArg Scalar.Cube.δ (h.measured q x)


omit [Fintype T.Group] [∀ i, Fintype (P.Letter i)] [∀ i, Nonempty (P.Letter i)] in
theorem from_grade (B : K ≃ₗ[Bit] Word (Fin d)) (A : Code T Unit K)
    (y : A.Label → K) (hy : y ∈ A.system.grade k) :
    FTQC.weight (System.full B A.Label y) ≤ FTQC.weight (A.system.showGrade B k y) := by
  let S := Finset.univ.filter fun v => A.system.showGrade B k y v ≠ 0
  have c : (Finset.univ.filter fun v => System.full B A.Label y v ≠ 0) ⊆
      S.image (fun v => (v.1.val,v.2)) := by
    rintro ⟨i,j⟩ z
    have nz : B (y i) j ≠ 0 := (Finset.mem_filter.mp z).2
    have a : A.system.shape i = k := of_not_not fun n =>
      nz (congrFun ((congrArg B (hy i n)).trans (map_zero B)) j)
    exact Finset.mem_image.mpr ⟨(⟨i,a⟩,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩,rfl⟩
  exact (Finset.card_le_card c).trans Finset.card_image_le

include h in
theorem filling {F : ℕ} (p : Check.Fills (A.system.test B k A.system.diff) F) :
    Check.Fills (matrix q s) (width P d * F * width P d) := by
  apply Fibre.transfer (h.matchBits q) _ _ p ((h.local_basis q).spread (top_count q))
  · intro x y e
    rw [System.test_at,System.test_at] at e
    rw [h.commutes,h.commutes,(System.full B _).injective e]
  intro x
  rw [System.test_at,h.commutes]
  have p := (h.local_basis s).back.spread (local_count A (k+1) d)
  have v := p (h.matchBits s
    (A.system.showGrade B (k+1) (A.system.diff (A.system.restore B k x))))
  rw [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at v
  exact (from_grade _ _ _ (A.system.moves (System.restored _ _ _ _))).trans v


def physical (h : Describes e A (r.book T.tile e) m)
    (q : Layout (r.book T.tile e) m k B) (a : System.Storage B A.system k) :=
  recode (h.matchBits q) a.css

theorem words (a : System.Storage B A.system k) :
    (h.physical q a).words = LinearMap.ker (matrix q s) := by
  ext y
  obtain ⟨x,rfl⟩ := (h.matchBits q).surjective y
  change (h.matchBits q).symm (h.matchBits q x) ∈ a.css.words ↔ _
  rw [LinearEquiv.symm_apply_apply,a.words,LinearMap.mem_ker,h.commutes,map_eq_zero_iff _ (h.matchBits s).injective]
  constructor
  · intro g; rw [g,map_zero]
  intro g
  have l := congrArg (A.system.restore B (k+1)) g
  rwa [System.restore_show,A.system.whole _ (A.system.moves (System.restored _ _ _ _)),map_zero] at l

variable (p : Layout (r.book T.tile e) m (k+1) B)

theorem shifts (a : System.Storage B A.system (k+1)) :
    (h.physical p a).shifts = LinearMap.range (matrix q p) := by
  ext y
  obtain ⟨x,rfl⟩ := (h.matchBits p).surjective y
  change (h.matchBits p).symm (h.matchBits p x) ∈ a.css.shifts ↔ _
  rw [LinearEquiv.symm_apply_apply,System.Storage.boundary]
  constructor
  · rintro ⟨v,hv,g⟩
    refine ⟨h.matchBits q (A.system.showGrade B k v),?_⟩
    rw [h.commutes,System.restore_show,A.system.whole k hv,g,System.show_restore]
  rintro ⟨z,g⟩
  obtain ⟨w,rfl⟩ := (h.matchBits q).surjective z
  rw [h.commutes] at g
  refine ⟨_,A.system.restored B k w,?_⟩
  rw [← (h.matchBits p).injective g,System.restore_show,
    A.system.whole _ (A.system.moves (System.restored _ _ _ _))]

theorem block (a : System.Storage B A.system k) [DecidableEq q.positions] {D₀ C R R' : ℕ}
    (b : Physical.Block a.checks D₀ C R) (enough : width P d * R' ≤ R) :
    Physical.Block (Fibre.checks (h.matchBits q) a.checks) (width P d*D₀) (width P d*C) R' :=
  preserve _ b (h.local_basis q) (local_count A k d) (top_count q) enough

end FTQC.Recovery.Format.Describes
end
end

@[expose] public section
noncomputable section
namespace FTQC.Fibre
open scoped BigOperators Classical

variable {L I J A : Type} {b D C R : ℕ}

def row (i : L) (v : Word (L × I)) : Word I := fun j => v (i,j)

def many (L : Type) (N : Check I J) : Check (L × I) (L × J) where
  toFun x v := N (row v.1 x) v.2
  map_add' x y := by
    funext i
    exact congrFun (map_add N (row i.1 x) (row i.1 y)) _
  map_smul' c x := by
    funext i
    exact congrFun (map_smul N c (row i.1 x)) _

theorem test_row (N : Check I J) (x : Word (L × I)) (i : L) :
    row i (many L N x) = N (row i x) := rfl

theorem by_row (x y : Word (L × I)) : x = y ↔ ∀ i, row i x = row i y := by
  constructor
  · rintro rfl _; rfl
  exact fun h => funext fun i => congrFun (h i.1) i.2

def allRows (L : Type) (V : Submodule Bit (Word I)) : Submodule Bit (Word (L × I)) where
  carrier := {x | ∀ i, row i x ∈ V}
  zero_mem' _ := V.zero_mem
  add_mem' a b i := V.add_mem (a i) (b i)
  smul_mem' c _ a i := V.smul_mem c (a i)

variable [Fintype L] [Fintype I] [Fintype J]

theorem pair_rows (x y : Word (L × I)) :
    pair x y = ∑ i, pair (row i x) (row i y) := by
  rw [pair,Fintype.sum_prod_type]
  rfl

theorem weight_rows (x : Word (L × I)) :
    weight x = ∑ i, weight (row i x) := by
  simp only [weight,Finset.card_filter,Fintype.sum_prod_type]; rfl

theorem part_le (i : L) (x : Word (L × I)) : weight (row i x) ≤ weight x := by
  rw [weight_rows]
  exact Finset.single_le_sum (f:=fun j => weight (row j x)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem kills_rows (V : Submodule Bit (Word I)) (z : Word (L × I)) :
    kills (allRows L V) z ↔ ∀ i, kills V (row i z) := by
  constructor
  · intro a i x h
    let v := fun j : L × I => if j.1 = i then x j.2 else 0
    have k (t : L) : row t v = if t = i then x else 0 := by
      funext j; by_cases p : t = i <;> simp [row,v,p]
    have e := a v (show ∀ t, row t v ∈ V by
      intro t
      rw [k]
      split
      · exact h
      exact V.zero_mem)
    simpa [pair_rows,k,apply_ite (pair _),pair_zero] using e
  intro a x hx
  rw [pair_rows]
  exact Finset.sum_eq_zero fun i _ => a i _ (hx i)

theorem many_trans [DecidableEq L] [DecidableEq I] (N : Check I J) :
    Check.trans (many L N) = many L (Check.trans N) := by
  apply LinearMap.ext
  intro z
  apply pair_ext
  intro x
  rw [Check.paired,pair_rows z,pair_rows (many L (Check.trans N) z)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [test_row,test_row,Check.paired]

theorem many_spread {N : Check I J} (h : Check.Spread N D) : Check.Spread (many L N) D := by
  intro x
  rw [weight_rows,weight_rows x,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h (row i x)

theorem many_fill {N : Check I J} (h : Check.Fills N C) :
    Check.Fills (many L N) C := by
  intro x
  choose v e t using fun i => h (row i x)
  refine ⟨fun j => v j.1 j.2,(by_row _ _).mpr e,?_⟩
  rw [weight_rows,weight_rows (many L N x),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => t i

def stack (c : CSS I (Word A)) (L : Type) : CSS (L × I) (Word (L × A)) where
  words := allRows L c.words
  shifts := allRows L c.shifts
  sub := fun _ h i => c.sub (h i)
  rep x j := c.rep (row j.1 x) j.2
  word x i := c.word (row i x)
  distinct x y h := (by_row x y).mpr fun i => c.distinct _ _ (h i)
  onto x hx := by
    choose y e using fun i => c.onto _ (hx i)
    exact ⟨fun j => y j.1 j.2,fun i => e i⟩

variable {c : CSS I (Word A)}

omit [Fintype I] [Fintype L] in
theorem stack_add (p : c.Additive) : (stack c L).Additive :=
  fun x y i => p (row i x) (row i y)

def stacked (M : Checks c J J) (L : Type) [Fintype L] : Checks (stack c L) (L × J) (L × J) where
  bit := many L M.bit
  phase := many L M.phase
  bit_ker x := (by_row _ _).trans (forall_congr' fun i => M.bit_ker (row i x))
  phase_ker z := (by_row _ _).trans ((forall_congr' fun i => M.phase_ker (row i z)).trans
    (kills_rows _ _).symm)

theorem stack_block [DecidableEq I] [DecidableEq L] {M : Checks c J J}
    (h : Physical.Block M D C R) :
    Physical.Block (stacked M L) D C R := by
  refine ⟨many_spread h.bitCol,?_,many_spread h.phaseCol,?_,
    many_fill h.bitFill,many_fill h.phaseFill,?_,?_⟩
  · change Check.Spread (Check.trans (many L M.bit)) _
    rw [many_trans]
    exact many_spread h.bitRow
  · change Check.Spread (Check.trans (many L M.phase)) _
    rw [many_trans]
    exact many_spread h.phaseRow
  · exact fun x hx t i => h.dist.1 _ (hx i) ((part_le i x).trans t)
  intro z hz t
  exact (kills_rows _ _).mpr fun i =>
    h.dist.2 _ ((kills_rows _ _).mp hz i) ((part_le i z).trans t)

end FTQC.Fibre
end
end

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Format.Describes
open Chambers Cube Scalar.Cube Fibre
open scoped Classical BigOperators
variable {D K Z : Type} [DecidableEq D] {P : Letters D} {T : Family P}
    [Fintype D] [Field K] [CharP K 2] [Algebra Bit K]
    [Fintype (Faces T)] [DecidableEq (Faces T)] [Fintype T.Group]
    [∀ i, Fintype (P.Letter i)] [∀ i, Nonempty (P.Letter i)]
    {e : Tops T ≃ Z} {A : Code T Unit K} {r : Marks K P.Letter} {m : D → ℕ} {k d : ℕ}
    {B : K ≃ₗ[Bit] Word (Fin d)}
    (h : Describes e A (r.book T.tile e) m)
    (cut : Module.Dual Bit K) {κ : ℕ}

def rankCap (P : Letters D) [∀ i, Fintype (P.Letter i)] := cap P * Fintype.card Unit

def rawCost (P : Letters D) [∀ i, Fintype (P.Letter i)] (d κ : ℕ) :=
  width P d * (rankCap P * d * Recovery.Row.bound P κ) * width P d

include h in
theorem raw (sol : A.system.Solved κ) (dim : 1 < Fintype.card D)
    (q : Layout (r.book T.tile e) m 0 B)
    (s : Layout (r.book T.tile e) m 1 B) (X : Type) [Fintype X] :
    Check.Fills (Scalar.Cube.checks q s X) (rawCost P d κ) ∧
    ∃ answer, ∀ bad radius, Check.Reliable (Scalar.Cube.checks q s X) answer bad radius
       (2 * rawCost P d κ) 1 (2 * rawCost P d κ) := by
  have f := h.filling q s (sol.raw B A.thin dim).1
  have w : Check.Fills (Scalar.Cube.checks q s X) (rawCost P d κ) := many_fill (L:=X) f
  exact ⟨w,Check.nearest _ w⟩

def density (P : Letters D) [∀ i, Fintype (P.Letter i)] (d κ j : ℕ) :=
  System.reserve P κ j * width P d

def spreads (P : Letters D) [∀ i, Fintype (P.Letter i)] (d : ℕ) :=
  width P d * (rankCap P * d * fan P)

def fillings (P : Letters D) [∀ i, Fintype (P.Letter i)] (d κ j : ℕ) :=
  width P d * (rankCap P * d * System.factor P κ j)

include h in
theorem protected_rows (sol : A.system.Solved κ) (unit : cut 1 = 1) {j R : ℕ}
    (dim : 2+j+1 = Fintype.card D) (hj : 0 < j)
    (budget : density P d κ j * R ≤ Fintype.card T.Group)
    (p : Layout (r.book T.tile e) m 1 B)
    (q : Layout (r.book T.tile e) m 2 B)
    (s : Layout (r.book T.tile e) m 3 B) (X : Type) [Fintype X] [DecidableEq X]
    [DecidableEq q.positions] :
    ∃ (n : ℕ) (c : CSS (X × q.positions) (Word (X × Fin n)))
      (M : Checks c (X × System.Whole A.Label d) (X × System.Whole A.Label d)),
       c.Additive ∧ c.words = LinearMap.ker (Scalar.Cube.checks q s X) ∧
       c.shifts = LinearMap.range (Scalar.Cube.checks p q X) ∧
       Physical.Block M (spreads P d) (fillings P d κ j) R := by
  obtain ⟨a⟩ := System.make B A.system 1
  have w := sol.store cut unit A.thin a dim (by decide) hj (R:=width P d*R)
    (by rwa [← mul_assoc])
  have z := h.block q a w (R':=R) le_rfl
  refine ⟨a.n,stack (h.physical q a) X,stacked _ X,
    stack_add (Fibre.additive _ a.add),?_,?_,stack_block z⟩
  · change allRows X (h.physical q a).words = _
    rw [h.words q s a]
    ext x
    exact (by_row (Scalar.Cube.checks q s X x) 0).symm
  change allRows X (h.physical q a).shifts = _
  rw [h.shifts p q a]
  ext x
  constructor
  · intro w
    choose y hy using fun i => LinearMap.mem_range.mp (w i)
    exact ⟨fun v => y v.1 v.2,funext fun v => congrFun (hy v.1) v.2⟩
  rintro ⟨y,rfl⟩ i
  exact LinearMap.mem_range_self (matrix p q) (Fibre.row i y)

end FTQC.Recovery.Format.Describes
end
end

@[expose] public section
noncomputable section
namespace FTQC.Chambers.Marks
open Scalar Scalar.Cube Tile
open scoped Classical BigOperators

variable {K D G Z : Type} [Field K] [DecidableEq D] [Fintype D] {A : D → Type}
    [Fintype G] [∀ i, Fintype (A i)] {r : Marks K A} {T : Tile G A} {e : Top G A ≃ Z}
    {m n : D → ℕ} {k l d : ℕ} [Algebra Bit K] {B : K ≃ₗ[Bit] Word (Fin d)}
    (p : Layout (r.book T e) m k B) (q : Layout (r.book T e) n l B)
    [DecidableEq p.positions]

theorem reverse {M : Check p.positions q.positions} (h : Depends p q M) :
    Depends q p (Check.trans M) := by
  intro i x y a
  change (∑ j, x j * M (Pi.single i 1) j) = ∑ j, y j * M (Pi.single i 1) j
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases u : j ∈ cone q (home p i)
  · rw [a j u]
  rw [zero p q h u,mul_zero,mul_zero]

theorem rows [CharP K 2] [∀ i, Nonempty (A i)] (q : Layout (r.book T e) m (k+1) B)
    (X : Type) [Fintype X] [DecidableEq X] :
    Check.Spread (Scalar.Cube.checks p q X) (cost A d) ∧
      Check.Spread (Check.trans (Scalar.Cube.checks p q X)) (cost A d) := by
  have w := differential p q
  refine ⟨Fibre.many_spread (L:=X) (spread p q w),?_⟩
  change Check.Spread (Check.trans (Fibre.many X (matrix p q))) _
  rw [Fibre.many_trans]
  exact Fibre.many_spread (spread q p (reverse p q w))

end FTQC.Chambers.Marks
end
end
