module

public import FTQCParallel.Binary
public import FTQCParallel.Clock

/-! # The joint triangular test as a physical memory

All four adjacent arrows retain their actual bases. We apply the
short-cycle estimate twice on each side of the data grade. This also
handles a growing kernel of the induced map on classes.
-/

@[expose] public section
noncomputable section
namespace FTQC.Cone
open Clock.Triangle Check
open scoped Classical BigOperators

variable {A B I J U V : Type}
  [Fintype I] [Fintype J] [Fintype A] [Fintype U] [Fintype V] [Fintype B]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq U] [DecidableEq V]
  [DecidableEq B]
  {H : Check A I} {M : Check I J} {K : Check B U} {N : Check U V}
  {t : Check A U} {g : Check I V}
  {D F r s : ℕ}

omit [DecidableEq I] [DecidableEq U] in
theorem dot (x x' : Word I) (y y' : Word U) :
    pair (both x y) (both x' y') = pair x x' + pair y y' := by
  rw [pair,Fintype.sum_sum_type]; rfl

omit [DecidableEq J] [DecidableEq V] in
theorem paired_step (x : Word J) (y : Word V) :
    trans (step M N g) (both x y) =
      both (trans M x + trans g y) (trans N y) := by
  apply pair_ext
  intro z
  obtain ⟨v,w,rfl⟩ := obtain_pair z
  rw [Check.paired,applied,dot,dot,add_pair,Check.paired,Check.paired,Check.paired,pair_add]
  abel

omit [DecidableEq J] [DecidableEq V] in
theorem paired_spread (m : Spread (trans M) D) (n : Spread (trans N) D)
    (v : Spread (trans g) D) :
    Spread (trans (step M N g)) (D+D) := by
  intro z
  obtain ⟨x,y,rfl⟩ := obtain_pair z
  rw [paired_step,mass,mass,add_mul,mul_add]
  have := m x
  have := n y
  have := v y
  have := weight_add (trans M x) (trans g y)
  omega

omit [DecidableEq V] in
theorem reverse_square (h : ∀ x, g (H x) = N (t x)) (y) :
    trans t (trans N y) = trans H (trans g y) := by
  apply pair_ext
  intro x
  rw [Check.paired,Check.paired,Check.paired,Check.paired,h]

omit [DecidableEq J] [DecidableEq V] in
theorem reverse (a : Tight (trans M) (trans H) r F)
    (b : Tight (trans N) (trans K) r F)
    (h : ∀ x, g (H x) = N (t x)) (small : Spread (trans g) D)
    (room : (1+D*F)*s ≤ r) :
    Tight (trans (step M N g)) (trans (step H K t)) s (F+F*(1+D*F)) := by
  have v : s ≤ r := (Nat.le_mul_of_pos_left _ (by omega : 0 < 1+D*F)).trans room
  have j := Clock.Triangle.linear b a (reverse_square h) small v room
  intro w p hw
  obtain ⟨x,y,rfl⟩ := obtain_pair w
  rw [mass,add_comm] at hw
  rw [paired_step,eq_zero] at p
  obtain ⟨u,e,z⟩ := j (both y x) (by rw [applied,eq_zero]; exact ⟨p.2,p.1⟩) (by rwa [mass])
  obtain ⟨d,c,rfl⟩ := obtain_pair u
  rw [applied] at e
  rw [mass,mass] at z
  refine ⟨both c d,?_,by rw [mass,mass,add_comm (weight c),add_comm (weight x)]; exact z⟩
  rw [paired_step]
  have q : trans M c + trans g d = x := funext fun i => congrFun e (.inr i)
  have l : trans N d = y := funext fun i => congrFun e (.inl i)
  rw [q,l]


variable {E G W Y : Type} [Fintype E] [Fintype G] [Fintype W] [Fintype Y]
    [DecidableEq E] [DecidableEq G] [DecidableEq W] [DecidableEq Y]

/-- The two arrows at a data grade and the two neighbouring arrows.
The outer arrows are needed only for the tiny exact cycles. -/
structure Band (P : Check E A) (H : Check A I) (M : Check I J) (Q : Check J G)
    (D F r : ℕ) : Prop where
  low : ∀ z, H (P z) = 0
  mid : ∀ z, M (H z) = 0
  high : ∀ z, Q (M z) = 0
  pre : Spread H D
  preT : Spread (trans H) D
  post : Spread M D
  postT : Spread (trans M) D
  bit : Tight H M r F
  out : Tight M Q r F
  phase : Tight (trans M) (trans H) r F
  back : Tight (trans H) (trans P) r F

variable {P : Check E A} {Q : Check J G} {L : Check W B} {R : Check V Y}
    {p : Check E B} {q : Check J Y}

/-- Three commuting squares. The two inner maps act on the data
or on reports. No weight bound is needed on the outer maps. -/
structure Cross (P : Check E A) (H : Check A I) (M : Check I J) (Q : Check J G)
    (L : Check W B) (K : Check B U) (N : Check U V) (R : Check V Y)
    (p : Check E B) (t : Check A U) (g : Check I V) (q : Check J Y) (D : ℕ) : Prop where
  low : ∀ z, t (P z) = K (p z)
  mid : ∀ z, g (H z) = N (t z)
  high : ∀ z, q (M z) = R (g z)
  pre : Spread t D
  preT : Spread (trans t) D
  post : Spread g D
  postT : Spread (trans g) D

omit [Fintype G] [Fintype Y] [DecidableEq G] [DecidableEq Y] in
omit [DecidableEq J] [DecidableEq V] in
theorem join (a : Band P H M Q D F r) (b : Band L K N R D F r)
    (c : Cross P H M Q L K N R p t g q D)
    (room : (1+D*F)*s ≤ r) :
    Band (step P L p) (step H K t) (step M N g) (step Q R q) (D+D) (F+F*(1+D*F)) s := by
  have small : s ≤ r := (Nat.le_mul_of_pos_left _ (by omega : 0 < 1+D*F)).trans room
  exact ⟨chain a.low b.low c.low,chain a.mid b.mid c.mid,chain a.high b.high c.high,
    spread a.pre b.pre c.pre,paired_spread a.preT b.preT c.preT,
    spread a.post b.post c.post,paired_spread a.postT b.postT c.postT,
    Clock.Triangle.linear a.bit b.bit c.mid c.pre small room,
    Clock.Triangle.linear a.out b.out c.high c.post small room,
    reverse a.phase b.phase c.mid c.postT room,
    reverse a.back b.back c.low c.preT room⟩


omit [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq A] in
theorem reduce {F' : ℕ} (h : Tight H M r F) (a : s ≤ r) (b : F ≤ F') :
    Tight H M s F' := by
  intro x e w
  obtain ⟨y,u,v⟩ := h x e (w.trans a)
  exact ⟨y,u,v.trans (Nat.mul_le_mul_right _ b)⟩

omit [Fintype G] [DecidableEq G] [DecidableEq J] in
omit [Fintype E] in
theorem Band.mono (h : Band P H M Q D F r) {D' F' : ℕ} (a : D ≤ D') (b : F ≤ F')
    (c : s ≤ r) : Band P H M Q D' F' s :=
  ⟨h.low,h.mid,h.high,fun x => (h.pre x).trans (Nat.mul_le_mul_right _ a),
    fun x => (h.preT x).trans (Nat.mul_le_mul_right _ a),
    fun x => (h.post x).trans (Nat.mul_le_mul_right _ a),
    fun x => (h.postT x).trans (Nat.mul_le_mul_right _ a),
    reduce h.bit c b,reduce h.out c b,reduce h.phase c b,reduce h.back c b⟩

omit [Fintype G] [Fintype Y] [DecidableEq G] [DecidableEq Y] [DecidableEq J] [DecidableEq V] in
theorem direct (a : Band P H M Q D F r) (b : Band L K N R D F r)
    (room : (1+D*F)*s ≤ r) :
    Band (step P L 0) (step H K 0) (step M N 0) (step Q R 0) (D+D) (F+F*(1+D*F)) s := by
  refine join a b ⟨by simp,by simp,by simp,?_,?_,?_,?_⟩ room
  all_goals intro x
  all_goals first
    | simp
    | have e : ∀ {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] (z : Word V),
          trans (0 : Check I V) z = 0 := by
        intro I V _ _ _ z
        apply pair_ext
        intro w
        rw [Check.paired,LinearMap.zero_apply,pair_zero,zero_pair]
      rw [e]; simp

omit [DecidableEq J] in
theorem chain_trans (h : ∀ x, M (H x) = 0) (z) : trans H (trans M z) = 0 := by
  apply pair_ext
  intro x
  rw [Check.paired,Check.paired,h,pair_zero,zero_pair]

section Pad
variable {S : Type} [Fintype S] {C : ℕ}

def left (J A : Type) : Check J (J ⊕ A) where
  toFun x := both x 0
  map_add' x y := by rw [both_add,add_zero]
  map_smul' c x := by funext i; cases i <;> simp [both]

def right (J A : Type) : Check A (J ⊕ A) where
  toFun x := both 0 x
  map_add' x y := by rw [both_add,add_zero]
  map_smul' c x := by funext i; cases i <;> simp [both]

omit [DecidableEq J] in
theorem pad (f : Check J S) (w : ∀ x, weight (f x) = weight x)
    (h : ∀ y, ∃ x, weight x ≤ weight y ∧ ∀ z, pair y (f z) = pair x z)
    (base : Spread M D) (dual : Spread (trans M) D) (fills : Fills M C) :
    Spread (f.comp M) D ∧ Spread (trans (f.comp M)) D ∧ Fills (f.comp M) C := by
  constructor
  · intro x; rw [LinearMap.comp_apply,w]; exact base _
  constructor
  · intro y
    obtain ⟨x,u,v⟩ := h y
    have e : trans (f.comp M) y = trans M x := by
      apply pair_ext
      intro z
      rw [Check.paired,Check.paired,LinearMap.comp_apply,v]
    rw [e]
    exact (dual x).trans (Nat.mul_le_mul_left _ u)
  intro x
  obtain ⟨y,e,p⟩ := fills x
  exact ⟨y,congrArg f e,by rw [LinearMap.comp_apply,w]; exact p⟩

structure Presentation (H : Check A I) (M : Check I J) where
  n : ℕ
  css : CSS I (Word (Fin n))
  add : css.Additive
  words : css.words = LinearMap.ker M
  shifts : css.shifts = LinearMap.range H

omit [Fintype J] [Fintype A] [DecidableEq I] [DecidableEq J] [DecidableEq A] in
theorem present (h : ∀ z, M (H z) = 0) : Nonempty (Presentation H M) := by
  have e : LinearMap.range H ≤ LinearMap.ker M := by
    rintro _ ⟨z,rfl⟩
    exact h z
  obtain ⟨n,c,u,v,p⟩ := Recovery.Cube.System.present _ _ e
  exact ⟨⟨n,c,Recovery.Cube.System.additive p,u,v⟩⟩

def checks (a : Presentation H M) : Checks a.css (J ⊕ A) (J ⊕ A) where
  bit := (left J A).comp M
  phase := (right J A).comp (trans H)
  bit_ker x := by
    change both (M x) (0 : Word A) = 0 ↔ _
    rw [eq_zero,a.words,LinearMap.mem_ker,and_iff_left rfl]
  phase_ker z := by
    change both (0 : Word J) (trans H z) = 0 ↔ _
    rw [eq_zero,and_iff_right rfl,← LinearMap.mem_ker,Check.ker_trans,a.shifts]
    rfl

omit [Fintype G] [DecidableEq G] in
theorem protect (a : Presentation H M) (b : Band P H M Q D F r)
    (dist : 2*s ≤ r) (small : F ≤ C) (size : Fintype.card I ≤ C*(r+1)) :
    Physical.Block (checks a) D C s := by
  have x := pad (left J A) (M:=M) (fun z => by change weight (both z (0 : Word A)) = _; simp [mass])
    (by
      intro z
      obtain ⟨x,y,rfl⟩ := obtain_pair z
      refine ⟨x,by rw [mass]; omega,fun t => ?_⟩
      change pair _ (both t (0 : Word A)) = _
      rw [dot,pair_zero,add_zero]) b.post b.postT (filling b.out b.high small size)
  have y := pad (right J A) (M:=trans H) (fun z => by change weight (both (0 : Word J) z) = _; simp [mass])
    (by
      intro z
      obtain ⟨x,y,rfl⟩ := obtain_pair z
      refine ⟨y,by rw [mass]; omega,fun t => ?_⟩
      change pair _ (both (0 : Word J) t) = _
      rw [dot,pair_zero,zero_add]) b.preT (by rw [Check.trans_trans]; exact b.pre)
      (filling b.back (chain_trans b.low) small size)
  refine ⟨x.1,x.2.1,y.1,y.2.1,x.2.2,y.2.2,?_,?_⟩
  · rw [a.words,a.shifts]
    exact fun v h w => cycles b.bit v h (w.trans dist)
  rw [a.words,a.shifts]
  intro z hz w
  have p : z ∈ LinearMap.ker (trans H) := by rw [Check.ker_trans]; exact hz
  have u := cycles b.phase z p (w.trans dist)
  rw [Check.range_trans] at u
  exact u

end Pad


omit [Fintype I] [Fintype A] [Fintype U] [Fintype B] [DecidableEq I] [DecidableEq A]
  [DecidableEq U] [DecidableEq B] in
theorem inject_boundary (x : Word U) :
    both (0 : Word I) x ∈ LinearMap.range (step H K t) ↔
      ∃ y, H y = 0 ∧ ∃ v, x = t y + K v := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨y,v,rfl⟩ := obtain_pair w
    rw [applied] at h
    refine ⟨y,funext fun i => congrFun h (.inl i),v,?_⟩
    rw [add_comm]
    exact funext fun i => (congrFun h (.inr i)).symm
  rintro ⟨y,h,v,rfl⟩
  exact ⟨both y v,by rw [applied,h,add_comm]⟩

omit [Fintype J] [Fintype V] [DecidableEq J] [DecidableEq V] in
omit [Fintype I] [Fintype A] [Fintype U] [Fintype B] [DecidableEq I] [DecidableEq A]
  [DecidableEq U] [DecidableEq B] in
/-- Inserting a word into the second component costs a single
ordinary addition. Its zero class tests the simultaneous image. -/
theorem insertion (a : Presentation K N)
    (z : Presentation (step H K t) (step M N g)) (x : Word U) :
    (both 0 x ∈ z.css.words ↔ x ∈ a.css.words) ∧
    (x ∈ a.css.shifts → both 0 x ∈ z.css.shifts) ∧
    (both 0 x ∈ z.css.shifts ↔ ∃ y, H y = 0 ∧ ∃ v, x = t y + K v) := by
  rw [a.words,z.words,a.shifts,z.shifts,inject_boundary,LinearMap.mem_ker,
    LinearMap.mem_ker,applied,map_zero,map_zero,add_zero,eq_zero,and_iff_right rfl]
  refine ⟨Iff.rfl,?_,Iff.rfl⟩
  rintro ⟨v,rfl⟩
  exact ⟨0,map_zero _,v,by simp⟩

end FTQC.Cone
end
end

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Cube.System
open Check Clock.Triangle
open scoped Classical BigOperators
variable {A K D : Type} [Field K] [Algebra Bit K] [DecidableEq D]
  {P : Letters D} {T : Family P} [Fintype A] [DecidableEq A] (C : System T A K)
  {d : ℕ} (B : K ≃ₗ[Bit] Word (Fin d)) (r : ℕ)

def upMap : Check (C.Data r d) (C.Data (r+1) d) :=
  (showGrade B C (r+1)).comp ((C.diff.restrictScalars Bit).comp (restore B C r))

def downMap : Check (C.Data (r+1) d) (C.Data r d) :=
  (showGrade B C r).comp ((C.down.restrictScalars Bit).comp (restore B C (r+1)))

omit [DecidableEq A] in
theorem up_read (x) :
    restore B C (r+1) (C.upMap B r x) = C.diff (restore B C r x) := by
  change restore B C (r+1) (showGrade B C (r+1) (C.diff (restore B C r x))) = _
  rw [restore_show,C.whole _ (C.moves (restored _ _ _ _))]

omit [Algebra Bit K] [DecidableEq A] in
theorem descends {x} (h : x ∈ C.grade (r+1)) : C.down x ∈ C.grade r := by
  intro i hi
  rw [C.down_at]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases g : C.M j i = 0
  · simp [g]
  rw [h j (by have := C.rise g; omega),mul_zero]

omit [DecidableEq A] in
theorem down_read (x) :
    restore B C r (C.downMap B r x) = C.down (restore B C (r+1) x) := by
  change restore B C r (showGrade B C r (C.down (restore B C (r+1) x))) = _
  rw [restore_show,C.whole _ (C.descends _ (restored _ _ _ _))]

theorem opposite_map (φ : Module.Dual Bit K) (u : φ 1 = 1) :
    trans (C.upMap B r) = C.downMap (dual B φ u) r := by
  apply LinearMap.ext
  intro z
  apply pair_ext
  intro x
  rw [Check.paired]
  change FTQC.pair z (showGrade B C (r+1) (C.diff _)) =
    FTQC.pair (showGrade (dual B φ u) C r (C.down _)) x
  rw [first B φ C _ u,second B φ C _ u,dotProduct_comm _ (C.diff _),C.pair,dotProduct_comm]

omit [DecidableEq A] in
theorem consecutive (x) : C.upMap B (r+1) (C.upMap B r x) = 0 := by
  change showGrade B C (r+1+1) (C.diff (restore B C _ _)) = _
  rw [up_read,C.dd,map_zero]

variable [Fintype (Faces T)] [Fintype D] [∀ i, Fintype (P.Letter i)] {L : ℕ}

omit [DecidableEq A] in
theorem forward_cost (h : C.Thin L) : Spread (C.upMap B r) (L*d*fan P) := by
  intro x
  exact (trim B C (r+1) _).trans (spread_test B C r h C.diff (Or.inl rfl) x)

theorem reverse_cost (φ : Module.Dual Bit K) (u : φ 1 = 1) (h : C.Thin L) :
    Spread (trans (C.upMap B r)) (L*d*fan P) := by
  rw [opposite_map _ _ _ φ u]
  intro x
  let b := dual B φ u
  exact (trim b C r _).trans (spread_test b C (r+1) h C.down (Or.inr rfl) x)


omit [DecidableEq A] in
omit [Fintype D] [(i : D) → Fintype (P.Letter i)] in
theorem tight_up (p : C.Thin L) {F R : ℕ}
    (h : ∀ x ∈ C.grade (r+1), C.diff x = 0 → C.faceBlocks.count x ≤ R →
      ∃ y ∈ C.grade r, C.diff y = x ∧ C.faceBlocks.count y ≤ F*C.faceBlocks.count x) :
    Tight (C.upMap B r) (C.upMap B (r+1)) R (L*d*F) := by
  intro x g v
  have hz := C.up_read B (r+1) x
  rw [g,map_zero] at hz
  have t := read_small B C _ x
  obtain ⟨y,a,e,w⟩ := h _ (restored B C _ x) hz.symm (t.trans v)
  refine ⟨showGrade B C r y,?_,(trim B C r y).trans ((large B C p y).trans ?_)⟩
  · change showGrade B C (r+1) (C.diff (restore B C r _)) = _
    rw [restore_show,C.whole _ a,e,show_restore]
  rw [mul_assoc (L*d)]
  exact Nat.mul_le_mul_left _ (w.trans (Nat.mul_le_mul_left _ t))

omit [Fintype D] [(i : D) → Fintype (P.Letter i)] in
theorem tight_down (φ : Module.Dual Bit K) (u : φ 1 = 1) (p : C.Thin L) {F R : ℕ}
    (h : ∀ x ∈ C.grade (r+1), C.down x = 0 → C.faceBlocks.count x ≤ R →
      ∃ y ∈ C.grade (r+1+1), C.down y = x ∧ C.faceBlocks.count y ≤ F*C.faceBlocks.count x) :
    Tight (trans (C.upMap B (r+1))) (trans (C.upMap B r)) R (L*d*F) := by
  rw [opposite_map _ _ _ φ u,opposite_map _ _ _ φ u]
  let b := dual B φ u
  intro x g v
  have hz := C.down_read b r x
  rw [g,map_zero] at hz
  have t := read_small b C _ x
  obtain ⟨y,a,e,w⟩ := h _ (restored b C _ x) hz.symm (t.trans v)
  refine ⟨showGrade b C (r+1+1) y,?_,(trim b C _ y).trans ((large b C p y).trans ?_)⟩
  · change showGrade b C (r+1) (C.down (restore b C (r+1+1) _)) = _
    rw [restore_show,C.whole _ a,e,show_restore]
  rw [mul_assoc (L*d)]
  exact Nat.mul_le_mul_left _ (w.trans (Nat.mul_le_mul_left _ t))

end FTQC.Recovery.Cube.System
end
end

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Cube.System
open scoped Classical BigOperators
open Geometry.Shadow.Cube (upPrice price)
variable {D K A : Type} [DecidableEq D] [Fintype D] {P : Letters D}
  [∀ i, Fintype (P.Letter i)] {T : Family P} [Fintype (Faces T)] [Fintype T.Group]
  [Field K] [CharP K 2] [Algebra Bit K] [Fintype A] [DecidableEq A]
  {d L t q k R : ℕ} {C : System T A K} (B : K ≃ₗ[Bit] Word (Fin d))
  (φ : Module.Dual Bit K)

def charge (P : Letters D) [∀ i, Fintype (P.Letter i)] (k q : ℕ) :=
  factor P k q + price (fan P) q (Row.bound P k)

theorem Solved.band (h : C.Solved k) (u : φ 1 = 1) (thin : C.Thin L)
    (degree : t+2+q+1 = Fintype.card D) (last : 0 < q)
    (budget : (reserve P k q + reserve P k (q+1))*R ≤ Fintype.card T.Group) :
    Cone.Band (C.upMap B t) (C.upMap B (t+1)) (C.upMap B (t+2)) (C.upMap B (t+3))
      (L*d * fan P) (L*d * charge P k q) R := by
  have bound (i : ℕ) (hi : i = q ∨ i = q+1) :
      Row.scale P k * ((fan P * upPrice (fan P) i + 1) * R) ≤ Fintype.card T.Group := by
    have b : reserve P k i ≤ reserve P k q + reserve P k (q+1) := by
      rcases hi with rfl|rfl <;> omega
    refine le_trans ?_ ((Nat.mul_le_mul_right R b).trans budget)
    rw [← mul_assoc,reserve]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide))
  have up (a : ℕ) (ha : a+1 < Fintype.card D) :
      Clock.Triangle.Tight (C.upMap B a) (C.upMap B (a+1)) R (L*d * charge P k q) := by
    apply C.tight_up B a thin
    intro x hx e w
    have l : Row.scale P k * C.faceBlocks.count x ≤ Fintype.card T.Group :=
      (Nat.mul_le_mul_left _ (w.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))).trans
        (bound q (Or.inl rfl))
    obtain ⟨y,hy,eq,m⟩ := h.forward.cycles (j:=a+1) (x:=x) ha hx e l
    rw [Row.Before,ite_eq_right (by omega),Nat.add_sub_cancel] at hy
    exact ⟨y,hy,eq,m.trans (Nat.mul_le_mul_right _ (by unfold charge factor Row.bound; omega))⟩
  have down (a i : ℕ) (ha : a+1+i+1 = Fintype.card D) (hi : i = q ∨ i = q+1) :
      Clock.Triangle.Tight (Check.trans (C.upMap B (a+1))) (Check.trans (C.upMap B a))
        R (L*d * charge P k q) := by
    apply C.tight_down B a φ u thin
    intro x hx e w
    have z := h.backward ha (Nat.succ_pos _)
    obtain ⟨v,hv,f⟩ := z.2 x hx e
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ _) w)).trans (bound i hi))
    obtain ⟨y,hy,b,m⟩ := z.1 v hv
    rw [f] at b m
    exact ⟨y,hy,b,m.trans (Nat.mul_le_mul_right _ (by
      unfold charge factor
      rcases hi with rfl|rfl <;> omega))⟩
  exact ⟨C.consecutive B _,C.consecutive B _,C.consecutive B _,
    C.forward_cost B _ thin,C.reverse_cost B _ φ u thin,
    C.forward_cost B _ thin,C.reverse_cost B _ φ u thin,
    up (t+1) (by omega),up (t+2) (by omega),
    down (t+1) q degree (Or.inl rfl),down t (q+1) (by omega) (Or.inr rfl)⟩

end FTQC.Recovery.Cube.System
end
end
