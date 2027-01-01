module

public import FTQCParallel.Registers

/-! # Installing the ordinary and suspended tests together

Charges depend only on the letters, coefficient dimensions and local
recovery constants. A common radius is used for all input grades and
the total complex. Check positions are charged even when redundant.
-/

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
  [Fintype T.Group] [Fintype W.Group]

def volume (P : Letters D) [∀ i, Fintype (P.Letter i)] (j d : ℕ) :=
  2 * (cap P * j * cap P * d)

omit [Algebra Bit K] in
theorem space_bound {Y : Type} [Fintype Y] [DecidableEq Y] (A : Code T Y K)
    (i d : ℕ) {N : ℕ} (size : Fintype.card T.Group ≤ N) :
    Fintype.card (A.system.Data i d) ≤ volume P (Fintype.card Y) d * N :=
  (Nat.le_add_right _ _).trans ((A.sites d i).trans (Nat.mul_le_mul_left _ size))

def lists (P : Letters D) [∀ i, Fintype (P.Letter i)] (j d : ℕ) :=
  j * (volume P 1 d + (volume P 1 d + volume P 1 d))

def triangle (Q : Letters (Option D)) [∀ i, Fintype (Q.Letter i)] (j d : ℕ) :=
  volume Q 1 d + (volume Q j d + volume Q j d)

omit [Algebra Bit K] in
theorem positions_bound (i d : ℕ) {N : ℕ} (size : Fintype.card W.Group ≤ N) :
    Fintype.card (Positions S V V' i d) ≤ triangle Q (Fintype.card J) d * N := by
  unfold Positions
  rw [Fintype.card_sum,Fintype.card_sum,triangle,add_mul,add_mul]
  have a := space_bound S i d size
  rw [Fintype.card_unit] at a
  exact Nat.add_le_add a (Nat.add_le_add (space_bound V _ d size) (space_bound V' _ d size))

abbrev Aux (J : Type) (d : ℕ) := J × (U.system.Data 3 d ⊕ U.system.Data 1 d)

omit [Algebra Bit K] in
/-- The checks use all adjacent grades. The finite choice of
coordinates has no influence on the number of sites. -/
theorem rows_bound (J : Type) [Fintype J] (d : ℕ) {N : ℕ} (size : Fintype.card T.Group ≤ N) :
    Fintype.card (Rows U J 2 d) + Fintype.card (Aux U J d) ≤ lists P (Fintype.card J) d * N := by
  have a (i : ℕ) : Fintype.card (U.system.Data i d) ≤ volume P 1 d * N := by
    simpa only [Fintype.card_unit] using space_bound U i d size
  unfold Rows Aux
  conv_lhs => rhs; rw [Fintype.card_prod,Fintype.card_sum]
  rw [Fintype.card_prod,← mul_add,lists,mul_assoc,add_mul,add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (a _) (Nat.add_le_add (a _) (a _)))

variable {D₀ C R₀ F N j k k' L : ℕ}

omit [(i : D) → Fintype (P.Letter i)] [Fintype T.Group] in
/-- Obtain a full physical block on the *same* binary coefficient
lists as in the insertion, with the two word subspaces specified. -/
theorem ordinary (J : Type) [Fintype J] [DecidableEq J]
    (band : Cone.Band (U.system.upMap B 0) (U.system.upMap B 1)
      (U.system.upMap B 2) (U.system.upMap B 3) D₀ F (2*R₀)) (small : F ≤ C)
    (size : Fintype.card (U.system.Data 2 d) ≤ C*(2*R₀+1)) :
    ∃ (l : ℕ) (s : CSS (Rows U J 2 d) (Word (J × Fin l))) (M : Checks s (Aux U J d) (Aux U J d)),
      Physical.Block M D₀ C R₀ ∧ s.Additive ∧
      s.words = words B U J ∧ s.shifts = shifts B U J := by
  obtain ⟨p⟩ := Cone.present band.mid
  have z := Cone.protect p band le_rfl small size
  refine ⟨p.n,Fibre.stack p.css J,Fibre.stacked (Cone.checks p) J,Fibre.stack_block z,
    Fibre.stack_add p.add,?_,?_⟩
  · change Fibre.allRows J p.css.words = _
    rw [p.words]
    rfl
  change Fibre.allRows J p.css.shifts = _
  rw [p.shifts]
  rfl


/-! Rates for five-dimensional tests. All parameters are independent
of the walking depths. The recovery price has to cover the source at
codimension three as well as both targets at codimension two. -/
namespace PlanCost
variable (P : Letters D) [∀ i, Fintype (P.Letter i)]
  (Q : Letters (Option D)) [∀ i, Fintype (Q.Letter i)]

def thick (j : ℕ) := cap P * j

def density (j d : ℕ) := thick P j * d * fan P

def fill (j d k r : ℕ) := thick P j * d * Cube.System.charge P k r

def demand (k i : ℕ) := Cube.System.reserve P k i + Cube.System.reserve P k (i+1)

def level (j d k : ℕ) := fill Q j d k 1 + fill Q j d k 2

def degree (j d : ℕ) := density P 1 d + width (density Q j d) +
  cap P * under (Option D) (thick Q j*d) + cap Q * (j * under D (thick P 1*d))

def limit (j d k : ℕ) := (demand Q k 1 + demand Q k 2) * loss (density Q j d) (level Q j d k)

def funds (j d k k' b : ℕ) := fill P 1 d k 1 + price (density Q j d) (level Q j d k') +
  (volume P 1 d + triangle Q j d) * b

def seats (j d : ℕ) := 3 * triangle Q j d + 2 * lists P j d

end PlanCost
open PlanCost


structure Fit (T : Family P) (W : Family Q)
    [Fintype T.Group] [Fintype W.Group] (j d k k' D₀ C R₀ b : ℕ) : Prop where
  dim : Fintype.card D = 4
  demand₀ : demand P k 1 * (2*R₀) ≤ Fintype.card T.Group
  demand₁ : limit Q j d k' * (2*R₀) ≤ Fintype.card W.Group
  top₀ : Fintype.card T.Group ≤ b * (2*R₀+1)
  top₁ : Fintype.card W.Group ≤ b * (2*R₀+1)
  deg : degree P Q j d ≤ D₀
  fee : funds P Q j d k k' b ≤ C

def total (P : Letters D) [∀ i, Fintype (P.Letter i)]
    (Q : Letters (Option D)) [∀ i, Fintype (Q.Letter i)] (j d b R₀ : ℕ) :=
  seats P Q j d * (b * (2*R₀+1))

variable {u : ℕ} (φ : Module.Dual Bit K)

omit [Fintype (Faces W)] [DecidableEq (Faces W)] in
theorem Fit.input (a : Fit T W j d k k' D₀ C R₀ u) (unit : φ 1 = 1)
    (sol : U.system.Solved k) (J : Type) [Fintype J] [DecidableEq J] :
    ∃ (l : ℕ) (s : CSS (Rows U J 2 d) (Word (J × Fin l))) (M : Checks s (Aux U J d) (Aux U J d)),
      Physical.Block M D₀ C R₀ ∧ s.Additive ∧
      s.words = words B U J ∧ s.shifts = shifts B U J := by
  have thin : U.system.Thin (thick P 1) := by
    simpa only [Fintype.card_unit,thick] using U.thin
  have raw := sol.band B φ unit thin (t:=0) (q:=1) a.dim.symm (by decide) a.demand₀
  have deg : density P 1 d ≤ D₀ := le_trans (by unfold degree; omega) a.deg
  have cost := a.fee
  unfold funds at cost
  have price : fill P 1 d k 1 ≤ C := by omega
  refine ordinary B U J (raw.mono deg le_rfl le_rfl) price ?_
  have f := space_bound U 2 d a.top₀
  rw [Fintype.card_unit,← mul_assoc] at f
  apply f.trans
  apply Nat.mul_le_mul_right
  rw [add_mul] at cost
  omega


variable {G J₀ : Type} [Fintype G] [Group G] [Group J₀] [Group J]
    {A : D → Type} [∀ i, Fintype (A i)] {b : Scalar.Book K Z G A}
    {m n n' : D → ℕ}
    (a : Motion b) {s : Finset K} {t : ℕ} (σ : R ≃ ↥s) {l : R → J₀}
    (H : Plan (nodes σ) l t t) (g : R → G) (nz : ∀ v, (σ v).val ≠ 0) (π : G →* J)
    [Finite K]

theorem Fit.recognizer
    (w : Fit T W (Fintype.card J) d k k' D₀ C R₀ u) (unit : φ 1 = 1)
    (ss : S.system.Solved k') (sv : V.system.Solved k') (sv' : V'.system.Solved k')
    (piv : Universal (matrix (nodes σ) H.pick H.u) (labels g) H.pick) (pos : 0 < t)
    (p : Plain e U b (m+n)) (p' : Plain e U' b (m+n'))
    (source : Source a σ H g nz h S m)
    (first : Target a σ H g nz π h V (m+n)) (second : Target a σ H g nz π h V' (m+n'))
    (Y : J → space b n 2) (Y' : J → space b n' 2)
    (hy : ∀ w j, a.act n 2 w (Y j) = Y (π w * j))
    (hy' : ∀ w j, a.act n' 2 w (Y' j) = Y' (π w * j))
    (cy : ∀ j, Scalar.Cube.δ (Y j).val = 0) (cy' : ∀ j, Scalar.Cube.δ (Y' j).val = 0) :
    Nonempty (Cone.Recognizer (Rows U J 2 d) (Rows U' J 2 d) (Positions S V V' 2 d)
      (Positions S V V' 3 d ⊕ Positions S V V' 1 d)
      (words B U J) (shifts B U J) (words B U' J) (shifts B U' J)
      (placed B e U U' p p' Y Y') D₀ C R₀) := by
  let j := Fintype.card J
  let r := loss (density Q j d) (level Q j d k') * (2*R₀)
  have bound (i : ℕ) (hi : i = 1 ∨ i = 2) :
      demand Q k' i * r ≤ Fintype.card W.Group := by
    have y : demand Q k' i ≤ demand Q k' 1 + demand Q k' 2 := by
      rcases hi with rfl|rfl <;> omega
    exact (Nat.mul_le_mul_right _ y).trans (by
      unfold r
      rw [← mul_assoc]
      exact w.demand₁)
  have u₀ : U.system.Thin (thick P 1) := by simpa only [Fintype.card_unit,thick] using U.thin
  have u₁ : U'.system.Thin (thick P 1) := by simpa only [Fintype.card_unit,thick] using U'.thin
  have s₀ : S.system.Thin (thick Q j) := by
    intro f
    apply (S.thin f).trans
    rw [Fintype.card_unit]
    exact Nat.mul_le_mul_left _ Fintype.card_pos
  have v₀ : V.system.Thin (thick Q j) := V.thin
  have v₁ : V'.system.Thin (thick Q j) := V'.thin
  have d₀ : 0+2+2+1 = Fintype.card (Option D) := by rw [Fintype.card_option,w.dim]
  have d₁ : 1+2+1+1 = Fintype.card (Option D) := by rw [Fintype.card_option,w.dim]
  have src := ss.band B φ unit s₀ (t:=0) (q:=2) d₀ (by decide) (bound 2 (Or.inr rfl))
  have fst := sv.band B φ unit v₀ (t:=1) (q:=1) d₁ (by decide) (bound 1 (Or.inl rfl))
  have snd := sv'.band B φ unit v₁ (t:=1) (q:=1) d₁ (by decide) (bound 1 (Or.inl rfl))
  have e₀ : fill Q j d k' 2 ≤ level Q j d k' := Nat.le_add_left _ _
  have e₁ : fill Q j d k' 1 ≤ level Q j d k' := Nat.le_add_right _ _
  have cost := w.fee
  have deg := w.deg
  unfold degree at deg
  unfold funds at cost
  rw [add_mul] at cost
  refine recognize B e h U U' S V V' a σ H g nz π piv pos p p' source first second Y Y'
    hy hy' cy cy' u₀ u₁ s₀ v₀ v₁ (src.mono le_rfl e₀ le_rfl)
    (fst.mono le_rfl e₁ le_rfl) (snd.mono le_rfl e₁ le_rfl) (q:=2*R₀) le_rfl le_rfl
    ?_ ?_ ?_ ?_ ?_
  · change price (density Q (Fintype.card J) d) (level Q (Fintype.card J) d k') ≤ C
    omega
  · have c := positions_bound S V V' 2 d w.top₁
    rw [← mul_assoc] at c
    exact c.trans (Nat.mul_le_mul_right _ (by omega))
  · dsimp [j]; omega
  · omega
  change width (density Q (Fintype.card J) d) ≤ D₀
  omega


omit [Fintype J] [DecidableEq J] [Fintype Z] [∀ i, Fintype (P.Letter i)]
  [Fintype T.Group] [Group G] [Group J] [Finite K] in
theorem legal (p : Plain e U b (m+n)) (Y : J → space b n 2)
    (cy : ∀ j, Scalar.Cube.δ (Y j).val = 0) {x : space b m 0} (hx : cob b m 0 x = 0)
    {z : Word (Rows U J 2 d)} (cl : ClassOf Y (decodeList B e U p J 2 z) x) :
    z ∈ words B U J := by
  obtain ⟨w,hw⟩ := cl
  obtain ⟨v,rfl⟩ := (hits B e U p J 1).2 w
  have y : Scalar.Cube.δ x.val = 0 := congrArg Subtype.val hx
  have ok : listCob J b (m+n) 2 (Motion.place Y m 0 x) = 0 := by
    funext i
    apply Subtype.ext
    change Scalar.Cube.δ (Motion.place Y m 0 x i).val = 0
    rw [Motion.chain Y cy,y,map_zero,LinearMap.zero_apply]
  rw [words,decode_words B e U p,hw,map_add,ok,zero_add,← following,← following]
  have sq : Fibre.many J (U.system.upMap B 2) (Fibre.many J (U.system.upMap B 1) v) = 0 :=
    (Fibre.by_row _ _).mpr fun i => U.system.consecutive B 1 (Fibre.row i v)
  rw [sq,map_zero]

omit [Algebra Bit K] [Group J] [Finite K] in
theorem Fit.sites (w : Fit T W (Fintype.card J) d k k' D₀ C R₀ u) :
    (Fintype.card (Positions S V V' 2 d) +
      Fintype.card (Positions S V V' 3 d ⊕ Positions S V V' 1 d)) +
      ((Fintype.card (Rows U J 2 d) + Fintype.card (Aux U J d)) +
       (Fintype.card (Rows U' J 2 d) + Fintype.card (Aux U' J d))) ≤
        total P Q (Fintype.card J) d u R₀ := by
  conv_lhs => lhs; rhs; rw [Fintype.card_sum]
  rw [total,seats,add_mul,mul_assoc,mul_assoc 2]
  have p := positions_bound S V V' 2 d w.top₁
  have q := positions_bound S V V' 3 d w.top₁
  have r := positions_bound S V V' 1 d w.top₁
  have z := rows_bound U J d w.top₀
  have y := rows_bound U' J d w.top₀
  omega

open Physical

/-- Full joint installation. One witness section is shared by both
ordinary memories, which stay in their original binary layouts. -/
theorem Fit.pair
    (su : U.system.Solved k) (su' : U'.system.Solved k)
    (w : Fit T W (Fintype.card J) d k k' D₀ C R₀ u) (unit : φ 1 = 1)
    (ss : S.system.Solved k') (sv : V.system.Solved k') (sv' : V'.system.Solved k')
    (piv : Universal (matrix (nodes σ) H.pick H.u) (labels g) H.pick) (pos : 0 < t)
    (p : Plain e U b (m+n)) (p' : Plain e U' b (m+n'))
    (source : Source a σ H g nz h S m)
    (first : Target a σ H g nz π h V (m+n)) (second : Target a σ H g nz π h V' (m+n'))
    (Y : J → space b n 2) (Y' : J → space b n' 2)
    (hy : ∀ w j, a.act n 2 w (Y j) = Y (π w * j))
    (hy' : ∀ w j, a.act n' 2 w (Y' j) = Y' (π w * j))
    (cy : ∀ j, Scalar.Cube.δ (Y j).val = 0) (cy' : ∀ j, Scalar.Cube.δ (Y' j).val = 0) :
    ∃ (l : ℕ) (c : WordBlock (Rows U J 2 d ⊕ Rows U' J 2 d) (Fin l) D₀ C R₀),
      c.Available (WordBlock.charge D₀ D₀) (total P Q (Fintype.card J) d u R₀) ∧
      (∀ z z', both z z' ∈ c.code.words ↔ placed B e U U' p p' Y Y' z z') ∧
      (∀ z z', both z z' ∈ c.code.shifts ↔ z ∈ shifts B U J ∧ z' ∈ shifts B U' J) := by
  obtain ⟨_,c,m₀,hc,ac,cw,cs⟩ := Fit.input B U φ w unit su J
  obtain ⟨_,v,m₁,hv,av,vw,vs⟩ := Fit.input B U' φ w unit su' J
  have x := Fit.recognizer B e h U U' S V V' φ a σ H g nz π w unit ss sv sv' piv pos
    p p' source first second Y Y' hy hy' cy cy'
  rw [← cw,← cs,← vw,← vs] at x
  obtain ⟨r⟩ := x
  obtain ⟨l,c₀,sz,f,words₀,shifts₀⟩ := WordBlock.joint hc hv ac av r
  have adjust : (fun x y : Rows U J 2 d ⊕ Rows U' J 2 d => Classical.propDecidable (x=y)) =
      (fun x y => instDecidableEqSum x y) := Subsingleton.elim _ _
  rw [adjust]
  let : DecidableEq (Rows U J 2 d ⊕ Rows U' J 2 d) := fun x y => instDecidableEqSum x y
  refine ⟨l,c₀,f.more le_rfl ?_,?_,?_⟩
  · rw [sz]
    exact Fit.sites U U' S V V' w
  · intro z z'
    rw [words₀,cw,vw]
    refine and_iff_right_of_imp ?_
    rintro ⟨y,hy₀,e₀,e₁⟩
    exact ⟨legal B e U p Y cy hy₀ e₀,legal B e U' p' Y' cy' hy₀ e₁⟩
  intro z z'
  rw [shifts₀,cs,vs]


theorem Fit.single
    (su : U.system.Solved k)
    (w : Fit T W (Fintype.card J) d k k' D₀ C R₀ u) (unit : φ 1 = 1)
    (ss : S.system.Solved k') (sv : V.system.Solved k')
    (piv : Universal (matrix (nodes σ) H.pick H.u) (labels g) H.pick) (pos : 0 < t)
    (p : Plain e U b (m+n))
    (source : Source a σ H g nz h S m)
    (first : Target a σ H g nz π h V (m+n))
    (Y : J → space b n 2)
    (hy : ∀ w j, a.act n 2 w (Y j) = Y (π w * j))
    (cy : ∀ j, Scalar.Cube.δ (Y j).val = 0) :
    ∃ (l : ℕ) (c : WordBlock (Rows U J 2 d) (Fin l) D₀ C R₀),
      c.Available (WordBlock.charge D₀ D₀) (total P Q (Fintype.card J) d u R₀) ∧
      (∀ z, z ∈ c.code.words ↔ ∃ x : space b m 0, cob b m 0 x = 0 ∧
        ClassOf Y (decodeList B e U p J 2 z) x) ∧ c.code.shifts = shifts B U J := by
  obtain ⟨_,c,m₀,hc,ac,cw,cs⟩ := Fit.input B U φ w unit su J
  have x := Fit.recognizer B e h U U S V V φ a σ H g nz π w unit ss sv sv piv pos
    p p source first first Y (0 : J → space b n 2) hy (fun _ _ => map_zero _)
    cy (fun _ => map_zero _)
  rw [← cw,← cs] at x
  obtain ⟨r⟩ := x
  obtain ⟨l,c₀,sz,f,words₀,shifts₀⟩ := WordBlock.single hc ac r
  refine ⟨l,c₀,f.more le_rfl ?_,?_,shifts₀.trans cs⟩
  · rw [sz]
    exact (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans (Fit.sites U U S V V w)
  intro z
  rw [words₀,cw]
  constructor
  · rintro ⟨_,x,hx,cl,_⟩
    exact ⟨x,hx,cl⟩
  rintro ⟨x,hx,cl⟩
  refine ⟨legal B e U p Y cy hx cl,x,hx,cl,0,?_⟩
  rw [map_zero,map_zero,add_zero]
  funext j
  apply Subtype.ext
  exact (map_zero (cup x.val)).symm

end FTQC.Recovery.Branch
end
end

@[expose] public section
noncomputable section
namespace FTQC.Walking.Setting
open Geometry Geometry.Walk Lines Recovery Chambers Physical Scalar.Cube
open scoped Classical BigOperators
attribute [local instance] finite binary dirFin labelFin faceFin

variable {M ν : ℕ} {B : Base 5 2 M ν} {p : B.Stationary}
    {K : Type} [Field K] [CharP K 2] (s : Setting p K) (e g : ℕ)
    [Algebra Bit K] [Finite K] [NeZero e] [NeZero g]
    [∀ i, Fintype (B.model.Letter i)] [Fintype (p.Labels e g)]
    [∀ i, Nonempty (Letters B i)] [Fintype (Tops p × H p e g)]
    {J : Type} [Group J] [Fintype J] [DecidableEq J] (π : p.Labels e g →* J)
    {d D C R u : ℕ} (F : K ≃ₗ[Bit] Word (Fin d)) (φ : Module.Dual Bit K)
    (P : s.Plan)
    (f y y' : Fin 4 → ℕ)

abbrev local₄ (ν : ℕ) := Grid.factor (Fin 4) (Grid.Scale.bins 5 ν)
abbrev local₅ (ν : ℕ) := Grid.factor (Option (Fin 4)) (Grid.Scale.bins 5 ν)

abbrev Enough (j d D C R u : ℕ) :=
  Branch.Fit (actual p e g) (Extra.family (suspension p e g)) j d (local₄ ν) (local₅ ν) D C R u

abbrev work (p : B.Stationary) (j d u R : ℕ) :=
  Branch.total (directions B) (Extra.letters (suspension p e g)) j d u R

omit [Algebra Bit K] [Finite K] [Fintype (Tops p × H p e g)] in
theorem plain :
    Branch.Plain (labelsAt (p:=p) e g) (s.memory e g (f + y))
      (s.upper e g) (levels B f + levels B y) := by
  rw [← shifted]
  exact s.visible e g (f+y)

abbrev Slots (J : Type) (d : ℕ) := Branch.Rows (s.memory e g (f+y)) J 2 d
abbrev fields (J : Type) (d : ℕ) (L : K ≃ₗ[Bit] Word (Fin d)) :=
  Branch.decodeList L (labelsAt (p:=p) e g) (s.memory e g (f+y)) (s.plain e g f y) J 2

abbrev Period (J : Type) (d : ℕ) (L : K ≃ₗ[Bit] Word (Fin d)) :=
  Branch.shifts L (s.memory e g (f+y)) J

include P φ in
theorem installed_one (large : 18 ≤ ν) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (w : Enough (p:=p) e g (Fintype.card J) d D C R u) (unit : φ 1 = 1)
    (src : Narrow ν f) (dst : Narrow ν (f+y))
    (Y : J → space (s.upper e g) (levels B y) 2)
    (hy : ∀ a j, (s.motion e g).act (levels B y) 2 a (Y j) = Y (π a * j))
    (cy : ∀ j, δ (Y j).val = 0) :
    ∃ (l : ℕ) (c : WordBlock (s.Slots e g f y J d) (Fin l) D C R),
      c.Available (WordBlock.charge D D) (work e g p (Fintype.card J) d u R) ∧
      (∀ z, z ∈ c.code.words ↔ ∃ x : space (s.upper e g) (levels B f) 0,
        Branch.cob (s.upper e g) (levels B f) 0 x = 0 ∧
        Branch.ClassOf Y (s.fields e g f y J d F z) x) ∧ c.code.shifts = s.Period e g f y J d F := by
  have adj : (fun a b : s.Slots e g f y J d => Classical.propDecidable (a=b)) =
      (fun a b => instDecidableEqProd a b) := Subsingleton.elim _ _
  rw [adj]
  exact Branch.Fit.single F (labelsAt (p:=p) e g) (onTops (p:=p) e g)
    (s.memory e g (f+y)) (s.raised e g P f) (s.expanded e g P (f+y) π) φ
    (s.motion e g) s.axis P (forward p e g) s.nz π (s.recovered e g (f+y) large big dst) w unit
    (s.suspended e g P f large big src) (s.expanded_recovery e g P (f+y) π large big dst)
    (s.pivot e g P) (room B).1 (s.plain e g f y) (s.solo_source e g P f)
    (s.many_shifted e g P f π y) Y hy cy


include P φ in
theorem installed_two (large : 18 ≤ ν) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (w : Enough (p:=p) e g (Fintype.card J) d D C R u) (unit : φ 1 = 1)
    (src : Narrow ν f) (dst : Narrow ν (f+y)) (dst' : Narrow ν (f+y'))
    (Y : J → space (s.upper e g) (levels B y) 2)
    (Y' : J → space (s.upper e g) (levels B y') 2)
    (hy : ∀ a j, (s.motion e g).act (levels B y) 2 a (Y j) = Y (π a * j))
    (hy' : ∀ a j, (s.motion e g).act (levels B y') 2 a (Y' j) = Y' (π a * j))
    (cy : ∀ j, δ (Y j).val = 0) (cy' : ∀ j, δ (Y' j).val = 0) :
    ∃ (l : ℕ) (c : WordBlock (s.Slots e g f y J d ⊕ s.Slots e g f y' J d) (Fin l) D C R),
      c.Available (WordBlock.charge D D) (work e g p (Fintype.card J) d u R) ∧
      (∀ z z', Clock.Triangle.both z z' ∈ c.code.words ↔ ∃ x : space (s.upper e g) (levels B f) 0,
        Branch.cob (s.upper e g) (levels B f) 0 x = 0 ∧
        Branch.ClassOf Y (s.fields e g f y J d F z) x ∧
        Branch.ClassOf Y' (s.fields e g f y' J d F z') x) ∧
      (∀ z z', Clock.Triangle.both z z' ∈ c.code.shifts ↔
        z ∈ s.Period e g f y J d F ∧ z' ∈ s.Period e g f y' J d F) := by
  have adj : (fun a b : s.Slots e g f y J d ⊕ s.Slots e g f y' J d => Classical.propDecidable (a=b)) =
      (fun a b => instDecidableEqSum a b) := Subsingleton.elim _ _
  rw [← adj]
  exact Branch.Fit.pair F (labelsAt (p:=p) e g) (onTops (p:=p) e g)
    (s.memory e g (f+y)) (s.memory e g (f+y')) (s.raised e g P f)
    (s.expanded e g P (f+y) π) (s.expanded e g P (f+y') π) φ
    (s.motion e g) s.axis P (forward p e g) s.nz π (s.recovered e g (f+y) large big dst)
    (s.recovered e g (f+y') large big dst') w unit (s.suspended e g P f large big src)
    (s.expanded_recovery e g P (f+y) π large big dst) (s.expanded_recovery e g P (f+y') π large big dst')
    (s.pivot e g P) (room B).1 (s.plain e g f y) (s.plain e g f y')
    (s.solo_source e g P f) (s.many_shifted e g P f π y) (s.many_shifted e g P f π y')
    Y Y' hy hy' cy cy'


/-! The constants below are chosen at depth one **before** selecting
the two walk lengths. They are unchanged when either length varies. -/
namespace Cost
open Branch.PlanCost

abbrev lifted (p : B.Stationary) := Extra.letters (suspension p 1 1)

def slope (p : B.Stationary) (j d : ℕ) :=
  2 * (demand (directions B) (local₄ ν) 1 + limit (lifted p) j d (local₅ ν) + 1)

def spread (p : B.Stationary) (j d : ℕ) := Branch.PlanCost.degree (directions B) (lifted p) j d

def filling (p : B.Stationary) (j d u : ℕ) :=
  funds (directions B) (lifted p) j d (local₄ ν) (local₅ ν) u

def sites (p : B.Stationary) (j d : ℕ) := seats (directions B) (lifted p) j d

omit [NeZero e] [NeZero g] [Fintype (p.Labels e g)] [∀ i, Nonempty (Letters B i)]
  [Fintype (Tops p × H p e g)] [∀ i, Fintype (B.model.Letter i)] in
theorem same_letters : Extra.letters (suspension p e g) = lifted p := by
  have f : (Extra.letters (suspension p e g)).seed = (lifted p).seed := by
    funext i
    cases i <;> rfl
  exact congrArg (fun a => Recovery.Letters.mk (Extra.Alphabet (directions B)
    (B.model.Letter last)) a) f

omit [NeZero e] [NeZero g] [Fintype (p.Labels e g)] [∀ i, Nonempty (Letters B i)]
  [Fintype (Tops p × H p e g)] in
theorem constant (P : ∀ L : Recovery.Letters (Option (Fin 4)),
    [∀ i, Fintype (L.Letter i)] → ℕ) :
    P (Extra.letters (suspension p e g)) = P (lifted p) := by
  have move (L L' : Recovery.Letters (Option (Fin 4)))
      [h₁ : ∀ i, Fintype (L.Letter i)] [h₂ : ∀ i, Fintype (L'.Letter i)]
      (h : L = L') : P L = P L' := by
    subst L'
    rw [Subsingleton.elim h₁ h₂]
  exact move (Extra.letters (suspension p e g)) (lifted p) (same_letters (p:=p) e g)

omit [NeZero e] [NeZero g] [Fintype (p.Labels e g)] [∀ i, Nonempty (Letters B i)]
  [Fintype (Tops p × H p e g)] in
theorem area (j d u R : ℕ) :
    work e g p j d u R = sites p j d * (u * (2*R+1)) := by
  unfold work Branch.total sites
  exact congrArg (fun v : ℕ => v * (u * (2*R+1)))
    (constant (p:=p) e g (fun Q _ => seats (directions B) Q j d))

variable [Fintype (Fixed p)] [Fintype (H p e g)]

omit [∀ i, Nonempty (Letters B i)] [Fintype (Tops p × H p e g)] [∀ i, Fintype (B.model.Letter i)] in
theorem orders : Fintype.card (p.Labels e g) = Fintype.card (Fixed p) * Fintype.card (H p e g) :=
  (Fintype.card_congr (split p e g)).trans (Fintype.card_prod _ _)

omit [∀ i, Nonempty (Letters B i)] [Fintype (Tops p × H p e g)] in
/-- The fixed part is charged to the area budget, and the moving
part alone suffices for the recovery lower bound. -/
theorem enough {j b : ℕ} (lo : slope p j d * R ≤ Fintype.card (H p e g))
    (hi : Fintype.card (H p e g) ≤ b * (2*R+1))
    (deg : spread p j d ≤ D) (fee : filling p j d (Fintype.card (Fixed p)*b) ≤ C) :
    Enough (p:=p) e g j d D C R (Fintype.card (Fixed p)*b) := by
  have l := lo.trans ((Nat.le_mul_of_pos_left _ (Fintype.card_pos (α:=Fixed p))).trans
    (orders (p:=p) e g).ge)
  have h : Fintype.card (p.Labels e g) ≤ (Fintype.card (Fixed p)*b) * (2*R+1) := by
    rw [orders,mul_assoc]
    exact Nat.mul_le_mul_left _ hi
  have lo₀ (x y n m : ℕ) (h : 2*(x+y+1)*m ≤ n) : x*(2*m) ≤ n ∧ y*(2*m) ≤ n := by
    rw [mul_comm 2,mul_assoc] at h
    exact ⟨(Nat.mul_le_mul_right _ (by omega : x ≤ x+y+1)).trans h,
      (Nat.mul_le_mul_right _ (by omega : y ≤ x+y+1)).trans h⟩
  unfold slope at l
  obtain ⟨q₁,q₂⟩ := lo₀ _ _ _ _ l
  refine ⟨by simp,q₁,?_,h,h,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ (constant (p:=p) e g
      (fun Q _ => limit Q j d (local₅ ν))).le).trans q₂
  · unfold spread at deg
    exact (constant (p:=p) e g (fun Q _ => Branch.PlanCost.degree (directions B) Q j d)).le.trans deg
  unfold filling at fee
  exact (constant (p:=p) e g (fun Q _ =>
    funds (directions B) Q j d (local₄ ν) (local₅ ν) (Fintype.card (Fixed p)*b))).le.trans fee

end Cost


/-! Full translated lists, including the unshifted test at the identity. -/
open Scalar

abbrev Copies (p : B.Stationary) (A : Type) := Fixed p × Multiplicative A

def copyAction (p : B.Stationary) (A : Type) [AddGroup A] :
    p.Labels e g →* Copies p A := (reduce p e g).prod 1

def original (p : B.Stationary) {A : Type} (i : A) : Copies p A := (1,Multiplicative.ofAdd i)

variable {A : Type} [AddGroup A]

omit [Algebra Bit K] [Finite K] [Fintype (Tops p × H p e g)] in
theorem orbit (I : Finset (Fin 4)) (v : A → Tops p → K)
    (m : Fin 4 → ℕ)
    (ok : ∀ i, diagonal I (fun z => v i z.1) ∈ space (s.upper e g) m 2) :
    ∃ Y : Copies p A → space (s.upper e g) m 2,
      (∀ i, (Y (original p i)).val = diagonal I (fun z => v i z.1)) ∧
      (∀ a j, (s.motion e g).act m 2 a (Y j) = Y (copyAction e g p A a * j)) ∧
      (∀ j, δ (Y j).val = 0) := by
  choose y b t c using fun i => s.then_orbit e g I (v i) (ok i)
  refine ⟨fun j => y j.2.toAdd j.1,fun i => b i,?_,fun j => c j.2.toAdd j.1⟩
  intro a j
  rw [t]
  have l : copyAction e g p A a * j = (reduce p e g a * j.1,j.2) :=
    Prod.ext rfl (one_mul _)
  rw [l]

def weight (r : ℕ) : Fin 4 → ℕ := fun _ => 2*r

section Degrees
omit [Algebra Bit K] [Finite K] [∀ i, Fintype (B.model.Letter i)] [Fintype (p.Labels e g)]
  [∀ i, Nonempty (Letters B i)] [Fintype (Tops p × H p e g)]

theorem scalar_degrees (r : ℕ) :
    levels B (weight r) = (s.upper e g).scalar r := by
  funext i
  change 2*r * Grid.Jets.unitDegree B (keep i) = 2*r * (s.r i).grade
  rw [s.grades]

theorem ordinary_degrees (I : Finset (Fin 4)) :
    levels B (Book.base (2^ν) I) = (s.upper e g).degree (2^ν) I 0 := by
  funext i
  change Book.base (2^ν) I i * Grid.Jets.unitDegree B (keep i) =
    (Book.base (2^ν) I i + 2*0) * (s.r i).grade
  rw [s.grades,mul_zero,add_zero]

theorem opposite_degrees (I : Finset (Fin 4)) :
    levels B (Book.start (2^ν) I) = (s.upper e g).mirror (2^ν) I 0 := by
  funext i
  change Book.start (2^ν) I i * Grid.Jets.unitDegree B (keep i) =
    (Book.start (2^ν) I i + 2*0) * (s.r i).grade
  rw [s.grades,mul_zero,add_zero]

end Degrees

variable [Fintype (Fixed p)]

def covers : s.ground.Above (s.upper e g) := by
  have q := above p e g s.marks
  have v : base p e g s.marks = s.ground := by
    unfold base ground
    rw [same_residue p e g]
  rw [v] at q
  exact q

variable (large : 18 ≤ ν) (I : Finset (Fin 4))

abbrev Tests := ((s.scale large).list I).Pairs

structure Catalogue where
  Y : Copies p (s.Tests large I) → space (s.upper e g) (levels B (Book.base (2^ν) I)) 2
  V : Copies p (s.Tests large I) → space (s.upper e g) (levels B (Book.start (2^ν) I)) 2
  evalY : ∀ i, (Y (original p i)).val = Scalar.Cube.left (s.scale large) i
  evalV : ∀ i, (V (original p i)).val = Scalar.Cube.second (s.scale large) i
  permY : ∀ a j, (s.motion e g).act _ 2 a (Y j) =
    Y (copyAction e g p (s.Tests large I) a * j)
  permV : ∀ a j, (s.motion e g).act _ 2 a (V j) =
    V (copyAction e g p (s.Tests large I) a * j)
  closedY : ∀ j, δ (Y j).val = 0
  closedV : ∀ j, δ (V j).val = 0

omit [Algebra Bit K] [Finite K] [Fintype (Tops p × H p e g)] in
theorem catalogue (two : I.card = 2) : Nonempty (s.Catalogue e g large I) := by
  have c : (Iᶜ).card = 2 := by rw [Finset.card_compl,two,Fintype.card_fin]
  obtain ⟨Y,b,t,q⟩ := s.orbit e g I (fun a : s.Tests large I => a.1.val)
    (levels B (Book.base (2^ν) I)) (by
      rw [s.ordinary_degrees e g]
      intro i
      have a := Scalar.Cube.left_mem (s.covers e g) (s.scale large) i
      rw [two] at a
      exact a)
  obtain ⟨V,b',t',q'⟩ := s.orbit e g Iᶜ (fun a : s.Tests large I => a.2.val)
    (levels B (Book.start (2^ν) I)) (by
      rw [s.opposite_degrees e g]
      intro i
      have a := Scalar.Cube.second_mem (s.covers e g) (s.scale large) s.checked_base i
      rw [c] at a
      exact a)
  exact ⟨⟨Y,V,b,b',t,t',q,q'⟩⟩


/-! Exact representatives of the sections on the physical positions.
Only the degree-zero step uses the equivalence between closed
cochains and scalar words. -/

abbrev Sections (r : ℕ) := Scalar.Space (s.upper e g).sheet r

def sectionIn (r : ℕ) :
    s.Sections e g r →ₗ[Bit] space (s.upper e g) (levels B (weight r)) 0 where
  toFun x := ⟨diagonal ∅ x.val,by
    rw [s.scalar_degrees e g]
    exact (liftSection (s.upper e g) r x).property⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext
    (map_smul ((diagonal (∅ : Finset (Fin 4)) (T:=Tops p × H p e g)
      (K:=K)).restrictScalars Bit) a x.val)

section Scalars
omit [Finite K] [Fintype (Tops p × H p e g)] [Fintype (Fixed p)] [∀ i, Nonempty (Letters B i)]

theorem scalar_closed {r : ℕ} (x : s.Sections e g r) :
    Branch.cob (s.upper e g) (levels B (weight r)) 0 (s.sectionIn e g r x) = 0 :=
  Subtype.ext (closed _ _)

theorem to_scalar {r : ℕ} (x : space (s.upper e g) (levels B (weight r)) 0)
    (hx : Branch.cob (s.upper e g) (levels B (weight r)) 0 x = 0) :
    ∃ f : s.Sections e g r, s.sectionIn e g r f = x := by
  have b : δ x.val = 0 := congrArg Subtype.val hx
  obtain ⟨w,hw,e₁⟩ := (degree_zero x.val).mp ⟨x.property,b⟩
  rw [s.scalar_degrees e g] at hw
  exact ⟨⟨_,hw⟩,Subtype.ext e₁⟩

end Scalars

variable (r : ℕ) (Y : J → space (s.upper e g) (levels B y) 2)

def sent : s.Sections e g r →ₗ[Bit] Word (s.Slots e g (weight r) y J d) :=
  let z := LinearEquiv.ofBijective (s.fields e g (weight r) y J d F)
    (Branch.hits F (labelsAt (p:=p) e g) (s.memory e g (weight r+y)) (s.plain e g (weight r) y) J 2)
  z.symm.toLinearMap.comp (((Motion.place Y (levels B (weight r)) 0).restrictScalars Bit).comp
    (s.sectionIn e g r))

section Placement
omit [Finite K] [Fintype (Tops p × H p e g)] [Fintype (Fixed p)] [Group J] [Fintype J] [DecidableEq J]

theorem at_fields (x : s.Sections e g r) :
    s.fields e g (weight r) y J d F (s.sent e g F y r Y x) =
      Motion.place Y (levels B (weight r)) 0 (s.sectionIn e g r x) :=
  (LinearEquiv.ofBijective (s.fields e g (weight r) y J d F)
    (Branch.hits F (labelsAt (p:=p) e g) (s.memory e g (weight r+y)) (s.plain e g (weight r) y) J 2)).apply_symm_apply _

theorem at_word (x : s.Sections e g r) (j : J) :
    (s.fields e g (weight r) y J d F (s.sent e g F y r Y x) j).val =
      mult x.val (Y j).val := by
  rw [s.at_fields]
  exact scalar_cup (b:=s.upper e g) (m:=levels B y) x.val (Y j).val (Y j).property.1



theorem represents (x : s.Sections e g r) (z : Word (s.Slots e g (weight r) y J d)) :
    Branch.ClassOf Y (s.fields e g (weight r) y J d F z) (s.sectionIn e g r x) ↔
      z + s.sent e g F y r Y x ∈ s.Period e g (weight r) y J d F := by
  let T := s.fields e g (weight r) y J d F
  let u := s.sent e g F y r Y x
  have h : z + u ∈ s.Period e g (weight r) y J d F ↔
      T (z+u) ∈ LinearMap.range (Branch.listCob J (s.upper e g)
        (levels B (weight r) + levels B y) 1) :=
    Branch.decode_shifts F (labelsAt (p:=p) e g) (s.memory e g (weight r+y))
      (s.plain e g (weight r) y) (r:=1) (z+u)
  rw [h,map_add]
  change Branch.ClassOf Y (T z) (s.sectionIn e g r x) ↔
    T z + T u ∈ LinearMap.range (Branch.listCob J (s.upper e g) (levels B (weight r) + levels B y) 1)
  have eq : T u = _ := s.at_fields e g F y r Y x
  have self : T u + T u = 0 := by rw [← map_add,twiceWord,map_zero]
  rw [Branch.ClassOf,← eq]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w,?_⟩
    rw [hw,add_comm (T u),add_assoc,self,add_zero]
  rintro ⟨w,hw⟩
  exact ⟨w,by rw [hw,add_comm (T u),add_assoc,self,add_zero]⟩

end Placement


abbrev Index := Copies p (s.Tests large I)
abbrev First (d : ℕ) := s.Slots e g (weight r) (Book.base (2^ν) I) (s.Index large I) d
abbrev Last (d : ℕ) := s.Slots e g (weight r) (Book.start (2^ν) I) (s.Index large I) d

abbrev firstPeriod :=
  s.Period e g (weight r) (Book.base (2^ν) I) (s.Index large I) d F
abbrev lastPeriod :=
  s.Period e g (weight r) (Book.start (2^ν) I) (s.Index large I) d F

namespace Catalogue
variable {s e g large I} (a : s.Catalogue e g large I)

def primal (r : ℕ) := s.sent e g F (Book.base (2^ν) I) r a.Y
def dual (r : ℕ) := s.sent e g F (Book.start (2^ν) I) r a.V

variable [Fintype (s.Tests large I)]

open Clock.Triangle

include P φ in
/-- The source and product registers use one cost, one correction
radius and the same full list. -/
theorem eight (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (w : Enough (p:=p) e g (Fintype.card (s.Index large I)) d D C R u) (unit : φ 1 = 1) :
    ∃ (l : ℕ) (c : WordBlock (s.First e g (d:=d) large I 8 ⊕ s.Last e g (d:=d) large I 8) (Fin l) D C R),
      c.Available (WordBlock.charge D D) (work e g p (Fintype.card (s.Index large I)) d u R) ∧
      (∀ z z', both z z' ∈ c.code.words ↔ ∃ x : s.Sections e g 8,
        z + a.primal F 8 x ∈ s.firstPeriod e g F large I 8 ∧
        z' + a.dual F 8 x ∈ s.lastPeriod e g F large I 8) ∧
      (∀ z z', both z z' ∈ c.code.shifts ↔
        z ∈ s.firstPeriod e g F large I 8 ∧ z' ∈ s.lastPeriod e g F large I 8) := by
  obtain ⟨l,c,ok,b,h⟩ := s.installed_two e g (copyAction e g p (s.Tests large I)) F φ P
    (weight 8) (Book.base (2^ν) I) (Book.start (2^ν) I) large big w unit
    (sections (j:=8) large (by decide) (by decide))
    (by rw [add_comm]; exact memories (j:=8) large (by decide) I)
    (by rw [add_comm]; exact mirrors (j:=8) large (by decide) I)
    a.Y a.V a.permY a.permV a.closedY a.closedV
  refine ⟨l,c,ok,?_,h⟩
  intro z z'
  rw [b]
  constructor
  · rintro ⟨x,hx,c₁,c₂⟩
    obtain ⟨f,rfl⟩ := s.to_scalar e g x hx
    exact ⟨f,(s.represents e g F (Book.base (2^ν) I) 8 a.Y f z).mp c₁,
      (s.represents e g F (Book.start (2^ν) I) 8 a.V f z').mp c₂⟩
  rintro ⟨f,c₁,c₂⟩
  exact ⟨_,s.scalar_closed e g f,(s.represents e g F (Book.base (2^ν) I) 8 a.Y f z).mpr c₁,
    (s.represents e g F (Book.start (2^ν) I) 8 a.V f z').mpr c₂⟩


include P φ in
theorem sixteen (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (w : Enough (p:=p) e g (Fintype.card (s.Index large I)) d D C R u) (unit : φ 1 = 1) :
    ∃ (l : ℕ) (c : WordBlock (s.Last e g (d:=d) large I 16) (Fin l) D C R),
      c.Available (WordBlock.charge D D) (work e g p (Fintype.card (s.Index large I)) d u R) ∧
      (∀ z, z ∈ c.code.words ↔ ∃ x : s.Sections e g 16,
        z + a.dual F 16 x ∈ s.lastPeriod e g F large I 16) ∧
      c.code.shifts = s.lastPeriod e g F large I 16 := by
  obtain ⟨l,c,ok,b,h⟩ := s.installed_one e g (copyAction e g p (s.Tests large I)) F φ P
    (weight 16) (Book.start (2^ν) I) large big w unit
    (sections (j:=16) large (by decide) (by decide))
    (by rw [add_comm]; exact mirrors (j:=16) large (by decide) I)
    a.V a.permV a.closedV
  refine ⟨l,c,ok,?_,h⟩
  intro z
  rw [b]
  constructor
  · rintro ⟨x,hx,c₀⟩
    obtain ⟨f,rfl⟩ := s.to_scalar e g x hx
    exact ⟨f,(s.represents e g F (Book.start (2^ν) I) 16 a.V f z).mp c₀⟩
  rintro ⟨f,c₀⟩
  exact ⟨_,s.scalar_closed e g f,(s.represents e g F (Book.start (2^ν) I) 16 a.V f z).mpr c₀⟩

end Catalogue

end FTQC.Walking.Setting
end
end
