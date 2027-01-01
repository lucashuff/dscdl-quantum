module

public import FTQCParallel.Private

/-! # A worst-case depth obstruction at every online horizon

Keep a single nonzero refinement of the prefix. No controller sees the
private indices. An extension is counted from the unchanged predecoder
matrix of that refinement. -/
@[expose] public section
noncomputable section
namespace FTQC.Flagship.Converse.Online

open Matrix
open scoped Classical BigOperators Kronecker ComplexConjugate

variable {l n t d C r : ℕ} {Z Y : Type} {row : Row}
abbrev Live (n l : ℕ) := Op (Bits n × Unit) (Bits l)

/-- A fine noiseless physical path with t actual calls to a layer.
The accumulated operator maps the original logical input to the whole
installation. The path stores the reported answer and the private index. -/
inductive Walk : Program (Fin n) Z → Live n l → Z → Live n l → ℕ → Prop
  | done (z : Z) (A : Live n l) : Walk (.done z) A z A 0
  | ask {u : Layer (Fin n)} {next : Report u.observe → Program (Fin n) Z}
      {A B : Live n l} {z : Z} {t : ℕ} (w : Report u.observe)
      (i : (u.actual (clean n)).priv w)
      (tail : Walk (next w) ((u.actual (clean n)).K w i * A) z B t) :
      Walk (.ask u next) A z B (t+1)

variable {π : Program (Fin n) Z} {A B D : Live n l} {z : Z}

theorem Walk.bound (h : Walk π A z B t) : t ≤ π.depth := by
  induction h with
  | done => exact le_rfl
  | @ask u next _ _ _ _ w i _ ih =>
    exact Nat.succ_le_succ (ih.trans (Finset.le_sup (f:=fun v => (next v).depth)
      (Finset.mem_univ w)))

theorem Walk.thenRun (h : Walk π A z B t) {k : Z → Program (Fin n) Y} {y : Y}
    (g : Walk (k z) B y D d) : Walk (π.bind k) A y D (t+d) := by
  induction h with
  | done => simpa only [Program.bind,Nat.zero_add] using g
  | ask w i _ ih =>
    rw [Program.bind,Nat.succ_add]
    exact .ask w i (ih g)

theorem Walk.endLegal (h : Walk π A z B t) (k : Z → Program (Fin n) Y)
    {P : Layer (Fin n) → Prop} (ok : (π.bind k).Every P) : (k z).Every P := by
  induction h with
  | done => exact ok
  | ask w i _ ih => exact ih (ok.2 w)

theorem Walk.operator [Fintype Z] (h : Walk π A z B t) (past : Past (Fin n)) :
    ∃ i, B = (π.execute (quiet n) past).K z i * A := by
  induction h generalizing past with
  | done z A =>
    refine ⟨(),?_⟩
    change A = (if z = z then (1 : Mat (Bits n × Unit)) else 0) * A
    rw [ite_eq_left rfl,Matrix.one_mul]
  | @ask u next A B z t w i _ ih =>
    obtain ⟨j,e⟩ := ih (⟨u,w⟩ :: past)
    refine ⟨⟨w,i,j⟩,?_⟩
    rw [e,← Matrix.mul_assoc]
    rfl

theorem keep (π : Program (Fin n) Z) (nz : A ≠ 0) :
    ∃ z B t, Walk π A z B t ∧ B ≠ 0 := by
  induction π generalizing A with
  | done z => exact ⟨z,A,0,.done _ _,nz⟩
  | ask u next ih =>
    let I := u.actual (clean n)
    have live : ∃ w i, I.K w i * A ≠ 0 := by
      by_contra! none
      apply nz
      calc
        A = (∑ w, ∑ i, (I.K w i)ᴴ * I.K w i) * A := by rw [I.tp,Matrix.one_mul]
        _ = 0 := by simp only [Matrix.sum_mul,Matrix.mul_assoc,none,Matrix.mul_zero,Finset.sum_const_zero]
    obtain ⟨w,i,e⟩ := live
    obtain ⟨z,B,t,h,b⟩ := ih w e
    exact ⟨z,B,t+1,.ask w i h,b⟩

variable {m : Installation l n} {h : ℕ}

theorem Walk.encode (h : Walk π A z B t) (bd : m.graph.bounded C)
    (hw : π.Every (Layer.physical row m.graph)) (cost : t ≤ d) :
    ∃ c : Code n C d, B = (decode row bd d c ⊗ₖ (1 : Mat Unit)) * A := by
  induction h generalizing d with
  | done =>
    refine ⟨fun _ => none,?_⟩
    rw [silent,one_kronecker_one,Matrix.one_mul]
  | @ask u next A B z t w i _ ih =>
    cases d with
    | zero => omega
    | succ d =>
      rcases i with ⟨b,c⟩
      have k : (u.actual (clean n)).K w (b,c) = branch u w b ⊗ₖ (1 : Mat Unit) := by
        rw [Layer.actual_eq]
        change _ * ((1 : Mat (Bits n × Unit)) * _) = _
        rw [Matrix.one_mul,← mul_kronecker_mul,Matrix.one_mul]; rfl
      obtain ⟨rest,e⟩ := ih (hw.2 w) (Nat.le_of_succ_le_succ cost)
      refine ⟨Fin.cons (some (description bd u w b)) rest,?_⟩
      rw [e,k,← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,decode]
      simp [symbol_ok bd hw.1]

theorem start_live (m : Installation l n) : pre m ≠ 0 := by
  have hi : (m.input ⊗ₖ (1 : Mat Unit))ᴴ * (m.input ⊗ₖ (1 : Mat Unit)) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, m.input_iso, conjTranspose_one,
      Matrix.one_mul, one_kronecker_one]
  have e : (pre m)ᴴ * pre m = 1 := by
    unfold pre
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ _ (attach _ ()),hi,Matrix.one_mul]
    exact wire_isometry (fun _ _ h => congrArg Prod.fst h)
  intro bad
  rw [bad,Matrix.mul_zero] at e
  exact zero_ne_one e

theorem post_live (m : Installation l n) (ne : A ≠ 0) : ∃ j, post m j * A ≠ 0 := by
  by_contra! hz
  let T := wire m.splitPorts * ((attach (Bits n) ())ᴴ * A)
  have k (w : Bits m.work) : (attach (Bits m.k) w)ᴴ * T = 0 := by
    let H := (attach (Bits m.k) w)ᴴ * T
    have v (j : m.decoder.index) : m.decoder.K j * H = 0 := by
      simpa only [post,Matrix.mul_assoc] using hz (j,w)
    change H = 0
    calc
      H = (∑ j, (m.decoder.K j)ᴴ * m.decoder.K j) * H := by rw [m.decoder.tp,Matrix.one_mul]
      _ = 0 := by simp only [Matrix.sum_mul,Matrix.mul_assoc,v,Matrix.mul_zero,Finset.sum_const_zero]
  have zero : T = 0 := by
    ext ⟨i,w⟩ x
    exact (attach_contract T w i x).symm.trans (congrArg (fun X => X i x) (k w))
  have a : (attach (Bits n) ())ᴴ * A = 0 := by
    have e := congrArg (fun X => (wire m.splitPorts)ᴴ * X) zero
    dsimp only [T] at e
    rwa [← Matrix.mul_assoc,wire_isometry m.splitPorts.injective,Matrix.one_mul,Matrix.mul_zero] at e
  apply ne
  ext ⟨i,w⟩ x
  cases w
  exact (attach_contract A () i x).symm.trans (congrArg (fun X => X i x) a)

def circuit : List (Request l) → Program (Fin l) Unit
  | [] => .done ()
  | u::us => .ask u.layer fun _ => circuit us

def history : List (Request l) → Past (Fin l)
  | [] => []
  | u::us => ⟨u.layer,0⟩ :: history us

def target : List (Request l) → Mat (Bits l)
  | [] => 1
  | u::us => target us * gatesOp u.ops

def Good (row : Row) (us : List (Request l)) := ∀ u ∈ us, u.layer.logical row

/-- Correctness of the same online transducer only on noiseless unitary lists.
Every shorter list is itself among the tests. -/
def Exact (m : Installation l n) (row : Row) : Prop :=
  ∀ us, Good row us →
    (m.strategy.compile m.strategy.start (circuit us)).Every (Layer.physical row m.graph) ∧
    m.CorrectAt (history us) (clean n) (quiet n) Unit

theorem of_simulates {a : ℕ} (q : m.Simulates row C a) : Exact m row := by
  intro us ok
  have leg : (circuit us).Every (Layer.logical row) := by
    induction us with
    | nil => trivial
    | cons u us ih =>
      exact ⟨ok u (by simp),fun _ => ih (fun v e => ok v (List.mem_cons_of_mem _ e))⟩
  have path : (circuit us).Reaches (history us) := by
    clear leg ok
    induction us with
    | nil => exact .stop _
    | cons u us ih => exact .step _ _ _ _ ih
  obtain ⟨hw,_,cut⟩ := q.2 _ leg
  exact ⟨hw,cut _ path 0 (by simp) Unit Unit (clean n) (quiet n)⟩

theorem depth_eq (us : List (Request l)) : (circuit us).depth = us.length := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [circuit,Program.depth,List.length_cons,ih]
    congr 1
    exact le_antisymm (Finset.sup_le (fun _ _ => le_rfl))
      (Finset.le_sup (f:=fun _ : Report u.layer.observe => us.length) (Finset.mem_univ 0))

def play (s : Strategy (Fin l) (Fin n)) : s.State → List (Request l) → Program (Fin n) s.State
  | a, [] => .done a
  | a, u::us => (s.step a u.layer).bind fun x => play s x.2 us

variable (s : Strategy (Fin l) (Fin n)) (a : s.State) (us vs : List (Request l))

theorem play_append : play s a (us ++ vs) = (play s a us).bind (fun b => play s b vs) := by
  induction us generalizing a with
  | nil => rfl
  | cons u us ih =>
    rw [List.cons_append,play,play,Program.bind_assoc]
    exact congrArg _ (funext fun x => ih x.2)

theorem comp_eq : (play s a us).bind (fun _ => .done ()) = s.compile a (circuit us) := by
  induction us generalizing a with
  | nil => rfl
  | cons u us ih =>
    rw [play,Program.bind_assoc,circuit,Strategy.compile]
    exact congrArg _ (funext fun x => ih x.2)

theorem cut_eq : (play s a us).bind (fun _ => .done true) = s.cutAt a (history us) := by
  induction us generalizing a with
  | nil => rfl
  | cons u us ih =>
    rw [play,Program.bind_assoc,history,Strategy.cutAt]
    congr 1
    funext x
    have e : x.1 = 0 := (Physical.silent 0 x.1).symm.trans (Physical.silent 0 0)
    rw [ite_eq_left e,ih]

theorem target_append : target (us ++ vs) = target vs * target us := by
  induction us with
  | nil => simp [target]
  | cons u us ih => rw [List.cons_append,target,ih,target,Matrix.mul_assoc]

theorem target_iso : target us * (target us)ᴴ = 1 := by
  induction us with
  | nil => simp [target]
  | cons u us ih =>
    have g := mul_eq_one_comm.mp (gates_iso u.ops)
    rw [target,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (gatesOp _),
      g,Matrix.one_mul,ih]

theorem ideal : requested (history us) = act (target us) := by
  induction us with
  | nil => ext ρ x y; simp [history,requested,target,act_apply]
  | cons u us ih =>
    have e : u.layer.ideal.branch 0 = act (gatesOp u.ops) := by
      simpa only [path,requested,LinearMap.id_comp] using test_map u
    apply LinearMap.ext
    intro ρ
    rw [history,requested,LinearMap.comp_apply,ih,e,target,act_mul]

theorem marginal (m : Installation l n)
    (ok : m.CorrectAt (history us) (clean n) (quiet n) Unit) (ρ : Mat (Bits l)) :
    let I := (m.strategy.cutAt m.strategy.start (history us)).execute (quiet n) []
    (∑ i : I.priv true × Ends m, act (decoded m (I.K true i.1) i.2) ρ) =
      act (target us) ρ := by
  have e := DFunLike.congr_fun (strip_ref ok) (act (attach (Bits l) ()) ρ)
  have k : discard Unit (act (attach (Bits l) ()) ρ) = ρ := by
    rw [discard_is_sum,kraus_apply,Fintype.sum_unique,act_mul]
    have iso : (attach (Bits l) ())ᴴ * attach (Bits l) () = 1 :=
      wire_isometry (fun _ _ h => congrArg Prod.fst h)
    simp [iso,act_apply]
  simp only [Installation.physicalMap,LinearMap.comp_apply,k,ideal,before] at e
  rw [Instrument.branch,kraus_apply,map_sum,map_sum] at e
  dsimp only
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [after]
  simp only [decoded,act_mul]

theorem scalar [Fintype Z] (U : Z → Mat (Bits l)) (V : Mat (Bits l))
    (q : ∀ ρ, ∑ z, act (U z) ρ = act V ρ) (z : Z) : ∃ b : ℂ, U z = b • V := by
  have e (i j : Bits l × Bits l) :
      ∑ z, U z i.1 i.2 * star (U z j.1 j.2) = V i.1 i.2 * star (V j.1 j.2) := by
    have a := congrArg (fun A : Mat (Bits l) => A i.1 j.1) (q (Matrix.single i.2 j.2 1))
    simpa only [Matrix.sum_apply,on_unit] using a
  obtain ⟨b,hb⟩ := rank_one (fun z (i : Bits l × Bits l) => U z i.1 i.2)
    (fun i => V i.1 i.2) e z
  exact ⟨b, Matrix.ext (fun x y => hb (x,y))⟩

variable {us vs : List (Request l)} {b c f : m.strategy.State} {u v : Request l} {p q : ℕ}

abbrev Run (m : Installation l n) (us : List (Request l)) :=
  Walk (play m.strategy m.strategy.start us) (pre m)

theorem ray (ex : Exact m row) (ok : Good row us) (run : Run m us b A t) (j : Ends m) :
    ∃ x : ℂ, post m j * A = x • target us := by
  have leg := Walk.thenRun run (k:=fun _ => .done true) (.done true A)
  rw [cut_eq] at leg
  obtain ⟨i,e⟩ := leg.operator []
  rw [e]
  let I := (m.strategy.cutAt m.strategy.start (history us)).execute (quiet n) []
  exact scalar (fun a : I.priv true × Ends m => decoded m (I.K true a.1) a.2)
    (target us) (marginal us m (ex us ok).2) (i,j)

theorem join (ok : Good row us) (hu : u.layer.logical row) : Good row (us ++ [u]) := by
  intro v hv
  rcases List.mem_append.mp hv with e | e
  · exact ok v e
  · rwa [List.mem_singleton.mp e]

theorem extend (run : Run m us b A t) (step : Walk (play m.strategy b vs) A c B p) :
    Run m (us ++ vs) c B (t+p) := by
  unfold Run
  rw [play_append]
  exact run.thenRun step

theorem before_bind {k : Z → Program (Fin n) Y} {P : Layer (Fin n) → Prop}
    (q : (π.bind k).Every P) : π.Every P := by
  induction π with
  | done => trivial
  | ask u next ih => exact ⟨q.1,fun w => ih w (q.2 w)⟩

theorem allowed (ex : Exact m row) (ok : Good row us) (run : Run m us b A t)
    (hu : u.layer.logical row) : (play m.strategy b [u]).Every (Layer.physical row m.graph) := by
  have a := (ex _ (join ok hu)).1
  rw [← comp_eq] at a
  have k := before_bind a
  rw [play_append] at k
  exact run.endLegal _ k

/-- Two different controller states at the end of the call do not give
two different meanings to the same physical continuation on this input. -/
theorem separate (ex : Exact m row) (ok : Good row us) (run : Run m us b A t)
    (hu : u.layer.logical row) (hv : v.layer.logical row)
    (a : Walk (play m.strategy b [u]) A c B p)
    (g : Walk (play m.strategy b [v]) A f B q) (nz : B ≠ 0) :
    ∃ x y : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ x • gatesOp u.ops = y • gatesOp v.ops := by
  obtain ⟨j,e⟩ := post_live m nz
  obtain ⟨x,hx⟩ := ray ex (join ok hu) (extend run a) j
  obtain ⟨y,hy⟩ := ray ex (join ok hv) (extend run g) j
  refine ⟨x,y,fun w => e (by rw [hx,w,zero_smul]),fun w => e (by rw [hy,w,zero_smul]),?_⟩
  have w := congrArg (fun X => X * (target us)ᴴ) (hx.symm.trans hy)
  simp only [target_append,target,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,
    target_iso,Matrix.mul_one] at w
  exact w

/-- Some nonzero refinement finishes within d ticks. There is no
restriction on the returned controller state. -/
def Fast (m : Installation l n) (b : m.strategy.State) (A : Live n l) (d : ℕ)
    (u : Request l) : Prop :=
  ∃ c B p, Walk (play m.strategy b [u]) A c B p ∧ B ≠ 0 ∧ p ≤ d

/-- The count applies separately after *every* fixed refinement, even
when the choice of continuation depends on all previous reports. -/
theorem fast_bound (bd : m.graph.bounded C) (ex : Exact m row) (ok : Good row us)
    (run : Run m us b A t) (room : 2*h ≤ l) (d : ℕ) (hl : 1 ≤ l) :
    (Finset.univ.filter fun σ => Fast m b A d (Matching.ask room σ)).card ≤
      2 ^ (price C * n * d) := by
  let S := Finset.univ.filter fun σ => Fast m b A d (Matching.ask room σ)
  have code (σ : S) : ∃ k : Code n C d,
      let D := (decode row bd d k ⊗ₖ (1 : Mat Unit)) * A
      D ≠ 0 ∧ ∃ c p, Walk (play m.strategy b [Matching.ask room σ.val]) A c D p := by
    obtain ⟨c,B,p,w,nz,cost⟩ := (Finset.mem_filter.mp σ.property).2
    obtain ⟨k,e⟩ := w.encode bd (allowed ex ok run (Matching.legal room σ.val row)) cost
    exact ⟨k,by dsimp only; rw [← e]; exact ⟨nz,c,p,w⟩⟩
  have inj : Function.Injective (fun σ => (code σ).choose) := by
    intro α β he
    have a := (code α).choose_spec
    change (code α).choose = (code β).choose at he
    rw [he] at a
    obtain ⟨_,c,p,w⟩ := a
    obtain ⟨nz,f,q,g⟩ := (code β).choose_spec
    obtain ⟨x,y,hx,_,e⟩ := separate ex ok run (Matching.legal room α.val row)
      (Matching.legal room β.val row) w g nz
    have rep (σ : S) : gatesOp (Matching.ask room σ.val).ops =
        wire (Matching.permute room σ.val (List.finRange h)) :=
      Matching.represents room σ.val _
    rw [rep α,rep β] at e
    apply Subtype.ext
    apply Matching.separates room
    funext z
    by_contra ne
    have k := congrArg (fun M : Mat (Bits l) => M (Matching.permute room α.val (List.finRange h) z) z) e
    simp [wire,ne,hx] at k
  have w := (Fintype.card_le_of_injective _ inj).trans (count _ _ (hl.trans (width m)))
  simpa only [Fintype.card_coe] using w

theorem twice (room : 2*h ≤ l) (σ : Equiv.Perm (Fin h)) :
    gatesOp (Matching.ask room σ).ops * gatesOp (Matching.ask room σ).ops = 1 := by
  let F := Matching.permute room σ
  have fixed (k : Fin l) (away : ∀ i, k ≠ Matching.right room (σ i))
      (is : List (Fin h)) (x : Bits l) : F is x k = x k := by
    induction is generalizing x with
    | nil => rfl
    | cons i is ih =>
      change F is (controller _ _ x) k = x k
      rw [ih]
      simp [controller,away]
  let js := List.finRange h
  have inv : F js ∘ F js = id := by
    funext x k
    by_cases e : ∃ i, k = Matching.right room (σ i)
    · obtain ⟨i,rfl⟩ := e
      have a := fixed (Matching.left room i) (fun _ => Matching.away room _ _) js x
      have e' (y : Bits l) : F js y (Matching.right room (σ i)) =
          y (Matching.right room (σ i)) + y (Matching.left room i) := by
        simp [F,js,Matching.readout _ _ _ (List.nodup_finRange h)]
      rw [Function.comp_apply,e',e',a,add_assoc]
      have k := congrFun (twiceWord x) (Matching.left room i)
      rw [show x (Matching.left room i) + x (Matching.left room i) = 0 from k,add_zero]; rfl
    · push Not at e
      rw [Function.comp_apply,fixed k e,fixed k e]; rfl
  have rep : gatesOp (Matching.ask room σ).ops = wire (F js) := Matching.represents _ _ _
  rw [rep,wire_mul,inv]
  ext i j
  simp [wire,Matrix.one_apply]

theorem not_fast (hl : 32 ≤ l) (bd : m.graph.bounded C) (ex : Exact m row)
    (ok : Good row us) (run : Run m us b A t) :
    ∃ σ, ¬ Fast m b A ((l * digits l - 1) / (10 * price C * n))
      (Matching.ask (by omega : 2*(l/2) ≤ l) σ) := by
  let d := (l * digits l - 1) / (10 * price C * n)
  have room : 2*(l/2) ≤ l := by omega
  by_contra! all
  have cap := fast_bound bd ex ok run room d (by omega)
  have full : (Finset.univ.filter fun σ => Fast m b A d (Matching.ask room σ)) = Finset.univ :=
    Finset.filter_true_of_mem (fun σ _ => all σ)
  rw [full,Finset.card_univ,Fintype.card_perm,Fintype.card_fin] at cap
  have a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((growth hl).trans cap)
  have w : 5 ≤ Nat.log 2 l :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : l ≠ 0)).mpr hl
  have b : l * digits l ≤ 10 * price C * n * d := by
    calc
      _ ≤ (5*(l/4)) * (2*(Nat.log 2 l-2)) :=
        Nat.mul_le_mul (by omega) (by unfold digits; omega)
      _ = 10 * ((Nat.log 2 l-2)*(l/4)) := by ring
      _ ≤ 10 * (price C * n * d) := Nat.mul_le_mul_left _ a
      _ = _ := by ring
  have small : 10 * price C * n * d ≤ l * digits l - 1 := Nat.mul_div_le _ _
  have pos : 0 < l * digits l := Nat.mul_pos (by omega) (Nat.succ_pos _)
  omega

theorem Walk.zero (w : Walk π A z B 0) : B = A := by cases w; rfl

theorem narrow (hl : 1 ≤ l) (ex : Exact m row) (ok : Good row us) (run : Run m us b A t) :
    ∃ u : Request l, u.layer.logical row ∧ gatesOp u.ops * gatesOp u.ops = 1 ∧
      ¬ Fast m b A 0 u := by
  let i : Fin l := ⟨0,hl⟩
  let e : Request l := ⟨[],List.Pairwise.nil⟩
  let a : Request l := ⟨[.had i],by simp⟩
  have he : e.layer.logical row := fun _ hw => by cases hw
  have ha : a.layer.logical row := by
    intro w hw
    have h : w = .had i := List.mem_singleton.mp hw
    subst w
    trivial
  by_cases empty : Fast m b A 0 e
  · refine ⟨a,ha,?_,?_⟩
    · change (1 * hadK i) * (1 * hadK i) = 1
      rw [Matrix.one_mul]
      simpa only [Grouped.had_adjoint] using had_iso i
    intro fast
    obtain ⟨c,B,p,w,nz,hp⟩ := empty
    obtain ⟨f,D,q,g,_,hq⟩ := fast
    obtain rfl := Nat.eq_zero_of_le_zero hp
    obtain rfl := Nat.eq_zero_of_le_zero hq
    rw [w.zero] at nz w
    rw [g.zero] at g
    obtain ⟨x,y,_,hy,hxy⟩ := separate ex ok run he ha w g nz
    change x • (1 : Mat (Bits l)) = y • (1 * hadK i) at hxy
    have ne : (0 : Bits l) ≠ Pi.single i 1 := fun z => by
      have t := congrFun z i
      simp at t
    have val : hadK i (Pi.single i 1) 0 = rootHalf := by
      simp [hadK,pauli,ne,twiceWord,pair]
    have k := congrArg (fun M : Mat (Bits l) => M (Pi.single i 1) 0) hxy
    have hr : rootHalf ≠ 0 := by
      intro z
      have w := rootHalf_sq
      rw [z,mul_zero] at w
      norm_num at w
    simp [ne.symm,val,hy,hr] at k
  · exact ⟨e,he,Matrix.one_mul _,empty⟩

/-- All nonzero refinements of this call from a fixed prefix pay the bound. -/
theorem hard (hl : 1 ≤ l) (bd : m.graph.bounded C) (ex : Exact m row)
    (ok : Good row us) (run : Run m us b A t) :
    ∃ u : Request l, u.layer.logical row ∧ gatesOp u.ops * gatesOp u.ops = 1 ∧
      ∀ c B p, Walk (play m.strategy b [u]) A c B p → B ≠ 0 →
        1 ≤ p ∧ l * digits l ≤ 10 * price C * n * p := by
  by_cases wide : 32 ≤ l
  · obtain ⟨σ,slow⟩ := not_fast wide bd ex ok run
    have room : 2*(l/2) ≤ l := by omega
    refine ⟨Matching.ask room σ,Matching.legal _ _ _,twice _ _,?_⟩
    intro c B p w nz
    have far : (l * digits l - 1) / (10 * price C * n) < p :=
      lt_of_not_ge (fun le => slow ⟨c,B,p,w,nz,le⟩)
    have pn : 0 < n := hl.trans (width m)
    have pc : 0 < price C := by unfold price; omega
    have e := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10 * price C * n)).mp far
    rw [mul_comm p] at e
    exact ⟨Nat.zero_lt_of_lt far,by omega⟩
  obtain ⟨u,hu,inv,slow⟩ := narrow hl ex ok run
  refine ⟨u,hu,inv,?_⟩
  intro c B p w nz
  have hp : 0 < p := lt_of_not_ge (fun le => slow ⟨c,B,p,w,nz,le⟩)
  have a : Nat.log 2 l < 5 := Nat.log_lt_of_lt_pow (by omega : l ≠ 0) (by omega)
  refine ⟨hp,?_⟩
  calc
    _ ≤ n * 10 := Nat.mul_le_mul (width m) (by unfold digits; omega)
    _ = 10 * n := mul_comm _ _
    _ ≤ 10 * price C * n := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by unfold price; omega))
    _ ≤ _ := Nat.le_mul_of_pos_right _ hp

/-- Retain the integer ceiling by charging it separately at each call. -/
def Paid (l n C d t : ℕ) : Prop :=
  d ≤ t ∧ d * (l * digits l) ≤ 10 * price C * n * t ∧
    ∀ B r : ℕ, 1 ≤ r → n ≤ B*l*r → d * stages l r ≤ 10 * price C * B * t

theorem Paid.plus (paid : Paid l n C d t) (hl : 1 ≤ l)
    (a : 1 ≤ p) (w : l * digits l ≤ 10 * price C * n * p) :
    Paid l n C (d+1) (t+p) := by
  refine ⟨Nat.add_le_add paid.1 a,?_,?_⟩
  · rw [Nat.add_mul,one_mul,Nat.mul_add]
    exact Nat.add_le_add paid.2.1 w
  intro B r hr space
  rw [Nat.add_mul,one_mul,Nat.mul_add]
  refine Nat.add_le_add (paid.2.2 B r hr space) ((divUp_le hr).mpr ?_)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < l by omega)
  calc
    _ ≤ _ := w
    _ ≤ 10 * price C * (B*l*r) * p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ space)
    _ = _ := by ring

theorem Paid.mono (paid : Paid l n C d t) (e : t ≤ p) : Paid l n C d p :=
  ⟨paid.1.trans e,paid.2.1.trans (Nat.mul_le_mul_left _ e),
   fun B r hr space => (paid.2.2 B r hr space).trans (Nat.mul_le_mul_left _ e)⟩

theorem compiled (run : Run m us b A t) :
    t ≤ (m.strategy.compile m.strategy.start (circuit us)).depth := by
  rw [← comp_eq]
  exact (Walk.thenRun run (k:=fun _ => .done ()) (.done () A)).bound

/-- A single predetermined list of length d with one nonzero fine path.
The existential choices do not give the online controller any private data. -/
theorem all_depths (hl : 1 ≤ l) (bd : m.graph.bounded C) (ex : Exact m row) (d : ℕ) :
    ∃ us : List (Request l), Good row us ∧ us.length = d ∧
      ∃ b A t, Run m us b A t ∧ A ≠ 0 ∧ Paid l n C d t := by
  induction d with
  | zero =>
    exact ⟨[],by simp [Good],rfl,_,_,0,.done _ _,start_live m,by simp [Paid]⟩
  | succ d ih =>
    obtain ⟨us,ok,len,b,A,t,run,nz,paid⟩ := ih
    obtain ⟨u,hu,_,slow⟩ := hard hl bd ex ok run
    obtain ⟨c,B,p,g,live⟩ := keep (play m.strategy b [u]) nz
    obtain ⟨a,w⟩ := slow c B p g live
    exact ⟨us ++ [u],join ok hu,by simp [len],c,B,t+p,extend run g,live,paid.plus hl a w⟩

/-- Even if each adjacent pair cancels, the first member of every pair
can be forced to pay on the same physical path. -/
theorem identity_pairs (hl : 1 ≤ l) (bd : m.graph.bounded C) (ex : Exact m row) (d : ℕ) :
    ∃ us : List (Request l), Good row us ∧ us.length = 2*d ∧ target us = 1 ∧
      (∃ vs : List (Request l), us = vs.flatMap (fun u => [u,u]) ∧
        ∀ u ∈ vs, gatesOp u.ops * gatesOp u.ops = 1) ∧
      ∃ b A t, Run m us b A t ∧ A ≠ 0 ∧ Paid l n C d t := by
  induction d with
  | zero =>
    exact ⟨[],by simp [Good],rfl,rfl,⟨[],rfl,by simp⟩,_,_,0,.done _ _,start_live m,by simp [Paid]⟩
  | succ d ih =>
    obtain ⟨us,ok,len,cancel,⟨vs,form,inv⟩,b,A,t,run,nz,paid⟩ := ih
    obtain ⟨u,hu,sq,slow⟩ := hard hl bd ex ok run
    obtain ⟨c,B,p,g,live⟩ := keep (play m.strategy b [u]) nz
    obtain ⟨a,w⟩ := slow c B p g live
    obtain ⟨f,D,q,j,ne⟩ := keep (play m.strategy c [u]) live
    refine ⟨us ++ [u] ++ [u],join (join ok hu) hu,by simp [len]; omega,?_,?_,
      f,D,t+p+q,extend (extend run g) j,ne,(paid.plus hl a w).mono (Nat.le_add_right _ _)⟩
    · simp only [target_append,target,Matrix.one_mul,cancel,Matrix.mul_one,sq]
    · refine ⟨vs ++ [u],by simp [form],?_⟩
      intro v hv
      rcases List.mem_append.mp hv with h | h
      · exact inv v h
      · rwa [List.mem_singleton.mp h]

theorem worst_depth (hl : 1 ≤ l) (bd : m.graph.bounded C) (ex : Exact m row) (d : ℕ) :
    ∃ us : List (Request l), Good row us ∧ (circuit us).depth = d ∧
      Paid l n C d (m.strategy.compile m.strategy.start (circuit us)).depth := by
  obtain ⟨us,ok,len,_,_,_,run,_,paid⟩ := all_depths hl bd ex d
  exact ⟨us,ok,(depth_eq us).trans len,paid.mono (compiled run)⟩

/-- One installation for all depths, with the original fault and instrument
guarantees, the single-layer peak and the every-horizon lower bound. -/
theorem optimal_online :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ l r : ℕ, 1 ≤ l → 1 ≤ r →
      ∃ n, 1 ≤ n ∧ l*r ≤ C*n ∧ n ≤ C*l*r ∧
        ∃ m : Installation l n, m.Simulates .cliffordT C (stages l r) ∧
          Joint.Extra m .cliffordT C ∧
          (∃ d, Peak m .cliffordT d ∧ 1 ≤ d ∧
            stages l r ≤ 10*price C*C*d ∧ d ≤ C*2*stages l r) ∧
          ∀ d : ℕ, ∃ us : List (Request l), Good .cliffordT us ∧ (circuit us).depth = d ∧
            Paid l n C d (m.strategy.compile m.strategy.start (circuit us)).depth := by
  obtain ⟨C,pos,all⟩ := optimal_parallel
  refine ⟨C,pos,fun l r hl hr => ?_⟩
  obtain ⟨n,hn,low,high,m,sim,joint,peak⟩ := all l r hl hr
  exact ⟨n,hn,low,high,m,sim,joint,peak,worst_depth hl sim.1 (of_simulates sim)⟩

/-! ## Counting lists with even one short nonzero execution -/

theorem Walk.split {k : Z → Program (Fin n) Y} {y : Y} (w : Walk (π.bind k) A y B t) :
    ∃ z D p q, Walk π A z D p ∧ Walk (k z) D y B q ∧ t = p+q := by
  induction π generalizing A t with
  | done z => exact ⟨z,A,0,t,.done _ _,w,(Nat.zero_add _).symm⟩
  | ask u next ih =>
    rw [Program.bind] at w
    cases w with
    | ask r i tail =>
      obtain ⟨z,D,p,q,h,g,e⟩ := ih r tail
      exact ⟨z,D,p+1,q,.ask r i h,g,by omega⟩

theorem Walk.live (w : Walk π A z B t) (nz : B ≠ 0) : A ≠ 0 := by
  induction w with
  | done => exact nz
  | ask r i _ ih => exact fun e => ih nz (by rw [e,Matrix.mul_zero])

/-- A code for each call, including zero-length calls. The first index
in a nonempty packet is the remaining budget after the first call. -/
def Packet (n C : ℕ) : ℕ → ℕ → Type
  | 0, _ => Unit
  | d+1, t => Σ i : Fin (t+1), Code n C (t-i.val) × Packet n C d i.val

instance packetFinite (n C d t : ℕ) : Finite (Packet n C d t) := by
  induction d generalizing t with
  | zero => rw [Packet]; infer_instance
  | succ d ih =>
    rw [Packet]
    let inst (i : Fin (t+1)) : Finite (Packet n C d i.val) := ih i.val
    infer_instance

theorem packet_bound (hn : 1 ≤ n) (C d t : ℕ) :
    Nat.card (Packet n C d t) ≤ (t+d).choose d * 2^(price C * n * t) := by
  induction d generalizing t with
  | zero =>
    simp only [Packet,Nat.card_eq_fintype_card,Fintype.card_unit,Nat.choose_zero_right,one_mul]
    exact Nat.succ_le_of_lt (by positivity)
  | succ d ih =>
    rw [Packet,Nat.card_sigma,← Nat.add_assoc,← Nat.sum_range_add_choose,
      ← Fin.sum_univ_eq_sum_range,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Nat.card_prod,Nat.card_eq_fintype_card]
    refine (Nat.mul_le_mul (count C _ hn) (ih i.val)).trans ?_
    rw [mul_left_comm,← pow_add,← Nat.mul_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]

abbrev Letter (h : ℕ) := Equiv.Perm (Fin h)
def schedule (room : 2*h ≤ l) (xs : Fin d → Letter h) : List (Request l) :=
  List.ofFn fun i => Matching.ask room (xs i)

/-- The decoder of a mathematical description may examine the fixed
output map at a cut. This is not an operation in the physical execution. -/
def Fits (m : Installation l n) (room : 2*h ≤ l) (us : List (Request l))
    (B : Live n l) (σ : Letter h) : Prop :=
  ∀ j, ∃ x : ℂ, post m j * B = x • target (us ++ [Matching.ask room σ])

def guess (m : Installation l n) (room : 2*h ≤ l) (us : List (Request l))
    (B : Live n l) : Letter h :=
  if e : ∃ σ, Fits m room us B σ then e.choose else 1

theorem guess_eq {room : 2*h ≤ l} {σ : Letter h}
    (nz : B ≠ 0) (fit : Fits m room us B σ) : guess m room us B = σ := by
  have e : ∃ τ, Fits m room us B τ := ⟨σ,fit⟩
  rw [guess,dite_eq_left e]
  obtain ⟨j,ne⟩ := post_live m nz
  obtain ⟨x,hx⟩ := e.choose_spec j
  obtain ⟨y,hy⟩ := fit j
  have nx : x ≠ 0 := fun w => ne (by rw [hx,w,zero_smul])
  have w := congrArg (fun X => X * (target us)ᴴ) (hx.symm.trans hy)
  have rep (τ : Letter h) : gatesOp (Matching.ask room τ).ops =
      wire (Matching.permute room τ (List.finRange h)) := Matching.represents _ _ _
  simp only [target_append,target,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,
    target_iso,Matrix.mul_one,rep] at w
  apply Matching.separates room
  funext z
  by_contra ne'
  have k := congrArg (fun M : Mat (Bits l) => M (Matching.permute room e.choose (List.finRange h) z) z) w
  simp [wire,ne',nx] at k

def unpack (m : Installation l n) (bd : m.graph.bounded C) (row : Row) (room : 2*h ≤ l) :
    ∀ d t, List (Request l) → Live n l → Packet n C d t → Fin d → Letter h
  | 0, _, _, _, _ => Fin.elim0
  | d+1, t, us, A, k =>
    let B := (decode row bd (t-k.1.val) k.2.1 ⊗ₖ (1 : Mat Unit)) * A
    let σ := guess m room us B
    Fin.cons σ (unpack m bd row room d k.1.val (us ++ [Matching.ask room σ]) B k.2.2)

theorem pack (bd : m.graph.bounded C) (ex : Exact m row) (room : 2*h ≤ l)
    (ok : Good row us) (run : Run m us b A p)
    (xs : Fin d → Letter h) (w : Walk (play m.strategy b (schedule room xs)) A c B q)
    (nz : B ≠ 0) (cost : q ≤ t) :
    ∃ k : Packet n C d t, unpack m bd row room d t us A k = xs := by
  induction d generalizing t p q us b A with
  | zero => exact ⟨(),funext fun i => Fin.elim0 i⟩
  | succ d ih =>
    let u := Matching.ask room (xs 0)
    let ys := fun i : Fin d => xs i.succ
    have e : schedule room xs = [u] ++ schedule room ys := by
      rw [schedule,List.ofFn_succ]; rfl
    rw [e,play_append] at w
    obtain ⟨f,D,s,v,g,j,len⟩ := w.split
    have hu : u.layer.logical row := Matching.legal _ _ _
    have ext := extend run g
    have ok' := join ok hu
    have guessD : guess m room us D = xs 0 :=
      guess_eq (j.live nz) (ray ex ok' ext)
    let i : Fin (t+1) := ⟨t-s,by omega⟩
    obtain ⟨code,key⟩ := g.encode bd (allowed ex ok run hu) (show s ≤ t-i.val by dsimp [i]; omega)
    obtain ⟨tail,decoded⟩ := ih ok' ext ys j (show v ≤ i.val by dsimp [i]; omega)
    refine ⟨⟨i,code,tail⟩,?_⟩
    let E := (decode row bd (t-i.val) code ⊗ₖ (1 : Mat Unit)) * A
    change Fin.cons (guess m room us E)
      (unpack m bd row room d i.val (us ++ [Matching.ask room (guess m room us E)]) E tail) = xs
    have eq : E = D := key.symm
    rw [eq,guessD]
    change Fin.cons (xs 0) (unpack m bd row room d i.val (us ++ [u]) D tail) = xs
    rw [decoded]
    funext j
    cases j using Fin.cases <;> simp [ys]

/-- No short nonzero fine path exists outside this exceptional set.
The set counts logical words, irrespective of the number of physical paths. -/
def Cheap (m : Installation l n) (room : 2*h ≤ l) (t : ℕ) (xs : Fin d → Letter h) : Prop :=
  ∃ b A p, Run m (schedule room xs) b A p ∧ A ≠ 0 ∧ p ≤ t

theorem rare_short (hl : 1 ≤ l) (bd : m.graph.bounded C) (ex : Exact m row)
    (room : 2*h ≤ l) (d t : ℕ) :
    (Finset.univ.filter fun xs : Fin d → Letter h => Cheap m room t xs).card ≤
      (t+d).choose d * 2^(price C * n * t) := by
  let S := Finset.univ.filter fun xs : Fin d → Letter h => Cheap m room t xs
  have enc (x : S) : ∃ k : Packet n C d t, unpack m bd row room d t [] (pre m) k = x.val := by
    obtain ⟨b,A,p,w,nz,cost⟩ := (Finset.mem_filter.mp x.property).2
    have init : Run m [] m.strategy.start (pre m) 0 := .done _ _
    exact pack bd ex room (by simp [Good]) init x.val w nz cost
  have inj : Function.Injective (fun x => (enc x).choose) := by
    intro x y e
    apply Subtype.ext
    exact (enc x).choose_spec.symm.trans
      ((congrArg (unpack m bd row room d t [] (pre m)) e).trans (enc y).choose_spec)
  have cap := (Nat.card_le_card_of_injective _ inj).trans (packet_bound (hl.trans (width m)) C d t)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using cap

end FTQC.Flagship.Converse.Online
end
end
