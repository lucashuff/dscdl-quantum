module

public import FTQCParallel.Flagship

/-! # Joint channels at public cuts

The extra output contains the final adversary memory and an arbitrary
finite label of the complete physical past. Private reset inputs must be
traced without turning their old labels into ordinary reads.
-/

@[expose] public section
noncomputable section
namespace FTQC.Joint

open Compiler Matrix
open scoped Classical BigOperators Kronecker

variable {A B C D E T P Q Z : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z]

def Product (J : Op P (A × D)) (F : Process P (C × T)) (G : Process A C) :=
  ∃ M : Channel D T, ∀ x y, F (act J (x ⊗ₖ y)) = G x ⊗ₖ M.run y

omit [Fintype Q] [DecidableEq Q] in
/-- Product tests include every off-diagonal matrix unit. -/
theorem tensors {F G : Process (A × D) Q}
    (h : ∀ x y, F (x ⊗ₖ y) = G (x ⊗ₖ y)) : F = G := by
  refine LinearMap.ext fun ρ => ?_
  rw [matrix_eq_sum_single ρ]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun ⟨i,d⟩ _ => Finset.sum_congr rfl fun ⟨j,e⟩ _ => ?_
  rw [← mul_one (ρ (i,d) (j,e)),← single_kronecker_single,h]

def parallel (G : Process A C) (M : Process D T) : Process (A × D) (C × T) where
  toFun ρ := of fun i j =>
    M (of fun d e => G (ρ.submatrix (·,d) (·,e)) i.1 j.1) i.2 j.2
  map_add' ρ σ := by
    ext ⟨i,d⟩ ⟨j,e⟩
    simp only [of_apply,submatrix_add,Pi.add_apply,map_add,Matrix.add_apply]
    rw [show (of fun r s => G (ρ.submatrix (·,r) (·,s)) i j + G (σ.submatrix (·,r) (·,s)) i j) =
      (of fun r s => G (ρ.submatrix (·,r) (·,s)) i j) +
      (of fun r s => G (σ.submatrix (·,r) (·,s)) i j) from rfl,map_add,Matrix.add_apply]
  map_smul' a ρ := by
    ext ⟨i,d⟩ ⟨j,e⟩
    simp only [of_apply,submatrix_smul,Pi.smul_apply,map_smul,Matrix.smul_apply,RingHom.id_apply]
    rw [show (of fun r s => a • G (ρ.submatrix (·,r) (·,s)) i j) =
      a • (of fun r s => G (ρ.submatrix (·,r) (·,s)) i j) from rfl,map_smul,Matrix.smul_apply]

omit [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] in
theorem parallel_at (G : Process A C) (M : Process D T) (x : Mat A) (y : Mat D) :
    parallel G M (x ⊗ₖ y) = G x ⊗ₖ M y := by
  ext ⟨i,d⟩ ⟨j,e⟩
  have k : (of fun r s => G ((x ⊗ₖ y).submatrix (·,r) (·,s)) i j) = G x i j • y := by
    ext r s
    have u : (x ⊗ₖ y).submatrix (·,r) (·,s) = y r s • x := by
      ext; simp [mul_comm]
    rw [of_apply,u,map_smul]
    simp [mul_comm]
  change M _ d e = _
  rw [k,map_smul]
  rfl

def constant [Nonempty T] : Channel D T :=
  ⟨D,record (fun _ => Classical.arbitrary T) id,
    record_complete (fun _ _ h => congrArg Prod.snd h)⟩

def collect (M : Z → Op E D) (tp : Complete M) (H : Z → Channel E T) :
    Channel D T where
  index := Σ i, (H i).index
  K i := (H i.1).K i.2 * M i.1
  tp := by
    rw [Complete,Fintype.sum_sigma]
    refine Eq.trans ?_ tp
    apply Finset.sum_congr rfl
    intro i _
    exact (H i).tp.on_input (M i)

omit [DecidableEq T] [DecidableEq Z] in
theorem collect_run (M : Z → Op E D) (tp : Complete M) (H : Z → Channel E T) (y : Mat D) :
    (collect M tp H).run y = ∑ i, (H i).run (act (M i) y) := by
  rw [Channel.run,kraus_apply]
  change (∑ i : Σ j, (H j).index, act ((H i.1).K i.2 * M i.1) y) = _
  rw [Fintype.sum_sigma]
  simp only [Channel.run,kraus_apply,act_mul]

omit [Fintype C] [DecidableEq C] [Fintype T] [DecidableEq T] [DecidableEq Z] in
theorem tensor_sum (x : Mat C) (Y : Z → Mat T) :
    x ⊗ₖ (∑ z, Y z) = ∑ z, x ⊗ₖ Y z := by
  ext ⟨i,d⟩ ⟨j,e⟩
  simp only [Matrix.sum_apply,kronecker_apply,Finset.mul_sum]

omit [Fintype C] [DecidableEq C] [DecidableEq Q] [DecidableEq Z] in
/-- At an observed outcome the rest of the circuit may see every
fine read. The extra channel is normalized before any restriction
of the logical input. -/
theorem step [Nonempty T] (I : Instrument P Q Z) (V : Z → Op B A)
    {J : Op P (A × D)} {L : Op Q (B × E)}
    (hin : Jᴴ * J = 1) (hout : Lᴴ * L = 1)
    (ok : Complete V ∧ Independent V)
    (law : ∀ z i, Termwise J L (V z) (I.K z i)) (z : Z)
    (F : I.priv z → Process Q (C × T)) (G : Process B C)
    (tail : ∀ i, Product L (F i) G) :
    Product J (∑ i, (F i).comp (act (I.K z i))) (G.comp (act (V z))) := by
  choose M eq using fun z i => factor (law z i)
  have h := normalize (J':=fun _ _ => L) (fun _ _ => hout) eq (restrict_complete I hin)
    ok.1 ok.2 z
  choose H next using tail
  by_cases ne : V z = 0
  · refine ⟨constant,fun x y => ?_⟩
    rw [LinearMap.comp_apply,LinearMap.sum_apply]
    have zero : act (V z) x = 0 := by simp [ne,act_apply]
    rw [zero,map_zero,zero_kronecker]
    apply Finset.sum_eq_zero
    intro i _
    rw [LinearMap.comp_apply,act_mul,eq,← act_mul,act_tensor,next,zero,map_zero,zero_kronecker]
  refine ⟨collect (M z) (h ne) H,fun x y => ?_⟩
  rw [LinearMap.comp_apply,collect_run,tensor_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply,act_mul,eq,← act_mul,act_tensor,next]


variable [Nonempty T] {I : Type} [Fintype I] [DecidableEq I] {p : ℕ}

def select (z : Z) (F : Past I → Process (Word I × E) (C × T))
    (y : Z) (h : Past I) : Process (Word I × E) (C × T) := if y = z then F h else 0

omit [Fintype C] [DecidableEq C] in
theorem run (π : Program I Z) (noise : Program.Noise I E p) (h : Past I)
    (V : Z → Op B A) {J : Op (Word I × E) (A × D)}
    {U : Type} [Fintype U] [DecidableEq U] {L : Op (Word I × E) (B × U)}
    (hin : Jᴴ * J = 1) (hout : Lᴴ * L = 1) (ok : Complete V ∧ Independent V)
    (law : ∀ z i, Termwise J L (V z) ((π.execute noise h).K z i)) (z : Z)
    (F : Past I → Process (Word I × E) (C × T)) (G : Process B C)
    (tail : ∀ h', Product L (F h') G) :
    Product J (π.runWith noise h (select z F)) (G.comp (act (V z))) := by
  obtain ⟨τ,eq⟩ := π.remember (Q:=C × T) noise h
  rw [eq,follow,Finset.sum_eq_single z]
  · simp only [select,ite_true]
    exact step _ V hin hout ok law z _ G (fun i => tail (τ z i))
  · intro y _ ne
    simp [select,ne]
  simp

omit [Fintype C] [DecidableEq C] in
theorem run_one (π : Program I Unit) (noise : Program.Noise I E p) (h : Past I)
    (V : Op B A) {J : Op (Word I × E) (A × D)}
    {U : Type} [Fintype U] [DecidableEq U] {L : Op (Word I × E) (B × U)}
    (hin : Jᴴ * J = 1) (hout : Lᴴ * L = 1) (iso : Vᴴ * V = 1)
    (law : ∀ z i, Termwise J L V ((π.execute noise h).K z i))
    (F : Past I → Process (Word I × E) (C × T)) (G : Process B C)
    (tail : ∀ h', Product L (F h') G) :
    Product J (π.runWith noise h (fun _ => F)) (G.comp (act V)) := by
  have a := run π noise h (fun _ => V) hin hout (single_isometry iso) law () F G tail
  rwa [show select () F = fun _ => F by funext u t; simp [select]] at a


/-- Inject an arbitrary finite statistic of the physical transcript
into a classical output, leaving the adversary memory untouched. -/
def marked (M : Process A C) (z : T) : Process (A × E) (C × E × T) :=
  (act ((1 : Mat C) ⊗ₖ attach E z)).comp (withRef E M)

omit [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E] in
theorem ref_one (M : Process A C) (x : Mat A) (y : Mat E) :
    withRef E M (x ⊗ₖ y) = M x ⊗ₖ y := by
  ext ⟨i,d⟩ ⟨j,e⟩
  have h : (x ⊗ₖ y).submatrix (·,d) (·,e) = y d e • x := by ext; simp [mul_comm]
  rw [withRef_apply,h,map_smul]
  simp [mul_comm]

omit [Fintype T] [Nonempty T] in
omit [Fintype A] [DecidableEq A] in
theorem mark_at (M : Process A C) (z : T) (x : Mat A) (y : Mat E) :
    marked M z (x ⊗ₖ y) = M x ⊗ₖ act (attach E z) y := by
  rw [marked,LinearMap.comp_apply,ref_one,act_tensor]
  simp [act_apply]

omit [Nonempty T] in
theorem mark_discard (M : Process A C) (z : T) (ρ : Mat (A × E)) :
    discard (E × T) (marked M z ρ) = M (discard E ρ) := by
  suffices (discard (E × T)).comp (marked M z) = M.comp (discard E) from
    DFunLike.congr_fun this ρ
  apply tensors
  intro x y
  have v := trace_kraus (single_isometry (V:=attach E z)
    (wire_isometry (fun _ _ h => congrArg Prod.fst h))).1 y
  simp only [kraus_apply,Fintype.sum_unique] at v
  rw [LinearMap.comp_apply,mark_at,discard_tensor,v,LinearMap.comp_apply,discard_tensor,map_smul]

omit [DecidableEq Z] in
omit [Fintype T] [Nonempty T] in
theorem sum_mark {K : Z → Op C A} (z : T) :
    marked (kraus K) z =
      kraus (fun i => K i ⊗ₖ attach E z) := by
  apply tensors
  intro x y
  rw [mark_at,kraus_apply,kraus_apply]
  simp only [act_tensor]
  ext ⟨i,d,e⟩ ⟨j,f,g⟩
  simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]

variable {l n : ℕ} (m : Installation l n)

def decode (i : m.decoder.index × Bits m.work) : Op (Bits l) (Bits n) :=
  m.decoder.K i.1 * ((attach (Bits m.k) i.2)ᴴ * wire m.splitPorts)

theorem decode_eq : m.output = kraus (decode m) := by
  refine LinearMap.ext fun ρ => ?_
  rw [Installation.output,LinearMap.comp_apply,LinearMap.comp_apply,Channel.run,
    discard_is_sum,kraus_apply (decode m),Fintype.sum_prod_type]
  simp only [decode,kraus_apply,map_sum,act_mul]
  rw [Finset.sum_comm]

theorem settle [Nonempty E] {r cap : ℕ} (hd : m.decoder = m.standardDecoder cap) (small : r ≤ cap)
    (z : T) :
    Product ((m.boundary E).chart r) (marked m.output z) LinearMap.id := by
  let J := (m.boundary E).chart r
  let K i := (decode m i ⊗ₖ attach E z) * J
  have law (ρ) : kraus K ρ = marked m.output z (act J ρ) := by
    rw [decode_eq,sum_mark,kraus_apply,kraus_apply]
    simp only [K,act_mul]
  obtain ⟨H,h⟩ := private_channel K (1 : Mat (Bits l)) (by
    intro ρ
    rw [law,mark_discard]
    have e := prefix_core (m.output.comp (discard E)) (m.output_boundary cap hd)
      (Boundary.enlarge (m.boundary E) small) ρ
    simpa only [LinearMap.comp_apply,LinearMap.id_apply,act_apply,conjTranspose_one,
      Matrix.one_mul,Matrix.mul_one] using e)
  refine ⟨H,fun x y => ?_⟩
  rw [← law,h,kraus_apply,LinearMap.id_apply,Channel.run,kraus_apply,tensor_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [act_tensor]; simp [act_apply]


omit [Fintype C] [DecidableEq C] [DecidableEq Q] in
theorem Product.feed {J : Op P (A × D)} {L : Op Q (B × E)}
    {V : Op B A} (hin : Jᴴ * J = 1) (hout : Lᴴ * L = 1)
    (iso : Vᴴ * V = 1) (H : Channel P Q)
    (law : ∀ i, Termwise J L V (H.K i))
    {F : Process Q (C × T)} {G : Process B C} (tail : Product L F G) :
    Product J (F.comp H.run) (G.comp (act V)) := by
  have h := step H.hidden (fun _ => V) hin hout (single_isometry iso)
    (fun _ i => law i) () (fun _ => F) G (fun _ => tail)
  have eq : (∑ i, F.comp (act (H.hidden.K () i))) = F.comp H.run := by
    ext
    simp only [LinearMap.sum_apply,LinearMap.comp_apply,Channel.run,kraus_apply,map_sum]
    rfl
  rwa [eq] at h

def decoded (m : Installation l n) (path : Past (Fin l))
    (initial : Fault (Fin n) E p) (noise : Program.Noise (Fin n) E p)
    (label : Past (Fin n) → T) : Process (Bits l × E) (Bits l × E × T) :=
  (((m.strategy.cutAt m.strategy.start path).runWith noise []
      (select true fun h => marked m.output (label h))).comp initial.run).comp
        (act (m.input ⊗ₖ (1 : Mat E)))

def PrivateAt (m : Installation l n) (path : Past (Fin l))
    (initial : Fault (Fin n) E p) (noise : Program.Noise (Fin n) E p) : Prop :=
  ∀ (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (label : Past (Fin n) → T),
    ∃ H : Channel E (E × T),
      decoded m path initial noise label = parallel (requested path) H.run

def Extra (m : Installation l n) (row : Row) (C : ℕ) : Prop :=
  ∀ tree : Program (Fin l) Unit, tree.Every (Layer.logical row) →
    ∀ z, tree.Reaches z → ∀ p : ℕ, p * C ≤ n →
      ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E]
        (initial : Fault (Fin n) E p) (noise : Program.Noise (Fin n) E p),
        PrivateAt m z initial noise

/-- Full output including an arbitrary statistic of the ordinary
physical past. The classical control convention is unchanged. -/
def Target (row : Row) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ l r : ℕ, 1 ≤ l → 1 ≤ r →
    ∃ n, 1 ≤ n ∧ l*r ≤ C*n ∧ n ≤ C*l*r ∧
      ∃ m : Installation l n, m.Simulates row C (Flagship.stages l r) ∧ Extra m row C

omit [Nonempty T] in
theorem forget (π : Program I Z) (noise : Program.Noise I E p) (h : Past I) (z : Z)
    (W : Process (Word I) C) (label : Past I → T) (ρ : Mat (Word I × E)) :
    discard (E × T) (π.runWith noise h (select z fun a => marked W (label a)) ρ) =
      W (discard E ((π.execute noise h).branch z ρ)) := by
  obtain ⟨τ,eq⟩ := π.remember (Q:=C × E × T) noise h
  rw [eq,follow,Finset.sum_eq_single z]
  · simp only [select,ite_true,LinearMap.sum_apply,LinearMap.comp_apply,map_sum,mark_discard,
      Instrument.branch,kraus_apply]
  · intro y _ ne
    simp [select,ne]
  simp

omit [Fintype C] [DecidableEq C] [DecidableEq T] [Nonempty T] in
theorem marginal (G : Process A C) (H : Channel D T) (ρ : Mat (A × D)) :
    discard T (parallel G H.run ρ) = G (discard D ρ) := by
  suffices (discard T).comp (parallel G H.run) = G.comp (discard D) from
    DFunLike.congr_fun this ρ
  apply tensors
  intro x y
  rw [LinearMap.comp_apply,parallel_at,discard_tensor,Channel.run,trace_kraus H.tp,
    LinearMap.comp_apply,discard_tensor,map_smul]

theorem PrivateAt.correct [Nonempty E] {path : Past (Fin l)} {initial : Fault (Fin n) E p}
    {noise : Program.Noise (Fin n) E p} (h : PrivateAt m path initial noise) (R : Type) :
    m.CorrectAt path initial noise R := by
  obtain ⟨H,eq⟩ := h Unit (fun _ => ())
  unfold Installation.CorrectAt
  apply congrArg (withRef R)
  ext ρ i j
  have a := marginal (requested path) H ρ
  rw [← eq,decoded,LinearMap.comp_apply,LinearMap.comp_apply,forget] at a
  exact congrArg (fun X => X i j) a


theorem enter [Nonempty E] {r : ℕ} (dist : m.code.Corrects r) (le : p ≤ r)
    (initial : Fault (Fin n) E p)
    {F : Process (Bits n × E) (Bits l × T)} {G : Process (Bits l) (Bits l)}
    (h : Product ((m.boundary E).chart r) F G) :
    ∃ H : Channel E T, (F.comp initial.run).comp (act (m.input ⊗ₖ (1 : Mat E))) =
      parallel G H.run := by
  have hi : (m.input ⊗ₖ (1 : Mat E))ᴴ * (m.input ⊗ₖ (1 : Mat E)) = 1 := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul,m.input_iso,conjTranspose_one,
      Matrix.one_mul,one_kronecker_one]
  obtain ⟨H,k⟩ := Product.feed (V:=1) hi ((m.boundary E).isometry _)
    (by simp) initial.toChannel (fun i => m.initial_raw initial i dist le) h
  refine ⟨H,tensors fun x y => ?_⟩
  rw [parallel_at,LinearMap.comp_apply,k,LinearMap.comp_apply]
  simp [act_apply]

omit [Fintype T] [DecidableEq T] [Nonempty T] in
theorem advance (π : ∀ u : Layer (Fin l), Program (Fin n) (Report u.observe))
    (u : Layer (Fin l)) (z : Report u.observe) (t : Past (Fin l))
    (noise : Program.Noise (Fin n) E p) (past : Past (Fin n))
    (out : Past (Fin n) → Process (Bits n × E) (Bits l × T)) :
    ((Bank.drive π).cutAt () (⟨u,z⟩ :: t)).runWith noise past (select true out) =
    (π u).runWith noise past (select z fun h =>
      ((Bank.drive π).cutAt () t).runWith noise h (select true out)) := by
  erw [Strategy.cutAt.eq_def]
  change (((π u).bind (fun y => .done (y,()))).bind _).runWith _ _ _ = _
  erw [Program.runWith_bind,Program.runWith_bind]
  apply congrArg ((π u).runWith noise past)
  funext y h
  by_cases eq : y = z <;> simp [Program.runWith,select,eq]

variable {g : Bank l n}

/-- One physical program for each logical layer, with a single
interface radius before and after. The continuation may depend on all
ordinary physical reports. -/
def Serves (g : Bank l n) (row : Row) (C depth : ℕ) (radius : ℕ → ℕ)
    (u : Layer (Fin l)) : Prop :=
  ∃ π : Program (Fin n) (Report u.observe),
    π.Every (Layer.physical row g.layout.graph) ∧ π.depth ≤ depth ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (p : ℕ), p*C ≤ n →
    ∀ (noise : Program.Noise (Fin n) E p) (past : Past (Fin n)) (z : Report u.observe)
      (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
      (F : Past (Fin n) → Process (Bits n × E) (Bits l × T)) (G : Process (Bits l) (Bits l)),
    (∀ h, Product ((g.layout.boundary E).chart (radius p)) (F h) G) →
      Product ((g.layout.boundary E).chart (radius p))
        (π.runWith noise past (select z F)) (G.comp (u.ideal.branch z))


/-- Assemble a single online strategy and prove the joint law by
induction over a selected public prefix, including the empty cut. -/
theorem install {row : Row} {C overhead : ℕ} {radius : ℕ → ℕ}
    (bd : g.layout.graph.bounded C) (dist : g.layout.code.Corrects g.cap)
    (sizes : ∀ p : ℕ, p*C ≤ n → p ≤ radius p ∧ radius p ≤ g.cap)
    (steps : ∀ u : Layer (Fin l), u.logical row → Serves g row C (C*overhead) radius u) :
    ∃ m : Installation l n, m.Simulates row C overhead ∧ Extra m row C := by
  choose build hw hc hs using steps
  let π (u : Layer (Fin l)) : Program (Fin n) (Report u.observe) :=
    if h : u.logical row then build u h else .done 0
  have eq (u : Layer (Fin l)) (h : u.logical row) : π u = build u h := by simp [π,h]
  let a := g.attachStrategy π
  have more : Extra a row C := by
    intro tree legal path hz p hp E _ _ _ initial noise T _ _ _ tag
    obtain ⟨le,ok⟩ := sizes p hp
    let out := fun h => marked (E:=E) a.output (tag h)
    have aux : ∀ h, Product ((a.boundary E).chart (radius p))
        (((Bank.drive π).cutAt () path).runWith noise h (select true out)) (requested path) := by
      induction hz with
      | stop =>
        intro h
        erw [Strategy.cutAt.eq_def]; change Product _ (select true out true h) LinearMap.id
        simpa only [select,ite_true,out] using settle (E:=E) a
          (cap:=g.cap) rfl ok (tag h)
      | step u next z t _ ih =>
        intro h
        rw [advance,requested,eq u legal.1]
        exact hs u legal.1 E p hp noise h z (E × T) _ _ (ih (legal.2 z))
    exact enter a (dist.mono ok) le initial (aux [])
  refine ⟨a,⟨bd,?_⟩,more⟩
  intro tree ht
  have each : ∀ state (u : Layer (Fin l)), u.logical row →
      (a.strategy.step state u).Every (Layer.physical row a.graph) ∧
      (a.strategy.step state u).depth ≤ C*overhead := by
    intro state u hu
    change ((π u).bind (fun z => Program.done (z,()))).Every _ ∧
      ((π u).bind (fun z => Program.done (z,()))).depth ≤ _
    rw [eq u hu]
    exact ⟨Program.every_bind (hw u hu) (fun _ => trivial),
      ((build u hu).depth_bind (a:=0) (fun _ => le_rfl)).trans (hc u hu)⟩
  obtain ⟨legal,cost⟩ := a.strategy.compile_cost each ht a.strategy.start
  refine ⟨legal,cost.trans ?_,?_⟩
  · rw [mul_right_comm C overhead]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  intro z reach p hp E R _ _ _ _ _ initial noise
  exact PrivateAt.correct a (more tree ht z reach p hp E initial noise) R

omit [Fintype T] [Nonempty T] in
theorem after_mark (M : Process A B) (W : Process B C) (z : T) :
    marked (E:=E) (W.comp M) z = (withRef (E × T) W).comp (marked M z) := by
  apply tensors
  intro x y
  rw [mark_at,LinearMap.comp_apply,LinearMap.comp_apply,mark_at,ref_one]

omit [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype T] [DecidableEq T] [Fintype Z] [Nonempty T] in
theorem post (π : Program I Z) (noise : Program.Noise I E p) (h : Past I) (z : Z)
    (W : Process (B × T) (C × T)) (F : Past I → Process (Word I × E) (B × T)) (ρ : Mat (Word I × E)) :
    π.runWith noise h (select z (fun a => W.comp (F a))) ρ =
      W (π.runWith noise h (select z F) ρ) := by
  induction π generalizing h ρ with
  | done y => by_cases eq : y = z <;> simp [Program.runWith,select,eq]
  | ask u next ih =>
    simp only [Program.runWith,follow,LinearMap.sum_apply,LinearMap.comp_apply,ih,map_sum]

open Padding

theorem padded {L : ℕ} (e : Fin l ↪ Fin L) (a : Installation L n) {row : Row} {C : ℕ}
    (ok : Extra a row C) :
    Extra (Installation.restrict e a) row C := by
  intro t legal z reach p hp E _ _ _ initial noise T _ _ _ label
  obtain ⟨H,h⟩ := ok (tree e t) (every e legal) (path e z) (reaches e reach)
    p hp E initial noise T label
  refine ⟨H,tensors fun x y => ?_⟩
  have u : (Installation.restrict e a).strategy.cutAt (Installation.restrict e a).strategy.start z =
      a.strategy.cutAt a.strategy.start (path e z) := stopped e a.strategy _ z
  have v : (Installation.restrict e a).output = (release e).run.comp a.output :=
    LinearMap.ext (Installation.restrict_output e a)
  have w := DFunLike.congr_fun h (act (wire (put e)) x ⊗ₖ y)
  simp only [decoded,LinearMap.comp_apply,act_tensor,parallel_at,requested_path] at w
  rw [decoded,LinearMap.comp_apply,LinearMap.comp_apply,u,v,Installation.restrict_input,act_tensor,
    ← act_mul]
  simp_rw [after_mark]
  rw [post,w,ref_one,released,parallel_at]


variable {S : Type} [Fintype S] [DecidableEq S]

omit [DecidableEq P] [Fintype Q] [DecidableEq Q] [DecidableEq Z] in
/-- Rotating an unobserved Kraus index through a rectangular isometry
leaves the complete operation unchanged, including all cross terms. -/
theorem rotate {K : Z → Op Q P} {N : S → Op Q P} {U : Op Z S}
    (hu : Uᴴ * U = 1) (eq : ∀ z, K z = ∑ i, U z i • N i) :
    kraus K = kraus N := by
  have dot (i j : S) : ∑ z, (U z i * star (U z j)) = if i = j then 1 else 0 := by
    simpa only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply,
      mul_comm,eq_comm] using congrArg (fun R : Mat S => R j i) hu
  refine LinearMap.ext fun x => ?_
  have expand (z : Z) : act (K z) x =
      ∑ i, ∑ j, (U z i * star (U z j)) • (N i * x * (N j)ᴴ) := by
    simp only [act_apply,eq,conjTranspose_sum,conjTranspose_smul,
      Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_sum,Matrix.mul_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm (star _) _]
  rw [kraus_apply,kraus_apply]
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,dot,ite_smul,one_smul,zero_smul]
  simp [act_apply]

omit [DecidableEq E] [DecidableEq S] in
theorem of_trace {M : S → Op E D} (tr : ∀ y, (kraus M y).trace = y.trace) :
    Complete M := by
  have ht (y : Mat D) : ((∑ z, (M z)ᴴ * M z) * y).trace = ((1 : Mat D) * y).trace := by
    rw [Matrix.one_mul,← tr y,kraus_apply,Matrix.sum_mul,trace_sum,trace_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [act_apply,trace_mul_comm (M z * y),Matrix.mul_assoc]
  unfold Complete
  ext d e
  simpa only [trace_mul_single,MulOpposite.op_one,one_smul] using ht (Matrix.single e d 1)


omit [DecidableEq P] in
theorem isometry_trace {J : Op P A} (h : Jᴴ * J = 1) (x : Mat A) :
    (act J x).trace = x.trace := by
  rw [act_apply,trace_mul_comm,← Matrix.mul_assoc,h,Matrix.one_mul]

omit [Fintype C] [DecidableEq C] [DecidableEq T] [DecidableEq Q] [DecidableEq Z] [Nonempty T] in
/-- Dispose of the former logical block without broadcasting its label.
The old logical subsystem B is sent to the hidden index through the
same isometry in every column, with the extra input transformed by H. -/
theorem Product.erase [Nonempty A] [Nonempty B]
    {J : Op P ((A × B) × D)} {L : Op Q (A × E)}
    (hin : Jᴴ * J = 1) (hout : Lᴴ * L = 1)
    {K : Z → Op Q P} (tp : Complete K) {U : Op Z (B × S)} (hu : Uᴴ * U = 1)
    (H : S → Op E D)
    (eq : ∀ z, K z * J = ∑ i : B × S, U z i • (L * ((attach A i.1)ᴴ ⊗ₖ H i.2)))
    {F : Process Q (C × T)} {G : Process A C} (tail : Product L F G) :
    Product J (F.comp (kraus K)) (G.comp (discard B)) := by
  have law (x : Mat (A × B)) (y : Mat D) :
      kraus K (act J (x ⊗ₖ y)) = act L (discard B x ⊗ₖ kraus H y) := by
    rw [show kraus K (act J (x ⊗ₖ y)) = kraus (fun z => K z * J) (x ⊗ₖ y) by
      simp only [kraus_apply,act_mul]]
    rw [rotate (K:=fun z : Z => K z * J) (U:=U) (N:=fun i : B × S => L * ((attach A i.1)ᴴ ⊗ₖ H i.2)) hu eq,kraus_apply,
      Fintype.sum_prod_type,discard_is_sum,kraus_apply,kraus_apply]
    simp only [← act_mul,act_tensor]
    rw [show (∑ b : B, act (attach A b)ᴴ x) ⊗ₖ (∑ s, act (H s) y) =
        ∑ b : B, act (attach A b)ᴴ x ⊗ₖ (∑ s, act (H s) y) by
      ext ⟨i,e⟩ ⟨j,f⟩; simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]]
    simp only [tensor_sum,map_sum]
  have good : Complete H := by
    apply of_trace
    intro y
    let a := Classical.arbitrary A
    let b := Classical.arbitrary B
    have h := congrArg Matrix.trace (law (Matrix.single a a 1 ⊗ₖ Matrix.single b b 1) y)
    rw [trace_kraus tp,isometry_trace hin,isometry_trace hout,discard_tensor] at h
    simpa [trace_kronecker] using h.symm
  obtain ⟨M,next⟩ := tail
  let N : Channel D E := ⟨S,H,good⟩
  refine ⟨N.thenDo M,fun x y => ?_⟩
  rw [LinearMap.comp_apply,law,next,Channel.run_then]
  rfl

omit [Fintype C] [DecidableEq C] [DecidableEq T] [DecidableEq Q] [DecidableEq Z] [Nonempty T] in
/-- A basis-column test, convenient for CSS translates on a joint
installation. Neither syndrome labelling nor the phase is required to
split before applying the physical reset. -/
theorem Product.erase_columns [Nonempty A] [Nonempty B]
    {J : Op P ((A × B) × D)} {L : Op Q (A × E)}
    (hin : Jᴴ * J = 1) (hout : Lᴴ * L = 1)
    {K : Z → Op Q P} (tp : Complete K) {U : Op Z (B × S)} (hu : Uᴴ * U = 1)
    (columns : ∀ d, ∃ e s, ∃ c : ℂ, ∀ z q a b,
      (K z * J) q ((a,b),d) = L q (a,e) * c * U z (b,s))
    {F : Process Q (C × T)} {G : Process A C} (tail : Product L F G) :
    Product J (F.comp (kraus K)) (G.comp (discard B)) := by
  choose f r c law using columns
  let H (s : S) : Op E D := of fun e d => if r d = s then
    (if e = f d then c d else 0) else 0
  refine Product.erase hin hout tp hu H ?_ tail
  intro z
  ext q ⟨⟨a,b⟩,d⟩
  rw [law]
  simp [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply,
    attach,wire,H,apply_ite (starRingEnd ℂ),ite_and,mul_ite,ite_mul]
  exact mul_comm _ _


/-- All possible final physical histories from a fixed start, listed
independently of the fault channels. The list convention is newest first. -/
def histories (π : Program I Z) (h : Past I) : Finset (Past I) :=
  match π with
  | .done _ => {h}
  | .ask u next => Finset.univ.biUnion fun z => histories (next z) (⟨u,z⟩ :: h)

omit [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z] in
theorem on_histories (π : Program I Z) (noise : Program.Noise I E p) (h : Past I)
    {F G : Z → Past I → Process (Word I × E) Q}
    (eq : ∀ t, t ∈ histories π h → ∀ z, F z t = G z t) :
    π.runWith noise h F = π.runWith noise h G := by
  induction π generalizing h with
  | done z => exact eq h (by simp [histories]) z
  | ask u next ih =>
    rw [Program.runWith,Program.runWith]
    apply congrArg (follow _)
    funext z i
    exact ih z _ (fun t a => eq t (by
      rw [histories]
      exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,a⟩))

abbrev logbook (π : Program I Z) := Option ↥(histories π [])

def logLabel (π : Program I Z) (h : Past I) : logbook π :=
  if a : h ∈ histories π [] then some ⟨h,a⟩ else none

omit [Fintype Z] [DecidableEq Z] in
theorem log_distinct (π : Program I Z) :
    Set.InjOn (logLabel π) ↑(histories π []) := by
  intro x hx y hy
  simp [logLabel,show x ∈ histories π [] from hx,show y ∈ histories π [] from hy]


/-- Keep a lossless classical copy of the physical record at this cut.
One memory channel works for every reference, including correlated
inputs and zero-probability logical prefixes. -/
theorem PrivateAt.all_records [Nonempty E] {z : Past (Fin l)} {initial : Fault (Fin n) E p}
    {noise : Program.Noise (Fin n) E p} (h : PrivateAt m z initial noise) :
    let π := m.strategy.cutAt m.strategy.start z
    Set.InjOn (logLabel π) ↑(histories π []) ∧
      ∃ H : Channel E (E × logbook π), ∀ R : Type,
        withRef R (decoded m z initial noise (logLabel π)) =
          withRef R (parallel (requested z) H.run) := by
  intro π
  obtain ⟨H,eq⟩ := h (logbook π) (logLabel π)
  exact ⟨log_distinct π,H,fun R => congrArg (withRef R) eq⟩


theorem Target.ordinary {row : Row} (h : Target row) : Flagship.Target row := by
  obtain ⟨C,c,h⟩ := h
  refine ⟨C,c,fun l r hl hr => ?_⟩
  obtain ⟨n,a,b,d,m,pub,_⟩ := h l r hl hr
  exact ⟨n,a,b,d,m,pub⟩

end FTQC.Joint
end
end
