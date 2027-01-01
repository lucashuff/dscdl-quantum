module

public import FTQCParallel.Mounting

/-! # Coherent alternatives before a decisive measurement

The raw branch may have more than one logical image. Only a later
comparison and correction are allowed to identify them.
-/

@[expose] public section
noncomputable section
namespace FTQC.Physical

open Compiler Matrix
open scoped Classical BigOperators Kronecker
variable {A B D E P Q T X Y Z S : Type}
  [Fintype P] [Fintype Q] [Fintype B] [Fintype T]
  {J : Op P (A × D)} {J' : Op Q (B × E)} {J'' : Op X (T × Y)}
  {V : Z → Op B A} {K : Op Q P} {W : Op T B} {L : Op X Q}

/-- A hidden alternative is a generator of a linear span and is never
made available as a measurement outcome. -/
def Vary (J : Op P (A × D)) (J' : Op Q (B × E)) (V : Z → Op B A) (K : Op Q P) :=
  ∀ d, fibre (K * J) d ∈ Submodule.span ℂ {U | ∃ z e, U = fibre J' e * V z}

namespace Vary

/-- All columns use the same coefficients, also when the continuation
retains a fine label. -/
theorem continueWith (h : Vary J J' V K) (k : Termwise J' J'' W L)
    {U : S → Op T A} (law : ∀ z, ∃ s, ∃ a : ℂ, W * V z = a • U s) :
    Vary J J'' U (L * K) := by
  intro d
  rw [Matrix.mul_assoc,fibre_mul]
  have hv := h d
  generalize fibre (K * J) d = M at hv ⊢
  induction hv using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ i j => rw [Matrix.mul_add]; exact Submodule.add_mem _ i j
  | smul _ _ _ i => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ i
  | mem _ p =>
    obtain ⟨z,e,rfl⟩ := p
    obtain ⟨s,a,eq⟩ := law z
    rw [← Matrix.mul_assoc,← fibre_mul]
    have hk := k e
    generalize fibre (L * J') e = N at hk ⊢
    induction hk using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ i j => rw [Matrix.add_mul]; exact Submodule.add_mem _ i j
    | smul _ _ _ i => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ i
    | mem _ r =>
      obtain ⟨b,rfl⟩ := r
      rw [Matrix.mul_assoc,eq,Matrix.mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s,b,rfl⟩)

theorem refresh [DecidableEq B] (h : Vary J J' V K)
    {J₂ : Op X (B × Y)} (k : Termwise J' J₂ (1 : Mat B) L) :
    Vary J J₂ V (L * K) :=
  continueWith h k fun z => ⟨z,(1:ℂ),by simp⟩

theorem collapse (h : Vary J J' V K) (k : Termwise J' J'' W L)
    {U : Op T A} (law : ∀ z, ∃ a : ℂ, W * V z = a • U) :
    Termwise J J'' U (L * K) := by
  have a := h.continueWith k (U:=fun _ : Unit => U) (fun z => ⟨(),law z⟩)
  intro d
  have le : Submodule.span ℂ {N | ∃ _ : Unit, ∃ e, N = fibre J'' e * U} ≤
      Submodule.span ℂ (Set.range fun e => fibre J'' e * U) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,e,rfl⟩
    exact Submodule.subset_span ⟨e,rfl⟩
  exact le (a d)

end Vary

section Pending
variable {m n q k : ℕ} {g : Bank m n}
    {s : Frame n A} {t : Frame n B} {u : Frame n T}

def Pending (g : Bank m n) (s : Frame n A) (t : Frame n B) (q : ℕ) (V : Z → Op B A) :=
  ∃ π : Program (Fin n) Unit, π.Every (Layer.physical .cliffordT g.layout.graph) ∧
    π.depth ≤ q*g.price ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (p : ℕ), p*g.denom ≤ n →
    ∀ (noise : Program.Noise (Fin n) E p) (h : Past (Fin n)) (w : ℕ),
      w + g.slots*p ≤ g.cap → ∀ a,
      Vary ((s.atMem E).chart w) ((t.atMem E).chart (g.b*(g.slots*p)))
        V ((π.execute noise h).K () a)

theorem Pending.resolve [Fintype S] (h : Pending g s t q V) {W : S → Op T B}
    (rest : g.Paths t u k W) (a : g.Margin) {U : Op T A}
    (law : ∀ y z, ∃ r : ℂ, W y * V z = r • U) : g.Lift s u (q+k) U := by
  obtain ⟨π,pOK,pT,pPath⟩ := h
  obtain ⟨ρ,rOK,rT,rPath⟩ := rest
  let f := fun _ : Unit => ρ
  have fixed : g.Paths s u (q+k) (fun _ : S => U) := by
    refine ⟨π.bind f,Program.every_bind pOK (fun _ => rOK),?_,?_⟩
    · rw [add_mul]
      exact (π.depth_bind (a:=k*g.price) (fun _ => rT)).trans (Nat.add_le_add_right pT _)
    intro E _ _ _ p hp noise past w gate y i
    obtain ⟨⟨⟩,next,b,c,hc⟩ := Program.bind_path π f noise past y i
    rw [hc]
    exact (pPath E p hp noise past w gate b).collapse
      (rPath E p hp noise next _ (a.admission p hp) y c) (law y)
  exact fixed.decode (U:=fun _ : Unit => U) (fun _ => ()) (fun _ => ⟨1,(one_smul ℂ _).symm⟩)

end Pending

end FTQC.Physical
end
end
@[expose] public section
noncomputable section
namespace FTQC.Physical

open Compiler Matrix
open scoped Classical BigOperators Kronecker

variable {Z I J L I' J' A B X Y E : Type} [Fintype L] [DecidableEq L]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [DecidableEq E] {graph : Hardware L} {w t r d p : ℕ}

namespace Ports
variable (b : Ports L I J)

def Alternatives (input : Op (Word I) X) (U : Mat (Word L)) (b' : Ports L I' J')
    (output : Z → Op (Word I') X) (W : Word J' → Mat (Word I')) (t r : ℕ) :=
  ∀ obs z : Word J', weight (obs+z) ≤ t →
    ∃ i, W obs * ((b'.port z)ᴴ * (U * (b.port 0 * input))) ∈ offsets (output i) r

def possible (d : CSS I B) (N : Op B Y) (V : Z → Op Y X) (r : ℕ) (T : Op (Word L) X) :=
  ∃ i, b.exit d N (V i) r T

omit [DecidableEq Y] in
theorem keep (b' : Ports L I' J') (c : CSS I A) (d : CSS I' B) (M : Op A X)
    (N : Op B Y) (V : Z → Op Y X) (dist : d.Corrects r) {K : Mat (Word L × E)}
    (h : ∀ (y : Word J) (q : Error I), wt q ≤ w →
      K * ((b.port y * (pauli q * (c.encode * M))) ⊗ₖ (1 : Mat E)) ∈
        cloud E E (b'.possible d N V r)) :
    Vary (promise ((b.boundary c E).chart w) M)
      (promise ((b'.boundary d E).chart r) N) V K := by
  rintro ⟨s,y,e⟩
  rw [fibre_mul,promise_fibre,b.column c s y e,c.column,← ket_mul,Matrix.mul_assoc,
    Matrix.mul_assoc]
  let U := b.port y * (pauli (c.leader s.val) * (c.encode * M))
  have eq : ket U e = (U ⊗ₖ (1 : Mat E)) * ket (1 : Mat X) e := by
    rw [tensor_ket,Matrix.mul_one]
    simp [Matrix.one_apply,ite_smul]
  rw [eq,← Matrix.mul_assoc]
  have mem := h y _ s.property
  generalize K * (U ⊗ₖ (1 : Mat E)) = R at mem ⊢
  induction mem using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨_,W,⟨j,z,q,a,hq,rfl⟩,rfl⟩ := ha
    obtain ⟨v,hv⟩ := d.translates dist hq
    rw [tensor_ket,Matrix.mul_one,hv,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      ← Matrix.mul_assoc,smul_smul]
    apply Submodule.sum_mem
    intro u _
    apply Submodule.smul_mem
    have into : fibre (promise ((b'.boundary d E).chart r) N) (d.label hq,z,u) * V j ∈
        Submodule.span ℂ {T | ∃ k i, T = fibre (promise ((b'.boundary d E).chart r) N) i * V k} :=
      Submodule.subset_span ⟨j,(d.label hq,z,u),rfl⟩
    rw [promise_fibre,b'.column d (d.label hq) z u] at into
    have ks (R : Op (Word L) X) (t : ℂ) : ket (t • R) u = t • ket R u := by
      ext; simp [ket,mul_ite]
    rw [ks,ket_mul,ket_mul]
    exact Submodule.smul_mem _ _ into
  | zero => simp
  | add _ _ _ _ i j => rw [Matrix.add_mul]; exact Submodule.add_mem _ i j
  | smul _ _ _ i => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ i
omit [Fintype J] [DecidableEq J] in
omit [DecidableEq J'] [DecidableEq A] [Fintype X] [DecidableEq X] [DecidableEq Y] in
/-- Permit a bounded circuit after the raw measurement. Its input
already carries the error transported through the first circuit. -/
theorem branchwise (b' : Ports L I' J') (c : CSS I' A) (M : Op A Y) (V : Z → Op Y X)
    {U : Mat (Word L)} {input : Op (Word I) X} {W : Word J' → Mat (Word I')}
    (valid : b.Alternatives input U b' (fun i => c.encode * M * V i) W t r)
    {l : List (Slice L)} (ok : legal graph l) (obs : Word J')
    (act : ∀ z, eval l * b'.port z = b'.port z * W obs)
    (noise : Program.Noise L E p) (h : Past L) (a : ((run l).execute noise h).priv ())
    (room : charge l.length p t + r ≤ w)
    {K : Op (Word L × E) (X × E)}
    (start : K ∈ cloud E E (branch b'.mask b'.answer obs (U * (b.port 0 * input)) t)) :
    ((run l).execute noise h).K () a * K ∈ cloud E E (b'.possible c M V w) := by
  apply cloud_map start
  rintro _ ⟨v,e,rfl,he,rfl⟩ P
  let trueReport := v + project b'.mask e.1
  let z := b'.answer trueReport
  have small : weight (b'.answer v + z) ≤ t := by
    change weight (b'.answer v + (b'.answer v + (b'.right e).1)) ≤ t
    rw [← add_assoc,twiceWord,zero_add]
    exact (wt_parts _).1.trans ((wt_restrict b'.work e).trans he)
  obtain ⟨i,clean⟩ := valid _ _ small
  rw [← Matrix.mul_assoc,before,Matrix.mul_assoc]
  have first := forward l ok noise h a (after_error
    (readK b'.mask trueReport * (U * (b.port 0 * input))) he P)
  have val : eval l * (readK b'.mask trueReport * (U * (b.port 0 * input))) =
      b'.port z * (W (b'.answer v) * ((b'.port z)ᴴ * (U * (b.port 0 * input)))) := by
    rw [b'.readout,Matrix.mul_assoc (b'.port _),← Matrix.mul_assoc,act,Matrix.mul_assoc]
  rw [val] at first
  exact change_cloud (fun _ u => ⟨i,u⟩) (corrected_cloud b' c M (V i) clean z first room)


omit [DecidableEq Y] in
theorem unresolved (c : CSS I A) (M : Op A X) {l : List (Slice L)}
    (ok : legal graph l) (b' : Ports L I' J') (c' : CSS I' B) (N : Op B Y) (V : Z → Op Y X)
    (W : Word J' → Mat (Word I')) (post : ∀ z, realizes (b'.within graph) d (W z))
    (law : b.Alternatives (c.encode * M) (eval l) b' (fun i => c'.encode * N * V i) W t r) :
    ∃ π : Program L Unit, π.Every (Layer.physical .cliffordT graph) ∧ π.depth ≤ l.length+2+d ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] (p w u : ℕ), budget l.length p w ≤ t →
      charge d p t + r ≤ u → c'.Corrects u →
      ∀ (noise : Program.Noise L E p) (h : Past L) (a : (π.execute noise h).priv ()),
        Vary (promise ((b.boundary c E).chart w) M)
          (promise ((b'.boundary c' E).chart u) N) V ((π.execute noise h).K () a) := by
  have seq (z : Word J') : ∃ j : List (Slice L), legal graph j ∧ j.length ≤ d ∧
      ∀ y, eval j * b'.port y = b'.port y * W z := by
    obtain ⟨_,⟨j,hj,cj,rfl⟩,val⟩ := b'.all_work (post z)
    exact ⟨j,hj,cj,val⟩
  choose k good time value using seq
  let read := sample b.mask l b'.mask b'.answer
  refine ⟨read.bind (fun z => run (k z)),Program.every_bind (sample_legal _ _ _ ok)
    (fun _ => allowed (good _)),?_,?_⟩
  · refine (Program.depth_bind _ (a:=d) ?_).trans (Nat.add_le_add_right (sample_time _ _ _) _)
    intro z
    rw [duration]
    exact time _
  intro E _ _ p w u cut small dist noise h a
  obtain ⟨z,h',i,j,eq⟩ := Program.bind_path read (fun z => run (k z)) noise h () a
  rw [eq]
  apply b.keep b' c c' M N V dist
  intro y q hq
  rw [Matrix.mul_assoc]
  refine b.branchwise b' c' N V law (good z) z (value z) noise h' j
    ((Nat.add_le_add_right (cost_mono (time _)) _).trans small) ?_
  apply change_cloud _ (b.capture b'.mask b'.answer ok noise h z i _ y hq)
  rintro _ ⟨v,e,hv,he,rfl⟩
  exact ⟨v,e,hv,he.trans cut,rfl⟩

end Ports


namespace Ready
open Ports Schedule Compiler
variable {m n D C R a b k : ℕ} {g : Bank m n}
    {s : Ports (Fin n) I J} {s' : Ports (Fin n) I' J'} {c : CSS I A} {c' : CSS I' B}

/-- One raw read with an observed, coherent circuit on the survivors,
then the ordinary refresh. Both budgets count the entire bank. -/
theorem unresolved (u : Ready s' c' g.layout.graph D C R)
    (terms : Terms g D C R (a+b) (charge b g.cap (budget a g.cap g.cap)+r))
    (M : Op A X) (hM : Mᴴ * M = 1) (N : Op B Y) (hN : Nᴴ * N = 1)
    {U : Mat (Bits n)} (net : realizes g.layout.graph a U) (V : Z → Op Y X)
    (W : Word J' → Mat (Word I')) (post : ∀ z, realizes (s'.within g.layout.graph) b (W z))
    (law : s.Alternatives (c.encode * M) U s' (fun i => c'.encode * N * V i) W (budget a g.cap g.cap) r) :
    Pending g ((frame s c).sub M hM) ((frame s' c').sub N hN) 1 V := by
  obtain ⟨l,ok,len,rfl⟩ := net
  obtain ⟨π,hw,ht,hv⟩ := s.unresolved c M ok s' c' N V W post law
  obtain ⟨base⟩ := s'.mount u.matrices g.layout.graph u.wiring u.bitCol u.bitRow u.phaseCol u.phaseRow
  obtain ⟨ρ,rw',rt,rv⟩ := base.nearest u.bitFill u.phaseFill u.phaseCol u.dist
  refine ⟨π.bind (fun _ => ρ),Program.every_bind hw (fun _ => rw'),?_,?_⟩
  · rw [one_mul]
    refine (Program.depth_bind _ (a:=3 * window D + 4) (fun _ => rt)).trans ?_
    have := terms.price
    omega
  rintro E _ _ _ p hp noise h w gate i
  have pc : p ≤ g.cap := by
    have j : p ≤ g.slots*p := by simpa using Nat.mul_le_mul_right p terms.slots
    omega
  have wc : w ≤ g.cap := by omega
  let t := charge b g.cap (budget a g.cap g.cap)+r
  have upto : charge b p (budget a g.cap g.cap)+r ≤ inside t g.cap :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left b pc) _)) _).trans (Nat.le_add_left _ _)
  have need : ask (window D) C D (inside t g.cap) p ≤ 2*R := by
    refine le_trans ?_ terms.comparison
    unfold ask
    rw [linear _ p,linear _ g.cap]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ pc))) _
  have paid : Schedule.fee (window D) C D*p ≤ g.b*(g.slots*p) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ terms.fee
  have fresh : g.b*(g.slots*p) ≤ R :=
    ((Nat.le_add_right _ _).trans (terms.margin.admission _ hp)).trans terms.room
  obtain ⟨⟨⟩,h',v,j,hk⟩ := Program.bind_path π (fun _ => ρ) noise h () i
  rw [hk]
  have first := hv E p w (inside t g.cap) (budget_mono len pc wc) upto
    (u.dist.mono terms.middle) noise h v
  have second := Boundary.sub_path (s:=s'.boundary c' E) (t:=s'.boundary c' E) hN hN
    (rv E p _ _ need paid fresh noise h' j) (W:=(1 : Mat Y)) (by simp)
  rw [Boundary.sub_chart,Boundary.sub_chart] at second
  have e := first.refresh second
  change Vary (((s.boundary c E).sub M hM).chart w)
    (((s'.boundary c' E).sub N hN).chart (g.b*(g.slots*p))) _ _
  rw [Boundary.sub_chart,Boundary.sub_chart]
  exact e

end Ready

namespace Ports
variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (o : Ports L I P) (v : Ports P J Q) (s : Ports I' I J)

omit [DecidableEq J] [Fintype X] [DecidableEq X] [DecidableEq P] [DecidableEq Q] in
theorem padded_alternatives {U : Mat (Word I')} {W : Word J → Mat (Word I)}
    {M : Op (Word I) X} {N : Z → Op (Word I) X} (good : s.Alternatives M U s N W t r)
    {H : Mat (Word L)} (act : H * (o.extra v s).port 0 = (o.extra v s).port 0 * U) :
    o.Alternatives M H o N (fun w => W (v.split w).1) t r := by
  intro a z hz
  rw [← extra_zero o v s,← Matrix.mul_assoc H,← Matrix.mul_assoc H,act]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,o.collect,Matrix.mul_smul]
  obtain ⟨i,h⟩ := good _ _ ((v.first_weight (a+z)).trans hz)
  exact ⟨i,Submodule.smul_mem _ _ h⟩

end Ports


namespace Bay
open Ports
variable {m n a b k D C R : ℕ} {T : Type}
    (x : Bay I A D C R) (y : Bay I B D C R)

omit [DecidableEq J] in
/-- Use the same named live sites for the entire response. Checks
and raw work each use the complementary area in their own slots. -/
theorem alternatives (s : Ports I' I J)
    (f : I ↪ Fin n) (room : y.area ≤ n) (space : Fintype.card I + Fintype.card J ≤ n)
    {U : T → Mat (Word I')} (pre : Pattern a U)
    {W : T × Word J → Mat (Word I)} (after : Pattern b W)
    (V : T → Z → Op B A)
    (law : ∀ z i, k*i ≤ R → s.Alternatives x.flat (U z) s (fun i => y.flat * V z i) (fun w => W (z,w)) i (k*i)) :
    Menu D C R (4*D+Allows.response a b k) (fun g : Bank m n =>
      ∀ z, Pending g (x.frame f) (y.frame f) 1 (V z)) := by
  let o := choose f
  let r := n - (Fintype.card I + Fintype.card J)
  have t := Fintype.card_congr o.site
  rw [Fintype.card_sum,Fintype.card_fin] at t
  let v : Ports (Rest f) J (Fin r) := ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin]; unfold r; omega)⟩
  let p := o.extra v s
  refine (((y.mount f room).both ((pre.assign p.data).both (after.assign f))).more
    (show 4*D+(a+b) ≤ 4*D+Allows.response a b k by unfold Allows.response; omega)).map ?_
  rintro g ok ⟨⟨u⟩,h,j⟩ z
  have use := ok.reduce (Nat.le_add_left (Allows.response a b k) (4*D))
  obtain ⟨H,net,act⟩ := p.all_work (G:=g.layout.graph) (h z)
  exact u.unresolved use.feedback _ x.iso _ y.iso net (V z)
    (fun w => W (z,(v.split w).1)) (fun w => j _) (o.padded_alternatives v s (law z _ use.room_in_report) (act 0))

end Bay


namespace Ports
variable {P : Type} [Fintype P] [DecidableEq P] (s : Ports I' I J)

omit [DecidableEq J] in
omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem live_alternatives {M : Op (Word I) A} {N : Z → Op (Word I) A} {U : Mat (Word I')} {W : Word J → Mat (Word I)}
    (Z : Op (Word P) B) (law : s.Alternatives M U s N W t r) :
    (s.withLive P).Alternatives (besideWord M Z) ((plain I' P).embed (U ⊗ₖ (1 : Mat (Word P))))
      (s.withLive P) (fun i => besideWord (N i) Z)
      (fun z => (plain I P).embed (W z ⊗ₖ (1 : Mat (Word P)))) t r := by
  intro a z h
  rw [s.with_insert,carry,s.with_take,carry]
  obtain ⟨i,v⟩ := law _ _ h
  exact ⟨i,preserve Z v⟩

end Ports


namespace Bay
open Ports
variable {m n a b k D C R : ℕ} {T P : Type} [Fintype P] [DecidableEq P]
    (x : Bay I A D C R) (y : Bay I B D C R) (z : Bay P X D C R)

omit [DecidableEq J] in
theorem beside_alternatives (s : Ports I' I J)
    (f : (I ⊕ P) ↪ Fin n) (room : y.area + Fintype.card J + z.area ≤ n)
    {U : T → Mat (Word I')} (pre : Pattern a U)
    {W : T × Word J → Mat (Word I)} (after : Pattern b W)
    (V : T → Z → Op B A)
    (law : ∀ u i, k*i ≤ R → s.Alternatives x.flat (U u) s (fun i => y.flat * V u i) (fun w => W (u,w)) i (k*i)) :
    Menu D C R (4*D+Allows.response a b k) (fun g : Bank m n =>
      ∀ u, Pending g ((x.pair z).frame f) ((y.pair z).frame f) 1 (fun i => V u i ⊗ₖ (1 : Mat X))) := by
  refine (x.pair z).alternatives (y.pair z) (s.withLive P) f
    (by rw [area_pair]; omega) (by rw [Fintype.card_sum]; unfold area at room; omega)
    (pre.beside (plain I' P)) (after.beside (plain I P)) _ ?_
  intro u i hi
  simp only [two_flat,on_second]
  exact s.live_alternatives z.flat (law u i hi)

end Bay


end FTQC.Physical
end
end

@[expose] public section
noncomputable section
namespace FTQC.Physical
open Compiler Matrix Ports
open scoped Classical Kronecker BigOperators
variable {I J L S A B Z Z' P E : Type}
    [Fintype I] [Fintype J] [Fintype L] [Fintype S] [Fintype P]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq S] [DecidableEq P]
    [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {m n k w l v D C R : ℕ} {g : Bank m n}

namespace Phase
open Entrance
variable {j : ℕ} {s : WordBlock I L D C R} {t : WordBlock J L D C R}

def zero (L : Type) [Fintype L] [DecidableEq L] := wire (fun _ : Unit => (0 : Word L))

theorem zero_iso (L : Type) [Fintype L] [DecidableEq L] :
    (zero L)ᴴ * zero L = 1 :=
  wire_isometry fun _ _ _ => Subsingleton.elim _ _

def pure (j : ℕ) (L : Type) [Fintype L] [DecidableEq L] := states j L * zero L

theorem entry (j : ℕ) (x : Word L) (a : Unit) : pure j L x a = states j L x 0 := by
  rw [pure,zero,wire_mul_entry]

theorem normalized (j : ℕ) (L : Type) [Fintype L] [DecidableEq L] :
    (pure j L)ᴴ * pure j L = 1 :=
  iso_mul (mul_eq_one_comm.mp (Entrance.complete j L)) (zero_iso L)

def noisy (j : ℕ) (p : Ball L R) := pauli p.val * pure j L

theorem in_span (j : ℕ) (p : Ball L R) :
    Network.Supported (j+1) R (noisy (j+1) p) := by
  refine ⟨rotated j p.val * zero L,?_,?_⟩
  · rw [rotated,noisy,pure,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,Entrance.complete,Matrix.one_mul]
  intro b h a
  rw [zero,wire_mul_entry]
  exact cutoff j _ _ (p.property.trans_lt h)

abbrev blank (s : WordBlock I L D C R) := s.bay.sub (zero L) (zero_iso L)

def Admit (s : WordBlock I L D C R) (j k w : ℕ) : Prop :=
  ∀ {m n : ℕ} {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
    (z : Bay P E D C R) (f : (I ⊕ P) ↪ Fin n), w + z.area ≤ n →
    Menu D C R k (fun bank : Bank m n =>
      Pending bank (((blank s).pair z).frame f) ((s.bay.pair z).frame f) 1
        (fun p : Ball L R => noisy j p ⊗ₖ (1 : Mat E)))

def insert (E : Type) [DecidableEq E] := wire (fun a : E => ((),a))

def ready (j : ℕ) (L E : Type) [Fintype L] [DecidableEq L] [Fintype E] [DecidableEq E] :=
  (pure j L ⊗ₖ (1 : Mat E)) * insert E

theorem blank_seed :
    CSS.seed false (Equiv.refl (Word L × E)) = (zero L ⊗ₖ (1 : Mat E)) * insert E := by
  rw [CSS.seed_zero,zero,wire_tensor,insert,wire_mul]
  rfl

theorem init (h : s.Seed k w false) (z : Bay P E D C R)
    (f : (I ⊕ P) ↪ Fin n) (r : w + z.area ≤ n) :
    Menu D C R k (fun g : Bank m n =>
      g.Lift (z.frame (tailSites f)) (((blank s).pair z).frame f) k (insert E)) := by
  refine (h z f r).map ?_
  intro g _ a
  unfold blank
  rw [Bay.sub_left]
  have hs : (zero L ⊗ₖ (1 : Mat E))ᴴ * (zero L ⊗ₖ (1 : Mat E)) = 1 := by
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      zero_iso,Matrix.one_mul,one_kronecker_one]
  have p := a.sub (by simp : (1 : Mat E)ᴴ * 1 = 1) hs (W:=insert E)
    (by rw [Matrix.mul_one]; exact blank_seed)
  rw [Ready.identity] at p
  exact p

def turn (I J P : Type) : J ⊕ I ⊕ P ≃ I ⊕ J ⊕ P :=
  ((Equiv.sumAssoc J I P).symm.trans
    (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _))).trans (Equiv.sumAssoc _ _ _)

abbrev extra (f : (J ⊕ I ⊕ P) ↪ Fin n) := Bay.relabel f (turn J I P)

theorem exchange (s : WordBlock I L D C R) (t : WordBlock J L D C R)
    (z : Bay P E D C R) (f : (J ⊕ I ⊕ P) ↪ Fin n) (ok : g.cap ≤ R) :
    Change g.cap ((s.bay.pair (t.bay.pair z)).frame (extra f))
      ((t.bay.pair (s.bay.pair z)).frame f) (wire (Test.crossing L E)) := by
  exact ((t.bay.pair (s.bay.pair z)).reshape (s.bay.pair (t.bay.pair z)) f
    (turn J I P) (Test.crossing L E) (by
      intro x y
      rw [Bay.flat_pair,Bay.flat_pair,Bay.flat_pair,Bay.flat_pair,mul_left_comm]
      rfl) ok).2

def duplicate (L E : Type) (x : Word L × E) := (x.1,x)

theorem erase (h : Word L) :
    (diagonal fun v : Word L × E => sgn (FTQC.pair h v.1)) *
      (CSS.measure true (Equiv.refl (Word L × Word L × E)) h * wire (duplicate L E)) =
        amp (Fintype.card (Word L)) • (1 : Mat (Word L × E)) := by
  ext ⟨y,a⟩ ⟨x,b⟩
  rw [diagonal_mul,wire_mul_entry,Bay.measure_entry,Matrix.smul_apply,smul_eq_mul]
  change sgn (FTQC.pair h y) * (fourier L h x * (1 : Mat (Word L × E)) (y,a) (x,b)) = _
  by_cases e : (y,a) = (x,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have u : sgn (FTQC.pair h y) * sgn (FTQC.pair h y) = 1 := by
      rw [← sgn_add,(bit_add_zero _ _).mpr rfl,sgn_zero]
    rw [fourier,of_apply,← mul_assoc,mul_left_comm _ (amp _),u,mul_one]
  rw [Matrix.one_apply_ne e,mul_zero,mul_zero,mul_zero]

end Phase


namespace Phase
open Entrance
variable {j : ℕ} {s : WordBlock I L D C R} {t : WordBlock J L D C R}

abbrev crossingCost (k D : ℕ) := k+k+4*D+(4*D+10)+2

/-- The carrier can be entangled and have a logical error. Move its
entire logical space, keeping the Fourier correction in every branch. -/
theorem pass (a : s.Available k w) (link : Link s t k w) (z : Bay P E D C R)
    (f : (J ⊕ I ⊕ P) ↪ Fin n) (r : 3*w+z.area ≤ n) :
    Menu D C R (crossingCost k D) (fun g : Bank m n =>
      g.Lift ((t.bay.pair z).frame (tailSites (extra f)))
        ((s.bay.pair z).frame (tailSites f)) (crossingCost k D) (1 : Mat (Word L × E))) := by
  have s₀ : s.bay.area ≤ w := a.room
  have t₀ : t.bay.area ≤ w := link.ready.room
  have add := WordBlock.append (s:=t) (t:=s) (F:=id) a link.add (m:=m) z (extra f)
    (by unfold WordBlock.area; omega)
  have read := t.read (m:=m) (s.bay.pair z) f (by rw [Bay.area_pair]; omega)
  have adjust := s.bay.character (m:=m) s.flat s.add z (tailSites f) (by omega)
  refine (((add.both read).both adjust).more (Nat.le_add_right _ 2)).map ?_
  rintro g q ⟨⟨b,c⟩,d⟩
  have copy : g.Lift ((t.bay.pair z).frame (tailSites (extra f)))
      ((t.bay.pair (s.bay.pair z)).frame f) (k+k) (wire (duplicate L E)) := by
    refine (Change.refl _).adapt (exchange s t z f q.room) b q.margin ?_
    exact fun _ => ⟨1,by rw [Matrix.mul_one,one_smul,wire_mul]; rfl⟩
  let m₀ := CSS.measure true (Equiv.refl (Word L × Word L × E))
  have stage : g.Paths ((t.bay.pair z).frame (tailSites (extra f)))
      ((s.bay.pair z).frame (tailSites f)) (k+k+1)
      (fun h => m₀ h * wire (duplicate L E)) :=
    Bank.Paths.bind copy (W:=fun _ => m₀) (fun _ => c true) q.margin
      (fun _ _ => ⟨1,(one_smul _ _).symm⟩)
  let corr := fun h : Word L => diagonal fun v : Word L × E => sgn (FTQC.pair h v.1)
  have ok (h : Word L) : g.Lift ((s.bay.pair z).frame (tailSites f))
      ((s.bay.pair z).frame (tailSites f)) 1 (corr h) :=
    d (WordBlock.functional (LinearMap.id : Check L L) h)
  have full : g.Lift ((t.bay.pair z).frame (tailSites (extra f)))
      ((s.bay.pair z).frame (tailSites f)) (k+k+1+1) (1 : Mat (Word L × E)) :=
    Bank.Paths.bind stage (W:=fun h (_ : Unit) => corr h) ok q.margin (fun h _ => ⟨_,erase h⟩)
  exact full.weaken (by unfold crossingCost; omega)

end Phase


namespace Phase
open Entrance
variable {j a b : ℕ} {s : WordBlock I L D C R} {t : WordBlock J L D C R}

/-- Exact on each small Pauli component before taking any sum. -/
def Filter (s : WordBlock I L D C R) (j k w : ℕ) : Prop :=
  ∀ {m n : ℕ} {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
    (z : Bay P E D C R) (f : (I ⊕ P) ↪ Fin n), w + z.area ≤ n →
    Menu D C R k (fun bank : Bank m n =>
      ∃ (Y : Type) (_ : Fintype Y) (W : Y → Mat (Word L)),
        bank.Paths ((s.bay.pair z).frame f) ((s.bay.pair z).frame f) k
          (fun y => W y ⊗ₖ (1 : Mat E)) ∧
        ∀ y (p : Ball L R), ∃ r : ℂ, W y * noisy j p = r • pure j L)

abbrev fee (D k a l : ℕ) := k + a + 1 + crossingCost k D + l

theorem supply (data : s.Available k w) (link : Link s t k w)
    (first : Admit t j a b) (last : Filter s j l v) :
    s.Prepare (fee D k a l) (3*w+b+v) (fun E _ _ => ready j L E) := by
  intro m n P E _ _ _ _ z f room
  have t₀ : t.bay.area ≤ w := link.ready.room
  have s₀ : s.bay.area ≤ w := data.room
  obtain ⟨f',hf⟩ := extendSites (S:=J) f (by
    rw [Fintype.card_sum]
    unfold Bay.area at s₀ t₀ room
    omega)
  let e := tailSites (extra f')
  have start := init (m:=m) link.ready.zero z e (by omega)
  have raw := first (m:=m) z e (by omega)
  have shift := pass (m:=m) data link z f' (by omega)
  have compare := last (m:=m) z f (by omega)
  rw [hf] at shift
  refine ((((start.both raw).both shift).both compare).more (show _ ≤ fee D k a l by
    unfold fee; omega)).map ?_
  rintro g q ⟨⟨⟨start₀,raw₀⟩,move⟩,Y,_,W,r,law⟩
  have post : g.Paths ((t.bay.pair z).frame e) ((s.bay.pair z).frame f)
      (crossingCost k D+l) (fun y => W y ⊗ₖ (1 : Mat E)) :=
    Bank.Paths.bind move (W:=fun _ y => W y ⊗ₖ (1 : Mat E)) (fun _ => r) q.margin
      (fun _ y => ⟨1,by rw [Matrix.mul_one,one_smul]⟩)
  have clean := raw₀.resolve post q.margin (U:=pure j L ⊗ₖ (1 : Mat E)) (by
    intro y p
    obtain ⟨α,hα⟩ := law y p
    exact ⟨α,by rw [← mul_kronecker_mul,hα,Matrix.one_mul,smul_kronecker]⟩)
  have site : tailSites e = tailSites f := by rw [← hf]; rfl
  rw [site] at start₀
  exact (start₀.seq clean q.margin).weaken (d:=fee D k a l) (by unfold fee; omega)

end Phase


namespace Phase
open Entrance
variable {j : ℕ} {s : WordBlock I L D C R} {T : Type} [Fintype T] [DecidableEq T]
    {f : Frame n (Word L × E)} (p : T → Equiv.Perm L)

omit [Fintype T] in
theorem ignore (y : T → Word L) (h : Word L) (u : T) (l : List T) (out : u ∉ l) :
    Network.chain p j (Function.update y u h) l = Network.chain p j y l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    have ne : r ≠ u := by rintro rfl; exact out (by simp)
    rw [Network.chain,Network.chain,Function.update_of_ne ne,ih (fun h => out (List.mem_cons_of_mem _ h))]

theorem probeList (margin : g.Margin) (idle : g.Lift f f 1 (1 : Mat (Word L × E)))
    (test : ∀ i, g.Paths f f k (fun y => Entrance.test j (p i) y ⊗ₖ (1 : Mat E)))
    (l : List T) (dis : l.Nodup) :
    g.Paths f f (l.length*k+1) (fun y => Network.chain p j y l ⊗ₖ (1 : Mat E)) := by
  induction l with
  | nil =>
    simp only [List.length_nil,zero_mul,zero_add,Network.chain,one_kronecker_one]
    exact Bank.Paths.decode idle (fun _ => (0 : T → Word L)) (fun _ => ⟨1,by simp⟩)
  | cons i l ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp dis
    have a := Chain.both (test i) (ih rest) margin
    rw [List.length_cons,Nat.succ_mul,show l.length*k+k+1 = k+(l.length*k+1) by omega]
    refine a.decode (fun z => Function.update z.2 i z.1) ?_
    intro z
    refine ⟨1,?_⟩
    rw [one_smul,Network.chain,Function.update_self,ignore _ _ _ _ _ out,
      ← mul_kronecker_mul,Matrix.one_mul]

theorem coupled (margin : g.Margin)
    (fix : ∀ z : Word L, g.Lift f f 1 (pauli (0,z) ⊗ₖ (1 : Mat E)))
    (tests : ∀ i, g.Paths f f k (fun y => Entrance.test j (p i) y ⊗ₖ (1 : Mat E)))
    (H : (T → Word L) →ₗ[Bit] Word L) (l : List T) (dis : l.Nodup) :
    g.Paths f f (l.length*k+1+1) (fun y => Network.result p j l H y ⊗ₖ (1 : Mat E)) := by
  have idle := fix 0
  rw [show ((0,0) : Error L) = 0 from rfl,pauli_zero,one_kronecker_one] at idle
  let corr (z y : T → Word L) :=
    if z = y then pauli (0,Network.decode H z) ⊗ₖ (1 : Mat E) else 0
  have after (z : T → Word L) : g.Paths f f 1 (corr z) :=
    Bank.Paths.decode (fix (Network.decode H z)) (fun _ => z) (fun _ => ⟨1,by simp [corr]⟩)
  refine (probeList p margin idle tests l dis).bind after margin ?_
  intro z y
  by_cases h : z = y
  · subst z
    exact ⟨1,by rw [show corr y y = _ from ite_eq_left rfl,← mul_kronecker_mul,
      Matrix.one_mul,one_smul]; rfl⟩
  exact ⟨0,by simp [corr,h]⟩

def Probes (s : WordBlock I L D C R) (j k w : ℕ) : Prop :=
  ∀ (i : T) {m n : ℕ} {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
    (z : Bay P E D C R) (f : (I ⊕ P) ↪ Fin n), w + z.area ≤ n →
    Menu D C R k (fun bank : Bank m n =>
      bank.Paths ((s.bay.pair z).frame f) ((s.bay.pair z).frame f) k
        (fun y => Entrance.test j (p i) y ⊗ₖ (1 : Mat E)))

abbrev compareCost (D count k : ℕ) := count*k+(4*D+10)+2

theorem purify (o : L) (connect : Network.Spans p o) (probes : Probes p s j k w)
    (small : 2*R < Fintype.card L) :
    Filter s (j+1) (compareCost D (Fintype.card T) k) (w+s.area) := by
  let l := (Finset.univ : Finset T).toList
  have all (r) : r ∈ l := by simp [l]
  have len : l.length = Fintype.card T := by simp [l]
  obtain ⟨H,law⟩ := Network.plan p o connect l all
  intro m n P E _ _ _ _ z f room
  let src := (s.bay.pair z).frame f
  let work (i : T) (g : Bank m n) := g.Paths src src k
    (fun y => Entrance.test j (p i) y ⊗ₖ (1 : Mat E))
  have tests := Menu.all work (k:=k) (fun i => probes i z f (by omega))
  have fix := s.bay.character (m:=m) s.flat s.add z f (by unfold WordBlock.area at room; omega)
  refine ((tests.both fix).more (Nat.le_add_right _ 2)).map ?_
  intro g h a
  have char (x : Word L) : g.Lift src src 1 (pauli (0,x) ⊗ₖ (1 : Mat E)) := by
    have eq : pauli (0,x) ⊗ₖ (1 : Mat E) =
        diagonal (fun v : Word L × E => sgn (FTQC.pair x v.1)) := by
      ext ⟨u,i⟩ ⟨v,t⟩
      by_cases hu : u = v
      · subst v
        simp [pauli,diagonal,Matrix.one_apply,mul_ite]
      simp [pauli,diagonal,Ne.symm hu,hu]
    rw [eq]
    exact a.2 (WordBlock.functional (LinearMap.id : Check L L) x)
  have hit := coupled p h.margin char a.1 H l (Finset.nodup_toList _)
  refine ⟨T → Word L,inferInstance,Network.result p j l H,
    Chain.bound hit (by rw [len]; unfold compareCost; omega),?_⟩
  intro y u
  obtain ⟨r,e⟩ := law j R small Unit _ (in_span j u) y
  refine ⟨r (),?_⟩
  ext x ⟨⟩
  rw [e,Matrix.smul_apply,entry,smul_eq_mul,mul_comm]

end Phase


namespace Phase
open Entrance
variable {j : ℕ} {s : WordBlock I L D C R} {u : Bay J A D C R}

def adjoin (χ : Op (Word L) Unit) (A : Type) [Fintype A] [DecidableEq A] :=
  (χ ⊗ₖ (1 : Mat A)) * insert A

def plus (L : Type) [Fintype L] [DecidableEq L] := fourier L * zero L

theorem plus_seed :
    CSS.seed true (Equiv.refl (Word L × A)) = adjoin (plus L) A := by
  ext ⟨x,a⟩ y
  rw [CSS.seed_entry,adjoin,insert,wire_mul_entry,kronecker_apply,plus,zero,wire_mul_entry]
  rfl

def sandwich (χ : Op (Word L) Unit) (x : Bool) (V : Mat (Word L × A)) (h : Word L) :=
  CSS.measure x (Equiv.refl (Word L × A)) h * (V * adjoin χ A)

def wide (V : Mat (Word L × A)) (E : Type) [Fintype E] [DecidableEq E] :=
  let p := Equiv.prodAssoc (Word L) A E
  wire p * ((V ⊗ₖ (1 : Mat E)) * wire p.symm)

theorem with_rest (χ : Op (Word L) Unit) (x : Bool) (V : Mat (Word L × A)) (h : Word L) :
    sandwich χ x (wide V E) h = sandwich χ x V h ⊗ₖ (1 : Mat E) := by
  let p := Equiv.prodAssoc (Word L) A E
  have prep : wire p.symm * adjoin χ (A × E) = adjoin χ A ⊗ₖ (1 : Mat E) := by
    ext ⟨⟨t,a⟩,u⟩ ⟨b,v⟩
    simp only [wire_left,adjoin,insert,wire_mul_entry,kronecker_apply]
    by_cases j : a = b <;> by_cases k : u = v <;> simp [p,Matrix.one_apply,j,k]
  have end₀ : CSS.measure x (Equiv.refl (Word L × A × E)) h * wire p =
      CSS.measure x (Equiv.refl (Word L × A)) h ⊗ₖ (1 : Mat E) := by
    ext ⟨a,u⟩ ⟨⟨t,b⟩,v⟩
    rw [wire_mul_entry,Bay.measure_entry,kronecker_apply,Bay.measure_entry]
    by_cases j : a = b <;> by_cases k : u = v <;> simp [p,Matrix.one_apply,j,k]
  change CSS.measure x _ h * (wire p * (_ * wire p.symm) * _) = _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,prep,← Matrix.mul_assoc,end₀,
    ← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul]
  rfl

abbrev cost (D k l : ℕ) := k+l+4*D+1

theorem borrow {χ : Op (Word L) Unit}
    (start : s.Prepare k w (fun A _ _ => adjoin χ A)) {V : Z → Mat (Word L × A)}
    (use : (s.bay.pair u).Family l v V) (x : Bool)
    (z : Bay P E D C R) (f : (J ⊕ P) ↪ Fin n) (room : w+v+s.area+u.area+z.area ≤ n) :
    Menu D C R (cost D k l) (fun g : Bank m n => ∀ i,
      g.Paths ((u.pair z).frame f) ((u.pair z).frame f) (cost D k l)
        (fun h => sandwich χ x (V i) h ⊗ₖ (1 : Mat E))) := by
  unfold WordBlock.area at room
  obtain ⟨d,hd⟩ := extendSites (S:=I) f (by rw [Fintype.card_sum]; unfold Bay.area at room; omega)
  have a := start (m:=m) (u.pair z) d (by rw [Bay.area_pair]; omega)
  have b := Bay.Family.head (m:=m) use z d (by omega) (fun i => wide (V i) E) (fun _ => rfl)
  have c := s.read (m:=m) (u.pair z) d (by rw [Bay.area_pair]; omega)
  rw [hd] at a c
  refine (((a.both b).both c).more (Nat.le_add_right _ 1)).map ?_
  rintro g ok ⟨⟨prep,act⟩,read⟩ i
  have q := Flagship.Passage.thenRead (prep.seq (act i) ok.margin) (read x) ok.margin
  simp_rw [← with_rest]
  exact Chain.bound q (by unfold cost; omega)

theorem restored (χ : Op (Word L) Unit) (h : Word L) :
    CSS.measure false (Equiv.refl (Word L × A)) h * adjoin χ A =
      χ h () • (1 : Mat A) := by
  ext a b
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.smul_apply,smul_eq_mul]
  by_cases e : a = b
  · subst b
    simp [Bay.measure_entry,CSS.basis,adjoin,insert,wire_mul_entry,Matrix.one_apply,eq_comm]
    rw [Finset.sum_eq_single h]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    simp
  simp [Bay.measure_entry,CSS.basis,adjoin,insert,wire_mul_entry,Matrix.one_apply,e]

/-- Borrow a fixed pure register and return it. The computation on the
other registers is arbitrary, and the equality is required only on the
given incoming column. -/
theorem around {χ : Op (Word L) Unit}
    (start : s.Prepare k w (fun A _ _ => adjoin χ A)) {V : Z → Mat (Word L × A)}
    (use : (s.bay.pair u).Family l v V) (U : Z → Mat A)
    (law : ∀ z, V z * adjoin χ A = adjoin χ A * U z) :
    u.Family (cost D k l) (w+v+s.area+u.area) U := by
  intro m n P E _ _ _ _ z f r
  refine (borrow (m:=m) start use false z f r).map ?_
  intro g _ a i
  refine (a i).decode (fun _ => ()) ?_
  intro h
  exact ⟨χ h (),by rw [sandwich,law,← Matrix.mul_assoc,restored,Matrix.smul_mul,
    Matrix.one_mul,smul_kronecker]⟩

end Phase


namespace Phase
open Entrance
variable {j : ℕ} {s : WordBlock I L D C R}

/-- The actual controlled matrix, without calling for a controlled
implementation of a circuit specified only up to a scalar. -/
def control (V : Word L → Mat A) : Mat (Word L × A) := Matrix.of fun x y =>
  if x.1 = y.1 then V x.1 x.2 y.2 else 0

omit [DecidableEq A] in
theorem times (V W : Word L → Mat A) :
    control V * control W = control (fun x => V x * W x) := by
  ext ⟨c,x⟩ ⟨d,y⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c]
  · by_cases h : c = d <;> simp [control,h,Matrix.mul_apply]
  · intro i _ h
    simp [control,Ne.symm h]
  simp

theorem change_control (V : Word L → Mat A) (e : Equiv.Perm (Word L)) :
    (wire e.symm ⊗ₖ (1 : Mat A)) * (control V * (wire e ⊗ₖ (1 : Mat A))) =
      control (fun x => V (e x)) := by
  let p := Equiv.prodCongr e (Equiv.refl A)
  rw [wire_tensor,wire_tensor]
  change wire p.symm * (control V * wire p) = _
  ext ⟨c,x⟩ ⟨d,y⟩
  rw [wire_left,wire_mul_entry]
  simp [control,p]

theorem incoming (χ : Op (Word L) Unit) (V : Word L → Mat A) (c : Word L) (x y : A) :
    (control V * adjoin χ A) (c,x) y = V c x y * χ c () := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single y]
    · simp [control,adjoin,insert,wire_mul_entry]
    · intro i _ ne
      simp [adjoin,insert,wire_mul_entry,ne]
    simp
  · intro i _ h
    simp [control,Ne.symm h]
  simp

theorem observed (j : ℕ) (p : Equiv.Perm L) (y : Word L) :
    sandwich (plus L) true (control (pulse j p)) y = Entrance.test j p y := by
  ext x b
  rw [sandwich,Test.readColumn,Entrance.test,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [incoming,Matrix.smul_apply,smul_eq_mul,plus,zero,wire_mul_entry]
  ring

theorem checked {T : Type} [Fintype T] [DecidableEq T] (p : T → Equiv.Perm L)
    (a : s.Available k w)
    (run : ∀ i, (s.bay.pair s.bay).Family l v
      (fun _ : Unit => control (pulse j (p i)))) :
    Probes p s j (cost D k l) (w+v+s.area+s.area) := by
  have prep : s.Prepare k w (fun A _ _ => adjoin (plus L) A) := by
    intro m n P E _ _ _ _ z f room
    simp_rw [← plus_seed]
    exact a.plus z f room
  intro i m n P E _ _ _ _ z f room
  refine (borrow (m:=m) prep (run i) true z f room).map ?_
  intro g _ r
  have h := r ()
  simp_rw [observed] at h
  exact h

end Phase


namespace Phase
open Entrance Grouped
variable {j : ℕ} {s : WordBlock I L D C R}

def reversed (V : Word L → Mat A) : Mat (A × Word L) :=
  (control V).submatrix Prod.swap Prod.swap

omit [DecidableEq A] in
theorem applied (V : Word L → Mat A) (χ : Op A Unit) (x : A) (c d : Word L) :
    (reversed V * ((χ ⊗ₖ (1 : Mat (Word L))) * insert (Word L))) (x,c) d =
      (V c * χ) x () * (1 : Mat (Word L)) c d := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single c]
  · rw [insert,wire_mul_entry,kronecker_apply]
    simp [reversed,control,mul_assoc]
  · intro u _ ne
    simp [reversed,control,Ne.symm ne]
  simp

def rotation (j : ℕ) (S : Finset L) := diagonal fun x => wave j (part S x)

def Rotations (s : WordBlock I L D C R) (j k w : ℕ) := s.bay.Family k w (rotation (L:=L) j)

theorem restore (j : ℕ) (S : Finset L) :
    reversed (fun x => Entrance.forward j (part S x)) * adjoin (pure (j+1) L) (Word L) =
      adjoin (pure (j+1) L) (Word L) * rotation (j+1) S := by
  have clean : Network.clean (j+1) (pure (j+1) L) :=
    ⟨fun _ => 1,fun x u => by rw [entry,mul_one]⟩
  ext ⟨x,c⟩ d
  rw [adjoin,applied,reuse clean,Matrix.smul_apply,smul_eq_mul,
    rotation,mul_diagonal,insert,wire_mul_entry,kronecker_apply]
  by_cases e : c = d
  · subst d
    rw [Matrix.one_apply_eq,mul_one,mul_one,mul_comm]
  simp [e]

theorem imprint (prep : s.Prepare k w (fun E _ _ => ready (j+1) L E))
    (act : (s.bay.pair s.bay).Family l v (fun S : Finset L =>
      control (fun x => Entrance.forward j (part S x)))) :
    Rotations s (j+1) (cost D k l) (w+v+s.area+s.area) := by
  have swapped : (s.bay.pair s.bay).Family l v (fun S : Finset L =>
      reversed (fun x => Entrance.forward j (part S x))) := by
    exact Bay.Family.permute act _ (Equiv.sumComm _ _) (Equiv.prodComm _ _)
      (by intro x y; rw [Bay.flat_pair,Bay.flat_pair,mul_comm]; rfl) _ (fun _ _ _ => rfl)
  intro m n P E _ _ _ _ z f r
  exact around (s:=s) (χ:=pure (j+1) L) (u:=s.bay) prep swapped (rotation (j+1)) (restore j) z f r

theorem third (r : Rotations s 3 k w) : Rotates s k w := by
  have eq : rotation (L:=L) 3 = fun S : Finset L => diagonal fun x => omegaPhase 3 ^ Mix.power S x := by
    funext S
    unfold rotation
    congr 1
    funext x
    exact Entrance.mask _ _ _
  unfold Rotations at r
  rw [eq] at r
  exact @r

end Phase

end FTQC.Physical
end
end
