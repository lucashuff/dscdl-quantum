module

public import FTQCParallel.Service

/-! # A raw measurement followed by a protected response

A report controls the actual circuit, with the ideal branch left in
a span of displaced columns. The comparison is made before the
subsequent refresh. The circuit can be non-Clifford.
-/

@[expose] public section
noncomputable section
namespace FTQC.Physical

open Compiler Matrix
open scoped Classical BigOperators Kronecker

variable {I J L I' J' A B X Y E : Type} [Fintype L] [DecidableEq L]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [DecidableEq E] {graph : Hardware L} {w t r d p : ℕ}

/-- A span of Pauli errors on a fixed, possibly unnormalised vector of
columns. The scalar is common to all columns of a generator. -/
def offsets (V : Op (Word I) X) (r : ℕ) := Submodule.span ℂ {U | near V r U}

omit [Fintype X] [DecidableEq X] in
theorem offsets.error (V : Op (Word I) X) {q : Error I} (h : wt q ≤ r) :
    pauli q * V ∈ offsets V r := Submodule.subset_span ⟨q,h,rfl⟩

theorem before (s : Mask L) (a : Report s) (e : Error L) :
    readK s a * pauli e = pauli e * readK s (a + project s e.1) := by
  have tag (v : Word L) : project s (v+e.1) = a + project s e.1 ↔ project s v = a := by
    change project s v + project s e.1 = a + project s e.1 ↔ _
    exact add_right_cancel_iff
  have diag (r : Report s) :
      readK s r = diagonal (fun x => if project s x = r then (1:ℂ) else 0) := by
    ext x y
    by_cases h : x=y
    · subst x
      simp [readK,record,wire]
    simp [readK,record,wire,diagonal,h]
  ext y x
  rw [diag,diagonal_mul,pauli_apply]
  by_cases k : x = y + e.1
  · subst x
    simp [pauli,readK,record,wire,tag]
  simp [pauli,readK,record,wire,k,Ne.symm k]

namespace Ports
variable (b : Ports L I J)


/-- A correction can be a circuit, including a bilinear sign. The
true report has the same meaning in every column. -/
def Valid (input : Op (Word I) X) (U : Mat (Word L)) (b' : Ports L I' J')
    (output : Op (Word I') X) (W : Word J' → Mat (Word I')) (t r : ℕ) :=
  ∀ obs z : Word J', weight (obs+z) ≤ t →
    W obs * ((b'.port z)ᴴ * (U * (b.port 0 * input))) ∈ offsets output r

omit [DecidableEq J'] [DecidableEq A] [Fintype X] [DecidableEq X] [DecidableEq Y]
  [Fintype E] [DecidableEq E] in
theorem corrected_cloud (b' : Ports L I' J') (c : CSS I' A) (M : Op A Y) (V : Op Y X)
    {T : Op (Word I') X} (h : T ∈ offsets (c.encode * M * V) r)
    (z : Word J') {K : Op (Word L × E) (X × E)}
    (a : K ∈ cloud E E (near (b'.port z * T) t)) (room : t+r ≤ w) :
    K ∈ cloud E E (b'.exit c M V w) := by
  induction a using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ u v => exact Submodule.add_mem _ u v
  | smul _ _ _ u => exact Submodule.smul_mem _ _ u
  | mem _ u =>
    obtain ⟨_,W,⟨e,he,rfl⟩,rfl⟩ := u
    induction h using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ i j => rw [Matrix.mul_add,Matrix.mul_add,add_kronecker]; exact Submodule.add_mem _ i j
    | smul _ _ _ i => rw [Matrix.mul_smul,Matrix.mul_smul,smul_kronecker]; exact Submodule.smul_mem _ _ i
    | mem _ g =>
      obtain ⟨q,hq,rfl⟩ := g
      rw [← Matrix.mul_assoc,b'.translate,Matrix.smul_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc (pauli _),pauli_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      apply cloud_in
      refine ⟨z+(b'.right e).1,b'.left e+q,
        sgn (pair (b'.right e).2 z) * sgn (pair (b'.left e).2 q.1),((wt_add _ _).trans (Nat.add_le_add
        ((wt_restrict b'.data e).trans he) hq)).trans room,?_⟩
      simp only [Matrix.mul_assoc]


omit [Fintype J] [DecidableEq J] in
omit [DecidableEq J'] [DecidableEq A] [Fintype X] [DecidableEq X] [DecidableEq Y] in
/-- Permit a bounded circuit after the raw measurement. Its input
already carries the error transported through the first circuit. -/
theorem follow (b' : Ports L I' J') (c : CSS I' A) (M : Op A Y) (V : Op Y X)
    {U : Mat (Word L)} {input : Op (Word I) X} {W : Word J' → Mat (Word I')}
    (valid : b.Valid input U b' (c.encode * M * V) W t r)
    {l : List (Slice L)} (ok : legal graph l) (obs : Word J')
    (act : ∀ z, eval l * b'.port z = b'.port z * W obs)
    (noise : Program.Noise L E p) (h : Past L) (a : ((run l).execute noise h).priv ())
    (room : charge l.length p t + r ≤ w)
    {K : Op (Word L × E) (X × E)}
    (start : K ∈ cloud E E (branch b'.mask b'.answer obs (U * (b.port 0 * input)) t)) :
    ((run l).execute noise h).K () a * K ∈ cloud E E (b'.exit c M V w) := by
  apply cloud_map start
  rintro _ ⟨v,e,rfl,he,rfl⟩ P
  let trueReport := v + project b'.mask e.1
  let z := b'.answer trueReport
  have small : weight (b'.answer v + z) ≤ t := by
    change weight (b'.answer v + (b'.answer v + (b'.right e).1)) ≤ t
    rw [← add_assoc,twiceWord,zero_add]
    exact (wt_parts _).1.trans ((wt_restrict b'.work e).trans he)
  have clean := valid _ _ small
  rw [← Matrix.mul_assoc,before,Matrix.mul_assoc]
  have first := forward l ok noise h a (after_error
    (readK b'.mask trueReport * (U * (b.port 0 * input))) he P)
  have val : eval l * (readK b'.mask trueReport * (U * (b.port 0 * input))) =
      b'.port z * (W (b'.answer v) * ((b'.port z)ᴴ * (U * (b.port 0 * input)))) := by
    rw [b'.readout,Matrix.mul_assoc (b'.port _),← Matrix.mul_assoc,act,Matrix.mul_assoc]
  rw [val] at first
  exact corrected_cloud b' c M V clean z first room


omit [DecidableEq Y] in
theorem feedback (c : CSS I A) (M : Op A X) {l : List (Slice L)}
    (ok : legal graph l) (b' : Ports L I' J') (c' : CSS I' B) (N : Op B Y) (V : Op Y X)
    (W : Word J' → Mat (Word I')) (post : ∀ z, realizes (b'.within graph) d (W z))
    (law : b.Valid (c.encode * M) (eval l) b' (c'.encode * N * V) W t r) :
    ∃ π : Program L Unit, π.Every (Layer.physical .cliffordT graph) ∧ π.depth ≤ l.length+2+d ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] (p w u : ℕ), budget l.length p w ≤ t →
      charge d p t + r ≤ u → c'.Corrects u →
      ∀ (noise : Program.Noise L E p) (h : Past L) (a : (π.execute noise h).priv ()),
        Termwise (promise ((b.boundary c E).chart w) M)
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
  apply b.transfer b' c c' M N V dist
  intro y q hq
  rw [Matrix.mul_assoc]
  refine b.follow b' c' N V law (good z) z (value z) noise h' j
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
theorem feedback (u : Ready s' c' g.layout.graph D C R)
    (terms : Terms g D C R (a+b) (charge b g.cap (budget a g.cap g.cap)+r))
    (M : Op A X) (hM : Mᴴ * M = 1) (N : Op B Y) (hN : Nᴴ * N = 1)
    {U : Mat (Bits n)} (net : realizes g.layout.graph a U) (V : Op Y X)
    (W : Word J' → Mat (Word I')) (post : ∀ z, realizes (s'.within g.layout.graph) b (W z))
    (law : s.Valid (c.encode * M) U s' (c'.encode * N * V) W (budget a g.cap g.cap) r) :
    g.Lift ((frame s c).sub M hM) ((frame s' c').sub N hN) 1 V := by
  obtain ⟨l,ok,len,rfl⟩ := net
  obtain ⟨π,hw,ht,hv⟩ := s.feedback c M ok s' c' N V W post law
  obtain ⟨base⟩ := s'.mount u.matrices g.layout.graph u.wiring u.bitCol u.bitRow u.phaseCol u.phaseRow
  obtain ⟨ρ,rw',rt,rv⟩ := base.nearest u.bitFill u.phaseFill u.phaseCol u.dist
  refine ⟨π.bind (fun _ => ρ),Program.every_bind hw (fun _ => rw'),?_,?_⟩
  · rw [one_mul]
    refine (Program.depth_bind _ (a:=3 * window D + 4) (fun _ => rt)).trans ?_
    have := terms.price
    omega
  rintro E _ _ _ p hp noise h w gate ⟨⟩ i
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
  have e := first.then_path second
  rw [Matrix.one_mul] at e
  change Termwise (((s.boundary c E).sub M hM).chart w)
    (((s'.boundary c' E).sub N hN).chart (g.b*(g.slots*p))) _ _
  rw [Boundary.sub_chart,Boundary.sub_chart]
  exact e

end Ready


namespace Allows
open Ports Ready
variable {m n D C R a b k : ℕ} {g : Bank m n}

def response (a b k : ℕ) := a+b+3^b*(1+b)+k

theorem feedback (ok : Allows g D C R (response a b k)) :
    Terms g D C R (a+b)
      (charge b g.cap (budget a g.cap g.cap) + k*budget a g.cap g.cap) := by
  obtain ⟨d,h,t⟩ := ok
  unfold response at h t
  have limit : a+b ≤ d := by omega
  have lo : g.cap ≤ budget a g.cap g.cap := Nat.le_add_right _ _
  have cost : charge b g.cap (budget a g.cap g.cap) ≤
      3^b*(1+b)*budget a g.cap g.cap := by
    rw [charge,mul_assoc,add_mul,one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ lo) _)
  have enough : charge b g.cap (budget a g.cap g.cap) + k * budget a g.cap g.cap ≤
      (1+2*C+(a+b+3^b*(1+b)+k))*budget d g.cap g.cap := by
    refine (Nat.add_le_add_right cost _).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul (by omega) (budget_mono (by omega) le_rfl le_rfl)
  have small := Rack.less t enough
  have := small.price
  exact ⟨by omega,small.margin,small.slots,small.fee,small.room,small.middle,small.comparison⟩

theorem room_in_report (ok : Allows g D C R (response a b k)) :
    k*budget a g.cap g.cap ≤ R := by
  have h := ok.feedback.middle
  unfold inside at h
  omega

end Allows


namespace Ports
variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (o : Ports L I P) (v : Ports P J Q) (s : Ports I' I J)

/-- Assign the measured sites within an existing work area. -/
def extra : Ports L I' Q :=
  ⟨(((o.site.trans (Equiv.sumCongr (Equiv.refl I) v.site)).trans
    (Equiv.sumAssoc I J Q).symm).trans (Equiv.sumCongr s.site.symm (Equiv.refl Q)))⟩

omit [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  [Fintype I'] [DecidableEq I'] [Fintype J] [DecidableEq J] [Fintype Q] [DecidableEq Q] in
theorem extra_split (x : Word L) :
    (o.extra v s).split x =
      (s.insert (v.split (o.split x).2).1 (o.split x).1, (v.split (o.split x).2).2) := by
  apply Prod.ext
  · apply s.split.injective
    rw [insert,Equiv.apply_symm_apply]
    apply Prod.ext
    · funext i
      change x ((o.extra v s).data (s.data i)) = x (o.data i)
      exact congrArg (fun a => x (o.site.symm (Sum.map id v.site.symm
        ((Equiv.sumAssoc I J Q) (Sum.inl a))))) (s.site.apply_symm_apply (Sum.inl i))
    funext j
    change x ((o.extra v s).data (s.work j)) = x (o.work (v.data j))
    exact congrArg (fun a => x (o.site.symm (Sum.map id v.site.symm
      ((Equiv.sumAssoc I J Q) (Sum.inl a))))) (s.site.apply_symm_apply (Sum.inr j))
  rfl

omit [DecidableEq J] [Fintype J] [DecidableEq I] [DecidableEq X] [Fintype X] in
omit [Fintype I] in
theorem take (z : Word J) (M : Op (Word I') X) (x : Word I) (y : X) :
    ((s.port z)ᴴ * M) x y = M (s.insert z x) y := by
  simp [port,wire,Matrix.mul_apply,insert]

omit [DecidableEq Q] [DecidableEq J] [DecidableEq P] [DecidableEq I] in
omit [DecidableEq L] [Fintype I] [Fintype J] [Fintype P] [Fintype Q] in
theorem extra_zero : (o.extra v s).port 0 * s.port 0 = o.port 0 := by
  rw [port,port,wire_mul,port]
  congr 1
  funext x
  apply (o.extra v s).split.injective
  rw [Function.comp_apply,Equiv.apply_symm_apply,o.extra_split,Equiv.apply_symm_apply]
  rfl

omit [DecidableEq J] [DecidableEq P] [DecidableEq I] [DecidableEq Q] [DecidableEq X] [Fintype X] in
omit [Fintype J] [Fintype P] in
omit [Fintype I] in
theorem collect (w : Word P) (M : Op (Word I') X) :
    (o.port w)ᴴ * ((o.extra v s).port 0 * M) =
      (if (v.split w).2 = 0 then (1:ℂ) else 0) • ((s.port (v.split w).1)ᴴ * M) := by
  ext x i
  rw [o.take,at_port,o.extra_split,insert,Equiv.apply_symm_apply,Matrix.smul_apply,s.take]
  simp only [smul_eq_mul,ite_mul,one_mul,zero_mul]

omit [DecidableEq J] [DecidableEq P] [DecidableEq Q] [Fintype Q] in
theorem first_weight (w : Word P) : weight (v.split w).1 ≤ weight w := by
  have h := wt_restrict v.data (w,0)
  exact (wt_parts _).1.trans (h.trans (by simp [wt,sites,weight]))

omit [DecidableEq J] [Fintype X] [DecidableEq X] [DecidableEq P] [DecidableEq Q] in
theorem padded {U : Mat (Word I')} {W : Word J → Mat (Word I)}
    {M N : Op (Word I) X} (good : s.Valid M U s N W t r)
    {H : Mat (Word L)} (act : H * (o.extra v s).port 0 = (o.extra v s).port 0 * U) :
    o.Valid M H o N (fun w => W (v.split w).1) t r := by
  intro a z hz
  rw [← extra_zero o v s,← Matrix.mul_assoc H,← Matrix.mul_assoc H,act]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,o.collect,Matrix.mul_smul]
  exact Submodule.smul_mem _ _ (good _ _ ((v.first_weight (a+z)).trans hz))

end Ports


namespace Bay
open Ports
variable {m n a b k D C R : ℕ} {T : Type}
    (x : Bay I A D C R) (y : Bay I B D C R)

omit [DecidableEq J] in
/-- Use the same named live sites for the entire response. Checks
and raw work each use the complementary area in their own slots. -/
theorem feedback (s : Ports I' I J)
    (f : I ↪ Fin n) (room : y.area ≤ n) (space : Fintype.card I + Fintype.card J ≤ n)
    {U : T → Mat (Word I')} (pre : Pattern a U)
    {W : T × Word J → Mat (Word I)} (after : Pattern b W)
    (V : T → Op B A)
    (law : ∀ z i, k*i ≤ R → s.Valid x.flat (U z) s (y.flat * V z) (fun w => W (z,w)) i (k*i)) :
    Menu D C R (4*D+Allows.response a b k) (fun g : Bank m n =>
      ∀ z, g.Lift (x.frame f) (y.frame f) 1 (V z)) := by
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
  exact u.feedback use.feedback _ x.iso _ y.iso net (V z)
    (fun w => W (z,(v.split w).1)) (fun w => j _) (o.padded v s (law z _ use.room_in_report) (act 0))

end Bay


namespace Ports
variable {P : Type} [Fintype P] [DecidableEq P]

def besideWord (M : Op (Word I) A) (N : Op (Word P) B) : Op (Word (I ⊕ P)) (A × B) :=
  Matrix.of fun x a => M (x ∘ Sum.inl) a.1 * N (x ∘ Sum.inr) a.2

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem arranged (M : Op (Word I) A) (N : Op (Word P) B) :
    wire (plain I P).split * besideWord M N = M ⊗ₖ N := by
  ext ⟨x,y⟩ a
  rw [wire_left]
  rfl

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem on_first (M : Op (Word I) A) (N : Op (Word P) B) {V : Mat (Word I)}
    {W : Mat (Word (I ⊕ P))}
    (eq : ∀ z, W * (plain I P).port z = (plain I P).port z * V) :
    W * besideWord M N = besideWord (V * M) N := by
  let s := plain I P
  have law := s.by_columns eq
  have inj : wire s.split.symm * wire s.split = 1 := wire_inv s.split.symm
  have h := congrArg (fun U => wire s.split.symm * U) law
  rw [← Matrix.mul_assoc,inj,Matrix.one_mul] at h
  rw [h,Matrix.mul_assoc,Matrix.mul_assoc,arranged,← mul_kronecker_mul,Matrix.one_mul,
    ← arranged,← Matrix.mul_assoc,inj,Matrix.one_mul]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem carry (M : Op (Word I) A) (N : Op (Word P) B) (V : Mat (Word I)) :
    (plain I P).embed (V ⊗ₖ (1 : Mat (Word P))) * besideWord M N =
      besideWord (V * M) N := by
  rw [embed,Matrix.mul_assoc,Matrix.mul_assoc,arranged,← mul_kronecker_mul,Matrix.one_mul,
    ← arranged,← Matrix.mul_assoc,show wire (plain I P).split.symm * wire (plain I P).split = 1
      from wire_inv (plain I P).split.symm,Matrix.one_mul]

omit [DecidableEq A] [Fintype X] [DecidableEq X] in
theorem on_second (M : Op (Word I) A) (N : Op (Word P) B) (V : Op A X) :
    besideWord M N * (V ⊗ₖ (1 : Mat B)) = besideWord (M * V) N := by
  have inj : wire (plain I P).split.symm * wire (plain I P).split = 1 :=
    wire_inv (plain I P).split.symm
  rw [← Matrix.one_mul (besideWord M N),← inj,Matrix.mul_assoc _ _ (besideWord M N),arranged,Matrix.mul_assoc,
    ← mul_kronecker_mul,Matrix.mul_one,← arranged,← Matrix.mul_assoc,inj,Matrix.one_mul]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem preserve {M M' : Op (Word I) A} (N : Op (Word P) B) (h : M' ∈ offsets M r) :
    besideWord M' N ∈ offsets (besideWord M N) r := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    obtain ⟨q,hq,eq⟩ := (plain I P).entrance e
    rw [← on_first _ _ eq]
    exact offsets.error _ (hq.trans he)
  | zero =>
    rw [show besideWord (0 : Op (Word I) A) N = 0 by ext; simp [besideWord]]
    exact Submodule.zero_mem _
  | add x y _ _ i j =>
    rw [show besideWord (x+y) N = besideWord x N + besideWord y N by ext; simp [besideWord,add_mul]]
    exact Submodule.add_mem _ i j
  | smul t x _ i =>
    rw [show besideWord (t • x) N = t • besideWord x N by ext; simp [besideWord,mul_assoc]]
    exact Submodule.smul_mem _ _ i

variable (s : Ports I' I J)

def withLive (P : Type) : Ports (I' ⊕ P) (I ⊕ P) J :=
  ⟨(((Equiv.sumCongr s.site (Equiv.refl P)).trans (Equiv.sumAssoc I J P)).trans
    (Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm J P))).trans (Equiv.sumAssoc I P J).symm⟩

omit [DecidableEq J] [DecidableEq I'] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem with_insert (z : Word J) (M : Op (Word I) A) (N : Op (Word P) B) :
    (s.withLive P).port z * besideWord M N = besideWord (s.port z * M) N := by
  ext x a
  rw [at_port,besideWord,besideWord,of_apply,of_apply,s.at_port,ite_mul,zero_mul]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem with_take (z : Word J) (M : Op (Word I') A) (N : Op (Word P) B) :
    ((s.withLive P).port z)ᴴ * besideWord M N = besideWord ((s.port z)ᴴ * M) N := by
  ext x a
  rw [take,besideWord,besideWord,of_apply,of_apply,s.take]
  have eq : (s.withLive P).insert z x ∘ Sum.inl = s.insert z (x ∘ Sum.inl) := by
    funext i
    obtain ⟨i,rfl⟩ := s.site.symm.surjective i
    cases i <;> simp [withLive,insert,split]
  rw [eq]
  rfl

omit [DecidableEq J] in
omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem live {M N : Op (Word I) A} {U : Mat (Word I')} {W : Word J → Mat (Word I)}
    (Z : Op (Word P) B) (law : s.Valid M U s N W t r) :
    (s.withLive P).Valid (besideWord M Z) ((plain I' P).embed (U ⊗ₖ (1 : Mat (Word P))))
      (s.withLive P) (besideWord N Z)
      (fun z => (plain I P).embed (W z ⊗ₖ (1 : Mat (Word P)))) t r := by
  intro a z h
  rw [s.with_insert,carry,s.with_take,carry]
  exact preserve Z (law _ _ h)

end Ports


namespace Bay
open Ports
variable {m n a b k D C R : ℕ} {T P : Type} [Fintype P] [DecidableEq P]
    (x : Bay I A D C R) (y : Bay I B D C R) (z : Bay P X D C R)

omit [Fintype A] [Fintype X] in
theorem two_flat : (x.pair z).flat = besideWord x.flat z.flat :=
  Matrix.ext (x.flat_pair z)

omit [DecidableEq J] in
theorem beside_feedback (s : Ports I' I J)
    (f : (I ⊕ P) ↪ Fin n) (room : y.area + Fintype.card J + z.area ≤ n)
    {U : T → Mat (Word I')} (pre : Pattern a U)
    {W : T × Word J → Mat (Word I)} (after : Pattern b W)
    (V : T → Op B A)
    (law : ∀ u i, k*i ≤ R → s.Valid x.flat (U u) s (y.flat * V u) (fun w => W (u,w)) i (k*i)) :
    Menu D C R (4*D+Allows.response a b k) (fun g : Bank m n =>
      ∀ u, g.Lift ((x.pair z).frame f) ((y.pair z).frame f) 1 (V u ⊗ₖ (1 : Mat X))) := by
  refine (x.pair z).feedback (y.pair z) (s.withLive P) f
    (by rw [area_pair]; omega) (by rw [Fintype.card_sum]; unfold area at room; omega)
    (pre.beside (plain I' P)) (after.beside (plain I P)) _ ?_
  intro u i hi
  rw [two_flat,two_flat,on_second]
  exact s.live z.flat (law u i hi)

end Bay

end FTQC.Physical
end
end
