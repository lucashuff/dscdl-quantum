module

public import FTQCParallel

/-! # Recovery while the origin is unknown

Change the checks using the observed differential. Analyse the
survivors in a frame determined by a true origin of the current
term. The processor does not have access to this origin.
-/

@[expose] public section
noncomputable section
namespace FTQC.Clock
open Matrix
open scoped Kronecker BigOperators

variable {I J A B L R : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

namespace Twist
open Check

def store (M : Check I J) : Mat (Word I × Word J) :=
  diagonal fun v => sgn (pair v.2 (M v.1))

def joint (p : Error I) (q : Error J) := pauli p ⊗ₖ pauli q

def onLeft (M : Check I J) (p : Error I) (q : Error J) : Error I :=
  (p.1,p.2 + trans M q.1)
def onRight (M : Check I J) (p : Error I) (q : Error J) : Error J :=
  (q.1,q.2 + M p.1)

theorem join (M N : Check I J) : store M * store N = store (M+N) := by
  rw [store,store,store,diagonal_mul_diagonal]
  simp only [LinearMap.add_apply,pair_add,sgn_add]

theorem cancel (M : Check I J) : store M * store M = 1 := by
  rw [join,show M+M = 0 from LinearMap.ext fun x => twiceWord (M x),store]
  simp only [LinearMap.zero_apply,pair_zero,sgn_zero]
  exact diagonal_one

theorem transport (M : Check I J) (p : Error I) (q : Error J) :
    joint p q * store M =
      sgn (pair q.1 (M p.1)) • (store M * joint (onLeft M p q) (onRight M p q)) := by
  ext ⟨x,y⟩ ⟨u,v⟩
  rw [store,mul_diagonal,Matrix.smul_apply,smul_eq_mul,diagonal_mul]
  simp only [joint,kroneckerMap_apply,pauli,of_apply,onLeft,onRight]
  by_cases a : u = x + p.1
  · by_cases b : v = y + q.1
    · subst u
      subst v
      simp only [ite_true,← sgn_add,add_pair,paired,map_add,pair_add]
      rw [pair_comm (M p.1) y,pair_comm (M p.1) q.1]
      congr 1
      abel_nf
      simp [show (3:Bit) = 1 by decide]
    simp [b]
  simp [a]

omit [DecidableEq J] in
theorem spread (M : Check I J) (p : Error I) (q : Error J)
    {D : ℕ} (d : Spread M D) (e : Spread (trans M) D) :
    wt (onLeft M p q) + wt (onRight M p q) ≤ (2+D)*(wt p + wt q) := by
  refine (Nat.add_le_add (wt_le_parts _) (wt_le_parts _)).trans ?_
  simp only [onLeft,onRight]
  have a := (weight_add p.2 (trans M q.1)).trans
    (Nat.add_le_add (wt_parts p).2 ((e _).trans (Nat.mul_le_mul_left _ (wt_parts q).1)))
  have b := (weight_add q.2 (M p.1)).trans
    (Nat.add_le_add (wt_parts q).2 ((d _).trans (Nat.mul_le_mul_left _ (wt_parts p).1)))
  rw [add_mul,mul_add D]
  have := (wt_parts p).1
  have := (wt_parts q).1
  omega


/-- The two cup identities at consecutive degrees. For a fixed current
origin M the two physical attachments l,r use only its differential. -/
structure Changes (c : CSS I L) (d : CSS J R) (M : Check I J)
    (X : Check A I) (Y : Check B J) (l : Check A J) (r : Check B I) : Prop where
  a : ∀ v, X v ∈ c.shifts
  b : ∀ v, Y v ∈ d.shifts
  left : ∀ v, kills d.words (l v + M (X v))
  right : ∀ v, kills c.words (r v + trans M (Y v))

variable {c : CSS I L} {d : CSS J R} {M : Check I J}
    {X : Check A I} {Y : Check B J} {l : Check A J} {r : Check B I}

theorem first (h : Changes c d M X Y l r) (a : Word A) :
    joint (X a,0) (0,l a) * (store M * (c.encode ⊗ₖ d.encode)) =
      store M * (c.encode ⊗ₖ d.encode) := by
  rw [← Matrix.mul_assoc,transport]
  simp only [onLeft,onRight,map_zero,add_zero,zero_pair,sgn_zero,one_smul,Matrix.mul_assoc]
  rw [joint,← mul_kronecker_mul,c.fixes (h.a a) (fun _ _ => zero_pair _),
    d.fixes d.shifts.zero_mem (h.left a)]

theorem second (h : Changes c d M X Y l r) (b : Word B) :
    joint (0,r b) (Y b,0) * (store M * (c.encode ⊗ₖ d.encode)) =
      store M * (c.encode ⊗ₖ d.encode) := by
  rw [← Matrix.mul_assoc,transport]
  simp only [onLeft,onRight,map_zero,add_zero,pair_zero,sgn_zero,one_smul,Matrix.mul_assoc]
  rw [joint,← mul_kronecker_mul,c.fixes c.shifts.zero_mem (h.right b),
    d.fixes (h.b b) (fun _ _ => zero_pair _)]

/-- Two consecutive degrees of the cup identity in the ordinary
cochain complexes. The second register is in the chain orientation. -/
theorem cup {U V : Type} [Fintype U] [Fintype B] [DecidableEq U]
    (Z : Check U J) (W : Check I V) (lower : Check A U) (upper : Check V B)
    (out : Check J B) (change : Check I B)
    (left : ∀ a, X a ∈ c.shifts)
    (right : ∀ b, Check.trans out b ∈ d.shifts)
    (zc : ∀ x ∈ c.words, W x = 0)
    (zd : ∀ y ∈ d.words, Check.trans Z y = 0)
    (lo : ∀ a, Z (lower a) + M (X a) = l a)
    (hi : ∀ x, out (M x) + upper (W x) = change x) :
    Changes c d M X (Check.trans out) l (Check.trans change) := by
  refine ⟨left,right,?_,?_⟩
  · intro a y hy
    rw [← lo,add_twice,pair_comm,← paired,zd y hy,zero_pair]
  intro b x hx
  rw [add_pair,paired,paired,paired,← hi,zc x hx,map_zero,add_zero,CharTwo.add_self_eq_zero]

def word (c : CSS I L) (d : CSS J R) (M : Check I J) (p : Error I) (q : Error J) :=
  store M * (joint p q * (c.encode ⊗ₖ d.encode))

theorem apply_fix {a p : Error I} (ha : a.1 ∈ c.shifts) (hu : kills c.words a.2) :
    pauli a * (pauli p * c.encode) =
      sgn (pair a.2 p.1 + pair p.2 a.1) • (pauli p * c.encode) := by
  have h : pauli a * pauli p =
      sgn (pair a.2 p.1 + pair p.2 a.1) • (pauli p * pauli a) := by
    rw [pauli_mul,pauli_mul,smul_smul,← sgn_add,add_assoc,CharTwo.add_self_eq_zero,add_zero,add_comm a p]
  rw [← Matrix.mul_assoc,h,Matrix.smul_mul,Matrix.mul_assoc,c.fixes ha hu]

theorem observe_left (h : Changes c d M X Y l r) (a : Word A) (p : Error I) (q : Error J) :
    joint (X a,0) (0,l a) * word c d M p q =
      sgn (pair (p.2) (X a) + pair (l a + M (X a)) q.1) • word c d M p q := by
  rw [word,← Matrix.mul_assoc,transport]
  simp only [onLeft,onRight,map_zero,add_zero,zero_pair,sgn_zero,one_smul,Matrix.mul_assoc]
  rw [joint,joint,← mul_kronecker_mul,← mul_kronecker_mul,
    apply_fix (h.a a) (a:=(X a,0)) (fun _ _ => zero_pair _),
    apply_fix (a:=(0,l a + M (X a))) d.shifts.zero_mem (h.left a)]
  simp only [zero_pair,pair_zero,zero_add,add_zero,sgn_add,smul_kronecker,
    kronecker_smul,Matrix.mul_smul,smul_smul]
  rw [mul_comm (sgn _)]

theorem observe_right (h : Changes c d M X Y l r) (b : Word B) (p : Error I) (q : Error J) :
    joint (0,r b) (Y b,0) * word c d M p q =
      sgn (pair (r b + trans M (Y b)) p.1 + pair q.2 (Y b)) • word c d M p q := by
  rw [word,← Matrix.mul_assoc,transport]
  simp only [onLeft,onRight,map_zero,add_zero,pair_zero,sgn_zero,one_smul,Matrix.mul_assoc]
  rw [joint,joint,← mul_kronecker_mul,← mul_kronecker_mul,
    apply_fix (a:=(0,r b + trans M (Y b))) c.shifts.zero_mem (h.right b),
    apply_fix (a:=(Y b,0)) (h.b b) (fun _ _ => zero_pair _)]
  simp only [zero_pair,pair_zero,zero_add,add_zero,sgn_add,smul_kronecker,
    kronecker_smul,Matrix.mul_smul,smul_smul]
  rw [mul_comm (sgn _)]

omit [DecidableEq J] in
/-- The extra syndrome at the changed X generators only sees the
remaining bit error through a bounded-incidence linear map. -/
theorem extra [Fintype A] [DecidableEq A] {D : ℕ}
    (edge : Check A J) (x : Word J) (s : Word A)
    (sp : Spread (Check.trans edge) D) :
    weight (s + fun a => pair (edge (Pi.single a 1)) x) ≤ weight s + D*weight x := by
  have eq : (fun a => pair (edge (Pi.single a 1)) x) = Check.trans edge x :=
    funext fun _ => pair_comm _ _
  rw [eq]
  exact (weight_add _ _).trans (Nat.add_le_add_left (sp _) _)

omit [DecidableEq I] [DecidableEq J] in
/-- The corrected cochain offset has a small residual even if
neither of the two fixed offsets was small before subtraction. -/
theorem offset {U V : Type} [Fintype U] [Fintype V] {D : ℕ}
    (δ : Check U V) (Z : Check I J) (add : Check U I) (delta : Check V J)
    (cup : ∀ x, Z (add x) = delta (δ x))
    (a : Spread add D) (b : Spread delta D) (v w : Word U) (s : Word V) :
    weight (Z (add v) + delta s) ≤ D*weight (δ v+s) ∧
    weight (add v+add w) ≤ D*weight (v+w) := by
  rw [cup,← map_add,← map_add]
  exact ⟨b _,a _⟩

end Twist

namespace Local
open Check

variable {M : Check I J} {D C G H R₀ : ℕ}

/-- The local improvement hypothesis is on genuine small syndromes.
The two sensitivity bounds concern the total available decrease in
a star pass, including on an inconsistent report. -/
structure Pass (M : Check I J) (C G H R₀ : ℕ) where
  score : Word J → ℕ
  small : ∀ s, score s ≤ weight s
  large : ∀ s, weight s ≤ C*score s
  change : ∀ s e, score (s+e) ≤ score s + weight e
  play : Word J → Word I
  gain : Word J → ℕ
  cost : ∀ s, weight (play s) + C*score (s+M (play s)) ≤ C*score s
  pay : ∀ s, gain s + G*score (s+M (play s)) ≤ G*score s
  available : ∀ x, weight x ≤ R₀ → score (M x) ≤ gain (M x)
  sensitivity : ∀ s e, gain s ≤ gain (s+e) + H*weight e

namespace Pass

variable (P : Pass M C G H R₀)

def moves (s : Word J) : ℕ → Word I
  | 0 => 0
  | n+1 => moves s n + P.play (s+M (moves s n))

def seen (s : Word J) (n : ℕ) := s + M (P.moves s n)

omit [DecidableEq I] [DecidableEq J] in
theorem update (s : Word J) (n : ℕ) :
    P.seen s (n+1) = P.seen s n + M (P.play (P.seen s n)) := by
  rw [seen,moves,map_add,← add_assoc]
  rfl

omit [DecidableEq I] [DecidableEq J] in
theorem bill (s : Word J) (n : ℕ) :
    weight (P.moves s n) + C * P.score (P.seen s n) ≤ C * P.score s := by
  induction n with
  | zero => simp [moves,seen]
  | succ n ih =>
    rw [P.update,moves]
    refine (Nat.add_le_add_right (weight_add _ _) _).trans ?_
    rw [add_assoc]
    exact (Nat.add_le_add_left (P.cost (P.seen s n)) _).trans ih

omit [DecidableEq I] [DecidableEq J] in
theorem monotone (pos : 0 < G) (s : Word J) (n : ℕ) :
    P.score (P.seen s (n+1)) ≤ P.score (P.seen s n) := by
  rw [P.update]
  exact Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_left _ _) (P.pay _)) pos

omit [DecidableEq I] [DecidableEq J] in
theorem observed (x : Word I) (e : Word J) (n : ℕ) :
    P.seen (M x+e) n = M (x + P.moves (M x+e) n) + e := by
  rw [seen,map_add,add_right_comm]

omit [DecidableEq I] [DecidableEq J] in
theorem improve (x : Word I) (e : Word J) (n : ℕ)
    (safe : weight x + C * P.score (M x+e) ≤ R₀) :
    P.score (P.seen (M x+e) n) + G*P.score (P.seen (M x+e) (n+1)) ≤
      G*P.score (P.seen (M x+e) n) + (H+1)*weight e := by
  let s := M x+e
  let t := x + P.moves s n
  have sz : weight t ≤ R₀ :=
    (weight_add _ _).trans ((Nat.add_le_add_left
      (le_trans (Nat.le_add_right _ _) (P.bill s n)) _).trans safe)
  have ok := (P.available t sz).trans (P.sensitivity _ e)
  have a : P.score (P.seen s n) ≤ P.gain (P.seen s n)+(H+1)*weight e := by
    rw [show P.seen s n = M t + e from P.observed x e n,add_mul,one_mul]
    exact (P.change _ _).trans ((Nat.add_le_add_right ok _).trans_eq (add_assoc _ _ _))
  rw [P.update]
  have b := P.pay (P.seen s n)
  change P.score (P.seen s n) + G*P.score (P.seen s n+M (P.play (P.seen s n))) ≤
      G*P.score (P.seen s n)+(H+1)*weight e
  omega

omit [DecidableEq I] [DecidableEq J] in
theorem telescope (pos : 0 < G) (x : Word I) (e : Word J) (n : ℕ)
    (safe : weight x + C * P.score (M x+e) ≤ R₀) :
    n * P.score (P.seen (M x+e) n) + G * P.score (P.seen (M x+e) n) ≤
      G * P.score (M x+e) + n*((H+1)*weight e) := by
  induction n with
  | zero => simp [seen,moves]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    have a := P.improve x e n safe
    have b := Nat.mul_le_mul_left n (P.monotone pos (M x+e) n)
    have k := P.monotone pos (M x+e) n
    omega

omit [DecidableEq I] [DecidableEq J] in
theorem residual (pos : 0 < G) (spread : Spread M D) (x : Word I) (e : Word J)
    (safe : weight x + C * P.score (M x+e) ≤ R₀) (b : ℕ) :
    b * P.score (P.seen (M x+e) (b*(G*(D+1)))) ≤
      weight x + weight e + b*((H+1)*weight e) := by
  let s := M x+e
  have eq : G*P.score s ≤ G*(D+1)*(weight x+weight e) := by
    rw [mul_assoc,add_mul,one_mul,mul_add D]
    apply Nat.mul_le_mul_left
    exact ((P.small s).trans (weight_add _ _)).trans (by have := spread x; omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos (Nat.succ_pos D))
  rw [mul_add (G*(D+1)),← mul_assoc,mul_comm (G*(D+1)) b,
    ← mul_assoc (G*(D+1)) b,mul_comm (G*(D+1)) b]
  exact (le_trans (Nat.le_add_right _ _) (P.telescope pos x e _ safe)).trans
    (Nat.add_le_add_right eq _)

def steps (b F C G D : ℕ) := (b*F*C)*(G*(D+1))

def errorCost (F C H : ℕ) := 1 + F*C*(H+1) + F

omit [DecidableEq I] [DecidableEq J] in
/-- The output represents the same corrected translate modulo S.
The coefficient of the report error is independent of b, which
sets the contraction strength. -/
theorem contract {F dist b : ℕ} (pos : 0 < G) (hb : 1 ≤ b)
    (spread : Spread M D) (fill : ∀ u, weight u ≤ dist → ∃ z, M z = M u ∧ weight z ≤ F*weight (M u))
    (S : Submodule Bit (Word I)) (distance : ∀ u, M u = 0 → weight u ≤ dist → u ∈ S)
    (x : Word I) (e : Word J)
    (safe : weight x + C*(D*weight x + weight e) ≤ R₀)
    (near : weight x + C*(D*weight x + weight e) + (weight x + errorCost F C H*weight e) ≤ dist) :
    let v := P.moves (M x+e) (steps b F C G D)
    weight v ≤ C*(D*weight x+weight e) ∧
    ∃ z, x+v+z ∈ S ∧ b*weight z ≤ weight x + b*(errorCost F C H*weight e) := by
  let n := steps b F C G D
  let s := M x+e
  let v := P.moves s n
  have init : P.score s ≤ D*weight x + weight e :=
    ((P.small s).trans (weight_add _ _)).trans (Nat.add_le_add_right (spread x) _)
  have a : weight x + C*P.score s ≤ R₀ :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left C init) _).trans safe
  have bound : weight v ≤ C*(D*weight x+weight e) :=
    (le_trans (Nat.le_add_right _ _) (P.bill s n)).trans (Nat.mul_le_mul_left C init)
  refine ⟨bound,?_⟩
  obtain ⟨z,hz,sz⟩ := fill (x+v) ((weight_add _ _).trans
    ((Nat.add_le_add_left bound _).trans (le_trans (Nat.le_add_right _ _) near)))
  have close : weight (M (x+v)) ≤ C*P.score (P.seen s n) + weight e := by
    have eq : M (x+v) = P.seen s n + e := by
      rw [show P.seen s n = M (x+v)+e from P.observed x e n,add_twice]
    rw [eq]
    exact (weight_add _ _).trans (Nat.add_le_add_right (P.large _) _)
  have radius : b*weight z ≤ weight x + b*(errorCost F C H*weight e) := by
    calc
      _ ≤ b * (F * (C * P.score (P.seen s n) + weight e)) :=
        Nat.mul_le_mul_left _ (sz.trans (Nat.mul_le_mul_left _ close))
      _ = b*F*C*P.score (P.seen s n) + b*F*weight e := by ring
      _ ≤ weight x + weight e + b*F*C*((H+1)*weight e) + b*F*weight e :=
        Nat.add_le_add_right (P.residual pos spread x e a (b*F*C)) _
      _ ≤ weight x + b*weight e + b*F*C*((H+1)*weight e) + b*F*weight e := by
        have := Nat.le_mul_of_pos_left (weight e) hb
        omega
      _ = _ := by unfold errorCost; ring
  refine ⟨z,distance _ (by rw [map_add,hz,twiceWord]) ?_,radius⟩
  have rz : weight z ≤ weight x + errorCost F C H*weight e := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [mul_add]
    exact radius.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hb) _)
  exact (weight_add _ _).trans ((Nat.add_le_add ((weight_add _ _).trans
    (Nat.add_le_add_left bound _)) rz).trans near)


omit [DecidableEq I] [DecidableEq J] in
theorem restart (s : Word J) (m n : ℕ) :
    P.seen s (m+n) = P.seen (P.seen s m) n := by
  induction n with
  | zero => simp [seen,moves]
  | succ n ih => rw [← Nat.add_assoc, P.update,ih,P.update (P.seen s m)]

omit [DecidableEq I] [DecidableEq J] in
theorem halving (pos : 0 < G) (x : Word I)
    (safe : weight x + C*P.score (M x) ≤ R₀) (n : ℕ) :
    2^n * P.score (P.seen (M x) (n*G)) ≤ P.score (M x) := by
  induction n with
  | zero => simp [seen,moves]
  | succ n ih =>
    let v := P.moves (M x) (n*G)
    have eq : P.seen (M x) (n*G) = M (x+v) := by rw [seen,map_add]
    have ready : weight (x+v) + C*P.score (M (x+v)+0) ≤ R₀ := by
      rw [add_zero,← eq]
      refine (Nat.add_le_add_right (weight_add _ _) _).trans ?_
      rw [add_assoc]
      exact (Nat.add_le_add_left (P.bill (M x) (n*G)) _).trans safe
    have step := P.telescope pos (x+v) 0 G ready
    simp only [add_zero,weight_zero,mul_zero,← mul_add] at step
    have dec := Nat.le_of_mul_le_mul_left step pos
    rw [Nat.succ_mul,P.restart,eq,pow_succ,mul_assoc, two_mul]
    rw [eq] at ih
    exact (Nat.mul_le_mul_left _ dec).trans ih

omit [DecidableEq I] [DecidableEq J] in
/-- A logarithmic number of passes suffices even when the
syndrome degree is the last degree in the complex. -/
theorem short {r n : ℕ} (pos : 0 < G) (spread : Spread M D)
    (room : r + C*(D*r) ≤ R₀) (enough : D*r < 2^n) :
    Small M (fun s => P.moves s (n*G)) r C := by
  intro x hx
  have e := (P.small (M x)).trans ((spread x).trans (Nat.mul_le_mul_left _ hx))
  have half := P.halving pos x ((Nat.add_le_add hx (Nat.mul_le_mul_left C e)).trans room) n
  have van : P.score (P.seen (M x) (n*G)) = 0 := by
    by_contra! h
    exact (Nat.not_le.mpr enough) ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans
      (half.trans e))
  have sz := P.large (P.seen (M x) (n*G))
  rw [van,mul_zero] at sz
  have hz : P.seen (M x) (n*G) = 0 := by
    funext i
    by_contra hi
    exact (Nat.not_lt_of_ge sz) (Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩)
  exact ⟨((sum_zero_iff _ _).mp hz).symm,
    (le_trans (Nat.le_add_right _ _) (P.bill _ _)).trans
      (Nat.mul_le_mul_left _ (P.small _))⟩

end Pass

/-- A response is indexed by the requested inverse contraction.
Both the radius and the report coefficient are independent of it.
The controller input is the reported string alone. -/
def Law (M : Check I J) (S : Submodule Bit (Word I)) (A r : ℕ)
    (respond : ℕ → Word J → Word I) : Prop :=
  ∀ b, 1 ≤ b → ∀ x e, weight x + weight e ≤ r →
    let v := respond b (M x+e)
    weight v ≤ A * (weight x+weight e) ∧
    ∃ z, x+v+z ∈ S ∧ b * weight z ≤ weight x + b*(A*weight e)

namespace Pass

def loss (C D H : ℕ) := C*(D+1) + errorCost C C H

omit [DecidableEq I] [DecidableEq J] in
theorem law {dist r n : ℕ} (P : Pass M C G H R₀) (pos : 0 < G)
    (spread : Spread M D) (S : Submodule Bit (Word I))
    (distance : ∀ u, M u = 0 → weight u ≤ dist → u ∈ S)
    (room : dist + C*(D*dist) ≤ R₀) (enough : D*dist < 2^n)
    (safe : r+C*((D+1)*r)+(r+errorCost C C H*r) ≤ dist) :
    Law M S (loss C D H) r (fun b s => P.moves s (steps b C C G D)) := by
  intro b hb x e small
  have le : D * weight x + weight e ≤ (D+1) * (weight x+weight e) := by
    rw [add_mul,one_mul,mul_add]
    omega
  have near := (Nat.add_le_add (Nat.add_le_add (show weight x ≤ r by omega)
    (Nat.mul_le_mul_left C (le.trans (Nat.mul_le_mul_left _ small))))
    (Nat.add_le_add (show weight x ≤ r by omega) (Nat.mul_le_mul_left (errorCost C C H)
      (show weight e ≤ r by omega)))).trans safe
  have init : weight x + C * (D*weight x + weight e) ≤ R₀ := by omega
  have fill := P.short pos spread room enough
  obtain ⟨v,z,st,sz⟩ := P.contract pos hb spread
    (F:=C) (fun u hu => ⟨_,fill u hu⟩) S distance x e init near
  refine ⟨v.trans ((Nat.mul_le_mul_left _ le).trans ?_),z,st,sz.trans ?_⟩
  · rw [loss,add_mul (C*(D+1)),← mul_assoc]
    exact Nat.le_add_right _ _
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.le_add_left _ _))) _

end Pass

namespace Law
variable {U V : Type} [Fintype U] [Fintype V]
  {N : Check U V} {S : Submodule Bit (Word I)} {T : Submodule Bit (Word U)}
  {f : ℕ → Word J → Word I} {r s K : ℕ}

omit [DecidableEq I] [DecidableEq J] in
/-- Transport through a sparse comparison. The homotopy is
required only modulo the physical stabilizers. -/
theorem transfer (law : Law M S K r f)
    (i : Check U I) (j : Check V J) (p : Check I U) (h : Check V U)
    (comm : ∀ x, j (N x) = M (i x)) (shifts : ∀ w ∈ S, p w ∈ T)
    (homotopy : ∀ x, x+p (i x)+h (N x) ∈ T)
    (d : 1 ≤ D) (a : Spread i D) (c : Spread j D)
    (m : Spread p D) (t : Spread h D) (dn : Spread N D) (small : D*s ≤ r) :
    Law N T (D*K*D+D*(D+1)) s (fun b y => p (f (b*D*D) (j y))+h y) := by
  intro b hb x e he
  have bd : 1 ≤ b*D*D := Nat.mul_pos (Nat.mul_pos hb d) d
  have top : weight (i x) + weight (j e) ≤ D*(weight x+weight e) := by
    rw [mul_add]; exact Nat.add_le_add (a _) (c _)
  let v := f (b*D*D) (M (i x)+j e)
  obtain ⟨cost,z,hz,sz⟩ := law _ bd (i x) (j e)
    (top.trans ((Nat.mul_le_mul_left _ he).trans small))
  simp only [map_add,comm]
  refine ⟨?_, p z+h e,?_,?_⟩
  · have l : weight (N x)+weight e ≤ (D+1)*(weight x+weight e) := by
      rw [add_mul,one_mul,mul_add]
      have := dn x
      omega
    calc
      _ ≤ weight (p v) + weight (h (N x)+h e) := weight_add _ _
      _ ≤ D*(K*(D*(weight x+weight e))) + D*((D+1)*(weight x+weight e)) := by
        rw [← map_add]
        exact Nat.add_le_add ((m v).trans (Nat.mul_le_mul_left _
          (cost.trans (Nat.mul_le_mul_left _ top)))) ((t _).trans
            (Nat.mul_le_mul_left _ ((weight_add _ _).trans l)))
      _ = _ := by ring
  · have shift := T.add_mem (homotopy x) (shifts _ hz)
    rw [map_add,map_add] at shift
    convert shift using 1
    change x+(p v+(h (N x)+h e))+(p z+h e) = x+p (i x)+h (N x)+(p (i x)+p v+p z)
    simp only [add_assoc]
    rw [add_left_comm (h e),twiceWord,add_zero,add_left_comm (p (i x)),
      ← add_assoc (p (i x)),twiceWord,zero_add,add_left_comm (p v)]
  · have core : b*(D*weight z) ≤ weight x + b*(D*K*D*weight e) := by
      apply Nat.le_of_mul_le_mul_left _ d
      calc
        _ = b*D*D*weight z := by ring
        _ ≤ D*weight x + b*D*D*(K*(D*weight e)) := sz.trans
          (Nat.add_le_add (a _) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (c _))))
        _ = _ := by ring
    have zz := Nat.mul_le_mul_left b ((weight_add _ _).trans (Nat.add_le_add (m z) (t e)))
    refine zz.trans ?_
    rw [mul_add]
    refine (Nat.add_le_add_right core _).trans ?_
    rw [add_assoc,add_mul (D*K*D),mul_add b]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos D)))) _) _

omit [DecidableEq I] [DecidableEq J] in
/-- At zero quantum cost one can choose enough passes for a
fresh-only exit without any assumption on dense preimages. -/
theorem fresh (law : Law M S K r f) (x : Word I) (e : Word J)
    (small : weight x + weight e ≤ r) :
    ∃ z, x+f (r+1) (M x+e)+z ∈ S ∧ weight z ≤ K * weight e := by
  obtain ⟨_,z,hz,wz⟩ := law (r+1) (Nat.succ_pos r) x e small
  refine ⟨z,hz,?_⟩
  by_contra! gt
  have bad := Nat.mul_le_mul_left (r+1) gt
  rw [Nat.mul_succ] at bad
  omega

end Law

end Local

/-! The same two-stage inequality is used for the triangular
differential and for the two sectors of a twisted period. -/
namespace Stages

def early (b K D : ℕ) := 2*b*(1+K*D)
def late (b B : ℕ) := 2*b*(1+B)
def loss (A B K D E F : ℕ) := (1+K*D)*A + B + K*E + F

theorem combine {b x y h u v w t A B K D E F : ℕ} (hb : 1 ≤ b)
    (first : early b K D * u ≤ x + early b K D * (A*h))
    (cross : v ≤ y+B*x+B*h)
    (second : late b B * w ≤ v + late b B * (K*(D*u+E*h)))
    (final : t ≤ u+w+F*h) :
    b*t ≤ x+y+b*(loss A B K D E F*h) := by
  have u₀ : 2*b*((1+K*D)*u) ≤ x+2*b*((1+K*D)*(A*h)) := by
    rw [← mul_assoc,← mul_assoc (2*b) (1+K*D)]
    exact first
  have w₀ : 2*b*w ≤ x+y+2*b*(B*h+K*(D*u+E*h)) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos B)
    rw [Nat.succ_eq_add_one,add_comm B]
    calc
      _ = late b B*w := by unfold late; ring
      _ ≤ y+B*x+B*h + late b B * (K*(D*u+E*h)) := second.trans (Nat.add_le_add_right cross _)
      _ ≤ (1+B)*(x+y)+late b B*(B*h)+late b B*(K*(D*u+E*h)) := by
        have hc : 1 ≤ late b B := Nat.mul_pos (Nat.mul_pos (by decide) hb)
          (Nat.add_pos_left (by decide) _)
        have := Nat.le_mul_of_pos_left (B*h) hc
        rw [add_mul,one_mul,mul_add B x]
        omega
      _ = _ := by unfold late; ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  calc
    _ ≤ 2*b*(u+w+F*h) := by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ final
    _ ≤ 2*b*u+(x+y+2*b*(B*h+K*(D*u+E*h))) + 2*b*(F*h) := by
      rw [mul_add (2*b) (u+w),mul_add (2*b) u]
      exact Nat.add_le_add_right (Nat.add_le_add_left w₀ _) _
    _ = 2*b*((1+K*D)*u)+(x+y)+2*b*((B+K*E+F)*h) := by ring
    _ ≤ (x+2*b*((1+K*D)*(A*h)))+(x+y)+2*b*((B+K*E+F)*h) :=
      Nat.add_le_add_right (Nat.add_le_add_right u₀ _) _
    _ ≤ x+y+2*b*((1+K*D)*(A*h))+(x+y)+2*b*((B+K*E+F)*h) := by omega
    _ = _ := by unfold loss; ring

end Stages

namespace Triangle
open Check Local

variable {U V : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
  {H : Check A I} {M : Check I J} {K : Check B U} {N : Check U V}
  {t : Check A U} {g : Check I V}
  {D F C W r s R₀ : ℕ}

def both (x : Word I) (y : Word U) : Word (I ⊕ U) := Sum.elim x y

omit [Fintype I] [DecidableEq I] [Fintype U] in
theorem obtain_pair (w : Word (I ⊕ U)) : ∃ x y, w = both x y :=
  ⟨w ∘ Sum.inl,w ∘ Sum.inr,funext fun i => by cases i <;> rfl⟩

omit [Fintype I] [DecidableEq I] [Fintype U] in
theorem both_add (x x' : Word I) (y y' : Word U) :
    both x y + both x' y' = both (x+x') (y+y') := by
  ext i
  cases i <;> rfl

omit [DecidableEq I] in
theorem mass (x : Word I) (y : Word U) : weight (both x y) = weight x + weight y := by
  classical
  have counts {T : Type} [Fintype T] (v : Word T) :
      weight v = ∑ i, if v i ≠ 0 then (1:ℕ) else 0 := by
    simp only [weight,Finset.sum_boole,Nat.cast_id]
  rw [counts,Fintype.sum_sum_type,counts,counts]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype U] in
theorem eq_zero {x : Word I} {y : Word U} : both x y = 0 ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun h => ⟨funext fun i => congrFun h (.inl i),funext fun i => congrFun h (.inr i)⟩,?_⟩
  rintro ⟨rfl,rfl⟩
  ext i
  cases i <;> rfl

def step (M : Check I J) (N : Check U V) (g : Check I V) : Check (I ⊕ U) (J ⊕ V) where
  toFun w := both (M (w ∘ Sum.inl)) (N (w ∘ Sum.inr)+g (w ∘ Sum.inl))
  map_add' a b := by
    obtain ⟨x,y,rfl⟩ := obtain_pair a
    obtain ⟨u,v,rfl⟩ := obtain_pair b
    rw [both_add,both_add]
    change both (M (x+u)) (N (y+v)+g (x+u)) = both (M x+M u) (N y+g x+(N v+g u))
    rw [map_add,map_add,map_add,add_add_add_comm (N y)]
  map_smul' c a := by
    obtain ⟨x,y,rfl⟩ := obtain_pair a
    change both (M (c • x)) (N (c • y)+g (c • x)) = c • both (M x) (N y+g x)
    rw [map_smul,map_smul,map_smul,← smul_add]
    ext i
    cases i <;> rfl

omit [Fintype I] [DecidableEq I] [Fintype U] [Fintype J] [DecidableEq J] [Fintype V] in
theorem applied (x : Word I) (y : Word U) :
    step M N g (both x y) = both (M x) (N y+g x) := rfl

omit [Fintype I] [DecidableEq I] [Fintype U] [Fintype J] [DecidableEq J] [Fintype V] [Fintype A] [Fintype B] in
theorem chain (a : ∀ x, M (H x) = 0) (b : ∀ y, N (K y) = 0)
    (c : ∀ z, g (H z) = N (t z)) (w : Word (A ⊕ B)) :
    step M N g (step H K t w) = 0 := by
  obtain ⟨x,y,rfl⟩ := obtain_pair w
  rw [applied,applied,eq_zero,a,map_add,b,c,zero_add,twiceWord]
  exact ⟨rfl,rfl⟩

omit [DecidableEq I] [DecidableEq J] in
theorem spread (a : Spread M D) (b : Spread N D) (c : Spread g D) :
    Spread (step M N g) (D+D) := by
  intro w
  obtain ⟨x,y,rfl⟩ := obtain_pair w
  rw [applied,mass,mass,add_mul,mul_add]
  have := a x
  have := b y
  have := c x
  have := weight_add (N y) (g x)
  omega

def Cycles (H : Check A I) (M : Check I J) (r : ℕ) : Prop :=
  ∀ x, M x = 0 → weight x ≤ r → x ∈ LinearMap.range H

omit [DecidableEq I] in
theorem preimage (fill : Fills H F) (x : Word I) (hx : x ∈ LinearMap.range H) :
    ∃ z, H z = x ∧ weight z ≤ F*weight x := by
  obtain ⟨w,rfl⟩ := hx
  exact fill w

def Tight (H : Check A I) (M : Check I J) (r F : ℕ) : Prop :=
  ∀ x, M x = 0 → weight x ≤ r → ∃ z, H z = x ∧ weight z ≤ F*weight x

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem cycles (a : Tight H M r F) : Cycles H M r := by
  intro x h b
  obtain ⟨y,e,_⟩ := a x h b
  exact ⟨y,e⟩

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem tight (a : Cycles H M r) (b : Fills H F) : Tight H M r F :=
  fun x h k => preimage b x (a _ h k)

omit [Fintype J] [Fintype V] [DecidableEq I] [DecidableEq J] in
/-- In the transpose, exchange the components and use the
transposed off-diagonal. No section of the induced class map. -/
theorem linear (a : Tight H M r F) (b : Tight K N s W) (c : ∀ z, g (H z) = N (t z))
    (sp : Spread t D) (top : R₀ ≤ r) (other : (1+D*F)*R₀ ≤ s) :
    Tight (step H K t) (step M N g) R₀ (F+W*(1+D*F)) := by
  intro w eq small
  obtain ⟨x,y,rfl⟩ := obtain_pair w
  rw [applied,eq_zero,sum_zero_iff] at eq
  rw [mass] at small ⊢
  obtain ⟨z,hz,sz⟩ := a x eq.1 (by omega)
  have hy : N (y+t z) = 0 := by rw [map_add,← c,hz,eq.2,twiceWord]
  have sy : weight (y+t z) ≤ (1+D*F)*(weight x+weight y) := by
    refine ((weight_add _ _).trans (Nat.add_le_add_left
      ((sp z).trans (Nat.mul_le_mul_left D sz)) _)).trans ?_
    rw [add_mul,one_mul,mul_add (D*F),mul_assoc D]
    omega
  obtain ⟨p,hp,wp⟩ := b _ hy (sy.trans ((Nat.mul_le_mul_left _ small).trans other))
  refine ⟨both z p,by rw [applied,hz,hp,add_twice],?_⟩
  rw [mass,add_mul,mul_assoc W]
  exact Nat.add_le_add (sz.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
    (wp.trans (Nat.mul_le_mul_left _ sy))

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem filling (a : Tight H M r F) (chain : ∀ v, M (H v) = 0)
    (le : F ≤ C) (all : Fintype.card A ≤ C*(r+1)) : Fills H C := by
  intro v
  by_cases sm : weight (H v) ≤ r
  · obtain ⟨w,hw,mw⟩ := a _ (chain v) sm
    exact ⟨_,hw,mw.trans (Nat.mul_le_mul_right _ le)⟩
  exact ⟨v,rfl,(weight_le v).trans (all.trans (Nat.mul_le_mul_left C (by omega)))⟩

def useBoth (g : Check I V) (a : Word J → Word I) (b : Word V → Word U)
    (w : Word (J ⊕ V)) : Word (I ⊕ U) :=
  let v := a (w ∘ Sum.inl)
  both v (b (w ∘ Sum.inr + g v))

omit [DecidableEq I] [DecidableEq J] in
/-- The noisy processor will use exactly this same triangular
order. Here the report admits a small preimage, and its last
component can be in top degree. -/
theorem short {a : Word J → Word I} {b : Word V → Word U} {q : ℕ}
    (first : Small M a r C) (second : Small N b s W)
    (fill : Tight H M q F) (c : ∀ z, g (H z) = N (t z))
    (sp : Spread t D) (sp' : Spread g D) (dm : Spread M D)
    (top : R₀ ≤ r) (mid : R₀+C*(D*R₀) ≤ q) (other : R₀+D*(F*(R₀+C*(D*R₀))) ≤ s) :
    Small (step M N g) (useBoth g a b) R₀ (C+W*(1+D*C)) := by
  intro w small
  obtain ⟨x,y,rfl⟩ := obtain_pair w
  rw [mass] at small
  have sx : weight x ≤ R₀ := by omega
  let v := a (M x)
  let z := N y+g x
  obtain ⟨hv,bv⟩ := first x (sx.trans top)
  have bound : weight (x+v) ≤ R₀+C*(D*R₀) :=
    (weight_add _ _).trans (Nat.add_le_add sx (bv.trans
      (Nat.mul_le_mul_left _ ((dm x).trans (Nat.mul_le_mul_left _ sx)))))
  obtain ⟨p,hp,wp⟩ := fill (x+v) (by rw [map_add,show M v = M x from hv,twiceWord])
    (bound.trans mid)
  have eq : N (y+t p) = z+g v := by
    rw [map_add,← c,hp,map_add,← add_assoc]
  have safe := (weight_add y (t p)).trans (Nat.add_le_add (show weight y ≤ R₀ by omega)
    ((sp p).trans (Nat.mul_le_mul_left _ (wp.trans (Nat.mul_le_mul_left _ bound)))))
  have ans := second (y+t p) (safe.trans other)
  rw [eq] at ans
  change step M N g (both v (b (z+g v))) = both (M x) z ∧
    weight (both v (b (z+g v))) ≤ (C+W*(1+D*C))*weight (both (M x) z)
  rw [applied,show M v = M x from hv,ans.1,add_twice,mass,mass,add_mul,mul_assoc W]
  refine ⟨rfl,Nat.add_le_add (bv.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
    (ans.2.trans (Nat.mul_le_mul_left _ ?_))⟩
  refine ((weight_add _ _).trans (Nat.add_le_add_left
    ((sp' v).trans (Nat.mul_le_mul_left _ bv)) _)).trans ?_
  rw [add_mul,one_mul,mul_add (D*C),mul_assoc D]
  omega

def bump (C : ℕ) := 1+C+(1+C)
def drag (D F C : ℕ) := D*F*bump C
def scale (D F C : ℕ) := 1 + drag D F C + D*(1+C)

theorem shrink {a b x h : ℕ} (ha : 1 ≤ a) (hz : a*x ≤ b + a*h) :
    x ≤ b+h := by
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [mul_add]
  exact hz.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ ha) _)

omit [Fintype B] [DecidableEq I] [DecidableEq J] in
/-- A single observed tuple is used in both decisions. The
primitive p never enters either decision or the correction. -/
theorem clock {a : ℕ → Word J → Word I} {b : ℕ → Word V → Word U}
    (first : Law M (LinearMap.range H) C r a) (second : Law N (LinearMap.range K) W s b)
    (fill : Fills H F) (c : ∀ z, g (H z) = N (t z))
    (sp : Spread t D) (sp' : Spread g D)
    (top : R₀ ≤ r) (other : scale D F C*R₀ ≤ s) :
    Law (step M N g) (LinearMap.range (step H K t))
      (C + W*scale D F C + Stages.loss C (drag D F C) W D 1 0)
      R₀ (fun j => useBoth g (a (Stages.early j W D)) (b (Stages.late j (drag D F C)))) := by
  intro j hj w err small
  obtain ⟨x,y,rfl⟩ := obtain_pair w
  obtain ⟨e,d,rfl⟩ := obtain_pair err
  rw [mass,mass] at small
  let m := weight x+weight y+(weight e+weight d)
  let i := Stages.early j W D
  let B := drag D F C
  let l := Stages.late j B
  have hi : 1 ≤ i := Nat.mul_pos (Nat.mul_pos (by decide) hj) (Nat.add_pos_left (by decide) _)
  have hl : 1 ≤ l := Nat.mul_pos (Nat.mul_pos (by decide) hj) (Nat.add_pos_left (by decide) _)
  have cap : weight x+weight e ≤ m := by unfold m; omega
  let v := a i (M x+e)
  obtain ⟨bv,z,hz,sz⟩ := first i hi x e (cap.trans (small.trans top))
  have zbound : weight z ≤ (1+C)*(weight x+weight e) := by
    rw [add_mul,one_mul,mul_add C]
    have := shrink hi sz
    omega
  obtain ⟨p,hp,wp⟩ := preimage fill (x+v+z) hz
  have wtp : weight (t p) ≤ B*(weight x+weight e) := by
    refine ((sp p).trans (Nat.mul_le_mul_left _ wp)).trans ?_
    rw [show B = D*F*bump C from rfl,mul_assoc (D*F),mul_assoc D]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    rw [bump,add_mul,add_mul,one_mul]
    exact (weight_add _ _).trans (Nat.add_le_add ((weight_add _ _).trans
      (Nat.add_le_add (Nat.le_add_right _ _) bv)) (by simpa only [add_mul,one_mul] using zbound))
  let y' := y+t p
  let d' := d+g z
  have eq : N y'+d' = N y+g x+d+g v := by
    unfold y' d'
    rw [map_add,← c,hp,map_add,map_add]
    abel_nf
    simp [two_smul,twiceWord]
  have sy : weight y' ≤ weight y+B*(weight x+weight e) :=
    (weight_add _ _).trans (Nat.add_le_add_left wtp _)
  have sd : weight d' ≤ weight d+D*weight z :=
    (weight_add _ _).trans (Nat.add_le_add_left (sp' _) _)
  have budget : weight y'+weight d' ≤ scale D F C*m := by
    refine (Nat.add_le_add sy sd).trans ?_
    rw [add_add_add_comm,scale,add_mul,add_mul,one_mul,mul_assoc D]
    exact (Nat.add_le_add (show weight y+weight d ≤ m by unfold m; omega)
      (Nat.add_le_add (Nat.mul_le_mul_left B cap)
        (Nat.mul_le_mul_left D (zbound.trans (Nat.mul_le_mul_left _ cap))))).trans_eq
          (add_assoc _ _ _).symm
  let u := b l (N y'+d')
  obtain ⟨bu,q,hq,sq⟩ := second l hl y' d'
    (budget.trans ((Nat.mul_le_mul_left _ small).trans other))
  rw [applied,both_add]
  change weight (both v (b l (N y+g x+d+g v))) ≤ _ ∧
    ∃ z', both x y + both v (b l (N y+g x+d+g v)) + z' ∈ _ ∧ _
  rw [← eq,mass,mass,mass]
  refine ⟨?_,both z q,?_,?_⟩
  · refine (Nat.add_le_add (bv.trans (Nat.mul_le_mul_left _ cap))
      (bu.trans (Nat.mul_le_mul_left _ budget))).trans ?_
    rw [add_mul (C+_),add_mul C,mul_assoc W]
    exact Nat.le_add_right _ _
  · obtain ⟨k,hk⟩ := hq
    refine ⟨both p k,?_⟩
    rw [applied,hp,hk,both_add,both_add]
    change both (x+v+z) (y+t p+u+q+t p) = both (x+v+z) (y+u+q)
    rw [add_right_comm _ (t p) u,add_right_comm _ (t p) q,add_twice]
  · rw [mass]
    have v0 : weight y' ≤ weight y+B*weight x+B*(weight e+weight d) := by
      rw [mul_add B,← add_assoc] at sy
      rw [mul_add B (weight e),← add_assoc]
      omega
    have u0 := sz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.le_add_right (weight e) (weight d)))) _)
    have q0 := sq.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left W (show weight d' ≤ D*weight z+1*(weight e+weight d) by
        rw [one_mul]; omega))) _)
    have res := Stages.combine (F:=0) (t:=weight z+weight q) hj u0 v0 q0 (by simp)
    exact res.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) _)

end Triangle

namespace Period
open Check Local

variable [Fintype A] {M : Check I J} {N : Check I A}
  {S T : Submodule Bit (Word I)} {L₀ : Check I I} {B₀ : Check I A}
  {D C W r s R₀ h : ℕ}
  {a : ℕ → Word J → Word I} {b : ℕ → Word A → Word I}

def side (D C : ℕ) := D*C + 1
def radius (D C : ℕ) := 1+side D C+1+D*(1+C)
def charge (D C W : ℕ) := Stages.loss (C+1) (side D C) W D 1 1

def move (a : ℕ → Word J → Word I) (W D : ℕ) := a (Stages.early 2 W D)
def finish (b : ℕ → Word A → Word I) (D C : ℕ) := b (Stages.late 2 (side D C))

omit [DecidableEq I] [DecidableEq J] in
/-- Untwisted coordinates for the true origin. L₀ is the
additional phase caused by a physical bit correction. B₀
is the extra syndrome read by the changed generators. The
four direct changes and the two inaccurate reports can be
arbitrary within the total budget h. -/
theorem correct (first : Law M S C r a) (second : Law N T W s b)
    (spread : Spread L₀ D) (edge : Spread B₀ D) (vanish : ∀ v ∈ S, B₀ v = 0)
    (top : R₀ ≤ r) (other : radius D C*R₀ ≤ s)
    (x z : Word I) (e : Word J) (d : Word A) (ξ η ρ σ : Word I)
    (damage : weight e+weight d+weight ξ+weight η+weight ρ+weight σ ≤ h)
    (small : weight x+weight z+h ≤ R₀) :
    let v := move a W D (M x+e)
    let x₁ := x+v+ξ
    let z₁ := z+L₀ v+η
    let u := finish b D C (N z₁+B₀ x₁+d)
    ∃ x₂ z₂, x₁+ρ+x₂ ∈ S ∧ z₁+u+σ+z₂ ∈ T ∧
      2*(weight x₂+weight z₂) ≤ weight x+weight z+2*(charge D C W*h) := by
  let i := Stages.early 2 W D
  let j := Stages.late 2 (side D C)
  have hi : 1 ≤ i := Nat.mul_pos (by decide) (Nat.add_pos_left (by decide) _)
  have hj : 1 ≤ j := Nat.mul_pos (by decide) (Nat.add_pos_left (by decide) _)
  let v := move a W D (M x+e)
  let l := z+L₀ v+η
  obtain ⟨bv,y,hy,sy⟩ := first i hi x e (by omega)
  let k := y+ξ
  have right : B₀ (x+v+ξ) = B₀ k := by
    have va : B₀ (x+v+y) = 0 := vanish _ hy
    rw [map_add,sum_zero_iff] at va
    rw [map_add,va,← map_add]
  have k₀ : i*weight k ≤ weight x+i*((C+1)*h) := by
    refine (Nat.mul_le_mul_left i (weight_add y ξ)).trans ?_
    rw [mul_add,add_mul C,one_mul,mul_add i (C*h),← add_assoc]
    exact Nat.add_le_add (sy.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (by omega))) _)) (Nat.mul_le_mul_left _ (by omega))
  have cross : weight l ≤ weight z+side D C*weight x+side D C*h := by
    have sp := (spread v).trans (Nat.mul_le_mul_left _ bv)
    rw [← mul_assoc,mul_add] at sp
    have hf := Nat.mul_le_mul_left (D*C) (show weight e ≤ h by omega)
    refine (weight_add _ _).trans ?_
    have := weight_add z (L₀ v)
    simp only [side,add_mul,one_mul]
    omega
  let delta := B₀ k+d
  have seen : weight delta ≤ D*weight k+1*h := by
    rw [one_mul]
    exact (weight_add _ _).trans (Nat.add_le_add (edge k) (by omega))
  have safe : weight l+weight delta ≤ s := by
    have y₀ : weight k ≤ (1+C)*R₀ := by
      refine (weight_add y ξ).trans ?_
      have := Triangle.shrink hi sy
      have := Nat.mul_le_mul_left C (show weight e ≤ R₀ by omega)
      rw [add_mul,one_mul]
      omega
    refine le_trans ?_ other
    have := Nat.mul_le_mul_left D y₀
    have := Nat.mul_le_mul_left (side D C) (show weight x+h ≤ R₀ by omega)
    rw [mul_add] at this
    rw [radius,add_mul,add_mul,add_mul,one_mul,mul_assoc D]
    omega
  obtain ⟨_,q,hq,sq⟩ := second j hj l delta safe
  refine ⟨k+ρ,q+σ,?_,?_,?_⟩
  · change x+v+ξ+ρ+(y+ξ+ρ) ∈ S
    rw [← add_assoc,add_right_comm _ ρ (y+ξ),add_twice,← add_assoc,
      add_right_comm _ ξ y,add_twice]
    exact hy
  · change l+finish b D C (N l+B₀ (x+v+ξ)+d)+σ+(q+σ) ∈ T
    rw [right,add_assoc (N l),← add_assoc,add_right_comm _ σ q,add_twice]
    exact hq
  · have q₀ := sq.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ seen)) _)
    apply Stages.combine (show 1 ≤ 2 by decide) k₀ cross q₀
    have := weight_add k ρ
    have := weight_add q σ
    omega

end Period

/-! A period charges the sum of all fresh weights across the
installation. The allowance can concentrate on one block. -/
namespace Wait

variable {K r h n w u v : ℕ}

theorem collect {ι : Type} [Fintype ι] (x y d : ι → ℕ)
    (step : ∀ i, x i+d i ≤ r → 2*y i ≤ x i + 2*K*d i)
    (budget : ∑ i, d i ≤ h) (small : (∑ i, x i)+h ≤ r) :
    2*(∑ i, y i) ≤ (∑ i, x i)+2*K*h := by
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left _ budget) _)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => step i
    ((Nat.add_le_add (Finset.single_le_sum (f:=x) (by intros; omega) hi)
      ((Finset.single_le_sum (f:=d) (by intros; omega) hi).trans budget)).trans small)

theorem ticks {ι : Type} [Fintype ι] {p : ℕ} (d : Fin n → ι → ℕ)
    (per : ∀ i, ∑ j, d i j ≤ p) :
    ∑ j, ∑ i, d i j ≤ n*p := by
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per i)

/-- A guard is an implication. Admission to the next correcting
ball is proved by the induction, not inserted into the path. -/
inductive Run (K r h w : ℕ) : ℕ → ℕ → Prop
  | start : Run K r h w 0 w
  | step {n u v : ℕ} (prefixRun : Run K r h w n u)
      (period : u+h ≤ r → 2*v ≤ u+2*K*h) : Run K r h w (n+1) v

theorem total (path : Run K r h w n v) (safe : w+(2*K+1)*h ≤ r) :
    2^n*v+2*K*h ≤ w+2^n*(2*K*h) ∧ v ≤ w+2*K*h := by
  induction path with
  | start => simp
  | @step n u v prev step ih =>
    rw [add_mul (2*K),one_mul] at safe
    have next := step (by omega)
    have push := Nat.mul_le_mul_left (2^n) next
    rw [mul_add,← mul_assoc] at push
    rw [pow_succ,show (2:ℕ)^n*2*(2*K*h) = 2*(2^n*(2*K*h)) by ring]
    omega

theorem flush {p Q : ℕ} (path : Run K r h w n v) (safe : w+(2*K+1)*h ≤ r)
    (entrance : w ≤ Q*(u+p)) (enough : 2*Q ≤ 2^n) :
    2*v ≤ u+p+4*K*h := by
  have est := (total path safe).1
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^n by positivity)
  calc
    _ = 2*(2^n*v) := by ring
    _ ≤ 2*(w+2^n*(2*K*h)) := Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _) est)
    _ = 2*w+2^n*(4*K*h) := by ring
    _ ≤ 2^n*(u+p)+2^n*(4*K*h) := by
      refine Nat.add_le_add_right ((Nat.mul_le_mul_left 2 entrance).trans ?_) _
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ enough
    _ = _ := (mul_add _ _ _).symm

structure Costs where
  start : ℕ
  error : ℕ
  undo : ℕ
  charge : ℕ
  slots : ℕ

namespace Costs
variable (c : Costs)

/-- The persistent offset report can have error proportional
to the incoming translate as well as fresh faults. -/
def first := c.start+(2*c.charge+1)*(c.slots+c.error)
def before := c.undo*(c.first+(c.slots+c.error))
def need := c.first+c.before+(2*c.charge+1)*c.slots
def reserve := 1+4*c.charge*c.slots

variable {c} {a d p y m z : ℕ}

/-- Arbitrarily many periods on the unknown origin, removal
of the estimated origin, followed by one fixed flush. -/
theorem piece
    (enter : a ≤ c.start*(w+p)) (report : d ≤ c.error*(w+p))
    (held : Run c.charge r (c.slots*p+d) a n u)
    (remove : y ≤ c.undo*(u+(c.slots*p+d)))
    (plain : Run c.charge r (c.slots*p) y m z)
    (safe : c.need*(w+p) ≤ r) (enough : 2*c.before ≤ 2^m) :
    u ≤ c.first*(w+p) ∧ y ≤ c.before*(w+p) ∧
    2*z ≤ w+c.reserve*p := by
  have budget : c.slots*p+d ≤ (c.slots+c.error)*(w+p) := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) report
  have ball : a+(2*c.charge+1)*(c.slots*p+d) ≤ c.first*(w+p) := by
    rw [first,add_mul c.start,mul_assoc]
    exact Nat.add_le_add enter (Nat.mul_le_mul_left _ budget)
  rw [need,add_mul,add_mul] at safe
  have middle := (total held (ball.trans (show c.first*(w+p) ≤ r by omega))).2
  have su : u ≤ c.first*(w+p) := middle.trans ((Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans ball)
  have sy : y ≤ c.before*(w+p) := by
    rw [before,mul_assoc,add_mul c.first]
    exact remove.trans (Nat.mul_le_mul_left _ (Nat.add_le_add su budget))
  have good : y+(2*c.charge+1)*(c.slots*p) ≤ r := by
    refine (Nat.add_le_add sy (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.le_add_left p w)))).trans ?_
    rw [← mul_assoc]
    omega
  refine ⟨su,sy,(flush plain good sy enough).trans_eq ?_⟩
  unfold reserve
  ring

/-- Admission uses the installed width N. The output cap is
the same as the incoming cap, even when the number of waits
depends on the path. -/
theorem admitted {N loss denom b slots : ℕ}
    (floor : N < loss*(r+1)) (budget : p*denom ≤ N)
    (room : loss*c.need*(b*slots+1) ≤ denom)
    (starting : w ≤ b*(slots*p)) : c.need*(w+p) ≤ r := by
  by_contra! bad
  apply (Nat.not_le.mpr floor)
  calc
    _ ≤ loss*(c.need*(w+p)) := Nat.mul_le_mul_left _ bad
    _ ≤ loss*(c.need*(b*(slots*p)+p)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right starting _))
    _ = loss*c.need*(b*slots+1)*p := by ring
    _ ≤ p*denom := by
      rw [mul_comm p]
      exact Nat.mul_le_mul_right p room
    _ ≤ N := budget

structure Piece (c : Costs) (r p w z : ℕ) where
  a : ℕ
  d : ℕ
  u : ℕ
  y : ℕ
  n : ℕ
  m : ℕ
  enter : a ≤ c.start*(w+p)
  report : d ≤ c.error*(w+p)
  held : Run c.charge r (c.slots*p+d) a n u
  remove : y ≤ c.undo*(u+(c.slots*p+d))
  plain : Run c.charge r (c.slots*p) y m z
  enough : 2*c.before ≤ 2^m

theorem continue_bound {N loss denom b slots : ℕ}
    (floor : N < loss*(r+1)) (budget : p*denom ≤ N)
    (room : loss*c.need*(b*slots+1) ≤ denom) (margin : c.reserve ≤ b*slots)
    (path : Relation.ReflTransGen (fun x y => Nonempty (Piece c r p x y)) w z)
    (starting : w ≤ b*(slots*p)) : z ≤ b*(slots*p) := by
  induction path with
  | refl => exact starting
  | tail _ link ih =>
    obtain ⟨f⟩ := link
    have out := (piece f.enter f.report f.held f.remove f.plain
      (admitted floor budget room ih) f.enough).2.2
    have := Nat.mul_le_mul_right p margin
    rw [mul_assoc] at this
    omega

end Costs
end Wait

namespace Pair
open Check Triangle Twist Local

variable {U V : Type} {c : CSS I L} {d : CSS J R}

def together (M : Check I U) (N : Check J V) : Check (I ⊕ J) (U ⊕ V) := step M N 0

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem together_apply (M : Check I U) (N : Check J V) (x : Word I) (y : Word J) :
    together M N (both x y) = both (M x) (N y) := by rw [together,applied,LinearMap.zero_apply,add_zero]

def exchange (M : Check I V) (N : Check J U) : Check (I ⊕ J) (U ⊕ V) where
  toFun w := both (N (w ∘ Sum.inr)) (M (w ∘ Sum.inl))
  map_add' a b := by
    obtain ⟨x,y,rfl⟩ := obtain_pair a
    obtain ⟨u,v,rfl⟩ := obtain_pair b
    rw [both_add,both_add]
    exact congrArg₂ both (map_add N y v) (map_add M x u)
  map_smul' a w := by
    obtain ⟨x,y,rfl⟩ := obtain_pair w
    change both (N (a • y)) (M (a • x)) = a • both (N y) (M x)
    rw [map_smul,map_smul]
    ext i
    cases i <;> rfl

variable [Fintype A] [Fintype B] [Fintype U] [Fintype V]

omit [DecidableEq I] [DecidableEq J] in
theorem spread {M : Check I V} {N : Check J U} {D : ℕ} (a : Spread M D) (b : Spread N D) :
    Spread (exchange M N) D := by
  intro w
  obtain ⟨x,y,rfl⟩ := obtain_pair w
  change weight (both (N y) (M x)) ≤ _
  rw [mass,mass,mul_add,add_comm]
  exact Nat.add_le_add (a x) (b y)

omit [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J] in
theorem parallel {H : Check A I} {M : Check I U} {K : Check B J} {N : Check J V}
    {C r : ℕ} {f : ℕ → Word U → Word I} {g : ℕ → Word V → Word J}
    (a : Law M (LinearMap.range H) C r f) (b : Law N (LinearMap.range K) C r g) :
    Law (together M N) (LinearMap.range (together H K)) C r
      (fun j w => both (f j (w ∘ Sum.inl)) (g j (w ∘ Sum.inr))) := by
  intro i hi w u small
  obtain ⟨x,y,rfl⟩ := obtain_pair w
  obtain ⟨e,l,rfl⟩ := obtain_pair u
  rw [mass,mass] at small
  obtain ⟨v,z,⟨p,hp⟩,sz⟩ := a i hi x e (by omega)
  obtain ⟨t,q,⟨k,hk⟩,sq⟩ := b i hi y l (by omega)
  rw [together_apply,both_add]
  change weight (both (f i (M x+e)) (g i (N y+l))) ≤ _ ∧ _
  refine ⟨?_,both z q,⟨both p k,?_⟩,?_⟩
  · rw [mass,mass,mass,add_add_add_comm (weight x),mul_add]
    exact Nat.add_le_add v t
  · rw [together_apply,hp,hk,both_add,both_add]; rfl
  rw [mass,mass,mass,mul_add i,mul_add C,mul_add i (C*weight e)]
  omega

variable (P : Checks c U A) (Q : Checks d V B) (M : Check I J)
    (l : Check A J) (r : Check B I)

def turn := exchange M (Check.trans M)

def leak [DecidableEq A] [DecidableEq B] :=
  exchange (Check.trans (r+(Check.trans M).comp (Check.trans Q.phase)))
    (Check.trans (l+M.comp (Check.trans P.phase)))

def shifts := together (Check.trans P.phase) (Check.trans Q.phase)
def signs := together (Check.trans P.bit) (Check.trans Q.bit)

omit [Fintype A] in
theorem in_signs (x : Word U) : kills c.words (Check.trans P.bit x) := by
  intro w hw
  rw [paired,(P.bit_ker w).mpr hw,pair_zero]

variable [DecidableEq A] [DecidableEq B]
variable {P Q M l r}

omit [Fintype U] [Fintype V] in
theorem silent (h : Changes c d M (Check.trans P.phase) (Check.trans Q.phase) l r) :
    ∀ v ∈ LinearMap.range (shifts P Q), leak P Q M l r v = 0 := by
  rintro _ ⟨w,rfl⟩
  obtain ⟨x,y,rfl⟩ := obtain_pair w
  rw [shifts,together_apply]
  apply eq_zero.mpr
  constructor
  · funext i
    exact (pair_comm _ _).trans (h.left (Pi.single i 1) _ (d.sub (h.b y)))
  · funext j
    exact (pair_comm _ _).trans (h.right (Pi.single j 1) _ (c.sub (h.a x)))

def matrix (c : CSS I L) (d : CSS J R) (M : Check I J)
    (x z : Word (I ⊕ J)) : Op (Word I × Word J) (L × R) :=
  word c d M (x ∘ Sum.inl,z ∘ Sum.inl) (x ∘ Sum.inr,z ∘ Sum.inr)

def paulis (x z : Word (I ⊕ J)) := joint (x ∘ Sum.inl,z ∘ Sum.inl) (x ∘ Sum.inr,z ∘ Sum.inr)

theorem updated (v w x z : Word (I ⊕ J)) :
    ∃ a : ℂ, paulis v w * matrix c d M x z =
      a • matrix c d M (x+v) (z+(w+turn M v)) := by
  obtain ⟨x,y,rfl⟩ := obtain_pair x
  obtain ⟨z,t,rfl⟩ := obtain_pair z
  obtain ⟨v,p,rfl⟩ := obtain_pair v
  obtain ⟨w,q,rfl⟩ := obtain_pair w
  rw [show turn M (both v p) = both (Check.trans M p) (M v) from rfl,
    both_add,both_add,both_add]
  change ∃ a : ℂ, joint (v,w) (p,q) * word c d M (x,z) (y,t) =
    a • word c d M (x+v,z+(w+Check.trans M p)) (y+p,t+(q+M v))
  rw [word,← Matrix.mul_assoc,transport,Matrix.smul_mul,Matrix.mul_assoc,← Matrix.mul_assoc
    (joint (onLeft M (v,w) (p,q)) (onRight M (v,w) (p,q)))]
  unfold joint
  rw [← mul_kronecker_mul,pauli_mul,pauli_mul,smul_kronecker,kronecker_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,smul_smul,smul_smul,
    add_comm (onLeft _ _ _),add_comm (onRight _ _ _)]
  exact ⟨_,rfl⟩

theorem representative {p q : Error I} (a : (p+q).1 ∈ c.shifts)
    (b : kills c.words (p+q).2) :
    ∃ s : ℂ, pauli p * c.encode = s • (pauli q * c.encode) := by
  have eq := congrArg (fun Y : Op (Word I) L => pauli q * Y) (c.fixes (p:=p+q) a b)
  simp only [← Matrix.mul_assoc,pauli_mul,Matrix.smul_mul,
    show q+(p+q) = p by rw [add_left_comm,twiceError,add_zero]] at eq
  refine ⟨sgn (pair q.2 (p+q).1),?_⟩
  rw [← eq,smul_smul,← sgn_add,CharTwo.add_self_eq_zero,sgn_zero,one_smul]

omit [DecidableEq A] [DecidableEq B] in
theorem reduce (h : Changes c d M (Check.trans P.phase) (Check.trans Q.phase) l r)
    {x z x' z' : Word (I ⊕ J)}
    (hx : x+x' ∈ LinearMap.range (shifts P Q))
    (hz : z+z' ∈ LinearMap.range (signs P Q)) :
    ∃ a : ℂ, matrix c d M x z = a • matrix c d M x' z' := by
  obtain ⟨v,hv⟩ := hx
  obtain ⟨w,hw⟩ := hz
  obtain ⟨u,y,rfl⟩ := obtain_pair v
  obtain ⟨p,q,rfl⟩ := obtain_pair w
  rw [shifts,together_apply] at hv
  rw [signs,together_apply] at hw
  have pu := h.a u
  have py := h.b y
  have pp := in_signs P p
  have pq := in_signs Q q
  rw [show Check.trans P.phase u = x ∘ Sum.inl + x' ∘ Sum.inl from
    congrArg (fun k => k ∘ Sum.inl) hv] at pu
  rw [show Check.trans Q.phase y = x ∘ Sum.inr + x' ∘ Sum.inr from
    congrArg (fun k => k ∘ Sum.inr) hv] at py
  rw [show Check.trans P.bit p = z ∘ Sum.inl + z' ∘ Sum.inl from
    congrArg (fun k => k ∘ Sum.inl) hw] at pp
  rw [show Check.trans Q.bit q = z ∘ Sum.inr + z' ∘ Sum.inr from
    congrArg (fun k => k ∘ Sum.inr) hw] at pq
  obtain ⟨s,hs⟩ := representative (p:=(x ∘ Sum.inl,z ∘ Sum.inl))
    (q:=(x' ∘ Sum.inl,z' ∘ Sum.inl)) pu pp
  obtain ⟨t,ht⟩ := representative (p:=(x ∘ Sum.inr,z ∘ Sum.inr))
    (q:=(x' ∘ Sum.inr,z' ∘ Sum.inr)) py pq
  refine ⟨s*t,?_⟩
  rw [matrix,word,joint,← mul_kronecker_mul,hs,ht,smul_kronecker,kronecker_smul,
    Matrix.mul_smul,Matrix.mul_smul,smul_smul,mul_kronecker_mul]
  rfl

def reading (P : Checks c U A) (Q : Checks d V B) (M : Check I J)
    (l : Check A J) (r : Check B I) (x z : Word (I ⊕ J)) :=
  together P.phase Q.phase z + leak P Q M l r x

omit [Fintype U] [Fintype V] in
theorem left_read (h : Changes c d M (Check.trans P.phase) (Check.trans Q.phase) l r)
    (a : A) (x z : Word (I ⊕ J)) :
    joint (Check.trans P.phase (Pi.single a 1),0) (0,l (Pi.single a 1)) * matrix c d M x z =
      sgn (reading P Q M l r x z (.inl a)) • matrix c d M x z := by
  rw [matrix,observe_left h]
  congr 2
  change pair (z ∘ Sum.inl) (Check.trans P.phase (Pi.single a 1)) +
    pair (l (Pi.single a 1)+M (Check.trans P.phase (Pi.single a 1))) (x ∘ Sum.inr) =
    P.phase (z ∘ Sum.inl) a + pair (x ∘ Sum.inr)
      (l (Pi.single a 1)+M (Check.trans P.phase (Pi.single a 1)))
  rw [pair_comm (z ∘ Sum.inl),paired,pair_comm (Pi.single a 1),pair_single,pair_comm]

omit [Fintype U] [Fintype V] in
theorem right_read (h : Changes c d M (Check.trans P.phase) (Check.trans Q.phase) l r)
    (a : B) (x z : Word (I ⊕ J)) :
    joint (0,r (Pi.single a 1)) (Check.trans Q.phase (Pi.single a 1),0) * matrix c d M x z =
      sgn (reading P Q M l r x z (.inr a)) • matrix c d M x z := by
  obtain ⟨z,t,rfl⟩ := obtain_pair z
  rw [matrix,observe_right h,reading,together_apply]
  congr 2
  change pair (r (Pi.single a 1)+Check.trans M (Check.trans Q.phase (Pi.single a 1)))
    (x ∘ Sum.inl) + pair t (Check.trans Q.phase (Pi.single a 1)) =
    Q.phase t a + pair (x ∘ Sum.inl)
      (r (Pi.single a 1)+Check.trans M (Check.trans Q.phase (Pi.single a 1)))
  rw [add_comm,pair_comm t,paired,pair_comm (Pi.single a 1),pair_single,pair_comm]

/-- On a single Pauli term the two actual reported strings
determine the corrections. The output has the same encoded
operator, up to the outside scalar and the bounded translate. -/
theorem term {a : ℕ → Word (U ⊕ V) → Word (I ⊕ J)}
    {b : ℕ → Word (A ⊕ B) → Word (I ⊕ J)} {C W f D s t R₀ : ℕ}
    (h : Changes c d M (Check.trans P.phase) (Check.trans Q.phase) l r)
    (hx : Law (together P.bit Q.bit) (LinearMap.range (shifts P Q)) C s a)
    (hz : Law (together P.phase Q.phase) (LinearMap.range (signs P Q)) W t b)
    (sp : Spread (turn M) D) (edge : Spread (leak P Q M l r) D)
    (top : R₀ ≤ s) (other : Period.radius D C * R₀ ≤ t)
    (x z : Word (I ⊕ J)) (e : Word (U ⊕ V)) (d' : Word (A ⊕ B))
    (ξ η ρ σ : Word (I ⊕ J))
    (damage : weight e+weight d'+weight ξ+weight η+weight ρ+weight σ ≤ f)
    (small : weight x+weight z+f ≤ R₀) :
    let v := Period.move a W D (together P.bit Q.bit x+e)
    let u := Period.finish b D C (reading P Q M l r (x+v+ξ) (z+turn M v+η)+d')
    ∃ x₂ z₂, ∃ k : ℂ, paulis ρ (u+σ+turn M ρ) *
      (paulis (v+ξ) (η+turn M ξ) * matrix c d M x z) = k • matrix c d M x₂ z₂ ∧
        2*(weight x₂+weight z₂) ≤ weight x+weight z+2*(Period.charge D C W*f) := by
  intro v u
  obtain ⟨x₂,z₂,xx,zz,sz⟩ :=
    Period.correct hx hz sp edge (silent h) top other x z e d' ξ η ρ σ damage small
  obtain ⟨k,eq⟩ := updated (M:=M) (c:=c) (d:=d) (v+ξ) (η+turn M ξ) x z
  rw [map_add,← add_assoc x,add_comm (turn M v),← add_assoc (η+turn M ξ),add_twice,
    add_comm η (turn M v),← add_assoc z] at eq
  obtain ⟨j,eq'⟩ := updated (M:=M) (c:=c) (d:=d) ρ (u+σ+turn M ρ) (x+v+ξ) (z+turn M v+η)
  rw [add_twice,← add_assoc _ u] at eq'
  obtain ⟨l,cmp⟩ := reduce h xx zz
  change matrix c d M (x+v+ξ+ρ) (z+turn M v+η+u+σ) = _ at cmp
  refine ⟨x₂,z₂,k*j*l,?_,sz⟩
  rw [eq,Matrix.mul_smul,eq',cmp,smul_smul,smul_smul]

end Pair
end FTQC.Clock
end
end
