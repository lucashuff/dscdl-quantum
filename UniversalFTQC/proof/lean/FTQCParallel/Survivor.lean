module

public import FTQCParallel.Tables
public import FTQCParallel.Feedback

/-! # Producing the weight-sixteen survivor\n\nThe raw interaction and the response use the installed CSS dictionaries\nand the feedback interval on the same sites.
-/

@[expose] public section
noncomputable section
namespace FTQC.Physical

open Compiler Matrix Ports Clock.Triangle
open scoped Classical BigOperators Kronecker

variable {I J V T L A P : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype T] [DecidableEq T] [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
    {a b c : ℕ}

namespace Pattern

theorem chain {U W : A → Mat (Word I)} (u : Pattern a U) (w : Pattern b W) :
    Pattern (a+b) (fun z => U z * W z) := by
  obtain ⟨G,p,h⟩ := u
  obtain ⟨F,q,k⟩ := w
  refine ⟨_,overlay_degree p q,?_⟩
  intro H ok z
  exact (h H (fun i j t => ok i j (by simp [overlay,t])) z).mul
    (k H (fun i j t => ok i j (by simp [overlay,t])) z)

theorem pick {U : A → Mat (Word I)} (u : Pattern a U) (e : P → A) :
    Pattern a (fun x => U (e x)) := by
  obtain ⟨G,p,h⟩ := u
  exact ⟨G,p,fun H ok x => h H ok (e x)⟩

theorem rewire (p : Ports L I J) {f : A → Word I → Bit}
    (h : Pattern a (fun z => diagonal fun x => sgn (f z x))) :
    Pattern a (fun z => diagonal fun x => sgn (f z (p.split x).1)) := by
  have eq : (fun z => p.embed ((diagonal fun x => sgn (f z x)) ⊗ₖ (1 : Mat (Word J)))) =
      (fun z => diagonal fun x => sgn (f z (p.split x).1)) := by
    funext z
    ext x y
    rw [p.at_embed,kronecker_apply,Matrix.one_apply]
    by_cases i : x=y
    · subst y
      simp
    by_cases e : (p.split x).1 = (p.split y).1
    · have k : (p.split x).2 ≠ (p.split y).2 := fun k => i (p.split.injective (Prod.ext e k))
      simp [diagonal,i,k]
    simp [diagonal,i,e]
  rw [← eq]
  exact h.beside p

theorem phases {f g : A → Word I → Bit}
    (h : Pattern a (fun z => diagonal fun x => sgn (f z x)))
    (k : Pattern b (fun z => diagonal fun x => sgn (g z x))) :
    Pattern (a+b) (fun z => diagonal fun x => sgn (f z x + g z x)) := by
  simpa only [diagonal_mul_diagonal,sgn_add] using h.chain k

theorem pairing {M : Check I V} (f : Check.Spread M a) (r : Check.Spread (Check.trans M) a) :
    Pattern (1+(2*a+1)+1) (fun _ : Unit =>
      diagonal fun w : Word (I ⊕ V) => sgn (pair (w ∘ Sum.inr) (M (w ∘ Sum.inl)))) := by
  let p := plain I V
  let H := (1 : Mat (Word I)) ⊗ₖ fourier V
  have hh : Pattern 1 (fun _ : Unit => p.embed H) := by
    let q : Ports (I ⊕ V) V I := ⟨Equiv.sumComm I V⟩
    have eq : p.embed H = q.embed (fourier V ⊗ₖ (1 : Mat (Word I))) := by
      ext y x
      rw [p.at_embed,q.at_embed]
      unfold H
      exact mul_comm _ _
    rw [eq]
    exact free (fun G _ => q.fourier_data G)
  let F := diagonal fun w : Word I × Word V => sgn (pair w.2 (M w.1))
  have eq : H * shear M = F * H := by
    ext ⟨i,j⟩ ⟨x,y⟩
    unfold F
    rw [shear,wire_mul_entry,diagonal_mul]
    by_cases k : i=x
    · subst x
      simp only [H,kronecker_apply,addPair,Equiv.coe_fn_mk,fourier,of_apply,pair_add,sgn_add]
      ring
    simp [H,addPair,k]
  have inv : H * H = 1 := by
    unfold H
    rw [← mul_kronecker_mul,fourier_sq,Matrix.one_mul,one_kronecker_one]
  have val : p.embed H * p.embed (shear M) * p.embed H =
      diagonal fun w : Word (I ⊕ V) => sgn (pair (w ∘ Sum.inr) (M (w ∘ Sum.inl))) := by
    rw [← p.product,← p.product,eq,Matrix.mul_assoc,inv,Matrix.mul_one]
    ext y x
    rw [p.at_embed]
    by_cases h : y=x
    · subst y
      unfold F
      rw [diagonal_apply_eq,diagonal_apply_eq]
      rfl
    simp [F,diagonal,h]
  rw [← val]
  exact (hh.chain (shear_all p f r)).chain hh

end Pattern


namespace Ports

/-- Apply a matrix to one component of the word, leaving the other
component as a live index. -/
theorem along (p : Ports L I J) (U : Mat (Word I)) (M : Op (Word L) A)
    (x : Word I) (y : Word J) (l : A) :
    (p.embed (U ⊗ₖ (1 : Mat (Word J))) * M) (p.insert y x) l =
      ∑ i, U x i * M (p.insert y i) l := by
  rw [Matrix.mul_apply,← Equiv.sum_comp p.split.symm,Fintype.sum_prod_type]
  simp only [p.at_embed,insert,Equiv.apply_symm_apply,kronecker_apply,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end Ports

namespace Scan

abbrev line (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] : Mat (Word (I ⊕ J)) :=
  (plain I J).embed (fourier I ⊗ₖ (1 : Mat (Word J)))

def array (I J T : Type) : Ports (T ⊕ I ⊕ J) (I ⊕ J) T := ⟨Equiv.sumComm _ _⟩

def lift (T : Type) [Fintype T] [DecidableEq T] (U : Mat (Word (I ⊕ J))) :=
  (array I J T).embed (U ⊗ₖ (1 : Mat (Word T)))

def wave (I J T : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype T] [DecidableEq T] := lift T (line I J)
def write (T : Type) [Fintype T] [DecidableEq T] (M : Check I J) := lift T ((plain I J).embed (shear M))

def sign (J : Type) [Fintype J] [DecidableEq J] (g : Word T → Word I → Bit) :=
  diagonal fun x : Word (T ⊕ I ⊕ J) => sgn (g (x ∘ Sum.inl) (fun i => x (.inr (.inl i))))

def raw (M : Check I J) (g : Word T → Word I → Bit) :=
  wave I J T * (sign J g * (write T M * wave I J T))

def price (a b : ℕ) := 1+(a+((2*b+1)+1))

theorem pattern {M : Check I J} {g : Word T → Word I → Bit}
    (f : Check.Spread M b) (r : Check.Spread (Check.trans M) b)
    (u : Pattern a (fun _ : Unit => diagonal fun w : Word (I ⊕ T) =>
      sgn (g (w ∘ Sum.inr) (w ∘ Sum.inl)))) :
    Pattern (price a b) (fun _ : Unit => raw M g) := by
  let p : Ports (T ⊕ I ⊕ J) (I ⊕ T) J :=
    ⟨(Equiv.sumAssoc T I J).symm.trans (Equiv.sumCongr (Equiv.sumComm T I) (Equiv.refl J))⟩
  have h : Pattern 1 (fun _ : Unit => wave I J T) :=
    (Pattern.free (T:=Unit) (fun G _ => (plain I J).fourier_data G)).beside (array I J T)
  have e : Pattern a (fun _ : Unit => sign J g) :=
    u.rewire p (f:=fun _ w => g (w ∘ Sum.inr) (w ∘ Sum.inl))
  have d : Pattern (2*b+1) (fun _ : Unit => write T M) :=
    (Pattern.shear_all (plain I J) f r).beside (array I J T)
  exact h.chain (e.chain (d.chain h))

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T] in
theorem array_insert (x : Word T) (w : Word (I ⊕ J)) :
    (array I J T).insert x w = both x w := by
  funext a
  cases a <;> rfl

theorem wave_at (C : Op (Word (T ⊕ I ⊕ J)) A)
    (x : Word T) (h : Word I) (s : Word J) (l : A) :
    (wave I J T * C) (both x (both h s)) l =
      ∑ z, fourier I h z * C (both x (both z s)) l := by
  rw [show both x (both h s) = (array I J T).insert x (both h s) from (array_insert x _).symm,
    wave,lift,along,← Equiv.sum_comp (plain I J).split.symm,Fintype.sum_prod_type]
  change ∑ i, ∑ j, line I J ((plain I J).insert s h) ((plain I J).insert j i) *
    C ((array I J T).insert x ((plain I J).insert j i)) l = _
  simp only [line,at_embed,Ports.insert,Equiv.apply_symm_apply,kronecker_apply,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  simp only [show ∀ w, (array I J T).split.symm (w,x) = both x w from fun w => array_insert x w]
  rfl

theorem write_at (M : Check I J) (C : Op (Word (T ⊕ I ⊕ J)) A)
    (x : Word T) (z : Word I) (s : Word J) (l : A) :
    (write T M * C) (both x (both z s)) l = C (both x (both z (s + M z))) l := by
  rw [show both x (both z s) = (array I J T).insert x (both z s) from (array_insert x _).symm,
    write,lift,along,← Equiv.sum_comp (plain I J).split.symm]
  change ∑ w, (plain I J).embed (shear M) ((plain I J).insert s z) ((plain I J).split.symm w) *
    C ((array I J T).insert x ((plain I J).split.symm w)) l = _
  simp only [at_embed,Ports.insert,Equiv.apply_symm_apply,shear,wire,of_apply,ite_mul,one_mul,zero_mul,
    ← (addPair M).symm_apply_eq,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [show ∀ w, (array I J T).split.symm (w,x) = both x w from fun w => array_insert x w]
  rfl


variable (M : Check I J) (g : Word T → Word I → Bit)

theorem launch (C : Op (Word T) A) (x : Word T) (z : Word I) (s : Word J) (l : A) :
    (wave I J T * ((plain T (I ⊕ J)).port 0 * C)) (both x (both z s)) l =
      if s=0 then fourier I z 0 * C x l else 0 := by
  rw [wave_at]
  have eq (i : Word I) : ((plain T (I ⊕ J)).port 0 * C) (both x (both i s)) l =
      if i=0 ∧ s=0 then C x l else 0 := by
    rw [at_port]
    change (if both i s = 0 then C x l else 0) = _
    have t : both i s = 0 ↔ i=0 ∧ s=0 := by
      constructor
      · intro k
        exact ⟨funext fun j => congrFun k (.inl j),funext fun j => congrFun k (.inr j)⟩
      rintro ⟨rfl,rfl⟩
      funext a
      cases a <;> rfl
    simp only [t]
  simp only [eq]
  by_cases h : s = 0 <;> simp [h]

def factor (h : Word I) (s : Word J) (x : Word T) :=
  ∑ z, if M z = s then fourier I h z * fourier I z 0 * sgn (g x z) else 0

def seen (C : Op (Word T) A) (h : Word I) (s : Word J) :=
  ((plain T (I ⊕ J)).port (both h s))ᴴ * (raw M g * ((plain T (I ⊕ J)).port 0 * C))

theorem branch (C : Op (Word T) A) (h : Word I) (s : Word J) (x : Word T) (l : A) :
    seen M g C h s x l = factor M g h s x * C x l := by
  rw [seen,Ports.take]
  change (raw M g * ((plain T (I ⊕ J)).port 0 * C)) (both x (both h s)) l = _
  rw [raw,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,wave_at,
    factor,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [sign,diagonal_mul,write_at,launch]
  change fourier I h z * (sgn (g x z) * _) = _
  have t : s + M z = 0 ↔ M z = s := by
    constructor
    · intro e
      rw [← add_twice s (M z),e,zero_add]
    intro e
    rw [e,twiceWord]
  simp only [t]
  split <;> ring


abbrev coupled (B : Check I V) (g : Word T → Word I →ₗ[Bit] Bit)
    (x : Word (V ⊕ T)) (z : Word I) := g (x ∘ Sum.inr) z + pair (x ∘ Sum.inl) (B z)

abbrev controlCost (a d : ℕ) := a+(1+(2*d+1)+1)

theorem couple {B : Check I V} {g : Word T → Word I →ₗ[Bit] Bit}
    (col : Check.Spread B c) (row : Check.Spread (Check.trans B) c)
    (draw : Pattern a (fun _ : Unit => diagonal fun w : Word (I ⊕ T) =>
      sgn (g (w ∘ Sum.inr) (w ∘ Sum.inl)))) :
    Pattern (controlCost a c) (fun _ : Unit => diagonal fun w : Word (I ⊕ V ⊕ T) =>
      sgn (coupled B g (w ∘ Sum.inr) (w ∘ Sum.inl))) := by
  let p : Ports (I ⊕ V ⊕ T) (I ⊕ T) V :=
    ⟨(Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm V T)).trans (Equiv.sumAssoc I T V).symm⟩
  let q : Ports (I ⊕ V ⊕ T) (I ⊕ V) T := ⟨(Equiv.sumAssoc I V T).symm⟩
  have m := draw.rewire p (f:=fun _ x => g (x ∘ Sum.inr) (x ∘ Sum.inl))
  have n := (Pattern.pairing col row).rewire q
    (f:=fun _ x => pair (x ∘ Sum.inr) (B (x ∘ Sum.inl)))
  exact m.phases n

def respond (B : Check I V) (g : Word T → Word I →ₗ[Bit] Bit)
    (x : Word V) (u : Word I) :=
  (diagonal fun y : Word (V ⊕ T) => sgn (g (y ∘ Sum.inr) u)) *
    (plain V T).embed (pauli (x,B u) ⊗ₖ (1 : Mat (Word T)))

omit [Fintype I] [DecidableEq I] in
theorem responses (B : Check I V) {g : Word T → Word I →ₗ[Bit] Bit}
    (draw : Pattern a (fun u : Word I => diagonal fun y => sgn (g y u)))
    (x : P → Word V) (u : P → Word I) :
    Pattern (a+10) (fun z => respond B g (x z) (u z)) := by
  let p : Ports (V ⊕ T) T V := ⟨Equiv.sumComm V T⟩
  have f := (draw.rewire p (f:=fun z y => g y z)).pick u
  exact f.chain ((Pattern.pauli_all (fun z => (x z,B (u z)))).beside (plain V T))

omit [Fintype I] [DecidableEq I] in
theorem respond_at (B : Check I V) (g : Word T → Word I →ₗ[Bit] Bit)
    (x : Word V) (u : Word I) (C : Op (Word (V ⊕ T)) A)
    (y : Word V) (w : Word T) (l : A) :
    (respond B g x u * C) (both y w) l =
      sgn (g w u) * (sgn (pair (B u) (y+x)) * C (both (y+x) w) l) := by
  rw [respond,Matrix.mul_assoc,diagonal_mul]
  change sgn (g w u) * ((plain V T).embed (pauli (x,B u) ⊗ₖ (1 : Mat (Word T))) * C) ((plain V T).insert w y) l = _
  rw [along]
  simp only [pauli,of_apply,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

end Scan

end FTQC.Physical
end
end

@[expose] public section
noncomputable section
namespace FTQC.Scalar.Register

open JetFlags Physical Physical.Scan Physical.Ports Matrix Clock.Triangle
open scoped BigOperators Classical Kronecker

variable {K Z H A I J V T L : Type} [Field K] [Algebra Bit K] [Fintype H] [Fintype A]
    [CharP K 2] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T] {d : ℕ} {S : Sheet K (Z × H)} {t : Charts S A I J d}
    {p : Probe S A} (r : Register t p V) (g : Word T → Word I →ₗ[Bit] Bit)

omit [DecidableEq J] [Fintype T] [DecidableEq T] in
theorem transformed (x : Word T) (h : Word I) (s : Word J) (y : Word V) :
    (fourier V * r.live (g x) h s) y () =
      Scan.factor t.δ (coupled r.addRaw g) h s (both y x) * r.image y () := by
  rw [Matrix.mul_apply,Scan.factor,Finset.sum_mul]
  simp only [live,of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro z _
  by_cases hz : t.δ z = s
  · simp only [ite_eq_left hz]
    let m := fourier I h z * fourier I z 0 * sgn (g x z)
    have e : (∑ v, fourier V y v * (m * r.translated z v ())) =
        m * (fourier V * r.translated z) y () := by
      rw [Matrix.mul_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [e,r.dual]
    change m * _ = fourier I h z * fourier I z 0 *
      sgn (g x z + pair y (r.addRaw z)) * r.image y ()
    rw [sgn_add]
    unfold m
    ring
  simp [hz]

variable [Fintype Z] [Fintype K]

def liftValue (h : Word I) := r.place (t.decode p h)

omit [Fintype Z] [Fintype K] in
omit [DecidableEq J] [Fintype T] [DecidableEq T] in
theorem response (x : Word T) (h obs : Word I) (s : Word J) (u : Word I) (y : Word V) :
    (r.post obs * r.corrected (g x) h s u) y () =
      sgn (g x u) * (sgn (pair (r.addRaw u) (y+r.liftValue obs)) *
        (Scan.factor t.δ (coupled r.addRaw g) h s (both (y+r.liftValue obs) x) *
          r.image (y+r.liftValue obs) ())) := by
  rw [post,corrected,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (fourier V),fourier_pauli]
  simp only [zero_pair,sgn_zero,one_smul,Prod.swap_prod_mk,Matrix.mul_assoc,
    pauli_apply,add_zero,one_mul,r.transformed,liftValue]

def pairInput (C : Op (Word T) L) : Op (Word (V ⊕ T)) L :=
  Matrix.of fun z l => r.image (z ∘ Sum.inl) () * C (z ∘ Sum.inr) l

def circuit := raw t.δ (coupled r.addRaw g)
def correction (answer : Word J → Word I) (u : Word (I ⊕ J)) :=
  respond r.addRaw g (r.liftValue (u ∘ Sum.inl)) (answer (u ∘ Sum.inr))

abbrev layout (V T I J : Type) := plain (V ⊕ T) (I ⊕ J)

def collect (answer : Word J → Word I) (obs z : Word (I ⊕ J)) (C : Op (Word T) L) :=
  r.correction g answer obs * (((layout V T I J).port z)ᴴ *
    (r.circuit g * ((layout V T I J).port 0 * r.pairInput C)))

omit [Fintype Z] [Fintype K] in
theorem execute (answer : Word J → Word I) (h obs : Word I) (σ s : Word J)
    (C : Op (Word T) L) (y : Word V) (x : Word T) (l : L) :
    r.collect g answer (both obs s) (both h σ) C (both y x) l =
      r.run C g h obs σ s answer (x,y) l := by
  change (respond r.addRaw g (r.liftValue obs) (answer s) *
    seen t.δ (coupled r.addRaw g) (r.pairInput C) h σ) (both y x) l = _
  rw [respond_at,Scan.branch,run,of_apply,r.response g]
  change _ * (_ * (_ * (r.image (y+r.liftValue obs) () * C x l))) = _
  ring


def pairGoal (C : Op (Word T) L) (X : L → Space S 16) : Op (Word (V ⊕ T)) L :=
  Matrix.of fun z l => r.code.encode (z ∘ Sum.inl) (X l) * C (z ∘ Sum.inr) l

omit [Fintype I] [DecidableEq I] [Fintype Z] [Fintype K] [Fintype J] [DecidableEq J] in
theorem agree (C : Op (Word T) L) (X : L → Space S 16) (a : Word T) (q y : Word V)
    (x : Word T) (l : L) :
    (pauli (0,both q a) * r.pairGoal C X) (both y x) l =
      ((pauli (0,a) ⊗ₖ pauli (0,q)) * r.goal C X) (x,y) l := by
  rw [r.hold,pauli_apply,pauli_apply,add_zero,add_zero]
  have e : pair (both q a) (both y x) = pair q y + pair a x :=
    (plain V T).pair_split _ _
  rw [e,sgn_add]
  change _ * (r.code.encode y (X l) * C x l) = _
  ring

omit [Fintype Z] [Fintype K] in
theorem absent (answer : Word J → Word I) (h obs : Word I) (σ s : Word J)
    (C : Op (Word T) L) (off : ¬ ∃ v, t.δ v = σ) :
    r.collect g answer (both obs s) (both h σ) C = 0 := by
  ext w l
  obtain ⟨y,x,rfl⟩ := obtain_pair w
  have empty : r.live (g x) h σ = 0 := by
    ext v i
    simp [live,show ∀ z, t.δ z ≠ σ from fun z hz => off ⟨z,hz⟩]
  rw [r.execute]
  simp [run,corrected,empty]


variable {D R U B C₀ bad radius k w : ℕ} {answer : Word J → Word I}
    (repair : Check.Reliable t.δ answer bad radius U C₀ B)
    (sp : Check.Spread r.addRaw D) (touch : Fourier.Touch g D)
    (C : Op (Word T) L) (X : L → Space S 16)
    (matching : ∀ x l, C x l ≠ 0 → ∀ W, g x (t.send W) = p.erase W (X l))

include repair sp touch matching in
theorem offset (few : w*d < Fintype.card H) (low : w ≤ bad) (cost : (D+D)*U ≤ k) :
    (layout V T I J).Valid (r.pairInput C) (r.circuit g) (layout V T I J) (r.pairGoal C X)
      (r.correction g answer) w (k*w) := by
  intro a z short
  obtain ⟨obs,s,rfl⟩ := obtain_pair a
  obtain ⟨h,σ,rfl⟩ := obtain_pair z
  rw [both_add,mass] at short
  change r.collect g answer (both obs s) (both h σ) C ∈ _
  by_cases hit : ∃ v, t.δ v = σ
  · obtain ⟨v,rfl⟩ := hit
    have bits : weight (obs+h)*d < Fintype.card H :=
      lt_of_le_of_lt (Nat.mul_le_mul_right d (by omega)) few
    obtain ⟨q,f,bound,act⟩ := r.expansion repair sp g touch h obs v s bits (by omega)
    have e : r.collect g answer (both obs s) (both h (t.δ v)) C =
        ∑ i, f i • (pauli (0,both q i) * r.pairGoal C X) := by
      ext z l
      obtain ⟨y,x,rfl⟩ := obtain_pair z
      rw [r.execute,act L C X matching]
      simp only [Matrix.sum_apply,Matrix.smul_apply,r.agree]
    rw [e]
    apply Submodule.sum_mem
    intro i _
    by_cases j : f i = 0
    · rw [j,zero_smul]; exact Submodule.zero_mem _
    apply Submodule.smul_mem
    apply offsets.error
    refine (wt_le_parts _).trans ?_
    change weight (0 : Word (V ⊕ T)) + weight (both q i) ≤ _
    rw [mass,show weight (0 : Word (V ⊕ T)) = 0 by simp [weight],zero_add,add_comm]
    refine (bound i j).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul cost (by omega)
  rw [r.absent g answer _ _ _ _ _ hit]
  exact Submodule.zero_mem _


open Compiler

variable [Fintype L] [DecidableEq L] {S₀ : Type} [Fintype S₀] [DecidableEq S₀]
  {D₀ C₁ R₀ m n b a c : ℕ} (x : Bay T L D₀ C₁ R₀) (y : WordBlock V S₀ D₀ C₁ R₀)
  (encode : Space S 16 ≃ₗ[Bit] Word S₀)
  (encoded : ∀ z v, y.bay.flat z (encode v) = r.code.encode z v)
  (initial : ∃ α : ℂ, ∀ z, (y.bay.flat * CSS.basis S₀ true) z 0 = α * r.image z ())

abbrev seeded := (y.bay.pair x).sub (CSS.seed true (Equiv.refl (Word S₀ × L)))
  (CSS.seed_iso true _)

include initial in
omit [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [Fintype Z] [Fintype K] in
theorem source : ∃ α : ℂ, (seeded x y).flat = α • r.pairInput x.flat := by
  obtain ⟨α,h⟩ := initial
  refine ⟨α,?_⟩
  change (y.bay.pair x).css.encode * ((y.bay.pair x).input * CSS.seed true (Equiv.refl (Word S₀ × L))) = _
  rw [← Matrix.mul_assoc]
  change (y.bay.pair x).flat * CSS.seed true (Equiv.refl (Word S₀ × L)) = _
  ext w l
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Bay.flat_pair,CSS.seed_entry,
    Equiv.refl_apply,Matrix.smul_apply,smul_eq_mul,pairInput,of_apply]
  rw [← mul_assoc,← h,Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single l]
  · rw [Matrix.one_apply,ite_eq_left (show ((Equiv.refl (Word S₀ × L)) (i,l)).2 = l from rfl),
      mul_one,mul_right_comm]
  · intro j _ ne
    rw [Matrix.one_apply,ite_eq_right (show ((Equiv.refl (Word S₀ × L)) (i,j)).2 ≠ l from ne),mul_zero,mul_zero]
  simp

include encoded in
omit [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [Fintype Z] [Fintype K] in
theorem sink : (y.bay.pair x).flat * wire (fun l => (encode (X l),l)) = r.pairGoal x.flat X := by
  ext w l
  rw [wire_mul_entry,Bay.flat_pair]
  exact congrArg (· * x.flat (w ∘ Sum.inr) l) (encoded _ _)

abbrev factorCost (d D U : ℕ) := d + (D+D)*U + 1

abbrev tariff (D₀ d D U a b c : ℕ) :=
  4*D₀ + Allows.response (Scan.price (controlCost a D) b) (c+10) (factorCost d D U)

variable (sp' : Check.Spread (Check.trans r.addRaw) D)
    (delta : Check.Spread t.δ b) (delta' : Check.Spread (Check.trans t.δ) b)
    (draw : Pattern a (fun _ : Unit => diagonal fun w : Word (I ⊕ T) =>
      sgn (g (w ∘ Sum.inr) (w ∘ Sum.inl))))
    (frozen : Pattern c (fun u : Word I => diagonal fun v => sgn (g v u)))
    (matchesInput : ∀ v l, x.flat v l ≠ 0 → ∀ W, g v (t.send W) = p.erase W (X l))
    (small : R₀ < Fintype.card H) (ok : R₀ ≤ bad)

include encoded initial repair sp touch matchesInput small ok in
theorem valid_seed (i : ℕ) (hi : factorCost d D U * i ≤ R₀) :
    (layout V T I J).Valid (seeded x y).flat (r.circuit g) (layout V T I J)
      ((y.bay.pair x).flat * wire (fun l => (encode (X l),l))) (r.correction g answer)
      i (factorCost d D U * i) := by
  rw [r.sink X x y encode encoded]
  have few : i*d < Fintype.card H := by
    rw [mul_comm]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_right _ (show d ≤ factorCost d D U by
      unfold factorCost; omega)).trans hi) small
  have low : i ≤ bad := by
    have e := Nat.mul_le_mul_right i (show 1 ≤ factorCost d D U by unfold factorCost; omega)
    rw [one_mul] at e
    exact e.trans (hi.trans ok)
  obtain ⟨α,h⟩ := r.source x y initial
  rw [h]
  intro u v short
  simp only [Matrix.mul_smul]
  exact Submodule.smul_mem _ α (r.offset g (k:=factorCost d D U) repair sp touch x.flat X matchesInput few low
    (by unfold factorCost; omega) u v short)

include encoded initial repair sp sp' touch delta delta' draw frozen matchesInput small ok in
theorem retain {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
    (z : Bay P E D₀ C₁ R₀) (f : ((V ⊕ T) ⊕ P) ↪ Fin n)
    (room : (y.bay.pair x).area + Fintype.card (I ⊕ J) + z.area ≤ n) :
    Menu D₀ C₁ R₀ (tariff D₀ d D U a b c) (fun bank : Bank m n =>
      bank.Lift (((seeded x y).pair z).frame f) (((y.bay.pair x).pair z).frame f) 1
        (wire (fun l => (encode (X l),l)) ⊗ₖ (1 : Mat E))) := by
  let V₀ := fun _ : Unit => wire (fun l => (encode (X l),l))
  let W := fun u : Unit × Word (I ⊕ J) => r.correction g answer u.2
  have before : Pattern (Scan.price (controlCost a D) b) (fun _ : Unit => r.circuit g) :=
    Scan.pattern (g:=coupled r.addRaw g) delta delta' (Scan.couple (g:=g) sp sp' draw)
  have after : Pattern (c+10) W :=
    Scan.responses (g:=g) (P:=Unit × Word (I ⊕ J)) r.addRaw frozen (fun u => r.liftValue (u.2 ∘ Sum.inl))
      (fun u => answer (u.2 ∘ Sum.inr))
  have run := (seeded x y).beside_feedback (m:=m) (k:=factorCost d D U)
    (y.bay.pair x) z (layout V T I J) f room before after V₀
    (fun _ => r.valid_seed g repair sp touch X x y encode encoded initial matchesInput small ok)
  exact run.map fun _ _ h => h ()


/-- Appending a classical function coherently to the front of the live state.
The graph must also tolerate an arbitrary protected spectator. -/
def _root_.FTQC.Physical.Bay.Computes (x : Bay T L D₀ C₁ R₀) (y : WordBlock V S₀ D₀ C₁ R₀)
    (k w : ℕ) (F : L → Word S₀) : Prop :=
  ∀ {m n : ℕ} {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
    (z : Bay P E D₀ C₁ R₀) (f : (V ⊕ T ⊕ P) ↪ Fin n), w + z.area ≤ n →
    Menu D₀ C₁ R₀ k (fun bank : Bank m n =>
      bank.Lift ((x.pair z).frame (tailSites f)) ((y.bay.pair (x.pair z)).frame f) k
        (wire fun v => (F v.1,v)))

theorem linked {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
    (z : Bay P E D₀ C₁ R₀) (f : (V ⊕ T ⊕ P) ↪ Fin n)
    {bank : Bank m n} (margin : bank.Margin) (room : bank.cap ≤ R₀)
    (prep : bank.Lift ((x.pair z).frame (tailSites f)) ((y.bay.pair (x.pair z)).frame f) k
      (CSS.seed true (Equiv.refl _))) :
    bank.Lift ((x.pair z).frame (tailSites f))
      (((seeded x y).pair z).frame (Bay.relabel f (Equiv.sumAssoc _ _ _))) k
      (1 : Mat (L × E)) := by
  let M := CSS.seed true (Equiv.refl (Word S₀ × L))
  have eq : wire (Equiv.prodAssoc (Word S₀) L E).symm *
      CSS.seed true (Equiv.refl (Word S₀ × L × E)) = M ⊗ₖ (1 : Mat E) := by
    ext ⟨⟨i,l⟩,a⟩ ⟨j,b⟩
    rw [wire_left]
    by_cases h : l = j <;> by_cases ha : a = b <;>
      simp [M,CSS.seed_entry,Matrix.one_apply,h,ha]
  have joint : bank.Lift ((x.pair z).frame (tailSites f))
      (((y.bay.pair x).pair z).frame (Bay.relabel f (Equiv.sumAssoc _ _ _))) k
      (M ⊗ₖ (1 : Mat E)) :=
    (Change.refl _).adapt (y.bay.group x z f room).1 prep margin
      (fun _ => ⟨1,by rw [Matrix.mul_one,one_smul,eq]⟩)
  have iso : (M ⊗ₖ (1 : Mat E))ᴴ * (M ⊗ₖ (1 : Mat E)) = 1 := by
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,show Mᴴ * M = 1 from
      CSS.seed_iso true _, Matrix.one_mul,one_kronecker_one]
  have sub := joint.sub (W:=1) (by simp : (1 : Mat (L × E))ᴴ * 1 = 1) iso rfl
  rw [Ready.identity] at sub
  unfold seeded
  rw [Bay.sub_left]
  exact sub


abbrev time (k D₀ d D U a b c : ℕ) := k + tariff D₀ d D U a b c + 1

include encoded initial repair sp sp' touch delta delta' draw frozen matchesInput small ok in
theorem compute (ready : y.Available k w) :
    x.Computes y (time k D₀ d D U a b c) (w + x.area + Fintype.card (I ⊕ J))
      (fun l => encode (X l)) := by
  intro m n P E _ _ _ _ z f room
  let f' := Bay.relabel f (Equiv.sumAssoc _ _ _)
  have area : (y.bay.pair x).area + Fintype.card (I ⊕ J) + z.area ≤ n := by
    rw [Bay.area_pair]
    have le : y.bay.area ≤ w := ready.room
    omega
  have prep := ready.plus (m:=m) (x.pair z) f (by rw [Bay.area_pair]; omega)
  have run := r.retain (m:=m) g repair sp touch X x y encode encoded initial
    sp' delta delta' draw frozen matchesInput small ok z f' area
  refine ((prep.both run).more (Nat.le_add_right _ 1)).map ?_
  intro bank h p₀
  have start := linked x y z f h.margin h.room p₀.1
  have end₀ := start.seq p₀.2 h.margin
  rw [Matrix.mul_one] at end₀
  have le : k + 1 ≤ time k D₀ d D U a b c := by unfold time; omega
  refine (Change.refl _).adapt (y.bay.group x z f h.room).2 (end₀.weaken le) h.margin ?_
  intro _
  exact ⟨1,by rw [one_smul,Matrix.mul_one,wire_tensor,wire_mul]; rfl⟩

end FTQC.Scalar.Register
end
end

@[expose] public section
noncomputable section
namespace FTQC.Chambers.Marks
open Tile Scalar.Cube Fibre
open scoped Classical BigOperators
variable {D G K : Type} {A : D → Type} [DecidableEq D]
    [Field K] [Fintype D] [Fintype G] [∀ i, Fintype (A i)]
    {r : Marks K A} {T : Tile G A} {Z : Type}
    {e : Top G A ≃ Z} {m : D → ℕ} {k d : ℕ} [Algebra Bit K]
    {B : K ≃ₗ[Bit] Word (Fin d)}
    (q : Layout (r.book T e) m k B) (s : Layout (r.book T e) m (k+1) B)
    [DecidableEq q.positions]

theorem backwards {M : Check q.positions s.positions} (h : Depends q s M) :
    Depends s q (Check.trans M) := by
  intro i x y he
  change (∑ j, x j * M (Pi.single i 1) j) = ∑ j, y j * M (Pi.single i 1) j
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ cone s (home q i)
  · rw [he j hj]
  rw [zero q s h hj,mul_zero,mul_zero]

variable [∀ i, Nonempty (A i)]

theorem checks_cost (X : Type) [Fintype X] [DecidableEq X] :
    Check.Spread (checks q s X) (cost A d) ∧
    Check.Spread (Check.trans (checks q s X)) (cost A d) := by
  have h := differential q s
  constructor
  · exact many_spread (L:=X) (spread q s h)
  change Check.Spread (Check.trans (many X (matrix q s))) _
  rw [many_trans]
  exact many_spread (spread s q (backwards q s h))

end FTQC.Chambers.Marks
end
end

@[expose] public section
noncomputable section
namespace FTQC.Walking.Setting
open Geometry Geometry.Walk Lines Recovery Chambers Physical Scalar Scalar.Cube
open scoped Classical BigOperators
attribute [local instance] finite binary dirFin labelFin faceFin

variable {M ν : ℕ} {B : Base 5 2 M ν} {p : B.Stationary}
    {K : Type} [Field K] [CharP K 2] (s : Setting p K) (e g : ℕ)
    [Algebra Bit K] [NeZero e] [NeZero g]
    [∀ i, Fintype (B.model.Letter i)] [Fintype (p.Labels e g)]
    [∀ i, Nonempty (Letters B i)] {d : ℕ} (F : K ≃ₗ[Bit] Word (Fin d))


abbrev feedbackBound (B : Base 5 2 M ν) [∀ i, Fintype (B.model.Letter i)] (d : ℕ) :=
  2 * Format.Describes.rawCost (directions B) d (local₄ ν)

/-- All raw checks are on the same geometric record. In particular
the correction used below never needs independent control pivots. -/
theorem raw_answers {j : ℕ} (large : 18 ≤ ν) (big : 8 * Grid.Scale.mixing 5 ≤ M)
    (lo : 1 ≤ j) (hi : j ≤ 40)
    (q : Layout (s.upper e g) ((s.upper e g).scalar j) 0 F)
    (t : Layout (s.upper e g) ((s.upper e g).scalar j) 1 F)
    (X : Type) [Fintype X] :
    ∃ answer, ∀ bad radius, Check.Reliable (checks q t X) answer bad radius
      (feedbackBound B d) 1 (feedbackBound B d) := by
  have desc : Format.Describes (labelsAt (p:=p) e g) (s.memory e g (weight j))
      (s.upper e g) ((s.upper e g).scalar j) := by
    rw [← s.scalar_degrees e g j]
    exact Recovery.Walking.describes s.r (levels B (weight j)) (actual p e g)
      (labelsAt (p:=p) e g) (matchRight p e g) (s.grade (weight j))
  have h := s.recovered e g (weight j) large big (sections (j:=j) large lo hi)
  exact (Format.Describes.raw (r:=s.marks) (T:=actual p e g) desc h (by decide) q t X).2


namespace Assembly
open Compiler Matrix
variable {s e g F} [Fintype (Fixed p)] [Fintype (H p e g)] {large : 18 ≤ ν}
    {I : Finset (Fin 4)} [Fintype (s.Tests large I)]
    {cut : Module.Dual Bit K} {D C R u : ℕ} (b : s.Assembly e g large I F cut D C R u)


abbrev testBits := b.Raw ⊕ s.Tests large I × b.U'.positions

abbrev duration (s : Setting p K) (large : 18 ≤ ν) (I : Finset (Fin 4))
    [Fintype (s.Tests large I)] (d D : ℕ) :=
  Scalar.Register.time (WordBlock.charge D D) D d (effort s large I d)
    (feedbackBound B d) (levels₃ s large I d) (Marks.cost (Letters B) d)
    (l₂ (c₀ B) (r₀ s large I d))

abbrev supplyArea := work e g p (Fintype.card (s.Index large I)) d u R + b.inputsBay.area +
  Fintype.card b.testBits

def value (x : Word (Fin b.input.n) × Word (Fin b.input.n)) :=
  b.target.names.toWord (b.product x)

variable [Fintype K] [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions]

theorem keepProduct (big : 8 * Grid.Scale.mixing 5 ≤ M) (small : R < Fintype.card (H p e g)) :
    b.inputsBay.Computes b.target.block (duration s large I d D) b.supplyArea b.value := by
  obtain ⟨ans,h⟩ := s.raw_answers e g F (j:=24) large big (by decide) (by decide)
    b.U b.U' (s.Tests large I)
  have j := Marks.checks_cost (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g)
    b.U b.U' (s.Tests large I)
  have freeze := b.frozen
  have adj : (fun x y : Word (DualSites s e g large I d) => Classical.propDecidable (x=y)) =
      (fun x y => Fintype.decidablePiFintype x y) := Subsingleton.elim _ _
  rw [adj] at freeze
  have draw := b.circuit
  have adj' : (fun x y : Word (b.Raw ⊕ DualSites s e g large I d) => Classical.propDecidable (x=y)) =
      (fun x y => Fintype.decidablePiFintype x y) := Subsingleton.elim _ _
  rw [adj'] at draw
  exact @Scalar.Register.compute K (Tops p) (H p e g) (s.Tests large I) b.Raw
    (s.Tests large I × b.U'.positions) (s.Last e g large I 16 d) (DualSites s e g large I d)
    (Word (Fin b.input.n) × Word (Fin b.input.n)) _ _ _ _ _ _ _ _ _ _ _ _ _
    d (s.upper e g).sheet (charts b.U b.U' (s.Tests large I)) b.P b.register b.bit _ _
    (effort s large I d) (feedbackBound B d) (feedbackBound B d) 1 R R
    (WordBlock.charge D D) (work e g p (Fintype.card (s.Index large I)) d u R)
    ans (h R R) b.spreads.1 b.touches b.product _ _ (Fin b.target.n) _ _
    D C R (Marks.cost (Letters B) d) (levels₃ s large I d) (l₂ (c₀ B) (r₀ s large I d))
    b.inputsBay b.target.block b.target.names.toWord
    b.encoded b.initial b.spreads.2 j.1 j.2 draw freeze b.matching small le_rfl
    b.target.available


def sqBit (x : Word (Sites s e g large I d)) := form cut b.U (b.pos x) (b.neg x)

omit [Fintype K] [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions] in
theorem matched (x : Word (Sites s e g large I d)) (l : Word (Fin b.input.n))
    (h : b.input.block.bay.flat x l ≠ 0) (W : s.Tests large I → s.Sections e g 24) :
    b.sqBit x ((charts b.U b.U' (s.Tests large I)).send W) = b.P.erase W (b.product (l,l)) := by
  rw [b.input.block.flat] at h
  have hx : x + b.input.block.code.rep l ∈ b.input.block.code.shifts := by
    by_contra he
    simp [CSS.encode,he] at h
  exact b.erase x x l l hx hx W

omit [Fintype K] [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions] in
omit [Algebra Bit K] [∀ i, Nonempty (Letters B i)] in
theorem squareCost : (inspect s e g large I d).Cost
    ((c₀ B+c₀ B)+(c₀ B+c₀ B)) ((r₀ s large I d+r₀ s large I d)+(r₀ s large I d+r₀ s large I d)) := by
  have j := cost (s:=s) (e:=e) (g:=g) (I:=I) (large:=large) (d:=d)
  exact ⟨fun i => (j.up i).trans (Nat.le_add_right _ _),
    fun z => (j.down z).trans (Nat.le_add_right _ _)⟩

def sqTouch : Scalar.Fourier.Touch b.sqBit (effort s large I d) := by
  have widen {k : ℕ} (n : ℕ) (h : Scalar.Fourier.Touch b.sqBit k) :
      Scalar.Fourier.Touch b.sqBit (n+k) :=
    ⟨h.support,fun i => (h.bound i).trans (Nat.le_add_left _ n),h.same⟩
  exact widen (Catalogue.paying B (Fintype.card (s.Index large I)) d +
    Catalogue.returning B (Fintype.card (s.Tests large I)) d)
    (touch cut b.U b.control (inspect s e g large I d) b.raw_cost
      (squareCost (s:=s) (e:=e) (g:=g) (I:=I) (large:=large) (d:=d))
      b.pos b.neg b.raw_read b.front_at b.back_at)

omit [Fintype K] in
theorem sqCircuit :
    Pattern (levels₃ s large I d) (fun _ : Unit =>
      Matrix.diagonal fun x : Word (b.Raw ⊕ Sites s e g large I d) =>
        sgn (b.sqBit (x ∘ Sum.inr) (x ∘ Sum.inl))) := by
  let T := inspect s e g large I d
  let π := Access.snd b.Raw (Sites s e g large I d)
  exact controlled cut b.U (b.control.together T) (b.pos.comp π) (b.neg.comp π)
    (b.control.on_right T (Y:=b.pos) b.front_at)
    (b.control.on_right T (Y:=b.neg) b.back_at)
    (Access.fst _ _) (b.control.on_left T (X:=fun v l => sample b.U l v) b.raw_read)
    (b.control.joint T b.raw_cost (squareCost (s:=s) (e:=e) (g:=g) (I:=I) (large:=large) (d:=d)))

abbrev planeArea := work e g p (Fintype.card (s.Index large I)) d u R + b.input.block.area +
  Fintype.card b.testBits

theorem keepSquare (big : 8 * Grid.Scale.mixing 5 ≤ M) (small : R < Fintype.card (H p e g)) :
    b.input.block.bay.Computes b.target.block (duration s large I d D) b.planeArea (fun l => b.value (l,l)) := by
  obtain ⟨ans,h⟩ := s.raw_answers e g F (j:=24) large big (by decide) (by decide)
    b.U b.U' (s.Tests large I)
  have j := Marks.checks_cost (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g)
    b.U b.U' (s.Tests large I)
  have freeze := Scalar.Cube.fixed cut b.U (inspect s e g large I d) b.pos b.neg
    b.front_at b.back_at (squareCost (s:=s) (e:=e) (g:=g) (I:=I) (large:=large) (d:=d))
  have draw := b.sqCircuit
  exact @Scalar.Register.compute K (Tops p) (H p e g) (s.Tests large I) b.Raw
    (s.Tests large I × b.U'.positions) (s.Last e g large I 16 d) (Sites s e g large I d)
    (Word (Fin b.input.n)) _ _ _ _ _ _ _ _ _ _ _ _ _
    d (s.upper e g).sheet (charts b.U b.U' (s.Tests large I)) b.P b.register b.sqBit _ _
    (effort s large I d) (feedbackBound B d) (feedbackBound B d) 1 R R
    (WordBlock.charge D D) (work e g p (Fintype.card (s.Index large I)) d u R)
    ans (h R R) b.spreads.1 b.sqTouch (fun l => b.product (l,l)) _ _ (Fin b.target.n) _ _
    D C R (Marks.cost (Letters B) d) (levels₃ s large I d) (l₂ (c₀ B) (r₀ s large I d))
    b.input.block.bay b.target.block b.target.names.toWord
    b.encoded b.initial b.spreads.2 j.1 j.2 draw freeze b.matched small le_rfl
    b.target.available


omit [Fintype K] [DecidableEq (s.Tests large I)] [DecidableEq b.U.positions] in
theorem scanSpace :
    Fintype.card b.testBits ≤ (Fintype.card (s.Tests large I) + Fintype.card (s.Tests large I)) *
      (Fintype.card (p.Labels e g) * Fintype.card (Marks.Index (Letters B) d)) := by
  unfold testBits Raw
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Marks.count (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g) b.U))
    (Nat.mul_le_mul_left _ (Marks.count (r:=s.marks) (T:=right p e g) (e:=labelsAt (p:=p) e g) b.U'))

end Assembly

end FTQC.Walking.Setting
end
end
