module

public import FTQCParallel.Endpoint
public import FTQCParallel.ScalarLines

/-! # Walking columns on the actual residue lines

The binary kernel gives a full orbit for the chosen residue root.
We align the constant subfields once. The letters defining the
squares then give the monic operators of the determinant comparison.
-/

@[expose] public section
noncomputable section
namespace FTQC.WalkingFlags

open Polynomial Geometry Geometry.Walk JetFlags JetFlags.Sequence Lines
open scoped Classical BigOperators
variable {F K : Type} [Field F] [CharP F 2] [Field K] [CharP K 2]

theorem period {a : K} {n : ℕ} (pos : 0 < n) (cyc : node a n = a) :
    ∃ p : K[X], bar p = p ∧ p.eval a = 0 ∧ p.degree = ↑n := by
  let f (i : ℕ) : K[X] := X - C (node a i)
  let p := ∏ i ∈ Finset.range n, f i
  refine ⟨p,?_,?_,?_⟩
  · have d (i) : bar (f i) = f (i+1) := by simp [f,node_succ]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold p
    rw [map_prod]
    simp only [d]
    conv_rhs => rw [Finset.prod_range_succ']
    rw [Finset.prod_range_succ]
    simp only [f,cyc,show node a 0 = a by simp [node]]
  · rw [show p = ∏ i ∈ Finset.range n, f i from rfl,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr pos) (by simp [f,node])
  rw [show p = ∏ i ∈ Finset.range n, f i from rfl,
    degree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp [f]

def ground (P : Place F) (φ : P.k →+* K) : F →+* K := φ.comp (P.red.comp C)
def root (P : Place F) (φ : P.k →+* K) := φ (P.red X)
def over (P : Place F) (ι : F →+* K) := P.p.map ι

structure FieldAt (P : Place F) (ι : F →+* K) where
  φ : P.k →+* K
  same : ground P φ = ι

namespace FieldAt
variable {P Q : Place F} {ι : F →+* K} (t : FieldAt P ι)

abbrev a := root P t.φ

omit [CharP K 2] in
theorem nz : t.a ≠ 0 := (_root_.map_ne_zero t.φ).mpr P.x_ne

omit [CharP K 2] in
theorem evaluate (b : F[X]) : (b.map ι).eval t.a = t.φ (P.red b) := by
  have e : (evalRingHom t.a).comp (mapRingHom ι) = t.φ.comp P.red := by
    ext x
    · simpa [ground] using (DFunLike.congr_fun t.same x).symm
    simp [a,root]
  exact DFunLike.congr_fun e b

omit [CharP K 2] in
theorem fix (x : P.k) : (t.φ x)^(2^(P.d+P.d)) = t.φ x := by
  rw [← P.card,← map_pow,FiniteField.pow_card]

omit [CharP K 2] in
theorem fixed : t.a^(2^(P.d+P.d)) = t.a := t.fix _

theorem frob (b : F[X]) (i : ℕ) :
    ((bar b).map ι).eval (node t.a (i+1)) = ((b.map ι).eval (node t.a i))^2 := by
  have e : (evalRingHom (node t.a (i+1))).comp ((mapRingHom ι).comp bar) =
      (frobenius K 2).comp ((evalRingHom (node t.a i)).comp (mapRingHom ι)) := by
    ext x
    · simp [frobenius_def]
    simp [node_succ,frobenius_def]
  exact DFunLike.congr_fun e b

theorem value (Q : Place F) (i : ℕ) :
    (over Q ι).eval (node t.a i) = (t.φ (P.red Q.p))^(2^i) := by
  induction i with
  | zero => simpa [node,over] using t.evaluate Q.p
  | succ i ih =>
    have e := t.frob Q.p i
    rw [Q.fixed] at e
    rw [pow_succ,pow_mul,← ih]
    exact e

theorem avoids (h : P.p ≠ Q.p) (i : ℕ) : (over Q ι).eval (node t.a i) ≠ 0 := by
  rw [t.value]
  exact pow_ne_zero _ ((_root_.map_ne_zero t.φ).mpr (P.apart Q h))

theorem separate : Function.Injective (fun i : Fin (P.d+P.d) => node t.a i.val) := by
  have lt {i j : ℕ} (h : i < j) (hj : j < P.d+P.d) (he : node t.a i = node t.a j) : False := by
    have r : node t.a (j-i) = t.a := by
      apply (iterateFrobenius K 2 i).injective
      rw [iterateFrobenius_def,iterateFrobenius_def,node,← pow_mul,
        ← pow_add,Nat.sub_add_cancel h.le]
      exact he.symm
    obtain ⟨b,f,z,d⟩ := period (by omega : 0 < j-i) r
    obtain ⟨c,rfl⟩ := binary_lift f
    let v := c.map (ZMod.castHom (dvd_refl 2) F)
    have ec : v.map ι = c.map (ZMod.castHom (dvd_refl 2) K) := by
      unfold v
      rw [map_map]
      congr 1
      exact Subsingleton.elim _ _
    rw [← ec,t.evaluate,map_eq_zero] at z
    rw [← ec,degree_map_eq_of_injective ι.injective] at d
    have le := degree_le_of_dvd (P.kernel v (binary_map _) z)
      (by intro e; rw [e,degree_zero] at d; simp at d)
    rw [d,P.deg,Nat.cast_le] at le
    omega
  intro i j e
  rcases lt_trichotomy i.val j.val with l|h|l
  · exact (lt l j.isLt e).elim
  · exact Fin.ext h
  exact (lt l i.isLt e.symm).elim

end FieldAt

variable [Fintype F] [Four F]

/-- There are exactly two choices of the embedding of the constant
field. Either choice extends to the whole residue field. -/
theorem align (P : Place F) (ι : F →+* K) (φ : P.k →+* K) : Nonempty (FieldAt P ι) := by
  let : Algebra (ZMod 2) F := ZMod.algebra _ _
  let : Algebra (ZMod 2) K := ZMod.algebra _ _
  let alg (r : F →+* K) : F →ₐ[ZMod 2] K :=
    ⟨r,fun x => DFunLike.congr_fun
      (Subsingleton.elim (r.comp (algebraMap (ZMod 2) F)) (algebraMap (ZMod 2) K)) x⟩
  let f (b : Bool) := if b then (frobenius K 2).comp φ else φ
  let e (b : Bool) := alg (ground P (f b))
  have ne : e false ≠ e true := by
    obtain ⟨u,hu⟩ := separate_coefficients (F:=F)
    intro eq
    have h : ground P φ u = (ground P φ u)^2 := DFunLike.congr_fun eq u
    rw [← map_pow] at h
    exact hu (sub_eq_zero.mpr ((ground P φ).injective h))
  have inj : Function.Injective e := by
    intro a b he
    cases a <;> cases b <;> first | rfl | exact (ne he).elim | exact (ne he.symm).elim
  have rank : Module.finrank (ZMod 2) F = 2 := by
    apply Nat.pow_right_injective (a:=2) (by decide)
    exact (FiniteField.pow_finrank_eq_card 2 F).trans (Four.card (F:=F))
  have le : Nat.card (F →ₐ[ZMod 2] K) ≤ Nat.card Bool := by
    simpa [rank] using card_algHom_le_finrank (ZMod 2) F K
  obtain ⟨b,h⟩ := (inj.bijective_of_nat_card_le le).2 (alg ι)
  exact ⟨f b,congrArg AlgHom.toRingHom h⟩


variable {ι : F →+* K} {P : Place F}

def op (ι : F →+* K) (A : Two (F[X])) : Step K where
  a b := (if b then bar (A 0 0) else A 0 0).map ι
  b b := (if b then bar (A 0 1) else A 0 1).map ι

def polynomial (V : Step K) : Two (K[X]) :=
  !![V.a false,V.b false; X*V.b true,V.a true]

omit [Fintype F] [Four F] [CharP K 2] in
theorem poly {A : Two (F[X])} (h : Good A) :
    polynomial (op ι A) = (mapRingHom ι).mapMatrix A := by
  obtain ⟨a,c,_,_,rfl⟩ := h
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [polynomial,op,Walk.mat,RingHom.mapMatrix_apply]

omit [Fintype F] [Four F] in
theorem poly_adj {A : Two (F[X])} (h : Good A) :
    polynomial (op ι A).adj = (mapRingHom ι).mapMatrix A.adjugate := by
  rw [RingHom.map_adjugate,← poly h]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [polynomial,Step.adj,Matrix.adjugate_fin_two,CharTwo.neg_eq]

theorem form (ι : F →+* K) (A : Two (F[X])) : (op ι A).Quaternion := by
  have e (p : F[X]) : (p.map ι).map (frobenius K 2) = (bar p).map ι := by
    ext n
    simp only [coeff_map,bar_coeff,frobenius_def,map_pow]
  constructor <;> intro i <;> cases i <;> simp [op,e]

omit [Fintype F] [Four F] [CharP K 2] in
theorem monic (ι : F →+* K) {A : Two (F[X])} (h : Good A) (d : A.det = P.p) :
    (op ι A).Shape P.d ∧ (op ι A).adj.norm = over P ι := by
  obtain ⟨a,c,ha,hc,rfl⟩ := h
  have e := P.half ha hc d
  have f : a.natDegree = P.d := natDegree_eq_of_degree_eq_some e
  have g : (bar a).natDegree = P.d := natDegree_eq_of_degree_eq_some ((bar_deg _).trans e)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro j
    cases j
    · exact ha.map _
    exact (bar_monic ha).map _
  · intro j
    cases j <;> simp [op,Walk.mat,natDegree_map,f,g]
  · intro j
    rw [e] at hc
    cases j <;> simp [op,Walk.mat,degree_map_eq_of_injective ι.injective,hc]
  rw [over,← d,Walk.mat_det]
  simp [Step.norm,op,Step.adj,Walk.mat,mul_comm]

omit [Fintype F] [Four F] [CharP K 2] in
theorem act_at {V : Step K} {A : Two (F[X])} (t : FieldAt P ι)
    (h : polynomial V = (mapRingHom ι).mapMatrix A) (x : Vec K) :
    V.apply t.a x = push (t.φ.mapMatrix (P.red.mapMatrix A)) x := by
  have e : (evalRingHom t.a).mapMatrix (polynomial V) = t.φ.mapMatrix (P.red.mapMatrix A) := by
    rw [h]
    ext i j : 1
    exact t.evaluate (A i j)
  rw [← e]
  simp [polynomial,push,Step.apply,RingHom.mapMatrix_apply]

omit [Fintype F] [Four F] [CharP K 2] in
def send {L : Type} [Field L] (φ : L →+* K) (x : Vec L) : Vec K := (φ x.1,φ x.2)

omit [Fintype F] [Four F] [CharP K 2] in
theorem adapted (t : FieldAt P ι) {A : Two (F[X])} (h : Good A) {x y : Vec P.k}
    (z : P.red.mapMatrix A = frame x y) :
    Adapted t.a (op ι A).adj (send t.φ x) (send t.φ y) := by
  intro v
  change (op ι A).apply t.a v = _
  rw [act_at t (poly h),z]
  ext <;> simp [frame,push,send,RingHom.mapMatrix_apply] <;> ring

open Chambers Chambers.Point Scalar.Density Lines.Decor

variable {D E : Type} [DecidableEq D] [DecidableEq E] [Fintype E]
  {w : D → Place F} {h : Function.Injective (fun i => (w i).p)} {ρ : E ↪ D}

local instance kfin (w : D → Place F) (h : Function.Injective (fun i => (w i).p))
    (i : D) : Fintype ((alphabet w h).k i) := (w i).finite
local instance kchar (w : D → Place F) (h : Function.Injective (fun i => (w i).p))
    (i : D) : CharP ((alphabet w h).k i) 2 := (w i).binary

structure Profile (ι : F →+* K) (r : Panel.Rows (alphabet w h) ρ K) where
  aligned : ∀ j, ground (w (ρ j)) (r j).chart.φ = ι
  length : ∀ j, (r j).d = (w (ρ j)).d
  bits : ∀ j, Fin (w (ρ j)).d → Bool
  weight : ∀ j, Pick.count (Pick.first (bits j)) = (r j).grade

namespace Profile
variable {r : Panel.Rows (alphabet w h) ρ K} (b : Profile ι r) {i j : E}

abbrev site (b : Profile ι r) (i : E) : FieldAt (w (ρ i)) ι := ⟨(r i).chart.φ,b.aligned i⟩

def degrees (r : Panel.Rows (alphabet w h) ρ K) (i : E) := 2*(r i).grade

abbrev chosen (b : Profile ι r) (j : E) := Pick.first (b.bits j)

def raw (r : Panel.Rows (alphabet w h) ρ K) (x : Box (Decor.Letters (alphabet w h) ρ)) (j : E) :=
  send (r j).chart.φ (start (x j)).v

def after (r : Panel.Rows (alphabet w h) ρ K) (x : Box (Decor.Letters (alphabet w h) ρ)) (j : E) :=
  send (r j).chart.φ (start (x j)).w

def part (j : E) (v : Vec K) :=
  (b.chosen j).map (points (point (b.site j).a v))

def group (x : Box (Decor.Letters (alphabet w h) ρ)) (j : E) := b.part j (raw r x j)

def cost (j : E) (p : K[X]) :=
  JetFlags.weight (b.chosen j) fun k => p.eval (node (b.site j).a k.val)

omit [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem factors (x : Box (Decor.Letters (alphabet w h) ρ)) (j : E) : Factors (b.group x j) (b.cost j) :=
  Factors.points (point_simple _ _) _

omit [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem disjoint (ne : j ≠ i) : b.cost j (over (w (ρ i)) ι) ≠ 0 :=
  weight_ne fun _ _ => (b.site j).avoids (h.ne (ρ.injective.ne ne)) _

def zero (E : Type) : E → Bool := fun _ => false

theorem origin (x : Box (Decor.Letters (alphabet w h) ρ)) (i : E) : rep (alphabet w h) ρ (zero E) x i = start (x i) :=
  (pick (alphabet w h) ρ).origin x i

omit [CharP K 2] in
theorem line0 (i : E) (x : Box (Decor.Letters (alphabet w h) ρ)) :
    Panel.pair r (zero E) x i = push (r i).linear (raw r x i) := by
  rw [Panel.pair,origin]
  rfl

include b in
omit [CharP K 2] in
theorem line1 (i : E) (x : Box (Decor.Letters (alphabet w h) ρ)) :
    Panel.pair r (toggle i (zero E)) (Panel.shift i x) i =
      push (r i).linear (conjugated (w (ρ i)).d (after r x i)) := by
  rw [Panel.pivot,origin,← b.length i]
  simp [Coordinate.Row.encode,Coordinate.Row.value,Coordinate.Row.phase,zero,
    conjugated,after,send,iterateFrobenius_def,map_pow]

omit [CharP K 2] [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem original (x : Box (Decor.Letters (alphabet w h) ρ)) (i : E) :
    Adapted (b.site i).a (op ι (x i).val).adj (raw r x i) (after r x i) :=
  adapted (b.site i) (x i).2.1 (start (x i)).form

omit [CharP K 2] [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem not_zero (x : Box (Decor.Letters (alphabet w h) ρ)) (i : E) : after r x i ≠ 0 := by
  have e : (start (x i)).w ≠ 0 := (start (x i)).turn.first
  intro a
  exact e (Prod.ext ((map_eq_zero (r i).chart.φ).mp (congrArg Prod.fst a))
    ((map_eq_zero (r i).chart.φ).mp (congrArg Prod.snd a)))

include b in
omit [CharP K 2] [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem fixed (x : Box (Decor.Letters (alphabet w h) ρ)) (i : E) :
    (after r x i).1 ^ (2^((w (ρ i)).d + (w (ρ i)).d)) = (after r x i).1 ∧
    (after r x i).2 ^ (2^((w (ρ i)).d + (w (ρ i)).d)) = (after r x i).2 :=
  ⟨(b.site i).fix _,(b.site i).fix _⟩

/-- The determinant factor for a different slot, stripping off
its encoded denominator. The remaining scalar is independent of
the varying letter. -/
def unitCost (r : Panel.Rows (alphabet w h) ρ K) (i : E) (y : Box (Decor.Letters (alphabet w h) ρ)) (j : E) : K :=
  (r j).chart.φ (Lines.root (alphabet w h) (ρ i) (ρ j)) / (Panel.pair r (zero E) y j).1

theorem carried (ne : i ≠ j) (x y : Box (Decor.Letters (alphabet w h) ρ)) (held : Panel.shift i x j = y j) :
    (op ι (x i).val).adj.apply (b.site j).a (raw r x j) =
      (unitCost r i y j * (Panel.pair r (toggle i (zero E)) (Panel.shift i x) j).1) •
        raw r y j := by
  let v := rep (alphabet w h) ρ (toggle i (zero E)) (Panel.shift i x) j
  have vl : v.letter = (start (y j)).letter := (projection ..).trans held
  obtain ⟨s,hv,_⟩ := Lines.same v (start (y j)) vl
  have nt := ρ.injective.ne ne
  have a : v.v = push (Lines.mat (alphabet w h) (ρ j) ((alphabet w h).back (x i))) (start (x j)).v := by
    unfold v Panel.shift
    rw [chart,origin,origin,Decor.fresh nt]
    rfl
  let z := Lines.root (alphabet w h) (ρ i) (ρ j)
  have b0 : push ((alphabet w h).atPrime (ρ j) ((alphabet w h).back (x i)).val) (start (x j)).v =
      (z * ↑s) • (start (y j)).v := by
    rw [← smul_smul,← hv,a,Lines.mat]
    have nz := Lines.unit (alphabet w h) nt
    ext <;> simp [push,z,mul_add,← mul_assoc,nz]
  have b1 : (Panel.pair r (toggle i (zero E)) (Panel.shift i x) j).1 =
      (r j).chart.φ s * (Panel.pair r (zero E) y j).1 := by
    change ((r j).encode _ v.v).1 = _
    rw [hv,Coordinate.Row.scaling,Panel.pair,origin,
      show toggle i (zero E) j = false by simp [toggle,zero,ne.symm]]
    rfl
  rw [act_at (A:=(x i).val.adjugate) (b.site j) (poly_adj (x i).2.1),b1,unitCost,
    mul_left_comm,div_mul_cancel₀ _ (Panel.read r (zero E) y j).1,mul_comm]
  have q := congrArg (send (r j).chart.φ) b0
  change push ((r j).chart.φ.mapMatrix ((alphabet w h).atPrime (ρ j) ((alphabet w h).back (x i)).val)) _ = _
  simpa [push,raw,send,z,RingHom.mapMatrix_apply] using q

theorem transported (ne : i ≠ j) (x y : Box (Decor.Letters (alphabet w h) ρ)) (held : Panel.shift i x j = y j) :
    Equivalent ((b.group x j).map (op ι (x i).val).adj.run) (b.group y j)
      (unitCost r i y j ^ (r j).grade *
        (Panel.pair r (toggle i (zero E)) (Panel.shift i x) j).1 ^ (r j).grade) := by
  rw [← mul_pow,← b.weight j]
  exact Sequence.transport _ _ _ _ _ (form ι _).adj _ (b.carried ne x y held)

def letters (x : Box (Decor.Letters (alphabet w h) ρ)) := Finset.univ.toList.flatMap (b.group x)

def others (i : E) := (Finset.univ.erase i).toList

def off (i : E) (x : Box (Decor.Letters (alphabet w h) ρ)) := (others i).flatMap (b.group x)

omit [CharP K 2] [DecidableEq D] in
theorem shuffle (i : E) (x : Box (Decor.Letters (alphabet w h) ρ)) (q : List (Col K)) :
    (b.letters x ++ q).Perm (b.group x i ++ (b.off i x ++ q)) := by
  have p : Finset.univ.toList.Perm (i :: others i) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      (List.nodup_cons.mpr ⟨by simp,Finset.nodup_toList _⟩)).mpr ?_
    intro j
    simp [or_iff_not_imp_left]
  rw [← List.append_assoc]
  exact (p.flatMap (fun j _ => List.Perm.refl (b.group x j))).append_right q

omit [DecidableEq E] [Fintype E] in
theorem others_equiv (q : List E) (x y : E → List (Col K)) (c : E → K)
    (ok : ∀ j ∈ q, Equivalent (x j) (y j) (c j)) :
    Equivalent (q.flatMap x) (q.flatMap y) (JetFlags.weight q c) := by
  induction q with
  | nil => exact Equivalent.refl _
  | cons i q ih =>
    exact (ok i (by simp)).join (ih fun j h => ok j (by simp [h]))

def factor (r : Panel.Rows (alphabet w h) ρ K) (i : E) (y : Box (Decor.Letters (alphabet w h) ρ)) :=
  ∏ j ∈ Finset.univ.erase i, unitCost r i y j ^ (r j).grade

def denom (r : Panel.Rows (alphabet w h) ρ K) (t : E → Bool) (i : E) (x : Box (Decor.Letters (alphabet w h) ρ)) :=
  ∏ j ∈ Finset.univ.erase i, (Panel.pair r t x j).1 ^ (r j).grade

theorem off_equiv (i : E) (x y : Box (Decor.Letters (alphabet w h) ρ)) (held : ∀ j, i ≠ j → Panel.shift i x j = y j) :
    Equivalent ((b.off i x).map (op ι (x i).val).adj.run) (b.off i y)
      (factor r i y * denom r (toggle i (zero E)) i (Panel.shift i x)) := by
  rw [off,off,List.map_flatMap,factor,denom,← Finset.prod_mul_distrib,← Finset.prod_map_toList]
  apply others_equiv
  intro j hj
  have ne : i ≠ j := ((Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1).symm
  exact b.transported ne x y (held j ne)

omit [CharP K 2] in
theorem prod (r : Panel.Rows (alphabet w h) ρ K) (t : E → Bool) (i : E) (x : Box (Decor.Letters (alphabet w h) ρ)) :
    (∏ j, (Panel.pair r t x j).1 ^ degrees r j) =
      denom r t i x ^ 2 * (Panel.pair r t x i).1 ^ (2*(r i).grade) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),denom,← Finset.prod_pow]
  simp only [degrees,mul_comm 2,← pow_mul]
def factorsOff (i : E) (v : K[X] → K) (p : K[X]) :=
  JetFlags.weight (others i) (fun j => b.cost j p) * v p

omit [DecidableEq D] in
theorem extra (i : E) (x : Box (Decor.Letters (alphabet w h) ρ)) {l : List (Col K)} {v : K[X] → K}
    (k : Factors l v) : Factors (b.off i x ++ l) (b.factorsOff i v) :=
  Factors.rows _ _ _ (b.factors x) k

omit [DecidableEq D] in
theorem free (i : E) {v : K[X] → K} (k : v (over (w (ρ i)) ι) ≠ 0) :
    b.factorsOff i v (over (w (ρ i)) ι) ≠ 0 :=
  mul_ne_zero (weight_ne fun _ hj =>
    b.disjoint (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1) k

omit [DecidableEq D] in
theorem regroup (i : E) (x : Box (Decor.Letters (alphabet w h) ρ)) (l l' : List (Col K)) :
    pairedLists (b.letters x ++ l) (b.letters x ++ l') =
      pairedLists (b.group x i ++ (b.off i x ++ l)) (b.group x i ++ (b.off i x ++ l')) := by
  rw [pairedLists,pairedLists,perm (b.shuffle i x l),perm ((b.shuffle i x l').map tail)]

omit [CharP K 2] [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem chart_of {U : Type} {x y : U → Vec K} (j : E)
    (e : ∀ u, y u = push (r j).linear (x u)) (n : ∀ u, (y u).1 ≠ 0) :
    Chart (fun u => (y u).1) (fun u => (y u).2/(y u).1) x := by
  apply Chart.of_inverse (r j).linear.adjugate _ n
  intro u
  change _ = push _ (y u)
  rw [e,← push_mul,Coordinate.Row.linear_one,push_one]

variable {U : Type}

/-- A zero chart line can have any fixed stationary lists, including
the empty ones. -/
theorem first (i : E) (x : U → Box (Decor.Letters (alphabet w h) ρ)) (y : Box (Decor.Letters (alphabet w h) ρ))
    (held : ∀ u j, i ≠ j → x u j = y j) (l l' : List (Col K)) :
    Along (degrees r) i (fun u => Panel.pair r (zero E) (x u))
      (fun u => pairedLists (b.letters (x u) ++ l) (b.letters (x u) ++ l')) := by
  have c := chart_of (r:=r) (x:=fun u => raw r (x u) i)
    (y:=fun u => Panel.pair r (zero E) (x u) i) i (fun u => line0 i _) (fun _ => (Panel.read ..).1)
  have q := Sequence.at_zero c (b.site i).a (b.bits i) (b.off i y ++ l) (b.off i y ++ l')
  rw [b.weight] at q
  have nz : denom r (zero E) i y ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (Panel.read ..).1
  obtain ⟨p,hp,e⟩ := q.times (denom r (zero E) i y ^ 2)⁻¹
  refine ⟨p,hp,fun u => ?_⟩
  have o : b.off i (x u) = b.off i y := by
    rw [off,off,List.flatMap_def,List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro j hj
    have he := held u j ((Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1).symm
    rw [group,group,raw,he]; rfl
  have d : denom r (zero E) i (x u) = denom r (zero E) i y := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [line0,line0,raw,held u j (Finset.mem_erase.mp hj).1.symm]; rfl
  dsimp only
  rw [b.regroup i,o,prod,d,mul_assoc,← e,mul_inv_cancel_left₀ (pow_ne_zero _ nz)]
  rfl

/-- A stationary block may have its own thickness and its own mark.
Only its shift factors and its change on this line enter the proof. -/
structure Other (ι : F →+* K) (i : E) (x : U → Box (Decor.Letters (alphabet w h) ρ))
    (l : U → List (Col K)) : Prop where
  give : ∃ (v : K[X] → K) (L : List (Col K)) (c : K),
    v (over (w (ρ i)) ι) ≠ 0 ∧
    (∀ u, Factors (l u) v) ∧
    ∀ u, Equivalent ((l u).map (op ι (x u i).val).adj.run) L c

omit [CharP K 2] [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem Other.nil (ι : F →+* K) (i : E) (x : U → Box (Decor.Letters (alphabet w h) ρ)) :
    Other ι i x (fun _ => []) :=
  ⟨fun _ => 1,[],1,one_ne_zero,fun _ => Factors.empty,fun _ => Equivalent.refl _⟩

theorem second (i : E) (x : U → Box (Decor.Letters (alphabet w h) ρ)) (y : Box (Decor.Letters (alphabet w h) ρ))
    (held : ∀ u j, i ≠ j → Panel.shift i (x u) j = y j)
    {l l' : U → List (Col K)} (o : Other ι i x l) (o' : Other ι i x l') :
    Along (degrees r) i (fun u => Panel.pair r (toggle i (zero E)) (Panel.shift i (x u)))
      (fun u => pairedLists (b.letters (x u) ++ l u) (b.letters (x u) ++ l' u)) := by
  obtain ⟨v,L,c,a,g,t⟩ := o.give
  obtain ⟨v',L',c',a',g',t'⟩ := o'.give
  let s := b.site i
  let V := fun u => (op ι (x u i).val).adj
  have rel (u) := monic (P:=w (ρ i)) ι (A:=(x u i).val) (x u i).2.1 (x u i).2.2
  have ch := chart_of (r:=r) (x:=conjugated (w (ρ i)).d ∘ fun u => after r (x u) i)
    (y:=fun u => Panel.pair r (toggle i (zero E)) (Panel.shift i (x u)) i)
    i (fun u => b.line1 i (x u)) (fun _ => (Panel.read ..).1)
  have z := Sequence.opposite (x:=fun u => raw r (x u) i) (V:=V)
    (y:=fun u => after r (x u) i) (f:=b.bits i) s.nz s.fixed s.separate
    (fun _ => (form _ _).adj) (fun u => (rel u).1.adj)
    (fun u => b.original _ _) (fun u => not_zero _ _) ch (fun u => b.fixed _ _)
    (fun u => b.extra i (x u) (g u)) (fun u => b.extra i (x u) (g' u)) (fun u => (rel u).2)
    (b.free i a) (b.free i a')
    (L:=b.off i y ++ L) (R:=b.off i y ++ L')
    (B:=fun u => denom r (toggle i (zero E)) i (Panel.shift i (x u)))
    (c:=factor r i y*c) (d:=factor r i y*c')
    (by
      intro u
      rw [List.map_append,mul_right_comm]
      exact (b.off_equiv i _ y (held u)).join (t u))
    (by
      intro u
      rw [List.map_append,mul_right_comm]
      exact (b.off_equiv i _ y (held u)).join (t' u))
  rw [b.weight] at z
  obtain ⟨p,hp,e⟩ := z
  refine ⟨p,hp,fun u => ?_⟩
  dsimp only
  rw [b.regroup i,prod r _ i]
  exact e u

variable {G Z : Type} {T : Tile G (Decor.Letters (alphabet w h) ρ)} {e : Tile.Top G (Decor.Letters (alphabet w h) ρ) ≃ Z}

/-- Stationary columns are functions of the label alone. Their factors
under a change of endpoint are independent of the moving letter. -/
structure Stationary (ι : F →+* K) (T : Tile G (Decor.Letters (alphabet w h) ρ)) (l : G → List (Col K)) : Prop where
  good : ∃ v : K[X] → K, (∀ i, v (over (w (ρ i)) ι) ≠ 0) ∧ ∀ g, Factors (l g) v
  change : ∀ i g, ∃ (L : List (Col K)) (c : K), ∀ a : (Decor.Letters (alphabet w h) ρ) i,
    Equivalent ((l (T.step (toggle i (zero E)) a g)).map
      (op ι ((alphabet w h).back a).val).adj.run) L c

omit [CharP K 2] [DecidableEq D] [Fintype E] in
theorem Stationary.empty (ι : F →+* K) (T : Tile G (Decor.Letters (alphabet w h) ρ)) :
    Stationary ι T (fun _ => []) :=
  ⟨⟨fun _ => 1,fun _ => one_ne_zero,fun _ => Factors.empty⟩,fun _ _ =>
    ⟨[],1,fun _ => Equivalent.refl _⟩⟩

omit [CharP K 2] [DecidableEq D] [Fintype E] in
theorem Stationary.pull {l : G → List (Col K)} (hl : Stationary ι T l)
    (g : G) (i : E) (y : Box (Decor.Letters (alphabet w h) ρ)) :
    Other ι i (fun a => Panel.shift i (Function.update y i a))
      (fun a => l (T.step (toggle i (zero E)) a g)) := by
  obtain ⟨v,hv,f⟩ := hl.good
  obtain ⟨L,c,d⟩ := hl.change i g
  refine ⟨v,L,c,hv i,fun _ => f _,fun a => ?_⟩
  simp only [Panel.shift,Function.update_self,Alphabet.own]
  exact d a

omit [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem round (i : E) (x : Box (Decor.Letters (alphabet w h) ρ)) : Panel.shift i (Panel.shift i x) = x := by
  funext j
  simp only [Panel.shift,Alphabet.own,Alphabet.reverse]

omit [DecidableEq D] in
theorem other_site (matchT : Panel.Matches T) (g : G) (i : E) (x : Box (Decor.Letters (alphabet w h) ρ)) :
    T.site (toggle i (zero E)) (g,x) =
      (T.step (toggle i (zero E)) (x i) g,Panel.shift i x) := by
  rw [← T.cross i (toggle i (zero E)),
    show toggle i (toggle i (zero E)) = (fun _ => false) by
      funext j; by_cases hj : j = i <;> simp [toggle,zero,hj],T.zero]
  exact congrArg (Prod.mk _) (funext fun j => matchT _ _)

variable [∀ i, Fintype ((Decor.Letters (alphabet w h) ρ) i)] [∀ i, Nonempty ((Decor.Letters (alphabet w h) ρ) i)] [Fintype G]

/-- Paired determinant on the full cubical scalar book, with no
assumption on the value of any walking minor. -/
theorem section_pair (matchT : Panel.Matches T)
    {l l' : G → List (Col K)} (o : Stationary ι T l) (o' : Stationary ι T l')
    {f : Z → K} (values : ∀ g x, f (e (g,x)) =
      pairedLists (b.letters x ++ l g) (b.letters x ++ l' g)) :
    f ∈ ((Panel.marks r).book T e).laws (degrees r) := by
  refine Panel.two matchT (fun _ => dvd_mul_left _ _) ?_ ?_
  · intro i g y
    simp only [T.zero,values]
    exact b.first i (Function.update y i) y (fun u j ne => Function.update_of_ne ne.symm ..) _ _
  intro i g y
  change Along _ _ (fun a => Panel.pair r (toggle i (zero E)) (Function.update y i a))
    (fun a => f (e (T.site (toggle i (zero E)) (g,Function.update y i a))))
  simp only [other_site matchT,values,Function.update_self]
  have v := b.second i (fun a => Panel.shift i (Function.update y i a)) y
    (fun u j ne => by rw [round,Function.update_of_ne ne.symm]) (o.pull g i y) (o'.pull g i y)
  simpa only [round] using v

end Profile

section Bare
open Matrix

omit [CharP K 2] in
/-- A full nonsingular flag in each orientation, of arbitrary length. -/
theorem vand {J : Type} (q : List J) (z c : J → K) (p : J → Col K)
    (nd : q.Nodup) (inj : Function.Injective z) (nz : ∀ i, c i ≠ 0)
    (v : ∀ i m, p i m = c i * z i ^ m) : JetFlags.D (q.map p) ≠ 0 := by
  let f := finCongr (List.length_map (f:=p) (as:=q))
  let y (i : Fin (q.map p).length) := q.get (f i)
  have iy : Function.Injective y := (List.nodup_iff_injective_get.mp nd).comp f.injective
  have t : table (q.map p) = Matrix.of (fun i j => c (y j) *
      (vandermonde (z ∘ y)).transpose i j) := by
    ext i j
    simp [table,y,f,List.get_eq_getElem,v,vandermonde_apply]
  rw [JetFlags.D,t,det_mul_row,det_transpose]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => nz _)
    (det_vandermonde_ne_zero_iff.mpr (inj.comp iy))

omit [CharP K 2] in
theorem radical {a d : K} (he : d^2 = a) (i m : ℕ) :
    digit i (point a (1,d)) m =
      (if Step.odd i then node d i else 1) * node d i ^ m := by
  have p (k : ℕ) : point a (1,d) k = d^k := by
    rw [Sequence.point,← he,← pow_mul]
    split
    · rename_i e
      simp only [Step.odd,decide_eq_true_eq] at e
      rw [← pow_succ]; congr 1; omega
    rename_i e
    simp only [Step.odd,decide_eq_true_eq] at e
    rw [mul_one]; congr 1; omega
  have r (k : ℕ) : powerCol i (point a (1,d)) k = node d i ^ k := by
    rw [powerCol,p,← pow_mul,mul_comm,pow_mul]; rfl
  rw [digit]
  split
  · exact (r (m+1)).trans (pow_succ' _ _)
  rw [one_mul,r]

end Bare

namespace Profile
variable {r : Panel.Rows (alphabet w h) ρ K} (b : Profile ι r)

abbrev Slots (w : D → Place F) (ρ : E ↪ D) := Σ i, Fin (w (ρ i)).d

def list (w : D → Place F) (ρ : E ↪ D) : List (Slots w ρ) :=
  Finset.univ.toList.sigma (fun i => List.finRange (w (ρ i)).d)

omit [Fintype F] [Four F] [DecidableEq D] [DecidableEq E] in
theorem unique (w : D → Place F) (ρ : E ↪ D) : (list w ρ).Nodup :=
  (Finset.nodup_toList _).sigma fun _ => List.nodup_finRange _

def power (u : Slots w ρ) := (Pick.index (b.bits u.1) u.2).val

def atSlot (u : Slots w ρ) := node (b.site u.1).a (b.power u)

def initial (x : Box (Decor.Letters (alphabet w h) ρ)) (u : Slots w ρ) :=
  digit (b.power u) (point (b.site u.1).a (raw r x u.1))

omit [CharP K 2] [DecidableEq D] [DecidableEq E] in
theorem asList (x : Box (Decor.Letters (alphabet w h) ρ)) :
    b.letters x = (list w ρ).map (b.initial x) := by
  rw [letters,list,List.sigma,List.map_flatMap]
  congr 1
  funext i
  simp only [group,part,chosen,Pick.first,
    List.map_map,Function.comp_def,initial,power,points]

omit [CharP K 2] [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem simple (x : Box (Decor.Letters (alphabet w h) ρ)) (u : Slots w ρ) :
    diff (b.atSlot u) (b.initial x u) = 0 := at_digit (point_simple _ _) _

omit [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem hits (u : Slots w ρ) : (over (w (ρ u.1)) ι).eval (b.atSlot u) = 0 := by
  rw [atSlot,FieldAt.value,(w (ρ u.1)).root,map_zero,zero_pow (by positivity)]

omit [DecidableEq D] [Fintype E] in
theorem distinct : Function.Injective b.atSlot := by
  rintro ⟨i,u⟩ ⟨j,v⟩ eq
  by_cases t : i = j
  · subst j
    have e : Pick.index (b.bits i) u = Pick.index (b.bits i) v := (b.site i).separate eq
    rw [Pick.injective _ e]
  have z := b.hits ⟨j,v⟩
  rw [← eq] at z
  exact ((b.site i).avoids (Q:=w (ρ j)) (h.ne (ρ.injective.ne t)) _ z).elim

omit [DecidableEq D] in
theorem exists_base : ∃ x : Box (Decor.Letters (alphabet w h) ρ), paired (b.letters x) ≠ 0 := by
  choose d hd using fun i => Finite.surjective_of_injective
    (frobenius (w (ρ i)).k 2).injective ((w (ρ i)).red X)
  let x : Box (Decor.Letters (alphabet w h) ρ) := fun i => ((alphabet w h).directions (ρ i)) (some (d i))
  let y (i : E) := (b.site i).φ (d i)
  have r2 (i : E) : y i ^ 2 = (b.site i).a := by
    exact (map_pow (b.site i).φ (d i) 2).symm.trans (congrArg (b.site i).φ (hd i))
  have e (i : E) : raw r x i = (1,y i) := by
    simp [raw,x,start,pos,send,ray,y]
    rfl
  let z (u : Slots w ρ) := node (y u.1) (b.power u)
  have sq (u) : z u ^ 2 = b.atSlot u := by
    unfold z atSlot node
    rw [← pow_mul,mul_comm,pow_mul,r2]
  have inj : Function.Injective z := fun u v eq => b.distinct (by rw [← sq,← sq,eq])
  have nz (u) : z u ≠ 0 := by
    intro he
    have p : b.atSlot u ≠ 0 := pow_ne_zero _ (b.site u.1).nz
    exact p (by rw [← sq,he]; simp)
  let c (u : Slots w ρ) := if Step.odd (b.power u) then z u else 1
  have nc (u) : c u ≠ 0 := by unfold c; split <;> first | exact nz u | exact one_ne_zero
  have v (u m) : b.initial x u m = c u * z u ^ m := by
    rw [initial,e]
    exact radical (r2 u.1) _ _
  refine ⟨x,?_⟩
  rw [JetFlags.paired,b.asList,List.map_map]
  refine mul_ne_zero (vand _ z c _ (unique ..) inj nc v)
    (vand _ z (fun u => c u*z u) _ (unique ..) inj (fun u => mul_ne_zero (nc u) (nz u)) ?_)
  intro u m
  rw [Function.comp_apply,tail,v,pow_succ',mul_assoc]

omit [DecidableEq D] [DecidableEq E] [Fintype E] in
/-- Choose the chart embeddings compatibly in the existing coefficient
field. The poles, the degrees and the supplied residue fields are fixed. -/
theorem choose (r : Panel.Rows (alphabet w h) ρ K) (ι : F →+* K)
    {q : ℕ} (pq : 0 < q) (periods : ∀ i, q+1 ∣ 2^(w (ρ i)).d + 1)
    (size : ∀ i, (q+1)*(r i).grade + 1 = 2^(w (ρ i)).d * 2^(w (ρ i)).d)
    (len : ∀ i, (r i).d = (w (ρ i)).d) :
    ∃ t : Panel.Rows (alphabet w h) ρ K, (∀ i, (t i).grade = (r i).grade) ∧ Nonempty (Profile ι t) := by
  let a (i : E) := Classical.choice (align (w (ρ i)) ι (r i).chart.φ)
  let t : Panel.Rows (alphabet w h) ρ K := fun i =>
    { r i with chart := { (r i).chart with φ := (a i).φ } }
  choose f hf using fun i => Pick.select pq (periods i) (size i)
  exact ⟨t,fun _ => rfl,⟨⟨fun i => (a i).same,len,f,hf⟩⟩⟩

end Profile

end FTQC.WalkingFlags
end
end
