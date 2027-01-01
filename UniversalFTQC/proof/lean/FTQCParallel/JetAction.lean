module

public import FTQCParallel.WalkingFlags
public import FTQCParallel.Jets

/-! # Stationary jets under an actual walking step

Multiplication by a polynomial matrix on even and odd subsequences
becomes Taylor multiplication on the corresponding strands. At odd
conjugates the two entries change places with the factor X in the
second entry. Projective ambiguity is invisible in the initial square.
-/

@[expose] public section
noncomputable section
namespace FTQC.JetAction

open Polynomial JetFlags JetFlags.Sequence JetFlags.Tangent
open scoped Classical BigOperators
variable {K : Type} [Field K] [CharP K 2] {j : ℕ}

def translate (a : K) : K[X] →+* K[X] := eval₂RingHom C (X+C a)

omit [CharP K 2] in
theorem effect (a : K) (M : Poly K) (b : Bool) (t : ℕ) (p : K[X]) (i : ℕ) :
    Sequence.act p (Tangent.seq a M b t) i =
      (translate a p * Tangent.apply M i a b).coeff t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,LinearMap.add_apply,Pi.add_apply,hp,hq,map_add,add_mul,coeff_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,show Sequence.act (X : K[X]) = jump from aeval_X _,
      Module.End.mul_apply,Sequence.const,Pi.smul_apply,smul_eq_mul,Sequence.power]
    have ax : axis (i+2*n) = axis i := Fin.ext (by simp [axis,Nat.add_mul_mod_self_left])
    have di : (i+2*n)/2 = n+i/2 := by omega
    have u : translate a (C c) = C c := by simp [translate]
    have v : translate a X = X+C a := by simp [translate]
    rw [Tangent.seq,ax,di,pow_add,map_mul,u,map_pow,v,Tangent.apply,mul_assoc,mul_assoc,coeff_C_mul]

def mat (V : Step K) (a : K) := (translate a).mapMatrix (WalkingFlags.polynomial V)

omit [CharP K 2] in
theorem multiply (a : K) (V : Step K) (M : Poly K) (b : Bool) (t : ℕ) :
    V.run (Tangent.seq a M b t) = Tangent.seq a (mat V a * M) b t := by
  funext i
  rw [Step.at_pos,effect,effect,← coeff_add,Tangent.seq]
  apply congrArg (fun p : K[X] => p.coeff t)
  have v : translate a X = X+C a := by simp [translate]
  rcases Nat.mod_two_eq_zero_or_one i with e|e
  · have r : axis i = 0 := Fin.ext e
    have s : axis (i+1) = 1 := Fin.ext (by simp only [axis,Fin.val_one]; omega)
    have d : (i+1)/2 = i/2 := by omega
    simp [Tangent.apply,r,s,d,Step.odd,e,Matrix.mul_apply,Fin.sum_univ_two,
      mat,WalkingFlags.polynomial,RingHom.mapMatrix_apply]
    ring
  have r : axis i = 1 := Fin.ext e
  have s : axis (i+1) = 0 := Fin.ext (by simp only [axis,Fin.val_zero]; omega)
  have d : (i+1)/2 = i/2+1 := by omega
  simp [Tangent.apply,r,s,d,Step.odd,e,Matrix.mul_apply,Fin.sum_univ_two,
    mat,WalkingFlags.polynomial,RingHom.mapMatrix_apply,v,pow_succ]
  ring

omit [CharP K 2] in
theorem mapped_block (p : Series K) (n : ℕ) (A : Module.End K (Col K)) :
    (block p n).map A = block (A ∘ p) n := by
  induction n <;> simp [block, *]

theorem compare {p q : Series K} {n : ℕ} {c : K[X]} (h : Tri p q n c) :
    Equivalent (block p n) (block q n) ((c.eval 0)^n) := by
  intro A l
  rw [mapped_block,mapped_block]
  apply triangular
  intro t ht
  simp only [Function.comp_apply,h t ht,map_sum,map_smul]

def pieces (N : Nodes K j) (M : Fin j → Poly K) (v : Fin j → Option K) (n : ℕ) :=
  (List.finRange j).flatMap fun i => block (Sheet.mark (columns N M) v i) n

theorem fixed_order (N : Nodes K j) (M : Fin j → Poly K) (v : Fin j → Option K)
    (n : ℕ) (l : List (Col K)) (b : Bool) :
    flag b n (Sheet.mark (columns N M) v) l = JetFlags.D (JetFlags.shifted b (l ++ pieces N M v n)) := by
  rw [flag,stack,JetFlags.shifted,JetFlags.shifted,List.map_append,perm List.perm_append_comm]
  simp only [pieces,List.map_flatMap,mapped_block,Function.comp_def]
  rfl

omit [CharP K 2] in
theorem marked (N : Nodes K j) (M : Fin j → Poly K) (v : Fin j → Option K)
    (i : Fin j) : Strand (N.x i) (Sheet.mark (columns N M) v i) := by
  have f (b) := strand (N.x i) (M i) b
  unfold Sheet.mark columns
  cases v i with
  | none => exact f true
  | some c =>
    have s (p q : Col K) :
        diff (N.x i) (p + c • q) = diff (N.x i) p + c • diff (N.x i) q := by
      funext k
      simp [diff]; ring
    constructor
    · rw [s,(f _).1,(f _).1,smul_zero,add_zero]
    intro t
    rw [s,(f _).2,(f _).2]

def prices (N : Nodes K j) (n : ℕ) (p : K[X]) :=
  JetFlags.weight (List.finRange j) (fun i => p.eval (N.x i) ^ n)

theorem factors (N : Nodes K j) (M : Fin j → Poly K) (v : Fin j → Option K) (n : ℕ) :
    Factors (pieces N M v n) (prices N n) := by
  unfold prices
  simpa only [stack,List.append_nil,mul_one,pieces] using
    Factors.thick (List.finRange j) N.x n (marked N M v) Factors.empty

omit [CharP K 2] in
theorem change (N : Nodes K j) (M : Fin j → Poly K) (v : Fin j → Option K)
    (V : Step K) (i : Fin j) : V.run ∘ Sheet.mark (columns N M) v i =
    Sheet.mark (columns N (fun i => mat V (N.x i)*M i)) v i := by
  funext s
  cases e : v i <;> simp [Sheet.mark,e,columns,multiply]

theorem columns_equiv (N : Nodes K j) (M P : Fin j → Poly K) (v : Fin j → Option K)
    (V : Step K) {e n : ℕ} (le : n ≤ e) {c : Fin j → K[X]}
    (rel : ∀ i, Related e (mat V (N.x i) * M i) (P i) (c i))
    (hc : ∀ i, (c i).eval 0 = 1) :
    Equivalent ((pieces N M v n).map V.run) (pieces N P v n) 1 := by
  simp only [pieces,List.map_flatMap,mapped_block,change]
  have one : JetFlags.weight (List.finRange j) (fun _ => (1:K)) = 1 := by simp [JetFlags.weight]
  rw [← one]
  apply Equivalent.all
  intro i
  rw [show (1:K) = ((c i).eval 0)^n by rw [hc,one_pow]]
  exact compare (from_poly _ _ (read_ray N _ v i) (read_ray N P v i)
    (fun s => (pow_dvd_pow X le).trans (line (rel i) _ _ s)))


open JetGroup JetGroup.Trunc JetWalk JetWalk.Transport JetWalk.Taylor Geometry
open scoped MatrixGroups

section Gauge

/-- Normalization at the corner with exactly one true bit. -/
def correct {R : Type} [CommRing R] (v : R) : JetGroup.Two R := !![1,0;0,v]

theorem resolve {R S D : Type} [CommRing R] [CommRing S] [Fintype D] [DecidableEq D]
    (P : Alphabet D R) (r : R →+* S) (good : ∀ i, IsUnit (r (P.p i)))
    (i : D) (a : P.Letter i) :
    r.mapMatrix a.val = correct (r (P.p i)) *
      (Transport.step P r good (Point.toggle i (fun _ => false)) a).val := by
  let p := Transport.factors P r good
  have zero : Transport.origin p (fun _ => false) = 1 := by
    simp [Transport.origin,side]
  have one : Transport.origin p (Point.toggle i (fun _ => false)) = p i := by
    rw [nextOrigin,zero]; simp
  have toggle : Point.toggle i (Point.toggle i (fun _ => false)) = fun _ => false := by
    funext j; by_cases e : j = i <;> simp [Point.toggle,e]
  have co : correct (r (P.p i)) * Transport.frame (p i).val = (p i).val • 1 := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [correct,Transport.frame,p,Transport.factors]
  rw [Transport.formula,toggle,zero,one,show side p (Point.toggle i (fun _ => false)) i = p i by
    simp [side,Point.toggle],inv_one,Units.val_one,frame_one,Matrix.mul_one,
    ← Matrix.mul_assoc,co,Matrix.smul_mul,Matrix.one_mul,smul_smul]
  simp

variable {F k : Type} [Field F] [Field k] [CharP k 2] {e : ℕ}

omit [CharP k 2] in
theorem reduction (r : F[X] →+* k) (M : Geometry.Two (F[X])) :
    Jets.image k e ((spread r).mapMatrix M) = (evalJet r e).mapMatrix M := rfl

omit [CharP k 2] in
theorem corrected (a : k[X]) :
    Jets.image k e (correct a) = correct (put k e a) := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [Jets.image,correct,RingHom.mapMatrix_apply]

variable [NeZero e]

/-- Projective representatives may differ by a central jet. Its
constant coefficient is one, regardless of the depth. -/
theorem compare_step (r : F[X] →+* k) (u : Geometry.Two (F[X])) (p : F[X])
    (A : Special (Trunc.A k e)) (form : (evalJet r e).mapMatrix u =
      correct (evalJet r e p) * A.val) (g : Project (Trunc.A k e)) :
    ∃ c : k[X], c.eval 0 = 1 ∧ Related e
      ((spread r).mapMatrix u * Jets.representative ((g * proj _ A)⁻¹))
      (correct (spread r p) * Jets.representative g⁻¹) c := by
  obtain ⟨B,hB,b⟩ := Jets.represents ((g * proj _ A)⁻¹)
  have e0 : proj _ (A*B) = g⁻¹ := by rw [map_mul,hB,mul_inv_rev,mul_inv_cancel_left]
  obtain ⟨c,hc,t⟩ := Jets.same _ e0 (Jets.represents g⁻¹)
  refine ⟨c,hc,Jets.related ?_⟩
  rw [map_mul,reduction,form,b,Matrix.mul_assoc,← Matrix.SpecialLinearGroup.coe_mul,t,
    Matrix.mul_smul,map_mul,corrected]
  rfl

end Gauge


open Geometry.Walk WalkingFlags

section Bases
variable {F : Type} [Field F] [CharP F 2] [Fintype F] [Four F]
  {ι : F →+* K} {P : Place F} (s : FieldAt P ι)

omit [CharP K 2] [CharP F 2] in
/-- Only the two orientations of the four-element coefficient
field occur, even on the largest stationary extension. -/
theorem alternate (x : F) (n : ℕ) :
    (ι x)^(2^n) = if Step.odd n then ι (x^2) else ι x := by
  induction n with
  | zero => simp [Step.odd]
  | succ n ih =>
    rw [pow_succ,pow_mul,ih,Step.other]
    have e : (x^2)^2 = x := by
      rw [← pow_mul]; simpa only [Four.card (F:=F)] using FiniteField.pow_card x
    cases Step.odd n <;> simp only [Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,
      ite_false,← map_pow,e]

def atRoot (ι : F →+* K) (a : K) : F[X] →+* K[X] := (translate a).comp (mapRingHom ι)

omit [Fintype F] [Four F] [CharP K 2] [CharP F 2] in
theorem root_X (ι : F →+* K) (a : K) : atRoot ι a X = X+C a := by
  simp [atRoot,translate]

def z (i : Fin j) := Sequence.node s.a i.val

def sideAt (i : Fin j) : F[X] →+* K[X] :=
  (Tangent.conjugate s.φ i).comp (spread P.red)

omit [CharP K 2] in
theorem splice (i : Fin j) :
    sideAt s i = (atRoot ι (z s i)).comp (if Step.odd i.val then bar else RingHom.id _) := by
  ext x
  · have e : s.φ (P.red (C x)) = ι x := DFunLike.congr_fun s.same x
    simp only [sideAt,RingHom.comp_apply,Taylor.constant,Tangent.conjugate,coe_mapRingHom,
      map_C,iterateFrobenius_def,map_pow s.φ,e,alternate]
    have a (u : F) : atRoot ι (z s i) (C u) = C (ι u) := by simp [atRoot,translate]
    split <;> simp only [bar_C,RingHom.id_apply,a]
  simp only [sideAt,RingHom.comp_apply,Taylor.on_X,Tangent.conjugate,coe_mapRingHom,
    Polynomial.map_add,map_C,map_X,iterateFrobenius_def,map_pow s.φ]
  have e : s.φ (P.red X) ^ 2 ^ i.val = z s i := rfl
  split <;> simp only [bar_X,RingHom.id_apply,root_X,e,add_comm]

def basis (i : Fin j) : Poly K :=
  if Step.odd i.val then !![0,1;X+C (z s i),0] else 1

omit [Fintype F] [Four F] [CharP K 2] in
theorem nonsingular (i : Fin j) : (Tangent.node (basis s i)).det ≠ 0 := by
  have nz : z s i ≠ 0 := pow_ne_zero _ s.nz
  unfold basis Tangent.node
  split
  · rw [← RingHom.map_det]
    simp [Matrix.det_fin_two,nz]
  simp

omit [CharP K 2] in
theorem cross (i : Fin j) {A : Geometry.Two (F[X])} (h : Good A) :
    (atRoot ι (z s i)).mapMatrix A * basis s i = basis s i * (sideAt s i).mapMatrix A := by
  rw [splice]
  unfold basis
  cases hi : Step.odd i.val
  · simp
  obtain ⟨a,c,_,_,rfl⟩ := h
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [Walk.mat,RingHom.mapMatrix_apply,root_X,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

omit [CharP K 2] [CharP F 2] [Fintype F] [Four F] in
theorem poly_mat {V : Sequence.Step K} {A : Geometry.Two (F[X])}
    (form : polynomial V = (mapRingHom ι).mapMatrix A) (a : K) :
    mat V a = (atRoot ι a).mapMatrix A := by rw [mat,form]; rfl

variable {e : ℕ} [NeZero e]

def data (g : Project (Trunc.A P.k e)) (i : Fin j) : Poly K :=
  Jets.columns s.φ (basis s) (Jets.representative g⁻¹) i

def result (p : F[X]) (g : Project (Trunc.A P.k e)) (i : Fin j) : Poly K :=
  Jets.columns s.φ (basis s)
    (correct (spread P.red p) * Jets.representative g⁻¹) i

/-- A single stationary list at any thickness up to the installed
depth is carried to a fixed list. No residue frame is resampled. -/
theorem action (N : Nodes K j) (hn : N.x = z s)
    (p : F[X]) (g : Project (Trunc.A P.k e)) (v : Fin j → Option K)
    (u : Geometry.Two (F[X])) (hu : Good u)
    (A : Special (Trunc.A P.k e)) (eq : (evalJet P.red e).mapMatrix u =
      correct (evalJet P.red e p) * A.val)
    (V : Sequence.Step K) (form : polynomial V = (mapRingHom ι).mapMatrix u)
    {n : ℕ} (le : n ≤ e) :
    Equivalent ((pieces N (data s (g * proj _ A)) v n).map V.run)
      (pieces N (result s p g) v n) 1 := by
  obtain ⟨c,hc,r⟩ := compare_step _ u p A eq g
  apply columns_equiv N _ _ _ _ le (c:=fun i => Tangent.conjugate s.φ i c)
  · intro i
    have a := Jets.transform r (s.φ.comp (iterateFrobenius P.k 2 i.val)) (basis s i)
    rw [data,Jets.columns,hn,poly_mat form,← Matrix.mul_assoc,cross s i hu,Matrix.mul_assoc]
    rw [result,Jets.columns,map_mul]
    simp only [map_mul] at a
    exact a
  intro i
  rw [Tangent.conjugate,coe_mapRingHom,eval_zero_map,hc,map_one]

end Bases

end FTQC.JetAction
end
end
