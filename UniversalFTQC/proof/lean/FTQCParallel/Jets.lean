module

public import FTQCParallel.JetWalk
public import FTQCParallel.JetFlags
public import FTQCParallel.Suspension

/-! # The joint relative trace on the routing deck

Identify the polynomial digit words with the actual projective kernels.
Evaluate flags on either lift and retain the same left translations
as the switch network.
-/

@[expose] public section
noncomputable section
namespace FTQC.Jets

open Matrix Polynomial JetGroup JetWalk JetFlags
open JetGroup.Trunc (A τ put)
open JetFlags.Tangent (Poly Path mat bump node word)
open JetFlags.Frame (Step Last)
open JetWalk.Cover (atZero)
open scoped Classical BigOperators

variable {k : Type} [Field k] [Fintype k] [CharP k 2] {e n j : ℕ}

abbrev Deck (k : Type) [Field k] (n : ℕ) := Kernel (τ k (n+1))

def image (k : Type) [Field k] (e : ℕ) : Poly k →+* Two (A k e) := (put k e).mapMatrix

omit [Fintype k] [CharP k 2] in
theorem read (M : Poly k) (i b : Fin 2) : image k e M i b = put k e (M i b) := rfl

omit [Fintype k] [CharP k 2] in
theorem put_zero [NeZero e] (P : k[X]) : atZero k e (put k e P) = P.eval 0 :=
  Taylor.point_put P

omit [Fintype k] [CharP k 2] in
theorem chart [NeZero e] (M : Poly k) :
    (atZero k e).mapMatrix (image k e M) = node M :=
  Matrix.ext fun i b => put_zero (e:=e) (M i b)

omit [Fintype k] [CharP k 2] in
theorem invertible [NeZero e] {a : k[X]} (h : a.eval 0 = 1) : IsUnit (put k e a) := by
  apply LocalRing.unit
  rw [← pow_one (τ k e),Trunc.divisibility (NeZero.pos e),pow_one,X_dvd_iff,
    coeff_zero_eq_eval_zero,h]
  exact one_ne_zero

omit [Fintype k] [CharP k 2] in
theorem determinant (M : Poly k) : (image k e M).det = put k e M.det := by
  rw [Matrix.det_fin_two,Matrix.det_fin_two,map_sub,map_mul,map_mul]
  rfl

omit [Fintype k] [CharP k 2] in
theorem cancel [NeZero e] {M : Poly k} (h : node M = 1) : IsUnit (image k e M) := by
  rw [Matrix.isUnit_iff_isUnit_det,determinant]
  apply invertible
  change evalRingHom 0 M.det = _
  rw [RingHom.map_det]
  exact (congrArg Matrix.det h).trans Matrix.det_one

theorem normalize (p : Path k n) :
    ∃ (g : Special (A k (n+1))) (a : k[X]), g ∈ level (τ k (n+1)) 1 ∧ a.eval 0 = 1 ∧
      image k (n+1) (word n p) = put k (n+1) a • g.val := by
  obtain ⟨a,ha,h0⟩ := Tangent.square n p
  obtain ⟨b,hb⟩ := (invertible (e:=n+1) h0).exists_right_inv
  let g : Special (A k (n+1)) := ⟨b • image k (n+1) (word n p),by
    rw [Matrix.det_smul,Fintype.card_fin,determinant,← ha,map_pow,mul_comm,← mul_pow,hb,one_pow]⟩
  have act : image k (n+1) (word n p) = put k (n+1) a • g.val := by
    change _ = _ • b • _
    rw [smul_smul,hb,one_smul]
  refine ⟨g,a,?_,h0,act⟩
  rw [← Cover.kernel]
  have w := congrArg (atZero k (n+1)).mapMatrix act
  rw [chart,Tangent.word_zero] at w
  ext i j
  have val := congrArg (fun M : Two k => M i j) w.symm
  change atZero k (n+1) (put k (n+1) a * g i j) = (1 : Two k) i j at val
  rw [map_mul,put_zero,h0,one_mul] at val
  exact val

def group (p : Path k n) : Special (A k (n+1)) := (normalize p).choose

def key (p : Path k n) : Deck k n :=
  member (group p) (normalize p).choose_spec.choose_spec.1

theorem scales (p : Path k n) :
    ∃ a : k[X], a.eval 0 = 1 ∧ image k (n+1) (word n p) = put k (n+1) a • (group p).val :=
  ⟨_,(normalize p).choose_spec.choose_spec.2⟩

omit [Fintype k] [CharP k 2] in
theorem vanishes (n : ℕ) (x : k) : put k (n+1) (bump n x) = 0 := by
  exact AdjoinRoot.mk_eq_zero.mpr (dvd_mul_left _ _)

omit [Fintype k] [CharP k 2] in
theorem shallow (n : ℕ) (x y z : k) : image k (n+1) (mat n x y z) = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [read]
  fin_cases i <;> fin_cases j <;> simp [mat,vanishes]

omit [Fintype k] [CharP k 2] in
theorem digit {x y : k} (h : put k (n+2) (bump n x) = put k (n+2) (bump n y)) : x = y := by
  rw [← sub_eq_zero,← map_sub,AdjoinRoot.mk_eq_zero,X_pow_dvd_iff] at h
  have eq := h (n+1) (Nat.lt_succ_self _)
  rw [coeff_sub,sub_eq_zero,bump,bump,coeff_mul_X_pow',coeff_mul_X_pow',ite_eq_left le_rfl,
    ite_eq_left le_rfl,Nat.sub_self,coeff_C_zero,coeff_C_zero] at eq
  exact eq

omit [Fintype k] [CharP k 2] in
theorem distinguish (a b : Step k n) (c : A k (n+2))
    (h : image k (n+2) (mat n a.2.1 a.1 a.2.2.val) =
      c • image k (n+2) (mat n b.2.1 b.1 b.2.2.val)) : a = b := by
  have w (i j : Fin 2) := congrArg (fun M : Two (A k (n+2)) => M i j) h
  have e : 1 = c := by simpa [read,mat] using w 0 0
  have x : a.2.1 = b.2.1 := by apply digit (n:=n); simpa [read,mat,← e] using w 0 1
  have y : a.1 = b.1 := by apply digit (n:=n); simpa [read,mat,← e] using w 1 0
  refine Prod.ext y (Prod.ext x (Subtype.ext (digit (n:=n) ?_)))
  simpa [read,mat,← e,x,y] using w 1 1

omit [Fintype k] [CharP k 2] in
theorem chop (p : Path k (n+1)) :
    (LocalRing.cut k (Nat.le_succ (n+1))).mapMatrix (image k (n+2) (word (n+1) p)) =
      image k (n+1) (word n p.1) := by
  have h : (LocalRing.cut k (Nat.le_succ (n+1))).mapMatrix (image k (n+2) (word (n+1) p)) =
      image k (n+1) (word (n+1) p) := rfl
  rw [h,word,_root_.map_mul,shallow,mul_one]

omit [Fintype k] [CharP k 2] in
theorem unique (p q : Path k n) (c : A k (n+1))
    (h : image k (n+1) (word n p) = c • image k (n+1) (word n q)) : p = q := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let d := LocalRing.cut k (Nat.le_succ (n+1))
    have low := congrArg d.mapMatrix h
    have sm (M : Two (A k (n+2))) : d.mapMatrix (c • M) = d c • d.mapMatrix M :=
      Matrix.ext fun i j => _root_.map_mul d c (M i j)
    rw [sm,chop,chop] at low
    have e := ih _ _ _ low
    apply Prod.ext e
    apply distinguish _ _ c
    apply (cancel (Tangent.word_zero n q.1)).mul_left_cancel
    rw [Matrix.mul_smul]
    rw [word,word,_root_.map_mul,_root_.map_mul,e] at h
    exact h

theorem injective : Function.Injective (key (n:=n) (k:=k)) := by
  intro p q h
  obtain ⟨a,ha,pa⟩ := scales p
  obtain ⟨b,hb,qb⟩ := scales q
  obtain ⟨u,hu⟩ := (invertible (e:=n+1) hb).exists_left_inv
  obtain ⟨c,_,hh⟩ := scalar_match (group p) (group q) (congrArg Subtype.val h)
  have r : (group p).val = c • (group q).val := Matrix.ext hh
  apply unique p q (put k (n+1) a * (c*u))
  rw [pa,qb,r,smul_smul,smul_smul,mul_assoc,mul_assoc,hu,mul_one]

omit [CharP k 2] in
theorem rank (b : Trunc.Binary k j) : Fintype.card k = 2^j := by
  rw [← Fintype.card_congr b.toEquiv]
  simp [Trunc.Label,ZMod.card]

omit [CharP k 2] in
theorem last_size (n : ℕ) :
    Fintype.card (Last k n) = if n%2 = 0 then 1 else Fintype.card k := by
  by_cases h : n%2 = 0
  · let : Unique (Last k n) := ⟨⟨⟨0,fun _ => rfl⟩⟩,fun z => Subtype.ext (z.property h)⟩
    rw [ite_eq_left h,Fintype.card_unique]
  rw [ite_eq_right h]
  exact Fintype.card_congr
    ⟨Subtype.val,fun z => ⟨z,fun u => False.elim (h u)⟩,fun _ => rfl,fun _ => rfl⟩

omit [CharP k 2] in
theorem number (n : ℕ) :
    Fintype.card (Path k n) = Fintype.card k ^ (n+n+n/2) := by
  induction n with
  | zero => rw [Fintype.card_unique]; simp
  | succ n ih =>
    rw [← Fintype.card_congr (Tangent.next n),Fintype.card_prod,ih]
    unfold Step
    rw [Fintype.card_prod,Fintype.card_prod,last_size]
    split
    · rw [mul_one,show n+1+(n+1)+(n+1)/2 = n+n+n/2+2 by omega,pow_add _ _ 2,sq]
    rw [show n+1+(n+1)+(n+1)/2 = n+n+n/2+3 by omega,pow_add _ _ 3,pow_succ' _ 2,sq]

theorem bijective (b : Trunc.Binary k j) : Function.Bijective (key (k:=k) (n:=n)) := by
  let := Fintype.ofFinite (Deck k n)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨injective,?_⟩
  rw [number,rank b,← pow_mul,← Nat.card_eq_fintype_card,Trunc.card (n+1) b]
  unfold Trunc.size Trunc.wide Trunc.thin Trunc.half
  rw [show (n+1+1)/2-1 = n/2 by omega,Nat.add_sub_cancel]
  congr 1
  ring

def encode (b : Trunc.Binary k j) (n : ℕ) : Path k n ≃ Deck k n :=
  Equiv.ofBijective key (bijective b)

/-- Apply the column change of basis only to the whole label.
The left action on the cover becomes a right factor on columns. -/
def reverse (g : Project (A k (n+1))) : Deck k n ≃ Deck k n where
  toFun x := ⟨g⁻¹ * x.val⁻¹ * g, by
    simpa only [inv_inv] using (sub_normal (τ k (n+1)) 1).conj_mem _ (inv_mem x.property) g⁻¹⟩
  invFun y := ⟨g * y.val⁻¹ * g⁻¹, by
    exact (sub_normal (τ k (n+1)) 1).conj_mem _ (inv_mem y.property) g⟩
  left_inv x := Subtype.ext (by dsimp; group)
  right_inv x := Subtype.ext (by dsimp; group)

def basis (n : ℕ) (b : Special k) := Cover.embed k (n+1) b

def index (u : Trunc.Binary k j) (b : Special k) (n : ℕ) : Deck k n ≃ Path k n :=
  (reverse (basis n b)).trans (encode u n).symm

def locate (b : Special k) (g : Project (A k (n+1))) := (basis n b)⁻¹ * g⁻¹ * basis n b

def origin (b x : Special k) := b⁻¹ * x⁻¹ * b

theorem read_index (u : Trunc.Binary k j) (b x : Special k) (a : Deck k n) :
    locate b (a.val * Cover.embed k (n+1) x) =
      Cover.embed k (n+1) (origin b x) * proj _ (group (index u b n a)) := by
  have e : proj _ (group (index u b n a)) = (reverse (basis n b) a).val :=
    congrArg Subtype.val ((encode u n).apply_symm_apply (reverse (basis n b) a))
  rw [e,locate,origin,map_mul,map_mul,map_inv,map_inv]
  dsimp [reverse,basis]
  group

def fixed (x : Special k) : Poly k := C.mapMatrix x.val

def Shows (g : Project (A k e)) (M : Poly k) : Prop :=
  ∃ y : Special (A k e), proj _ y = g ∧ image k e M = y.val

omit [Fintype k] [CharP k 2] in
theorem displayed (g : Project (A k e)) : ∃ M, Shows g M := by
  obtain ⟨y,rfl⟩ := JetGroup.onto g
  choose f hf using fun i j => AdjoinRoot.mk_surjective (y i j)
  exact ⟨Matrix.of f,y,rfl,Matrix.ext hf⟩

def representative (g : Project (A k e)) := (displayed g).choose

omit [Fintype k] [CharP k 2] in
theorem represents (g : Project (A k e)) : Shows g (representative g) := (displayed g).choose_spec

omit [Fintype k] [CharP k 2] in
theorem related {M N : Poly k} {P : k[X]} (h : image k e M = put k e P • image k e N) :
    Tangent.Related e M N P := by
  intro i j
  rw [← AdjoinRoot.mk_eq_zero,map_sub,map_mul,mul_comm,sub_eq_zero]
  exact congrArg (fun T : Two (A k e) => T i j) h

omit [Fintype k] in
theorem same [NeZero e] {g : Project (A k e)} (y : Special (A k e)) (hy : proj _ y = g)
    {M : Poly k} (h : Shows g M) :
    ∃ c : k[X], c.eval 0 = 1 ∧ y.val = put k e c • image k e M := by
  obtain ⟨v,hv,hm⟩ := h
  obtain ⟨d,hd,he⟩ := scalar_match y v (hy.trans hv.symm)
  obtain ⟨c,rfl⟩ := AdjoinRoot.mk_surjective d
  refine ⟨c,?_,by rw [hm]; exact Matrix.ext he⟩
  have e0 : (atZero k e (put k e c))^2 = 1 := by rw [← map_pow,hd,map_one]
  rw [put_zero] at e0
  exact (sq_eq_one_iff.mp e0).elim id (fun a => a.trans (CharTwo.neg_eq _))

omit [Fintype k] in
theorem compare [NeZero e] {g : Project (A k e)} {M P : Poly k}
    (hm : Shows g M) (hp : Shows g P) :
    ∃ c : k[X], c.eval 0 = 1 ∧ Tangent.Related e M P c := by
  obtain ⟨y,hy,h⟩ := hm
  obtain ⟨c,hc,hyc⟩ := same y hy hp
  exact ⟨c,hc,related (h.trans hyc)⟩

theorem coordinates (u : Trunc.Binary k j) (b x : Special k) (d : Deck k n)
    {M : Poly k} (h : Shows (locate b (d.val * Cover.embed k (n+1) x)) M) :
    ∃ c : k[X], c.eval 0 = 1 ∧
      Tangent.Related (n+1) (fixed (origin b x) * word n (index u b n d)) M c := by
  let y := Matrix.SpecialLinearGroup.map (Taylor.constants k (n+1)) (origin b x)
  obtain ⟨c,hc,eq⟩ := same (y * group (index u b n d))
    (by rw [map_mul,read_index u]; rfl) h
  obtain ⟨a,ha,hg⟩ := scales (index u b n d)
  refine ⟨a*c,by rw [eval_mul,ha,hc,one_mul],related ?_⟩
  rw [_root_.map_mul,hg,Matrix.mul_smul,show image k (n+1) (fixed (origin b x)) = y.val from rfl,
    ← Matrix.SpecialLinearGroup.coe_mul,eq,smul_smul,map_mul]

variable {K : Type} [Field K] [CharP K 2]

omit [Fintype k] [CharP k 2] [CharP K 2] in
theorem transform {M P : Poly k} {c : k[X]} (h : Tangent.Related e M P c)
    (f : k →+* K) (B : Poly K) :
    Tangent.Related e (B * (mapRingHom f).mapMatrix M) (B * (mapRingHom f).mapMatrix P)
      (mapRingHom f c) := by
  intro i j
  have a (t) : X^e ∣ (mapRingHom f).mapMatrix M t j -
      (mapRingHom f).mapMatrix P t j * mapRingHom f c := by
    have h' := _root_.map_dvd (mapRingHom f) (h t j)
    rw [_root_.map_pow,_root_.map_sub,_root_.map_mul,show mapRingHom f X = X from map_X _] at h'
    exact h'
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun t _ => ?_
  rw [mul_assoc,← mul_sub]
  exact dvd_mul_of_dvd_right (a t) _

def columns (r : k →+* K) (B : Fin j → Poly K) (M : Poly k) (i : Fin j) :=
  B i * (Tangent.conjugate r i).mapMatrix M

omit [Fintype k] in
theorem equal_flags {M P : Poly k} {c : k[X]} (h : Tangent.Related e M P c)
    (hc : c.eval 0 = 1) (r : k →+* K) (B : Fin j → Poly K) (N : Nodes K j)
    (l : List (Col K)) (v : Fin j → Option K) (b : Bool) {m : ℕ} (hm : m ≤ e) :
    flag b m (Sheet.mark (Tangent.columns N (columns r B M)) v) l =
    flag b m (Sheet.mark (Tangent.columns N (columns r B P)) v) l := by
  apply Tangent.allowed (c:=fun i => Tangent.conjugate r i c) _ _ _ _ _ _ hm
  · exact fun i => transform h (r.comp (iterateFrobenius k 2 i.val)) (B i)
  intro i
  rw [Tangent.conjugate,coe_mapRingHom,eval_zero_map,hc,map_one]

omit [Fintype k] [CharP K 2] in
theorem normal (r : k →+* K) (B : Fin j → Poly K) (x : Special k) (i : Fin j) :
    (node (columns r B (fixed x) i)).det = (node (B i)).det := by
  have eq : ((Tangent.conjugate r i).mapMatrix (fixed x)).det = 1 := by
    rw [fixed,← RingHom.map_det,← RingHom.map_det,x.property,map_one,map_one]
  rw [columns,node,← RingHom.map_det,Matrix.det_mul,eq,mul_one,RingHom.map_det]
  rfl

omit [Fintype k] [CharP K 2] in
theorem extend (r : k →+* K) (B : Fin j → Poly K) (x : Special k) (p : Path k n) :
    Tangent.data r (columns r B (fixed x)) n p = columns r B (fixed x * word n p) := by
  funext i
  rw [Tangent.data,columns,columns,_root_.map_mul,mul_assoc]

/-- The size and change of basis are fixed before either depth is chosen. -/
structure Station (k K : Type) [Field k] [Field K] (j : ℕ) where
  u : Trunc.Binary k j
  enough : 2 ≤ j
  b : Special k
  r : k →+* K
  N : Nodes K j
  B : Fin j → Poly K
  good : ∀ i, (node (B i)).det = N.det i

namespace Station

variable {Z : Type} (s : Station k K j)

def value (x : Special k) (d : Deck k n) : Frame K j :=
  Tangent.columns s.N (columns s.r s.B
    (representative (locate s.b (d.val * Cover.embed k (n+1) x))))

def initial (x : Special k) := columns s.r s.B (fixed (origin s.b x))

omit [Fintype k] [CharP K 2] in
theorem initial_det (x : Special k) (i : Fin j) :
    (node (s.initial x i)).det = s.N.det i := (normal _ _ _ _).trans (s.good i)

theorem frame (x : Special k) (d : Deck k n) (l : List (Col K))
    (v : Fin j → Option K) (b : Bool) {m : ℕ} (hm : m ≤ n+1) :
    flag b m (Sheet.mark (Tangent.frames s.r s.N (s.initial x) n
      (index s.u s.b n d)) v) l = flag b m (Sheet.mark (s.value x d) v) l := by
  obtain ⟨c,hc,h⟩ := coordinates s.u s.b x d (represents _)
  change flag b m (Sheet.mark (Tangent.columns s.N
    (Tangent.data s.r (s.initial x) n (index s.u s.b n d))) v) l = _
  rw [initial,extend]
  exact equal_flags h hc _ _ _ _ _ _ hm

theorem four [Fintype (Deck k n)] (S : Sheet K (Z × Deck k n)) (x : Z → Special k)
    (l : Z → List (Col K)) (walk : ∀ z, s.N.Base (l z))
    (h : S.Admits l (fun z => s.value (x z)) (n+1)) :
    ∃ f ∈ S.space 4, ∀ z, ∑ a, f (z,a) = paired (l z)^4 := by
  have large : 2 < Fintype.card k := by
    rw [rank s.u]
    exact lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) s.enough)
  apply Sheet.four s.r (rank s.u) large S s.N l walk (fun z => s.initial (x z))
    (fun z => s.initial_det (x z)) n (fun _ => index s.u s.b n)
  intro m hm t ht v w
  simp only [s.frame _ _ _ _ _ hm,s.frame _ _ _ _ _ ht]
  exact h _ hm _ ht v w

end Station

variable {Z H G : Type}

def pre (K : Type) [Field K] (f : G → H) : (Z × H → K) →ₗ[K] (Z × G → K) where
  toFun a p := a (p.1,f p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def along (S : Sheet K (Z × G)) (f : G → H) : Sheet K (Z × H) where
  space m := (S.space m).comap (pre K f)
  mul := fun hu hv => S.mul hu hv

variable {k' : Type} [Field k'] [Fintype k'] [CharP k' 2] {i m : ℕ}

omit [Fintype k] [Fintype k'] in
theorem joint_two (u : Trunc.Binary k j) (v : Trunc.Binary k' i) :
    IsPGroup 2 (Deck k n × Deck k' m) := by
  have a : ∃ r, Nat.card (Deck k n × Deck k' m) = 2^r := by
    rw [Nat.card_prod,Trunc.card _ u,Trunc.card _ v,Trunc.size,Trunc.size,← pow_add]
    exact ⟨_,rfl⟩
  exact IsPGroup.of_card a.choose_spec

/-- The only geometric obligations here are membership of single pairs
of flags, and the usual two-step equation on the walking columns. -/
structure Pair (s : Station k K j) (t : Station k' K i)
    (S : Sheet K (Z × (Deck k n × Deck k' m)))
    (x : Z → Special k) (y : Z → Special k') (l : Z → List (Col K)) : Prop where
  left : ∀ z, s.N.Base (l z)
  right : ∀ z, t.N.Base (l z)
  first : (along S Prod.fst).Admits l (fun z => s.value (x z)) (n+1)
  second : (along S Prod.snd).Admits l (fun z => t.value (y z)) (m+1)

namespace Pair
variable [Fintype (Deck k n)] [Fintype (Deck k' m)]
    {s : Station k K j} {t : Station k' K i} {S : Sheet K (Z × (Deck k n × Deck k' m))}
    {x : Z → Special k} {y : Z → Special k'} {l : Z → List (Col K)}
    (p : Pair s t S x y l)
include p

theorem eight : ∃ E ∈ S.space 8, ∀ z, ∑ a, E (z,a) = paired (l z)^8 := by
  obtain ⟨f,hf,uf⟩ := s.four _ x l p.left p.first
  obtain ⟨g,hg,ug⟩ := t.four _ y l p.right p.second
  have h : pre K Prod.fst f ∈ S.space 4 := hf
  have k : pre K Prod.snd g ∈ S.space 4 := hg
  exact ⟨_,S.mul h k,fun z => Suspension.Fibre.product
    (fun a => f (z,a)) (fun b => g (z,b)) _ (uf z) (ug z)⟩

/-- All translates use the same section and the same joint group. -/
theorem prescribe [Finite K]
    (closed : ∀ f ∈ S.space 8, ∀ a : Deck k n × Deck k' m,
      (fun w => f (w.1,a⁻¹*w.2)) ∈ S.space 8) :
    ∃ E ∈ S.space 8, (∀ z, ∑ a, E (z,a) = paired (l z)^8) ∧
      ∀ z, paired (l z) ≠ 0 → ∀ v : Deck k n × Deck k' m → K,
        ∃ f ∈ S.space 8, ∀ a, f (z,a) = v a := by
  obtain ⟨E,hE,eq⟩ := p.eight
  refine ⟨E,hE,eq,?_⟩
  intro z hz v
  have aug : ∑ a, E (z,a) ≠ 0 := (eq z).symm ▸ pow_ne_zero _ hz
  obtain ⟨w,hw⟩ := Suspension.Fibre.prescribe (fun a => E (z,a)) (joint_two s.u t.u) aug v
  refine ⟨∑ a, w a • (fun u => E (u.1,a⁻¹*u.2)),?_,?_⟩
  · exact (S.space 8).sum_mem fun a _ => (S.space 8).smul_mem _ (closed E hE a)
  intro a
  rw [Finset.sum_apply]
  exact hw a

end Pair

/-- The initial two-column basis need only be invertible. Its scalar
normalization cancels from conjugation. -/
theorem basis_lift (B : Two k) (h : B.det ≠ 0) :
    ∃ b : Special k, ∃ c : k, c ≠ 0 ∧ B = c • b.val := by
  let c := Tangent.root B.det
  have d : c^2 = B.det := Tangent.radical _
  have nc : c ≠ 0 := by intro e; rw [e,zero_pow (by decide)] at d; exact h d.symm
  let b : Special k := ⟨c⁻¹ • B,by rw [Matrix.det_smul,Fintype.card_fin,inv_pow,d,inv_mul_cancel₀ h]⟩
  exact ⟨b,c,nc,(smul_inv_smul₀ nc B).symm⟩

namespace Extension

variable {D R J : Type} [Fintype D] [Group J] (F : D → Type)
    [∀ d, Field (F d)] [∀ d, Finite (F d)] [∀ d, CharP (F d) 2]

/-- One finite coefficient field, simultaneously large enough for the
prescribed evaluation sets and containing all the listed fields. -/
theorem common (limit : ℕ) :
    ∃ (e : ℕ) (_ : NeZero e), limit < Nat.card (GaloisField 2 e) ∧
      Nonempty (∀ d, F d →+* GaloisField 2 e) := by
  let : ∀ d, Algebra (ZMod 2) (F d) := fun d => ZMod.algebra _ _
  let w (d : D) := Module.finrank (ZMod 2) (F d)
  have pos : 0 < ∏ d, w d := Finset.prod_pos (fun d _ => by
    let := Module.finite_of_finite (ZMod 2) (M:=F d)
    exact Module.finrank_pos)
  let e := (limit+1) * ∏ d, w d
  have low : limit+1 ≤ e := Nat.le_mul_of_pos_right _ pos
  let : NeZero e := ⟨by omega⟩
  refine ⟨e,inferInstance,?_,?_⟩
  · rw [GaloisField.card 2 _ (NeZero.ne e)]
    exact lt_trans (by omega : limit < e) Nat.lt_two_pow_self
  have h (d : D) : w d ∣ Module.finrank (ZMod 2) (GaloisField 2 e) := by
    rw [GaloisField.finrank _ (NeZero.ne e)]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ d)) _
  exact ⟨fun d => (FiniteField.nonempty_algHom_of_finrank_dvd (h d)).some.toRingHom⟩

open Suspension

theorem pivot [Fintype R] [Fintype J] (u : R → J) (a b : ℕ)
    (free : a+b < Fintype.card R) (limit : ℕ) :
    ∃ (e : ℕ) (_ : NeZero e) (_ : ∀ d, F d →+* GaloisField 2 e),
      limit < Nat.card (GaloisField 2 e) ∧
      ∃ z : R ↪ GaloisField 2 e, Nonempty (Axis.Plan z u a b) := by
  obtain ⟨e,he,large,⟨maps⟩⟩ := common F
    (limit + Fintype.card R + ((a+b)*Fintype.card J+1))
  let := he
  let : Fintype (GaloisField 2 e) := Fintype.ofFinite _
  refine ⟨e,he,maps,by omega,?_⟩
  rw [Nat.card_eq_fintype_card] at large
  obtain ⟨z⟩ : Nonempty (R ↪ GaloisField 2 e) := Function.Embedding.nonempty_of_card_le (by omega)
  exact ⟨z,Axis.plan z u free (by omega)⟩

end Extension
end FTQC.Jets
