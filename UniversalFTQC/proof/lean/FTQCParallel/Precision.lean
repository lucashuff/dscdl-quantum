module
public import FTQCParallel.Offline

@[expose] public section
noncomputable section
namespace FTQC.Flagship.Converse.Precision

open Matrix Online
open scoped Classical BigOperators Kronecker ComplexConjugate

variable {l n h b t C m : ℕ} {X Y J : Type} [Fintype X] [DecidableEq X] [Fintype J]

/-! The variational definition of Choi distance. We clear denominators:
Kraus vectors have total squared norm N. An effect has been multiplied by N. -/

def mass (K : Mat X) : ℝ := ∑ p : X × X, ‖K p.2 p.1‖^2

def test (A : Mat (X × X)) (K : Mat X) : ℝ :=
  (∑ x, ∑ z, ∑ y, ∑ w, A (x,y) (z,w) * (K y x * conj (K w z))).re

def Close (F : J → Mat X) (U : Mat X) : Prop :=
  (∑ i, mass (F i)) = Fintype.card X ∧
    ∀ A : Mat (X × X), (∀ K, 0 ≤ test A K ∧ test A K ≤ Fintype.card X * mass K) →
      16 * |(∑ i, test A (F i)) - test A U| ≤ (Fintype.card X : ℝ)^2

def score (f : X → X) (K : Mat X) : ℝ := ‖∑ x, K (f x) x‖ ^ 2

def effect (f : X → X) : Mat (X × X) :=
  Matrix.of fun p q => if p.2 = f p.1 ∧ q.2 = f q.1 then 1 else 0

theorem tested (f : X → X) (K : Mat X) : test (effect f) K = score f K := by
  simp only [test,effect,Matrix.of_apply,ite_mul,one_mul,zero_mul,ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero]
  rw [show (∑ x, ∑ z, K (f x) x * conj (K (f z) z)) =
      (∑ x, K (f x) x) * conj (∑ x, K (f x) x) by
        rw [map_sum,Finset.sum_mul]; simp_rw [Finset.mul_sum]]
  rw [Complex.mul_conj, Complex.ofReal_re,Complex.normSq_eq_norm_sq,score]

def indicator (f : X → X) (p : X × X) : ℝ := if p.2 = f p.1 then 1 else 0

theorem row_bound (f : X → X) (K : Mat X) :
    ‖∑ x, K (f x) x‖ ≤ ∑ p : X × X, indicator f p * ‖K p.2 p.1‖ := by
  rw [Fintype.sum_prod_type]
  simp only [indicator,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact norm_sum_le _ _

theorem score_bound (f : X → X) (K : Mat X) : score f K ≤ Fintype.card X * mass K := by
  have a : ∑ p : X × X, (indicator f p)^2 = (Fintype.card X : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [indicator,ite_pow]
  unfold score
  refine (pow_le_pow_left₀ (norm_nonneg _) (row_bound f K) 2).trans ?_
  rw [← a]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (indicator f) (fun p => ‖K p.2 p.1‖)

def hits (f g : X → X) : ℕ := ∑ x, if f x = g x then 1 else 0


theorem pair_bound (f g : X → X) (K : Mat X) :
    score f K + score g K ≤ (Fintype.card X + (hits f g : ℝ)) * mass K := by
  let a := ‖∑ x, K (f x) x‖
  let b := ‖∑ x, K (g x) x‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hw : 0 ≤ mass K := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have r (u : X → X) : ∑ p : X × X, (indicator u p)^2 = (Fintype.card X : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [indicator,ite_pow]
  have q : ∑ p : X × X, indicator f p * indicator g p = (hits f g : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [hits,indicator,eq_comm]
  let v := fun p => a*indicator f p + b*indicator g p
  have e : ∑ p, v p ^ 2 ≤ (a^2+b^2)*(Fintype.card X + (hits f g : ℝ)) := by
    have d (p) : v p ^ 2 = a^2 * (indicator f p)^2 + b^2 * (indicator g p)^2 +
        (2*a*b)*(indicator f p * indicator g p) := by unfold v; ring
    simp_rw [d,Finset.sum_add_distrib, ← Finset.mul_sum, r, q]
    nlinarith [mul_nonneg (sq_nonneg (a-b)) (Nat.cast_nonneg (α:=ℝ) (hits f g))]
  have t : a^2+b^2 ≤ ∑ p, v p * ‖K p.2 p.1‖ := by
    simp only [v,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,sq]
    exact add_le_add (mul_le_mul_of_nonneg_left (row_bound f K) ha)
      (mul_le_mul_of_nonneg_left (row_bound g K) hb)
  change a^2+b^2 ≤ _
  rcases (show 0 ≤ a^2+b^2 by positivity).eq_or_lt with z | z
  · rw [← z]; positivity
  apply le_of_mul_le_mul_left _ z
  rw [← sq,← mul_assoc]
  exact (pow_le_pow_left₀ z.le t 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq _ v (fun p => ‖K p.2 p.1‖)).trans
      (mul_le_mul_of_nonneg_right e hw))

def GoodCode (f : X → X) (F : J → Mat X) :=
  119 * (Fintype.card X : ℝ) * (∑ j, mass (F j)) < 128 * (∑ j, score f (F j))

theorem close_words (f g : X → X) (F : J → Mat X) (a : GoodCode f F) (b : GoodCode g F) :
    55 * Fintype.card X < 64 * hits f g := by
  have p : (∑ j, score f (F j)) + (∑ j, score g (F j)) ≤
      (Fintype.card X + (hits f g : ℝ)) * ∑ j, mass (F j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => pair_bound _ _ _
  have hw : 0 ≤ ∑ j, mass (F j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold GoodCode at a b
  by_contra! bad
  have bb : 64 * (hits f g : ℝ) ≤ 55 * Fintype.card X := by exact_mod_cast bad
  linarith [mul_le_mul_of_nonneg_right bb hw]

def Accept (M : Installation l n) (t : ℕ) (U : Mat (Bits l)) :=
  ∃ π : Program (Fin n) Unit, π.Every (Layer.physical .cliffordT M.graph) ∧ π.depth ≤ t ∧
    let I := π.execute (quiet n) []
    Close (fun a : I.priv () × Ends M => decoded M (I.K () a.1) a.2) U

def Covers (M : Installation l n) (d t : ℕ) :=
  ∀ us : List (Request l), Good .cliffordT us → us.length = d → Accept M t (target us)

variable {M : Installation l n}

def family (bd : M.graph.bounded C) (k : Code n C t) :=
  decoded M (decode .cliffordT bd t k ⊗ₖ (1 : Mat Unit))

theorem witness (bd : M.graph.bounded C) (f : Bits l → Bits l)
    (acc : Accept M t (wire f)) : ∃ k : Code n C t, GoodCode f (family bd k) := by
  obtain ⟨π,hw,cost,ok⟩ := acc
  let I := π.execute (quiet n) []
  let F := fun a : I.priv () × Ends M => decoded M (I.K () a.1) a.2
  let N : ℝ := Fintype.card (Bits l)
  have hN : 0 < N := by unfold N; positivity
  have small : 16 * |(∑ a, score f (F a)) - N^2| ≤ N^2 := by
    have hh := ok.2 (effect f) fun K => by
      rw [tested]; exact ⟨sq_nonneg _,score_bound _ _⟩
    have ht : score f (wire f) = N^2 := by simp [score,wire,N]
    simp only [tested,ht] at hh
    exact hh
  have win : 119*N*(∑ a, mass (F a)) < 128 * (∑ a, score f (F a)) := by
    have tr : ∑ a, mass (F a) = N := ok.1
    rw [tr]
    linarith [neg_le_abs ((∑ a, score f (F a)) - N^2), sq_pos_of_pos hN]
  have exists_i : ∃ i : I.priv (), GoodCode f (decoded M (I.K () i)) := by
    by_contra! bad
    simp only [F,Fintype.sum_prod_type,Finset.mul_sum] at win
    apply win.not_ge
    apply Finset.sum_le_sum
    intro i _
    have e := le_of_not_gt (bad i)
    simp only [Finset.mul_sum,Fintype.sum_prod_type] at e
    exact e
  obtain ⟨i,hi⟩ := exists_i
  have nz : I.K () i ≠ 0 := by
    intro z
    simp [GoodCode,z,decoded,score,mass] at hi
  obtain ⟨k,hk⟩ := encoded bd π hw cost [] () i nz
  exact ⟨k,by unfold family; rw [← hk]; exact hi⟩

/-! Gate realization. All scratch bits can have arbitrary input values. -/

def Cost (d : ℕ) (f : Bits l → Bits l) :=
  ∃ us : List (Request l), Good .cliffordT us ∧ us.length ≤ d ∧ target us = wire f

variable {d e : ℕ} {f g : Bits l → Bits l}

theorem Cost.bound (a : Cost d f) (h : d ≤ e) : Cost e f := by
  obtain ⟨u,x,y,z⟩ := a
  exact ⟨u,x,y.trans h,z⟩

theorem Cost.seq (a : Cost d f) (b : Cost e g) : Cost (d+e) (fun x => g (f x)) := by
  obtain ⟨u,x,y,z⟩ := a
  obtain ⟨v,w,r,s⟩ := b
  refine ⟨u++v,fun q h => (List.mem_append.mp h).elim (x q) (w q),by simp; omega,?_⟩
  rw [target_append,s,z,wire_mul]; rfl

theorem nil_cost : Cost 0 (fun x : Bits l => x) := by
  refine ⟨[],by simp [Good],le_rfl,?_⟩
  ext i j; simp [target,wire,Matrix.one_apply]

theorem Cost.run (a : Cost d f) (all : Covers M d t) : Accept M t (wire f) := by
  obtain ⟨us,ok,le,z⟩ := a
  have pad (k : ℕ) : Good .cliffordT (List.replicate k (Offline.idle l)) ∧
      target (List.replicate k (Offline.idle l)) = 1 := by
    induction k with
    | zero => exact ⟨by simp [Good,List.replicate],rfl⟩
    | succ k ih =>
      rw [List.replicate_succ]
      constructor
      · intro u e
        rcases List.mem_cons.mp e with rfl | e
        · exact fun _ hw => by cases hw
        · exact ih.1 u e
      · rw [target,ih.2,Matrix.one_mul]; rfl
  obtain ⟨a,b⟩ := pad (d-us.length)
  have out := all (us ++ List.replicate (d-us.length) (Offline.idle l))
    (fun u hu => (List.mem_append.mp hu).elim (ok u) (a u)) (by simp; omega)
  rwa [target_append,b,Matrix.one_mul,z] at out

def put (i : Fin l) (v : Bits l → Bit) (x : Bits l) := x + Pi.single i (v x)

theorem cx {a c : Fin l} (ac : a ≠ c) : Cost 1 (put c (fun x => x a)) := by
  let u : Request l := ⟨[.cx a c ac],by simp⟩
  refine ⟨[u],?_,le_rfl,?_⟩
  · intro v hv j hj
    simp only [List.mem_singleton] at hv
    subst v
    simp [u] at hj
    subst j; trivial
  · simp only [target,Matrix.one_mul,u,gatesOp,Gate.op]; rfl

theorem cc {a b c : Fin l} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Cost 1 (put c (fun x => x a * x b)) := by
  let u : Request l := ⟨[.ccx a b c ab ac bc],by simp⟩
  refine ⟨[u],?_,le_rfl,?_⟩
  · intro v hv j hj
    simp only [List.mem_singleton] at hv
    subst v
    simp [u] at hj
    subst j; exact Or.inr rfl
  · simp only [target,Matrix.one_mul,u,gatesOp,Gate.op]; rfl

def vec (w : Fin h → Fin l) (v : Bits h) : Bits l :=
  ∑ j, Pi.single (w j) (v j)

theorem vec_at {w : Fin h → Fin l} (u : Function.Injective w) (v : Bits h) (j : Fin h) :
    vec w v (w j) = v j := by
  simp [vec,Finset.sum_apply,Pi.single_apply,u.eq_iff]

theorem vec_off {w : Fin h → Fin l} (v : Bits h) {i : Fin l} (u : ∀ j, i ≠ w j) :
    vec w v i = 0 := by simp [vec,Finset.sum_apply,u]

theorem vec_add (w : Fin h → Fin l) (v u : Bits h) : vec w v + vec w u = vec w (v+u) := by
  unfold vec
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ext i; simp [Pi.single_apply,← ite_add_zero]

def change (w : Fin h → Fin l) (v : Bits l → Bits h) (x : Bits l) := x + vec w (v x)

theorem parCC {a b c : Fin h → Fin l} (ia : Function.Injective a) (ib : Function.Injective b)
    (ic : Function.Injective c) (ab : ∀ i j, a i ≠ b j)
    (ac : ∀ i j, a i ≠ c j) (bc : ∀ i j, b i ≠ c j) :
    Cost 1 (change c (fun x j => x (a j) * x (b j))) := by
  let g := fun j => Gate.ccx (a j) (b j) (c j) (ab j j) (ac j j) (bc j j)
  let u : Request l := ⟨(List.finRange h).map g, by
    apply List.pairwise_map.mpr
    refine (List.nodup_finRange h).imp ?_
    intro i j ne
    simp [g, Gate.onSites, ia.ne ne.symm,ib.ne ne.symm,ic.ne ne.symm,
      ab,ac,bc,(ab i j).symm,(ac i j).symm,(bc i j).symm]⟩
  refine ⟨[u],?_,le_rfl,?_⟩
  · intro v hv z hz
    obtain rfl := List.mem_singleton.mp hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact Or.inr rfl
  have go (s : List (Fin h)) (nd : s.Nodup) :
      gatesOp (s.map g) =
        wire (fun x : Bits l => x + ∑ j ∈ s.toFinset, Pi.single (c j) (x (a j) * x (b j))) := by
    induction s with
    | nil => ext i j; simp [gatesOp,wire,Matrix.one_apply]
    | cons i s ih =>
      obtain ⟨fresh,ok⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,gatesOp,ih ok]
      unfold g
      rw [Gate.op,wire_mul]
      congr 1
      funext x
      rw [Function.comp_apply,List.toFinset_cons,Finset.sum_insert (by simpa using fresh)]
      simp [controller,ac,bc,add_assoc]
  have all : (List.finRange h).toFinset = Finset.univ := by ext; simp
  simp only [target,Matrix.one_mul,u,go _ (List.nodup_finRange h),all]
  rfl

theorem put_invol (i : Fin l) (v : Bits l → Bit) (x : Bits l)
    (h : v (put i v x) = v x) : put i v (put i v x) = x := by
  unfold put at *
  rw [h,add_assoc,twiceWord,add_zero]

theorem fanout {w : Fin h → Fin l} {a : Fin l} (ne : ∀ j, a ≠ w j) :
    Cost h (change w (fun x _ => x a)) := by
  have aux (s : List (Fin h)) (nd : s.Nodup) :
      Cost s.length (fun x : Bits l => x + ∑ j ∈ s.toFinset, Pi.single (w j) (x a)) := by
    induction s with
    | nil => simpa using (nil_cost (l:=l))
    | cons i s ih =>
      obtain ⟨fresh,ok⟩ := List.nodup_cons.mp nd
      rw [List.length_cons, List.toFinset_cons]
      convert (ih ok).seq (cx (ne i)) using 1
      funext x
      have k : (∑ j ∈ s.toFinset, (Pi.single (w j) (x a) : Bits l)) a = 0 := by
        simp [Finset.sum_apply, ne]
      simp only [put,Pi.add_apply,k,add_zero,Finset.sum_insert (by simpa using fresh : i ∉ s.toFinset)]
      rw [add_comm (Pi.single _ _),add_assoc]
  have all : (List.finRange h).toFinset = Finset.univ := by ext; simp
  change Cost h (fun x : Bits l => x + ∑ j, Pi.single (w j) (x a))
  simpa only [List.length_finRange,all] using aux _ (List.nodup_finRange h)

abbrev Ports (m h : ℕ) := (Fin 5 × Fin h) ⊕ Fin (m+1) ⊕ Fin m ⊕ Bool
abbrev Layout (l m h : ℕ) := Ports m h ↪ Fin l
variable (p : Layout l m h)
def bank (i : Fin 5) (j : Fin h) := p (.inl (i,j))
def aux (i : Fin (m+1)) := p (.inr (.inl i))
def key (i : Fin m) := p (.inr (.inr (.inl i)))
def tag (i : Bool) := p (.inr (.inr (.inr i)))

theorem bank_inj (i : Fin 5) : Function.Injective (bank p i) := by
  intro j k e
  simpa [bank] using e

@[simp] theorem readBank (i j : Fin 5) (k : Fin h) (v : Bits h) :
    vec (bank p i) v (bank p j k) = if j = i then v k else 0 := by
  by_cases ne : j = i
  · subst j; rw [vec_at (bank_inj p i),ite_eq_left rfl]
  rw [ite_eq_right ne]
  exact vec_off _ fun z => by simp [bank,ne]

@[simp] theorem readAux (i : Fin 5) (k : Fin (m+1)) (v : Bits h) :
    vec (bank p i) v (aux p k) = 0 := vec_off _ fun z => by simp [bank,aux]
@[simp] theorem readKey (i : Fin 5) (k : Fin m) (v : Bits h) :
    vec (bank p i) v (key p k) = 0 := vec_off _ fun z => by simp [bank,key]
@[simp] theorem readTag (i : Fin 5) (k : Bool) (v : Bits h) :
    vec (bank p i) v (tag p k) = 0 := vec_off _ fun z => by simp [bank,tag]

theorem single_add (i : Fin l) (a b : Bit) :
    (Pi.single i a : Bits l) + Pi.single i b = Pi.single i (a+b) := by
  ext j; simp [Pi.single_apply,← ite_add_zero]

theorem put_pair (i : Fin l) (a b : Bits l → Bit) (fix : ∀ x, b (put i a x) = b x)
    (ca : Cost d (put i a)) (cb : Cost e (put i b)) :
    Cost (d+e) (put i (fun x => a x + b x)) := by
  convert ca.seq cb using 1
  funext x
  simp only [put] at *
  rw [fix,add_assoc,single_add]

def probeStep (u : Bits m) (i : Fin m) (x : Bits l) :=
  if x (key p i) = u i then x (aux p i.succ) else 0

theorem step_cost (u : Bits m) (i : Fin m) :
    Cost 2 (put (aux p i.castSucc) (probeStep p u i)) := by
  have ne : aux p i.succ ≠ aux p i.castSucc := by simp [aux,Fin.ext_iff]
  have a := cc (show key p i ≠ aux p i.succ by simp [key,aux])
    (show key p i ≠ aux p i.castSucc by simp [key,aux]) ne
  have v : ∀ x : Bit, x = 0 ∨ x = 1 := by intro x; fin_cases x; exact .inl rfl; exact .inr rfl
  rcases v (u i) with e | e
  · convert put_pair _ _ _ (fun x => by simp [put,ne]) a (cx ne) using 1
    congr 1
    funext x
    rcases v (x (key p i)) with z|z <;> simp [probeStep,e,z,CharTwo.add_self_eq_zero]
  · convert a.bound (by decide : 1 ≤ 2) using 1
    congr 1
    funext x
    rcases v (x (key p i)) with z|z <;> simp [probeStep,e,z]

def drive (u : Bits m) : (k : ℕ) → k ≤ m → Bits l → Bit
  | 0, _, x => x (aux p 0)
  | k+1, le, x =>
    let i : Fin m := ⟨k,le⟩
    drive u k (by omega) (put (aux p i.castSucc) (probeStep p u i) x)

theorem drive_cost (u : Bits m) (k : ℕ) (le : k ≤ m) :
    Cost (4*k+h) (change (bank p 0) (fun x _ => drive p u k le x)) := by
  induction k with
  | zero =>
    simpa only [Nat.mul_zero,Nat.zero_add,drive] using
      fanout (w:=bank p 0) (a:=aux p 0) (by intro j; simp [bank,aux])
  | succ k ih =>
    let i : Fin m := ⟨k,le⟩
    have ne : aux p i.succ ≠ aux p i.castSucc := by simp [aux,Fin.ext_iff]
    have neq : key p i ≠ aux p i.castSucc := by simp [key,aux]
    have z := ((step_cost p u i).seq (ih (by omega))).seq (step_cost p u i)
    convert z.bound (by omega : 2+(4*k+h)+2 ≤ 4*(k+1)+h) using 1
    funext x
    let y := put (aux p i.castSucc) (probeStep p u i) x
    let v : Bits h := fun _ => drive p u k (by omega) y
    have r : probeStep p u i (y + vec (bank p 0) v) = probeStep p u i x := by
      simp [probeStep,y,put,ne,neq]
    change x + vec (bank p 0) v = y + vec (bank p 0) v + (Pi.single (aux p i.castSucc)
      (probeStep p u i (y + vec (bank p 0) v)) : Bits l)
    rw [r,add_right_comm]
    unfold y put
    rw [add_assoc x (Pi.single _ _) (Pi.single _ _),twiceWord,add_zero]

def label (x : Bits l) : Bits m := fun i => x (key p i)

theorem responds (u : Bits m) (k : ℕ) (le : k ≤ m) (x y : Bits l)
    (keys : label p x = label p y)
    (same : ∀ i : Fin (m+1), i.val < k → x (aux p i) = y (aux p i)) :
    drive p u k le x + drive p u k le y =
    if ∀ i : Fin m, i.val < k → x (key p i) = u i
    then x (aux p ⟨k,by omega⟩) + y (aux p ⟨k,by omega⟩) else 0 := by
  induction k generalizing x y with
  | zero => simp [drive]
  | succ k ih =>
    let i : Fin m := ⟨k,le⟩
    let T := put (aux p i.castSucc) (probeStep p u i)
    have keyT (z : Bits l) (j : Fin m) : T z (key p j) = z (key p j) := by
      simp [T,put,key,aux]
    have a : label p (T x) = label p (T y) := by
      funext j; simp only [label,keyT]; exact congrFun keys j
    have b : ∀ j : Fin (m+1), j.val < k → T x (aux p j) = T y (aux p j) := by
      intro j lt
      have ne : aux p j ≠ aux p i.castSucc := by simp [aux,Fin.ext_iff,i,lt.ne]
      simp [T,put,ne,same j (by omega)]
    rw [drive,drive,ih _ _ _ a b]
    have eq : (∀ j : Fin m, j.val < k+1 → x (key p j) = u j) ↔
        (∀ j : Fin m, j.val < k → x (key p j) = u j) ∧ x (key p i) = u i := by
      constructor
      · exact fun h => ⟨fun j t => h j (by omega),h i (by simp [i])⟩
      rintro ⟨h,e⟩ j lt
      by_cases w : j.val < k
      · exact h j w
      have ji : j = i := Fin.ext (by dsimp [i]; omega)
      exact ji.symm ▸ e
    have s : x (aux p i.castSucc) = y (aux p i.castSucc) := same _ (by simp [i])
    have ky : y (key p i) = x (key p i) := (congrFun keys i).symm
    simp only [keyT,eq,ite_and]
    split
    · change T x (aux p i.castSucc) + T y (aux p i.castSucc) =
        if x (key p i) = u i then x (aux p i.succ) + y (aux p i.succ) else 0
      simp only [T,put,Pi.add_apply,Pi.single_eq_same,probeStep,ky,s]
      rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
      split <;> simp
    · rfl

def active (x : Bits l) := x (tag p false) + x (tag p true) +
    x (tag p false) * x (tag p true)

def flag (u : Bits m) (x : Bits l) : Bit := if label p x = u then active p x else 0

theorem fire (u : Bits m) :
    Cost (8*m+2*h+6) (change (bank p 0) (fun x _ => flag p u x)) := by
  let i := Fin.last m
  let T := put (aux p i) (active p)
  have f0 : tag p false ≠ aux p i := by simp [tag,aux]
  have f1 : tag p true ≠ aux p i := by simp [tag,aux]
  have c : Cost 3 T := put_pair _ _ _ (fun x => by simp [put,f0,f1])
    (put_pair _ _ _ (fun x => by simp [put,f1]) (cx f0) (cx f1))
    (cc (by simp [tag]) f0 f1)
  let D := drive p u m le_rfl
  have act (x) : D (T x) + D x = flag p u x := by
    have a : label p (T x) = label p x := by funext j; simp [label,T,put,key,aux]
    have r := responds p u m le_rfl (T x) x a (fun j t => by
      have n : aux p j ≠ aux p i := by simp [aux,i,Fin.ext_iff,t.ne]
      simp [T,put,n])
    have e : (∀ j : Fin m, j.val < m → T x (key p j) = u j) ↔ label p x = u := by
      rw [← a,funext_iff]; exact ⟨fun z j => z j j.isLt,fun z j _ => z j⟩
    change D (T x) + D x = _
    rw [r]
    simp only [e]
    unfold flag
    split
    · change T x (aux p i) + x (aux p i) = _
      simp only [T,put,Pi.add_apply,Pi.single_eq_same]
      rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
    · rfl
  have z := drive_cost p u m le_rfl
  convert (((c.seq z).seq c).seq z).bound (by omega : 3+(4*m+h)+3+(4*m+h) ≤ 8*m+2*h+6) using 1
  funext x
  let v : Bits h := fun _ => D (T x)
  have y : T (T x + vec (bank p 0) v) = x + vec (bank p 0) v := by
    have a : active p (T x + vec (bank p 0) v) = active p x := by simp [active,T,put,f0,f1]
    unfold T put at a ⊢
    rw [a,add_right_comm,add_assoc x (Pi.single _ _) (Pi.single _ _),twiceWord,add_zero]
  have keep : D (x+vec (bank p 0) v) = D x := by
    have r := responds p u m le_rfl (x+vec (bank p 0) v) x (by funext j; simp [label])
      (by intro j _; simp)
    simp only [Pi.add_apply,readAux,add_zero,CharTwo.add_self_eq_zero,ite_self] at r
    exact (add_right_cancel (r.trans (CharTwo.add_self_eq_zero _).symm))
  change x + _ = T (T x + vec (bank p 0) v) + vec (bank p 0) (fun _ => D (T (T x + vec (bank p 0) v)))
  rw [y,keep,add_assoc,vec_add]
  congr 2
  funext j
  exact (act x).symm

theorem collect {I : Type} (r : Fin 5) (V : I → Bits l → Bits h)
    (free : ∀ i x v, V i (x + vec (bank p r) v) = V i x)
    (cost : ∀ i, Cost d (change (bank p r) (V i))) (s : Finset I) :
    Cost (s.card*d) (change (bank p r) (fun x => ∑ i ∈ s, V i x)) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa [show change (bank p r) (fun _ => (0 : Bits h)) = (fun x => x) by
      funext x; simp [change,vec]] using (nil_cost (l:=l))
  | @insert i s fresh ih =>
    rw [Finset.card_insert_of_notMem fresh,add_mul,one_mul,add_comm]
    convert (cost i).seq ih using 1
    funext x
    simp only [change,free,add_assoc,vec_add,Finset.sum_insert fresh]

theorem echo (a b : Fin 5) (v u z : Bits l → Bits h)
    (fix : ∀ x w r, v (x + vec (bank p a) w + vec (bank p b) r) = v x)
    (effect : ∀ x w r j, u (x + vec (bank p a) w + vec (bank p b) r) j =
      u x j + w j * z x j)
    (c : Cost d (change (bank p a) v)) (k : Cost e (change (bank p b) u)) :
    Cost (d+e+d+e) (change (bank p b) (fun x j => v x j * z x j)) := by
  convert (((c.seq k).seq c).seq k) using 1
  funext x
  have zero (r) : vec (bank p r) 0 = 0 := by simp [vec]
  have first : u (x + vec (bank p a) (v x)) = u x + fun j => v x j * z x j := by
    funext j; simpa only [zero,add_zero,Pi.add_apply] using effect x (v x) 0 j
  let q := u (x + vec (bank p a) (v x))
  have second : u (x + vec (bank p b) q) = u x := by
    funext j; simpa only [zero,add_zero,Pi.zero_apply,zero_mul] using effect x 0 q j
  have h : change (bank p a) v (change (bank p b) u (change (bank p a) v x)) =
      x + vec (bank p b) q := by
    unfold change
    rw [fix,add_right_comm,add_assoc x (vec _ _) (vec _ _),twiceWord,add_zero]
  change _ = change (bank p b) u (change (bank p a) v (change (bank p b) u (change (bank p a) v x)))
  rw [h]
  unfold change
  rw [second,add_assoc,vec_add]
  unfold q
  rw [first,add_right_comm (u x),twiceWord,zero_add]

abbrev Block (h b : ℕ) := Fin b → Equiv.Perm (Fin h)
variable (sh : Fin b ↪ Fin h)

def term (W : Block h b) (i : Fin b) (x : Bits l) (j : Fin h) : Bit :=
  x (bank p 1 (sh i+j)) * x (bank p 2 (W i j))

def quad (W : Block h b) (x : Bits l) : Bits h := ∑ i, term p sh W i x

theorem basic (W : Block h b) : Cost b (change (bank p 3) (quad p sh W)) := by
  have c (i) : Cost 1 (change (bank p 3) (term p sh W i)) := by
    exact parCC (a:=fun j => bank p 1 (sh i + j)) (b:=fun j => bank p 2 (W i j))
      (fun _ _ e => add_left_cancel (bank_inj p 1 e))
      ((bank_inj p 2).comp (W i).injective) (bank_inj p 3)
      (by intros; simp [bank]) (by intros; simp [bank]) (by intros; simp [bank])
  unfold quad
  simpa only [Finset.card_univ,Fintype.card_fin,mul_one] using
    collect p 3 (term p sh W) (by intro i x v; funext j; simp [term]) c Finset.univ

theorem lifted (W : Block h b) :
    Cost (b+1+b+1) (change (bank p 4) (fun x j => x (bank p 0 j) * quad p sh W x j)) := by
  have sw (x : Bits l) (j : Fin h) := mul_comm (x (bank p 0 j)) (quad p sh W x j)
  simp_rw [sw]
  apply echo p 3 4 (quad p sh W) (fun x j => x (bank p 3 j) * x (bank p 0 j))
    (fun x j => x (bank p 0 j)) _ _ (basic p sh W)
  · exact parCC (bank_inj p 3) (bank_inj p 0) (bank_inj p 4)
      (by intros; simp [bank]) (by intros; simp [bank]) (by intros; simp [bank])
  · intro x w r; funext j; simp [quad,Finset.sum_apply,term]
  · intro x w r j; simp [add_mul]

@[simp] theorem keepLabel (x : Bits l) (i : Fin 5) (v : Bits h) :
    label p (x + vec (bank p i) v) = label p x := by funext j; simp [label]

def chunk (u : Bits m) (W : Block h b) (x : Bits l) : Bits h :=
  fun j => flag p u x * quad p sh W x j

theorem gated (u : Bits m) (W : Block h b) :
    Cost (16*m+4*h+4*b+16) (change (bank p 4) (chunk p sh u W)) := by
  apply Cost.bound (echo p 0 4 (fun x _ => flag p u x)
    (fun x j => x (bank p 0 j) * quad p sh W x j) (quad p sh W) _ _ (fire p u) (lifted p sh W))
  · omega
  · intro x w r; simp [flag,active]
  · intro x w r j; simp [quad,term,Finset.sum_apply,add_mul]

abbrev Table (m h b : ℕ) := Bits m → Block h b

def whole (T : Table m h b) := change (bank p 4)
  (fun x => ∑ u, chunk p sh u (T u) x)

theorem whole_cost (T : Table m h b) :
    Cost (2^m * (16*m+4*h+4*b+16)) (whole p sh T) := by
  have c := collect p 4 (fun u => chunk p sh u (T u))
    (by intro i x v; funext j; simp [chunk,flag,active,quad,term,Finset.sum_apply])
    (fun i => gated p sh i (T i)) Finset.univ
  have z : Fintype.card (Bits m) = 2^m := by simp [Bits,Word,Bit,ZMod.card]
  rwa [Finset.card_univ,z] at c

theorem whole_read (T : Table m h b) (x : Bits l) (j : Fin h) :
    whole p sh T x (bank p 4 j) =
      x (bank p 4 j) + active p x * quad p sh (T (label p x)) x j := by
  simp [whole,change,Finset.sum_apply,chunk,flag,ite_mul]

/-! Disagreement measured on the entire computational basis. -/
section separation

def countBit (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

def zone (u : Bits m) (x : Bits l) := countBit (label p x = u ∧ active p x = 1)

theorem four (s t : Bits l) (w : Bits l → ℕ) :
    ∑ x, (w x + w (x+s) + w (x+t) + w (x+t+s)) = 4 * ∑ x, w x := by
  have e (a : Bits l) : ∑ x, w (x+a) = ∑ x, w x := Equiv.sum_comp (Equiv.addRight a) w
  simp only [Finset.sum_add_distrib,add_assoc,e]; omega

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x; exact .inl rfl; exact .inr rfl

theorem tags : 3 * Fintype.card (Bits l) ≤ 4 * ∑ x, countBit (active p x = 1) := by
  rw [← four (Pi.single (tag p false) 1) (Pi.single (tag p true) 1)]
  rw [mul_comm,← smul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro x _
  have a : tag p true ≠ tag p false := by simp [tag]
  rcases bit_cases (x (tag p true)) with u|u <;>
    rcases bit_cases (x (tag p false)) with v|v <;>
    simp [countBit,active,a,a.symm,u,v,CharTwo.add_self_eq_zero]

theorem total (x : Bits l) : ∑ u, zone p u x = countBit (active p x = 1) := by
  by_cases w : active p x = 1 <;> simp [zone,countBit,w]

theorem equal_zones (u v : Bits m) : ∑ x, zone p u x = ∑ x, zone p v x := by
  let z := vec (key p) (u+v)
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ ?_
  intro x
  change zone p u x = zone p v (x+z)
  have ky : label p (x+z) = label p x + (u+v) := by
    funext j
    have inj : Function.Injective (key p) := fun i j e => by simpa [key] using e
    simp only [label,Pi.add_apply,z,vec_at inj]
  have act : active p (x+z) = active p x := by
    have off (a) : z (tag p a) = 0 := vec_off _ fun j => by simp [tag,key]
    simp [active,off]
  have e : label p x + (u+v) = v ↔ label p x = u := by
    rw [← add_assoc, add_eq_right, ← neg_eq_iff_add_eq_zero]
    have n : -label p x = label p x := neg_eq_of_add_eq_zero_right (twiceWord _)
    rw [n]
  simp only [zone,countBit,ky,act,e]

theorem deriv (W : Block h b) (x : Bits l) (i : Fin b) (j : Fin h) :
    quad p sh W (x + vec (bank p 1) (Pi.single (sh i+j) 1)) j =
      quad p sh W x j + x (bank p 2 (W i j)) := by
  have s (k : Fin b) : term p sh W k (x + vec (bank p 1) (Pi.single (sh i+j) 1)) j =
      term p sh W k x j + if k = i then x (bank p 2 (W i j)) else 0 := by
    by_cases e : k = i
    · subst k; simp [term,add_mul]
    · have ne : sh k + j ≠ sh i + j := fun h => e (sh.injective (add_right_cancel h))
      simp [term,e,ne]
  simp only [quad,Finset.sum_apply,s,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

def Reads (T : Table m h b) (i : Fin 5) (f : Bits l → Bits l) :=
  ∀ x j, active p x = 1 →
    f x (bank p i j) = x (bank p i j) + quad p sh (T (label p x)) x j

def miss (f g : Bits l → Bits l) (x : Bits l) := countBit (f x ≠ g x)

theorem disagree {T S : Table m h b} {r : Fin 5} (a : Reads p sh T r f)
    (c : Reads p sh S r g) (u : Bits m) (ne : T u ≠ S u) :
    ∑ x, zone p u x ≤ 4 * ∑ x, zone p u x * miss f g x := by
  obtain ⟨i,di⟩ := Function.ne_iff.mp ne
  obtain ⟨j,dj⟩ := Function.ne_iff.mp (show ⇑(T u i) ≠ ⇑(S u i) from fun h => di (Equiv.ext (congrFun h)))
  let s := vec (bank p 1) (Pi.single (sh i+j) 1)
  let t := vec (bank p 2) (Pi.single (T u i j) 1)
  rw [← four s t]
  apply Finset.sum_le_sum
  intro x _
  have z (y : Bits l) (k : Fin 5) (v) : zone p u (y+vec (bank p k) v) = zone p u y := by
    have act : active p (y+vec (bank p k) v) = active p y := by simp [active]
    unfold zone
    rw [act,keepLabel]
  simp only [s,t,z]
  by_cases ok : label p x = u ∧ active p x = 1
  · have hit (y : Bits l) (h : label p y = u) (w : active p y = 1) (e : f y = g y) :
        quad p sh (T u) y j = quad p sh (S u) y j := by
      have q := congrFun e (bank p r j)
      rw [a y j w,c y j w,h] at q
      exact add_left_cancel q
    have both (y : Bits l) (h : label p y = u) (w : active p y = 1)
        (e : f y = g y) (e' : f (y+s) = g (y+s)) :
        y (bank p 2 (T u i j)) = y (bank p 2 (S u i j)) := by
      have q := hit (y+s) (by simpa [s] using h) (by simpa [s,active] using w) e'
      unfold s at q
      rw [deriv,deriv,hit y h w e] at q
      exact add_left_cancel q
    have bad : ¬(f x = g x ∧ f (x+s) = g (x+s) ∧ f (x+t) = g (x+t) ∧
        f (x+t+s) = g (x+t+s)) := by
      rintro ⟨r₀,r₁,r₂,r₃⟩
      have q := both (x+t) (by simpa [t] using ok.1) (by simpa [t,active] using ok.2) r₂ r₃
      have e := both x ok.1 ok.2 r₀ r₁
      simp [t,dj.symm] at q
      rw [e] at q
      simp at q
    change zone p u x ≤ zone p u x * miss f g x + zone p u x * miss f g (x+s) +
      zone p u x * miss f g (x+t) + zone p u x * miss f g (x+t+s)
    have value : zone p u x = 1 := by unfold zone countBit; exact ite_eq_left ok
    simp only [value,one_mul,miss,countBit]
    by_contra! fail
    apply bad
    refine ⟨?_,?_,?_,?_⟩ <;> by_contra e <;> rw [ite_eq_left e] at fail <;> omega
  · simp [zone,countBit,ok]

def diff {A B : Type} [Fintype A] [DecidableEq B] (T S : A → B) :=
  Finset.univ.filter fun u => T u ≠ S u

theorem radius {T S : Table m h b} {r : Fin 5} (a : Reads p sh T r f)
    (c : Reads p sh S r g) (high : 55 * Fintype.card (Bits l) < 64 * hits f g) :
    4 * (diff T S).card < 3 * Fintype.card (Bits m) := by
  let Z := ∑ x, zone p (0 : Bits m) x
  let q := Fintype.card (Bits m)
  let N := Fintype.card (Bits l)
  have hz : 3*N ≤ 4*(q*Z) := by
    have eq : ∑ x, countBit (active p x = 1) = q*Z := by
      simp_rw [← total p]
      rw [Finset.sum_comm]
      simp_rw [fun u => equal_zones p u 0]
      simp [q,Z]
    exact (tags p).trans_eq (by rw [eq])
  have bad : (diff T S).card * Z ≤ 4 * ∑ x, miss f g x := by
    calc
      _ = ∑ u ∈ diff T S, ∑ x, zone p u x := by
        simp_rw [fun u => equal_zones p u 0]
        simp [Z]
      _ ≤ ∑ u ∈ diff T S, 4 * ∑ x, zone p u x * miss f g x :=
        Finset.sum_le_sum fun u e => disagree p sh a c u (Finset.mem_filter.mp e).2
      _ ≤ ∑ u, 4 * ∑ x, zone p u x * miss f g x :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ _ := by
        rw [← Finset.mul_sum,Finset.sum_comm]
        apply Nat.mul_le_mul_left
        apply Finset.sum_le_sum
        intro x _
        rw [← Finset.sum_mul,total]
        unfold countBit
        split <;> simp
  have z : (∑ x, miss f g x) + hits f g = N := by
    unfold hits
    rw [← Finset.sum_add_distrib]
    have e (x) : miss f g x + (if f x = g x then 1 else 0) = 1 := by
      by_cases w : f x = g x <;> simp [miss,countBit,w]
    simp [e,N]
  have pos : 0 < q := Fintype.card_pos
  have v : 16*((diff T S).card * Z) < 9*N := by dsimp [N] at *; omega
  have r1 := Nat.mul_le_mul_left (4*(diff T S).card) hz
  have r2 := Nat.mul_lt_mul_of_pos_left v pos
  change _ < 3*q
  suffices 4*(diff T S).card * (3*N) < 3*q * (3*N) from lt_of_mul_lt_mul_right this (Nat.zero_le _)
  nlinarith only [r1,r2]

end separation

/-! A shared short description leaves fewer than 3/4 of the table entries undetermined. -/

theorem compress {A B K : Type} [Fintype A] [Fintype B] [Fintype K]
    [DecidableEq A] [DecidableEq B] [Nonempty B]
    (enc : (A → B) → K)
    (rad : ∀ T S, enc T = enc S → 4*(diff T S).card < 3*Fintype.card A) :
    Fintype.card B ^ (Fintype.card A - 3*Fintype.card A/4) ≤
      Fintype.card K * 2^Fintype.card A := by
  let q := Fintype.card A
  let r := 3*q/4
  let base := fun k => if h : ∃ T, enc T = k then h.choose else Classical.ofNonempty
  have same (T) : enc (base (enc T)) = enc T := by
    unfold base; rw [dite_eq_left (show ∃ S, enc S = enc T from ⟨T,rfl⟩)]
    exact (show ∃ S, enc S = enc T from ⟨T,rfl⟩).choose_spec
  let s := fun T => diff T (base (enc T))
  have size (T) : (s T).card ≤ r := by
    have e := rad T _ (same T).symm
    unfold s r q; omega
  let index : (u : Finset A) → u.card ≤ r → ↥u ↪ Fin r :=
    fun u hu => Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hu))
  let pack := fun T (i : Fin r) =>
    if h : ∃ x, index (s T) (size T) x = i then T h.choose else Classical.ofNonempty
  have unpack (T) (x : ↥(s T)) : pack T (index (s T) (size T) x) = T x := by
    have yes : ∃ y, index (s T) (size T) y = index (s T) (size T) x := ⟨x,rfl⟩
    unfold pack
    rw [dite_eq_left yes]
    exact congrArg T (congrArg Subtype.val ((index _ (size T)).injective yes.choose_spec))
  let code := fun T => ((enc T,s T),pack T)
  have inj : Function.Injective code := by
    intro T S e
    have e1 : (enc T,s T) = (enc S,s S) := congrArg Prod.fst e
    obtain ⟨a,v⟩ := Prod.mk.inj e1
    have w : pack T = pack S := congrArg Prod.snd e
    funext x
    by_cases h : x ∈ s T
    · have g : x ∈ s S := v ▸ h
      rw [← unpack T ⟨x,h⟩,← unpack S ⟨x,g⟩,w]
      congr 1
      exact (show ∀ (U V : Finset A) (hu : U.card ≤ r) (hv : V.card ≤ r)
          (h : x ∈ U) (g : x ∈ V), U = V → index U hu ⟨x,h⟩ = index V hv ⟨x,g⟩ from
        fun _ _ _ _ _ _ eq => by subst eq; rfl) _ _ (size T) (size S) h g v
    · have g : x ∉ s S := v ▸ h
      simp [s,diff] at h g
      rw [h,g,a]
  have cap := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin] at cap
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α:=B)) r)
  rw [← pow_add, Nat.sub_add_cancel (show r ≤ Fintype.card A by unfold r q; omega)]
  exact cap

def Ready (p : Layout l m h) (sh : Fin b ↪ Fin h) (r : Fin 5) (d : ℕ) :=
  ∀ T : Table m h b, ∃ f, Cost d f ∧ Reads p sh T r f

theorem shallow (p : Layout l 0 h) (sh : Fin b ↪ Fin h) (le : b ≤ d) :
    Ready p sh 3 d := by
  intro T
  refine ⟨_,(basic p sh (T 0)).bound le,?_⟩
  intro x j _
  have e : label p x = 0 := Subsingleton.elim _ _
  simp [change,e]

theorem deep (le : 2^m * (16*m+4*h+4*b+16) ≤ d) : Ready p sh 4 d := by
  intro T
  refine ⟨_,(whole_cost p sh T).bound le,?_⟩
  intro x j a; rw [whole_read,a,one_mul]

theorem finite_count (hl : 1 ≤ l) (bd : M.graph.bounded C) {r : Fin 5}
    (ready : Ready p sh r d) (all : Covers M d t) :
    ((h.factorial)^b)^(2^m - (3*2^m)/4) ≤ 2^(price C*n*t+2^m) := by
  choose F U H using ready
  have key (T) := witness bd (F T) ((U T).run all)
  choose enc good using key
  have cap := compress enc (fun T S w => radius p sh (H T) (H S)
    (close_words _ _ _ (good T) (by rw [w]; exact good S)))
  have card : Fintype.card (Bits m) = 2^m := by simp [Bits,Word,Bit,ZMod.card]
  have blk : Fintype.card (Block h b) = h.factorial^b := by
    simp only [Block,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin]
  rw [blk,card] at cap
  rw [pow_add]
  exact cap.trans (Nat.mul_le_mul_right _ (count C t (hl.trans (width M))))

def rate (h : ℕ) := (Nat.log 2 (2*h) - 2) * (2*h/4)

theorem bits_per_slot (hl : 1 ≤ l) (bd : M.graph.bounded C) {r : Fin 5}
    (ready : Ready p sh r d) (all : Covers M d t) (hh : 32 ≤ h) (hb : 1 ≤ b) :
    2^m * b * rate h ≤ 8 * (price C*n*t) := by
  have log : 6 ≤ Nat.log 2 (2*h) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : 2*h ≠ 0)).mpr (by norm_num; omega)
  have rate8 : 8 ≤ b * rate h := by
    have z : 8 ≤ rate h := by
      unfold rate
      exact le_trans (by decide : 8 ≤ 4*16) (Nat.mul_le_mul (by omega) (by omega))
    exact z.trans (Nat.le_mul_of_pos_left _ hb)
  have bound : 2^(rate h) ≤ h.factorial := by
    have a := growth (show 32 ≤ 2*h by omega)
    rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at a
  let q := 2^m
  have f : (b*rate h)*(q-3*q/4) ≤ price C*n*t + q := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [mul_comm b, pow_mul,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left bound b) _).trans
      (finite_count p sh hl bd ready all)
  have z := Nat.mul_le_mul_left (b*rate h) (show q ≤ 4*(q-3*q/4) by omega)
  have y := Nat.mul_le_mul_left q rate8
  change q*b*rate h ≤ _
  nlinarith only [z,y,f]

theorem layout_exists (room : 5*h + 2*m + 3 ≤ l) : Nonempty (Layout l m h) := by
  apply Function.Embedding.nonempty_of_card_le
  simp [Ports]; omega

theorem wide (hh : 128 ≤ h) (width_bound : l ≤ 9*h) : l * digits l ≤ 64 * rate h := by
  have lg : 8 ≤ Nat.log 2 (2*h) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : 2*h ≠ 0)).mpr (by norm_num; omega)
  have log : Nat.log 2 l ≤ Nat.log 2 (2*h) + 3 := by
    have w := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*h)
    have t : l ≤ 2^(Nat.log 2 (2*h)+3) * 2 - 1 := by
      rw [pow_add]
      norm_num [pow_succ] at w ⊢
      omega
    have e : Nat.log 2 l < Nat.log 2 (2*h)+3+1 := by
      by_cases z : l = 0
      · simp [z]
      apply Nat.log_lt_of_lt_pow z
      rw [pow_succ]
      omega
    omega
  have a : digits l ≤ 2*(Nat.log 2 (2*h)-2) := by unfold digits; omega
  calc
    _ ≤ (32*(2*h/4)) * (2*(Nat.log 2 (2*h)-2)) := Nat.mul_le_mul (by omega) a
    _ = _ := by unfold rate; ring

theorem choose_scale (hh : 128 ≤ h) (pos : 1 ≤ d) (limit : d ≤ 2^h) :
    ∃ m b : ℕ, m ≤ h ∧ 1 ≤ b ∧ b ≤ h ∧ d ≤ 64*(2^m*b) ∧
      (m = 0 ∧ b ≤ d ∨ 2^m * (16*m+4*h+4*b+16) ≤ d) := by
  by_cases s : d < 32*h
  · refine ⟨0,min h d,?_,?_,?_,?_,Or.inl ⟨rfl,by omega⟩⟩ <;> simp <;> omega
  let q := d/(32*h)
  have lo : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < 32*h)).mpr (by omega)
  let k := Nat.log 2 q
  have le : k ≤ h :=
    (Nat.log_mono_right (b:=2) (show q ≤ 2^h from (Nat.div_le_self _ _).trans limit)).trans_eq
      (Nat.log_pow (by decide) h)
  refine ⟨k,h,le,by omega,le_rfl,?_,Or.inr ?_⟩
  · have e : q < 2^k*2 := by rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) _
    have v : d < 2^k*2*(32*h) := by
      have a := Nat.mod_lt d (by omega : 0 < 32*h)
      have w : q+1 ≤ 2^k*2 := e
      have g := Nat.mul_le_mul_left (32*h) w
      rw [Nat.mul_add,mul_one] at g
      rw [mul_comm (2^k*2)]
      have j : d % (32*h) + 32*h*q = d := Nat.mod_add_div _ _
      omega
    nlinarith only [v]
  · have a : 2^k ≤ q := Nat.pow_log_le_self _ (by omega : q ≠ 0)
    exact (Nat.mul_le_mul a (by omega : 16*k+4*h+4*h+16 ≤ 32*h)).trans
      (Nat.div_mul_le_self d _)

/-- Constant normalized Choi error, fixed labelled interfaces. This is
uniform over an exponential interval of logical depths. -/
theorem exponential (hl : 1024 ≤ l) (bd : M.graph.bounded C)
    (pos : 1 ≤ d) (limit : d ≤ 2^(l/8)) (all : Covers M d t) :
    d * (l * digits l) ≤ 32768 * (price C*n*t) := by
  let h := l/8
  have hh : 128 ≤ h := by unfold h; omega
  obtain ⟨m,b,hm,hb,bh,cost,cond⟩ := choose_scale hh pos limit
  obtain ⟨p⟩ := layout_exists (show 5*h+2*m+3 ≤ l by unfold h at *; omega)
  obtain ⟨sh⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin b) ≤ Fintype.card (Fin h) by simpa using bh)
  have ready : ∃ r, Ready p sh r d := by
    rcases cond with ⟨z,a⟩|a
    · subst m; exact ⟨3,shallow p sh a⟩
    · exact ⟨4,deep p sh a⟩
  obtain ⟨r,hr⟩ := ready
  have z := bits_per_slot p sh (by omega) bd hr all (by omega) hb
  calc
    _ ≤ (64*(2^m*b)) * (64 * rate h) :=
      Nat.mul_le_mul cost (wide hh (by unfold h; omega))
    _ = 4096 * (2^m*b*rate h) := by ring
    _ ≤ 4096 * (8 * (price C*n*t)) := Nat.mul_le_mul_left _ z
    _ = _ := by ring

theorem square_le (k : ℕ) (hk : 4 ≤ k) : k*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ]
    nlinarith

theorem polynomial (hl : 1024 ≤ l) (bd : M.graph.bounded C) (a : ℕ)
    (large : 2^(16*a) ≤ l) (pos : 1 ≤ d) (limit : d ≤ l^a) (all : Covers M d t) :
    d * (l * digits l) ≤ 32768 * (price C*n*t) := by
  apply exponential hl bd pos _ all
  let k := Nat.log 2 l
  have hk : 4 ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : l ≠ 0)).mpr (by norm_num; omega)
  have ha : 16*a ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : l ≠ 0)).mpr large
  have ss := (square_le k hk).trans (Nat.pow_log_le_self 2 (by omega : l ≠ 0))
  have low : (k+1)*a ≤ l/8 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    nlinarith [Nat.mul_le_mul (show k+1 ≤ 2*k by omega) ha]
  refine limit.trans ((Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) l).le a).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) low

theorem of_exact (F : J → Mat X) (U : Mat X) (iso : Uᴴ * U = 1)
    (exactness : ∀ ρ, ∑ j, act (F j) ρ = act U ρ) : Close F U := by
  have entries (x z y w) :
      ∑ j, F j y x * conj (F j w z) = U y x * conj (U w z) := by
    have h := congrArg (fun M : Mat X => M y w) (exactness (Matrix.single x z 1))
    simp only [Matrix.sum_apply,on_unit] at h
    exact h
  constructor
  · unfold mass
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have col (x : X) : (∑ y, ∑ j, ‖F j y x‖^2) = 1 := by
      have e : (∑ y, U y x * conj (U y x)) = 1 := by
        have z := congrArg (fun M : Mat X => M x x) iso
        simpa [Matrix.mul_apply,mul_comm] using z
      have u := congrArg Complex.re (show (∑ y, ∑ j, F j y x * conj (F j y x)) = 1 by
        simp_rw [entries]; exact e)
      simpa only [Complex.re_sum,Complex.mul_conj,Complex.ofReal_re,
        Complex.normSq_eq_norm_sq,Complex.one_re] using u
    simp [col]
  · intro A _
    have s : ∑ j, test A (F j) = test A U := by
      unfold test
      rw [← Complex.re_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,entries]
    rw [s,sub_self,abs_zero,mul_zero]
    exact sq_nonneg _

theorem covers_of_exact (a : Offline.Covers M d t) : Covers M d t := by
  intro us leg len
  obtain ⟨π,phys,cost,e⟩ := a us leg len
  exact ⟨π,phys,cost,of_exact _ _ (mul_eq_one_comm.mp (target_iso us)) e⟩

theorem installed :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ l r : ℕ, 1 ≤ l → 1 ≤ r →
      ∃ n, 1 ≤ n ∧ l*r ≤ C*n ∧ n ≤ C*l*r ∧
        ∃ M : Installation l n, M.Simulates .cliffordT C (stages l r) ∧
          Joint.Extra M .cliffordT C ∧
          ∀ D : ℕ, Covers M D (C * (1+D) * stages l r) ∧
            (1024 ≤ l → 1 ≤ D → D ≤ 2^(l/8) → ∀ t, Covers M D t →
              D * (l * digits l) ≤ 32768 * (price C * n * t)) := by
  obtain ⟨C,pos,all⟩ := Offline.installed
  refine ⟨C,pos,fun l r hl hr => ?_⟩
  obtain ⟨n,hn,low,high,M,sim,joint,ok⟩ := all l r hl hr
  exact ⟨n,hn,low,high,M,sim,joint,fun D => ⟨covers_of_exact (ok D).1,
    fun hl hd lim _ h => exponential hl sim.1 hd lim h⟩⟩

end FTQC.Flagship.Converse.Precision
end
end
