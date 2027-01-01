module

public import FTQCParallel.JetFlags

/-! # Comparing two endpoint flags by one larger minor

For an order-n monic operator on sequences, n initial rows and the
successive operator rows form a unit lower triangular basis. Adjoining
complementary columns lets us compare determinants in this basis and
by two-column elimination. Neither computation requires a nonzero
walking minor.
-/

@[expose] public section
noncomputable section
namespace FTQC.JetFlags

open Matrix
open scoped BigOperators Classical
variable {K : Type} [Field K]

namespace Forward

def Leading (W : Col K →ₗ[K] Col K) (n : ℕ) :=
  ∀ x i, (∀ j < i+n, x j = 0) → W x i = x (i+n)

variable {W : Col K →ₗ[K] Col K} {n : ℕ}

theorem sum (h : Leading W n) (x : Col K) (i m : ℕ) (hi : i+n < m) :
    ∑ j : Fin m, W (unit j.val) i * x j.val = W x i := by
  let y : Col K := ∑ j : Fin m, x j.val • unit j.val
  have a (k : ℕ) (hk : k < m) : y k = x k := by
    unfold y
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem
      (⟨k,hk⟩ : Fin m) (Finset.mem_univ _)]
    · simp [unit]
    intro j _ ne
    simp [unit,show j.val ≠ k from fun e => ne (Fin.ext e)]
  have b : W (y-x) i = 0 := (h _ _ (fun j hj => sub_eq_zero.mpr (a j (by omega)))).trans
    (sub_eq_zero.mpr (a _ hi))
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at b
  rw [← b]
  simp [y,map_sum,Finset.sum_apply,mul_comm]

def basis (W : Col K →ₗ[K] Col K) (n m : ℕ) : Matrix (Fin m) (Fin m) K :=
  of fun i j => if i.val < n then (1 : Matrix (Fin m) (Fin m) K) i j
                else W (unit j.val) (i.val-n)

theorem determinant (h : Leading W n) (m : ℕ) : (basis W n m).det = 1 := by
  have a (i j : Fin m) (le : i ≤ j) : basis W n m i j = if i = j then 1 else 0 := by
    simp only [basis,of_apply,one_apply]
    split
    · rfl
    rename_i b
    rw [h, Nat.sub_add_cancel (by omega : n ≤ i.val)]
    · simp [unit,Fin.val_inj,eq_comm]
    intro k hk
    exact ite_eq_right (by omega)
  have t : (basis W n m).IsLowerTriangular := by
    intro i j e
    have lt : i < j := e
    rw [a i j lt.le,ite_eq_right lt.ne]
  rw [det_of_isLowerTriangular _ t]
  simp [a]

/-- Row reduction by a monic recurrence, with no nonsingularity
assumption on either of the two diagonal blocks. -/
theorem eliminate (l r : List (Col K)) (h : Leading W l.length)
    (kill : ∀ v ∈ l, W v = 0) :
    D (l ++ r) = D l * D (r.map W) := by
  let m := (l ++ r).length
  let e : Fin l.length ⊕ Fin r.length ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (List.length_append.symm))
  let A := table (l ++ r)
  let C := basis W l.length m * A
  have u (i : Fin l.length) : (e (.inl i)).val = i.val := rfl
  have v (i : Fin r.length) : (e (.inr i)).val = l.length + i.val := rfl
  have t (i : Fin l.length) (j : Fin m) : C (e (.inl i)) j = (l ++ r).get j i.val := by
    unfold C
    rw [Matrix.mul_apply]
    simp only [basis,of_apply,u,i.isLt,ite_true]
    exact congrArg (fun z : Matrix (Fin m) (Fin m) K => z (e (.inl i)) j) (one_mul A)
  have w (i : Fin r.length) (j : Fin m) :
      C (e (.inr i)) j = W ((l ++ r).get j) i.val := by
    unfold C
    rw [Matrix.mul_apply]
    simp only [basis,of_apply,v,Nat.not_lt_of_ge (Nat.le_add_right _ _),ite_false,
      Nat.add_sub_cancel_left]
    exact sum h ((l ++ r).get j) _ _ (by unfold m; rw [List.length_append]; omega)
  have a (i : Fin l.length) : (l ++ r).get (e (.inl i)) = l.get i := by
    simp only [List.get_eq_getElem,u,List.getElem_append_left i.isLt]
  have b (i : Fin r.length) : (l ++ r).get (e (.inr i)) = r.get i := by
    simp only [List.get_eq_getElem,v,List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  let f : Fin r.length ≃ Fin (r.map W).length := finCongr (List.length_map (as:=r) (f:=W)).symm
  let E := (table (r.map W)).submatrix f f
  let B := C.submatrix (fun i => e (.inl i)) (fun j => e (.inr j))
  have block : C.submatrix e e = fromBlocks (table l) B 0 E := by
    ext (i|i) (j|j)
    · rw [submatrix_apply,t,a]
      rfl
    · rfl
    · rw [submatrix_apply,w,a,kill _ (List.get_mem ..)]
      rfl
    rw [submatrix_apply,w,b]
    change _ = E i j
    simp [E,table,f]
  have d : C.det = D (l ++ r) := by
    unfold C
    rw [det_mul,determinant h,one_mul]
    rfl
  rw [← d,← det_submatrix_equiv_self e C,block,det_fromBlocks_zero₂₁]
  unfold E
  rw [det_submatrix_equiv_self]
  rfl

end Forward

namespace Half

variable [CharP K 2] {J : Type} {x d w : J → K} {u v : J → Col K}
    {l : List (Col K)}

def minor (q : List J) (x d w : J → K) : K :=
  match q with
  | [] => 1
  | i::r => let z := weight r fun j => x j - x i
            d i * ((z * z) * w i) * minor r x d w

omit [CharP K 2] in
theorem minor_ne {q : List J} (nd : q.Nodup) (inj : Function.Injective x)
    (ndet : ∀ i ∈ q, d i ≠ 0) (nz : ∀ i ∈ q, w i ≠ 0) :
    minor q x d w ≠ 0 := by
  induction q with
  | nil => exact one_ne_zero
  | cons i q ih =>
    have a := List.nodup_cons.mp nd
    have b : weight q (fun j => x j - x i) ≠ 0 :=
      weight_ne fun j hj => sub_ne_zero.mpr fun e => a.1 (inj e ▸ hj)
    exact mul_ne_zero (mul_ne_zero (ndet i (by simp)) (mul_ne_zero (mul_ne_zero b b)
      (nz i (by simp)))) (ih a.2 (fun j h => ndet j (by simp [h])) (fun j h => nz j (by simp [h])))

theorem simple (q : List J) (a : K) (h : ∀ i, diff (x i) (u i) = 0) :
    Eigen (q.map u) a (weight q fun j => x j - a) := by
  induction q with
  | nil =>
    intro r
    simp [weight]
  | cons i q ih =>
    rw [List.map_cons,weight,List.map_cons,List.prod_cons,mul_comm]
    exact ih.simple (h i)

theorem pairs (q : List J) (s : ∀ i, diff (x i) (u i) = 0)
    (t : ∀ i, diff (x i) (v i) = 0) (b : ∀ i, Wedge (u i) (v i) = d i)
    (r : ∀ i ∈ q, Eigen l (x i) (w i)) :
    D (q.map u ++ q.map v ++ l) = minor q x d w * D l := by
  induction q with
  | nil => simp [minor]
  | cons i q ih =>
    have p := ((simple q (x i) s).join (simple q (x i) t)).join (r i (by simp))
    have m : D ((i::q).map u ++ (i::q).map v ++ l) =
        D (u i :: v i :: (q.map u ++ q.map v ++ l)) := by
      simp only [List.map_cons,List.cons_append]
      exact perm (List.Perm.cons _ ((List.perm_middle ..).append_right l))
    rw [m,peel _ _ _ _ (s i) (t i),p.value,ih (fun j h => r _ (by simp [h]))]
    change Wedge _ _ * _ = _
    rw [b,minor]
    simp only [mul_assoc]

def price {α : Type} (I J : List α) (x d w : α → K) :=
  minor I x d (fun i => weight J (fun j => x j - x i) * w i)

omit [CharP K 2] in
theorem price_ne {I L : List J} (nd : (I++L).Nodup) (inj : Function.Injective x)
    (ndet : ∀ i, d i ≠ 0) (nz : ∀ i ∈ I, w i ≠ 0) : price I L x d w ≠ 0 := by
  obtain ⟨p,_,r⟩ := List.nodup_append.mp nd
  exact minor_ne p inj (fun i _ => ndet i) fun i hi =>
    mul_ne_zero (weight_ne fun j hj => sub_ne_zero.mpr fun h => r _ hi _ hj (inj h).symm) (nz i hi)

/-- The factor lost in changing the endpoint is independent of the
moving data. There is no condition on either minor being compared. -/
theorem compare (I L : List J) (s : ∀ i, diff (x i) (u i) = 0)
    (t : ∀ i, diff (x i) (v i) = 0) (b : ∀ i, Wedge (u i) (v i) = d i)
    {W : Col K →ₗ[K] Col K} (lead : Forward.Leading W (I++L).length)
    (kill : ∀ i, W (u i) = 0) (r : ∀ i ∈ I, Eigen l (x i) (w i)) :
    price I L x d w * D (L.map u ++ l) =
      D ((I++L).map u) * D (I.map (W ∘ v) ++ l.map W) := by
  have a := Forward.eliminate ((I++L).map u) (I.map v ++ l) (W:=W)
    (by rw [List.length_map]; exact lead) (by
      intro y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      exact kill _)
  rw [List.map_append (f:=W),List.map_map] at a
  rw [← a, List.map_append]
  have z : D (I.map u ++ L.map u ++ (I.map v ++ l)) =
      D (I.map u ++ I.map v ++ (L.map u ++ l)) := by
    simp only [List.append_assoc]
    exact perm ((List.perm_append_comm_assoc _ _ _).append_left _)
  rw [z,pairs I s t b (w:=fun i => weight L (fun j => x j - x i) * w i)
    (fun i hi => (simple L _ s).join (r i hi))]
  rfl

theorem regular (q : List J) (s : ∀ i, diff (x i) (u i) = 0)
    (t : ∀ i, diff (x i) (v i) = 0) (b : ∀ i, Wedge (u i) (v i) = d i)
    {W : Col K →ₗ[K] Col K} (lead : Forward.Leading W q.length)
    (kill : ∀ i, W (u i) = 0) (nd : q.Nodup) (inj : Function.Injective x)
    (ndet : ∀ i, d i ≠ 0) : D (q.map u) ≠ 0 := by
  have a := compare (l:=[]) (w:=fun _ => 1) q [] s t b (W:=W) (by simpa using lead) kill
    (by intro i _ z; simp)
  simp only [List.append_nil,List.map_nil] at a
  let : IsEmpty (Fin ([] : List (Col K)).length) := inferInstanceAs (IsEmpty (Fin 0))
  have e : D ([] : List (Col K)) = 1 := Matrix.det_isEmpty
  rw [e,mul_one] at a
  intro k
  exact price_ne (w:=fun _ => 1) (by simpa using nd : (q++[]).Nodup) inj ndet
    (fun i _ => one_ne_zero) (by rw [a,k,zero_mul])

end Half

/-! ## The polynomial matrix on a single sequence

Write a matrix as [a,b; X d,c]. Even positions see (a,b)
and odd positions see (c,d). Thus a change of orientation
just exchanges the two polynomial pairs.
-/

namespace Sequence
open Polynomial

def jump : Module.End K (Col K) where
  toFun v i := v (i+2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act : K[X] →ₐ[K] Module.End K (Col K) := aeval jump

theorem power (n : ℕ) (x : Col K) (i : ℕ) : ((jump (K:=K)) ^ n) x i = x (i+2*n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (jump^n) x (i+2) = _
    rw [ih]
    congr 1
    omega

theorem value (p : K[X]) (x : Col K) (i : ℕ) :
    act p x i = ∑ n ∈ Finset.range (p.natDegree+1), p.coeff n * x (i+2*n) := by
  rw [act,aeval_eq_sum_range]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,power]

theorem low {p : K[X]} {n : ℕ} (d : p.degree < n) (x : Col K) (i : ℕ)
    (e : ∀ j < i+2*n, x j = 0) : act p x (i+1) = 0 := by
  rw [value]
  apply Finset.sum_eq_zero
  intro j _
  by_cases b : j < n
  · rw [e _ (by omega),mul_zero]
  rw [coeff_eq_zero_of_degree_lt (d.trans_le (WithBot.coe_le_coe.mpr (by omega : n ≤ j))),
    zero_mul]

theorem main {p : K[X]} (a : p.Monic) (x : Col K) (i : ℕ)
    (e : ∀ j < i+2*p.natDegree, x j = 0) :
    act p x i = x (i+2*p.natDegree) := by
  rw [value,Finset.sum_range_succ,Finset.sum_eq_zero,a.coeff_natDegree,zero_add,one_mul]
  intro j hj
  have := Finset.mem_range.mp hj
  rw [e _ (by omega),mul_zero]

structure Step (K : Type) [Field K] where
  a : Bool → K[X]
  b : Bool → K[X]

namespace Step
variable (s : Step K)

def odd (i : ℕ) : Bool := decide (i%2 = 1)

@[simp] theorem other (i : ℕ) : odd (i+1) = !odd i := by
  apply Bool.eq_iff_iff.mpr
  simp only [odd,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

@[simp] theorem same (i n : ℕ) : odd (i+2*n) = odd i := by
  unfold odd
  rw [show (i+2*n)%2 = i%2 by omega]

def run : Module.End K (Col K) where
  toFun x i := act (s.a (odd i)) x i + act (s.b (odd i)) x (i+1)
  map_add' x y := by funext i; simp [add_add_add_comm]
  map_smul' c x := by funext i; simp [mul_add]

theorem at_pos (x : Col K) (i : ℕ) :
    s.run x i = act (s.a (odd i)) x i + act (s.b (odd i)) x (i+1) := rfl

def flip : Step K := ⟨fun j => s.a (!j),fun j => s.b (!j)⟩

theorem orientation (x : Col K) : tail (s.run x) = s.flip.run (tail x) := by
  have t (p : K[X]) (i : ℕ) : act p (tail x) i = act p x (i+1) := by
    simp only [value,tail]
    exact Finset.sum_congr rfl fun n _ => by rw [show i+2*n+1 = i+1+2*n by omega]
  funext i
  simp only [tail,at_pos,other,flip]
  rw [t,t]

structure Shape (d : ℕ) : Prop where
  monic : ∀ j, (s.a j).Monic
  full : ∀ j, (s.a j).natDegree = d
  side : ∀ j, (s.b j).degree < d

theorem leading {d : ℕ} (p : s.Shape d) : Forward.Leading s.run (2*d) := by
  intro x i hx
  have r := low (p.side (odd i)) x i hx
  rw [at_pos,r,add_zero,main (p.monic _),p.full]
  rwa [p.full]


theorem after (p : K[X]) (x : Col K) (i : ℕ) :
    act p (s.run x) i =
      act (p * s.a (odd i)) x i + act (p * s.b (odd i)) x (i+1) := by
  rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,value,value p,value p,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [at_pos,same,show i+1+2*j = i+2*j+1 by omega,mul_add]

def adj : Step K := ⟨fun j => s.a (!j),s.b⟩
def norm : K[X] := s.a false * s.a true + X*(s.b false*s.b true)

theorem Shape.adj {s : Step K} {d : ℕ} (p : s.Shape d) : s.adj.Shape d :=
  ⟨fun _ => p.monic _,fun _ => p.full _,p.side⟩

theorem Shape.flip {s : Step K} {d : ℕ} (p : s.Shape d) : s.flip.Shape d :=
  ⟨fun _ => p.monic _,fun _ => p.full _,fun _ => p.side _⟩

@[simp] theorem norm_flip : s.flip.norm = s.norm := by
  simp [flip,norm,mul_comm]

theorem determinant [CharP K 2] (x : Col K) :
    s.adj.run (s.run x) = act s.norm x := by
  funext i
  have h : s.norm = s.a (!odd i) * s.a (odd i) + X*(s.b (odd i)*s.b (!odd i)) := by
    unfold norm
    cases odd i <;> simp [mul_comm]
  rw [at_pos,after,after,other,h,map_add,map_mul act X,LinearMap.add_apply,Module.End.mul_apply]
  simp only [adj,Pi.add_apply,show act (X : K[X]) = jump from aeval_X _]
  rw [mul_comm (s.b (odd i)) (s.a (!odd i)),add_assoc,← add_assoc _ _ (act _ x (i+1+1)),
    CharTwo.add_self_eq_zero,zero_add]
  rfl
end Step


theorem const (c : K) (x : Col K) : act (C c) x = c • x := by
  rw [act,aeval_C]
  rfl

theorem difference (a : K) (x : Col K) : act (X - C a) x = diff a x := by
  rw [map_sub,LinearMap.sub_apply,const,show act (X : K[X]) = jump from aeval_X _]
  rfl

theorem reduce (p : K[X]) (a : K) :
    ∃ q : K[X], ∀ x : Col K, act p x = (p.eval a) • x + act q (diff a x) := by
  obtain ⟨q,h⟩ := X_sub_C_dvd_sub_C_eval (p:=p) (a:=a)
  refine ⟨q,fun x => ?_⟩
  rw [← difference,← Module.End.mul_apply,← map_mul,mul_comm q,← h,
    map_sub,LinearMap.sub_apply,const]
  abel

theorem simple {a : K} {x : Col K} (d : diff a x = 0) (p : K[X]) :
    act p x = p.eval a • x := by
  obtain ⟨q,e⟩ := reduce p a
  rw [e,d,map_zero,add_zero]

/-- Triangularity along one Taylor chain for any polynomial in the
two-row shift. Earlier orders are tested through a single functional. -/
theorem chain {a : K} {x : ℕ → Col K} (s : Strand a x) (F : Col K →ₗ[K] K)
    (n : ℕ) (d : ∀ i < n, F (x i) = 0) (p : K[X]) :
    F (act p (x n)) = p.eval a * F (x n) := by
  induction n generalizing p with
  | zero => rw [simple s.1,map_smul,smul_eq_mul]
  | succ n ih =>
    obtain ⟨q,m⟩ := reduce p a
    rw [m,s.2,map_add,map_smul,ih (fun i hi => d i (by omega)),d n (by omega),
      mul_zero,add_zero,smul_eq_mul]

/-- A table retains its determinant factors after applying any
operator that commutes with the two-step shift. -/
def Factors (l : List (Col K)) (w : K[X] → K) :=
  ∀ U : Col K → Col K, (∀ a x, diff a (U x) = U (diff a x)) → U 0 = 0 →
    ∀ p : K[X], ∀ r, D ((l.map U).map (act p) ++ r) = w p * D (l.map U ++ r)

variable [CharP K 2] {a : K} {l r : List (Col K)} {w v : K[X] → K}

omit [CharP K 2] in
theorem Factors.empty : Factors ([] : List (Col K)) (fun _ => 1) := by
  intro U _ _ p l
  simp

theorem Factors.cons {x : Col K} (h : Factors l w) (a : K)
    (c : ∀ U : Col K → Col K, (∀ b y, diff b (U y) = U (diff b y)) → U 0 = 0 →
      ∀ p : K[X], ∀ q, D (act p (U x)::(l.map U ++ q)) =
        p.eval a * D (U x::(l.map U ++ q))) :
    Factors (x::l) (fun p => w p * p.eval a) := by
  intro U f z p q
  rw [List.map_cons,List.map_cons,List.cons_append,List.cons_append,← cycle,h U f z,cycle,
    c U f z,mul_assoc]

theorem Factors.simple {x : Col K} (h : Factors l w) (d : diff a x = 0) :
    Factors (x::l) (fun p => w p * p.eval a) := by
  apply h.cons
  intro U f z p q
  rw [Sequence.simple (show diff a (U x) = 0 by rw [f,d,z]),scale]

theorem Factors.join (h : Factors l w) (g : Factors r v) :
    Factors (l++r) (fun p => w p * v p) := by
  intro U f z p q
  have t (b : List (Col K)) : D (l.map U ++ b ++ q) = D (b ++ l.map U ++ q) :=
    perm (List.perm_append_comm.append_right _)
  rw [List.map_append,List.map_append,List.append_assoc,h U f z,← List.append_assoc,t,
    t (r.map U),List.append_assoc,List.append_assoc,g U f z,mul_assoc]

theorem Factors.block {x : ℕ → Col K} (s : Strand a x) (n : ℕ) :
    Factors (JetFlags.block x n) (fun p => (p.eval a)^n) := by
  induction n with
  | zero => simpa [JetFlags.block] using (Factors.empty (K:=K))
  | succ n ih =>
    simp only [JetFlags.block,pow_succ]
    apply ih.cons
    intro U f z p q
    have d : Strand a (U ∘ x) := by
      constructor
      · simp only [Function.comp_apply,f,s.1,z]
      intro i; simp only [Function.comp_apply,f,s.2]
    apply chain d (functional ((JetFlags.block x n).map U ++ q)) n
    intro i hi
    have u : x i ∈ JetFlags.block x n := by
      clear ih
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases e : i = n
        · simp [JetFlags.block,e]
        exact List.mem_cons_of_mem _ (ih (by omega))
    exact repeated _ (List.mem_append_left q (List.mem_map.mpr ⟨_,u,rfl⟩))


omit [CharP K 2] in
theorem Factors.transformed (h : Factors l w) {U : Col K → Col K}
    (f : ∀ a x, diff a (U x) = U (diff a x)) (z : U 0 = 0) : Factors (l.map U) w := by
  intro V g e p q
  rw [show (l.map U).map V = l.map (V ∘ U) from List.map_map]
  exact h (V ∘ U) (fun j y => by simp only [Function.comp_apply,g,f]) (by simp [z,e]) p q

omit [CharP K 2] in
theorem Factors.tails (h : Factors l w) : Factors (l.map tail) w :=
  h.transformed (fun a x => by
    funext i
    simp only [diff,tail,Nat.add_assoc,Nat.add_comm 1 2]) rfl

omit [CharP K 2] in
theorem Factors.value (h : Factors l w) (p : K[X]) (q : List (Col K)) :
    D (l.map (act p) ++ q) = w p * D (l ++ q) := by
  simpa only [List.map_id] using h id (fun _ _ => rfl) rfl p q

omit [CharP K 2] in
theorem Factors.eigen (h : Factors l w) (a : K) : Eigen l a (w (X - C a)) := by
  intro r
  have b : (diff a : Col K → Col K) = ⇑(act (X-C a)) := (funext (difference a)).symm
  rw [b]
  exact h.value _ r

omit [CharP K 2] in
theorem Step.comm (s : Step K) (a : K) (x : Col K) :
    diff a (s.run x) = s.run (diff a x) := by
  have b (p : K[X]) : act (X-C a) (act p x) = act p (act (X-C a) x) := by
    rw [← Module.End.mul_apply,← map_mul,mul_comm, map_mul,Module.End.mul_apply]
  funext i
  rw [← difference,after,← difference,Step.at_pos]
  rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,b,b]

variable {J : Type}

def charge (I R : List J) (z d : J → K) (w : K[X] → K) :=
  Half.price I R z d (fun i => w (X - C (z i)))

omit [CharP K 2] in
theorem charge_ne {I R : List J} {z d : J → K} (nd : (I++R).Nodup)
    (inj : Function.Injective z) (hd : ∀ i, d i ≠ 0)
    (nz : ∀ i ∈ I, w (X - C (z i)) ≠ 0) :
    charge I R z d w ≠ 0 := Half.price_ne nd inj hd nz

theorem raw (I R : List J) (z d : J → K) (s : Step K) (n : ℕ)
    (shape : s.Shape n) (len : (I++R).length = 2*n)
    (u v : J → Col K) (hu : ∀ i, diff (z i) (u i) = 0)
    (hv : ∀ i, diff (z i) (v i) = 0) (dets : ∀ i, Wedge (u i) (v i) = d i)
    (kill : ∀ i, s.adj.run (u i) = 0) (hl : Factors l w) :
    charge I R z d w * D (R.map u ++ l.map s.run) =
      D ((I++R).map u) * w s.norm * D (I.map (s.adj.run ∘ v) ++ l) := by
  have h := Half.compare I R hu hv dets (W:=s.adj.run) (by rw [len]; exact s.adj.leading shape.adj)
    kill (w:=fun i => w (X-C (z i))) (fun i _ =>
      (hl.transformed s.comm (map_zero _)).eigen (z i))
  rw [List.map_map,show s.adj.run ∘ s.run = ⇑(act s.norm) from funext s.determinant,
    perm (List.perm_append_comm (l₂:=l.map (act s.norm))),hl.value,
    perm (List.perm_append_comm (l₁:=l)),← mul_assoc] at h
  exact h

def square (x : Col K) : Col K := fun i => (x i)^2

theorem square_det (l : List (Col K)) : D (l.map square) = (D l)^2 := by
  let e : Fin (l.map square).length ≃ Fin l.length := finCongr (List.length_map (as:=l) (f:=square))
  have b : table (l.map square) =
      ((frobenius K 2).mapMatrix (table l)).submatrix e e := by
    ext i j
    simp [table,e,square,RingHom.mapMatrix_apply,frobenius_def]
  rw [D,b,det_submatrix_equiv_self,← RingHom.map_det]
  rfl

theorem factor (q : List J) (p : J → Col K) (c : J → K) (l : List (Col K)) :
    D (q.map (fun i => c i • p i) ++ l) = weight q c * D (q.map p ++ l) := by
  induction q generalizing l with
  | nil => simp [weight]
  | cons i q ih =>
    rw [List.map_cons,List.map_cons,List.cons_append,List.cons_append,scale,
      ← cycle,ih,cycle,← mul_assoc (c i) (weight q c)]
    rfl

/-- The adjacent conjugate interchanges orientation. The double
conjugate preserves each orientation. -/
theorem cubic (q : List J) (p : J → Col K) (c : J → K) (next : J → J)
    (rot : (q.map next).Perm q)
    (move : ∀ i, tail (p (next i)) = c i • square (p i))
    (again : ∀ i, p (next (next i)) = square (square (p i)))
    (nz : D (q.map p) ≠ 0) :
    D (q.map p) * D ((q.map p).map tail) = weight q c := by
  have h : D (q.map p) ^ 4 = D (q.map p) := by
    rw [show 4 = 2*2 from rfl,pow_mul,← square_det,← square_det]
    have b : ((q.map p).map square).map square = ((q.map next).map next).map p := by
      simp only [List.map_map,Function.comp_def,again]
    rw [b]
    exact perm (((rot.map next).trans rot).map p)
  have r : D ((q.map p).map tail) = weight q c * D (q.map p)^2 := by
    rw [← perm ((rot.map p).map tail),← square_det]
    simpa only [List.map_map,Function.comp_def,move,List.append_nil] using
      factor q (square ∘ p) c []
  have z : D (q.map p)^3 = 1 :=
    mul_right_cancel₀ nz (by rw [← pow_succ,h,one_mul])
  rw [r,← mul_assoc,mul_comm _ (weight q c),mul_assoc,← pow_succ',z,mul_one]

structure Orbit (q : List J) (z d c : J → K) (s : Step K) (u v : J → Col K) : Prop where
  nodup : q.Nodup
  separate : Function.Injective z
  det_ne : ∀ i, d i ≠ 0
  column : ∀ i, diff (z i) (u i) = 0
  complement : ∀ i, diff (z i) (v i) = 0
  wedge : ∀ i, Wedge (u i) (v i) = d i
  kernel : ∀ i, s.adj.run (u i) = 0
  conjugate : ∃ next : J → J, (q.map next).Perm q ∧
    (∀ i, tail (u (next i)) = c i • square (u i)) ∧
    ∀ i, u (next (next i)) = square (square (u i))

variable {I R : List J} {z d c : J → K} {s : Step K} {u t : J → Col K}

def pairedLists (l r : List (Col K)) := D l * D (r.map tail)

theorem Orbit.both {n : ℕ} (h : Orbit (I++R) z d c s u t)
    (shape : s.Shape n) (len : (I++R).length = 2*n)
    (hl : Factors l w) (hr : Factors r v) :
    charge I R z d w * charge I R z (fun j => z j * d j) v *
        pairedLists (R.map u ++ l.map s.run) (R.map u ++ r.map s.run) =
      weight (I++R) c * w s.norm * v s.norm *
        pairedLists (I.map (s.adj.run ∘ t) ++ l) (I.map (s.adj.run ∘ t) ++ r) := by
  have reg := Half.regular (I++R) h.column h.complement h.wedge (W:=s.adj.run)
    (by rw [len]; exact s.adj.leading shape.adj) h.kernel h.nodup h.separate h.det_ne
  obtain ⟨next,p,a,b⟩ := h.conjugate
  have cb := cubic _ _ _ next p a b reg
  have even := raw I R z d s n shape len u t h.column h.complement h.wedge h.kernel hl
  have e (x : Col K) : s.flip.adj.run (tail x) = tail (s.adj.run x) :=
    (s.adj.orientation x).symm
  have k : ∀ i, s.flip.adj.run ((tail ∘ u) i) = 0 := by
    intro i
    rw [Function.comp_apply,e,h.kernel]; rfl
  have odd := raw I R z (fun i => z i * d i) s.flip n shape.flip len
    (tail ∘ u) (tail ∘ t)
    (fun i => diff_tail (h.column i)) (fun i => diff_tail (h.complement i))
    (fun i => (wedge_tail (h.column i) (h.complement i)).trans
      (congrArg (z i * ·) (h.wedge i))) k hr.tails
  rw [Step.norm_flip] at odd
  unfold pairedLists
  rw [List.map_append,List.map_append,List.map_map,List.map_map,List.map_map,
    show tail ∘ s.run = s.flip.run ∘ tail from funext s.orientation,
    show tail ∘ (s.adj.run ∘ t) = s.flip.adj.run ∘ (tail ∘ t) from
      funext fun i => (e (t i)).symm,← List.map_map (f:=tail) (g:=s.flip.run)]
  rw [mul_mul_mul_comm,even,odd,← cb,List.map_map]
  ring

/-! ## Conjugate simple columns

For an odd digit we take the tail of the Frobenius-conjugated
sequence. This implements both the factor of the node in the second
entry and the interchange of the two coordinates.
-/

def node (a : K) (i : ℕ) := a^(2^i)

def powerCol (i : ℕ) (x : Col K) : Col K := fun n => x n ^ (2^i)

def digit (i : ℕ) (x : Col K) : Col K :=
  if Step.odd i then tail (powerCol i x) else powerCol i x

def sign (a : K) (i : ℕ) := if Step.odd i then node a i else 1

def twist (a : K) (i : ℕ) := if Step.odd i then 1 else node a (i+1)

omit [CharP K 2] in
theorem node_succ (a : K) (i : ℕ) : node a (i+1) = node a i ^ 2 := by
  rw [node,node,pow_succ,pow_mul]

omit [CharP K 2] in
theorem step (i : ℕ) (x : Col K) : powerCol (i+1) x = square (powerCol i x) :=
  funext fun n => node_succ (x n) i

omit [CharP K 2] in
theorem two (i : ℕ) (x : Col K) : digit (i+2) x = square (square (digit i x)) := by
  have e : Step.odd (i+2) = Step.odd i := Step.same i 1
  rw [digit,digit,e,step,step]
  cases Step.odd i <;> rfl

omit [CharP K 2] in
theorem at_node {x : Col K} (b : diff a x = 0) (i : ℕ) :
    diff (node a i) (powerCol i x) = 0 := by
  funext n
  have v := sub_eq_zero.mp (show x (n+2) - a*x n = 0 from congrFun b n)
  simp [diff,powerCol,node,v,mul_pow]

omit [CharP K 2] in
theorem at_digit {x : Col K} (b : diff a x = 0) (i : ℕ) :
    diff (node a i) (digit i x) = 0 := by
  rw [digit]
  split
  · exact diff_tail (at_node b i)
  exact at_node b i

omit [CharP K 2] in
theorem shifted {x : Col K} (b : diff a x = 0) (i : ℕ) :
    tail (digit (i+1) x) = twist a i • square (digit i x) := by
  rw [digit,digit,Step.other,twist]
  cases Step.odd i
  · have r := at_node b (i+1)
    simp only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
    rw [← step]
    exact funext fun n => sub_eq_zero.mp (congrFun r n)
  simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true,one_smul,step]
  rfl

theorem det_digit {x y : Col K} (hx : diff a x = 0) (hy : diff a y = 0)
    (b : Wedge x y = 1) (i : ℕ) :
    Wedge (digit i x) (digit i y) = sign a i := by
  have d : Wedge (powerCol i x) (powerCol i y) = 1 := by
    have e := congrArg (⇑(iterateFrobenius K 2 i)) b
    simpa only [Wedge,powerCol,map_add,map_mul,map_one,iterateFrobenius_def] using e
  rw [digit,digit,sign]
  split
  · rw [wedge_tail (at_node hx i) (at_node hy i),d,mul_one]
  exact d

theorem act_square (p : K[X]) (x : Col K) :
    act (p.map (frobenius K 2)) (square x) = square (act p x) := by
  funext i
  simp only [square,value,natDegree_map,coeff_map]
  change _ = frobenius K 2 _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  rfl

namespace Step
variable {s : Step K}

structure Quaternion (s : Step K) : Prop where
  diag : ∀ i, (s.a i).map (frobenius K 2) = s.a (!i)
  off : ∀ i, (s.b i).map (frobenius K 2) = s.b (!i)

theorem Quaternion.adj (h : s.Quaternion) : s.adj.Quaternion :=
  ⟨fun _ => h.diag _,h.off⟩

theorem Quaternion.flip (h : s.Quaternion) : s.flip.Quaternion :=
  ⟨fun _ => h.diag _,fun _ => h.off _⟩

omit [CharP K 2] in
@[simp] theorem flip_flip (s : Step K) : s.flip.flip = s := by
  simp [flip]

theorem Quaternion.conjugate (h : s.Quaternion) (x : Col K) :
    s.flip.run (square x) = square (s.run x) := by
  funext i
  rw [at_pos]
  simp only [Step.flip,← h.diag (odd i),← h.off (odd i),act_square]
  change _ = frobenius K 2 (s.run x i)
  rw [at_pos,map_add]
  rfl

theorem Quaternion.digit (h : s.Quaternion) (x : Col K) (i : ℕ) :
    s.run (Sequence.digit i x) = Sequence.digit i (s.run x) := by
  induction i using Nat.twoStepInduction with
  | zero =>
    have d (x : Col K) : Sequence.digit 0 x = x := by
      funext n; simp [Sequence.digit,odd,powerCol]
    rw [d,d]
  | one =>
    have d (x : Col K) : Sequence.digit 1 x = tail (square x) := by
      funext n; simp [Sequence.digit,odd,powerCol,tail,square]
    rw [d,d,← h.conjugate,s.flip.orientation,flip_flip]
  | more i a b =>
    have g := h.flip.conjugate (square (Sequence.digit i x))
    rw [flip_flip,h.conjugate,a] at g
    rw [two,two,g]

end Step

def point (a : K) (x : K × K) : Col K :=
  fun i => a^(i/2) * (if Step.odd i then x.2 else x.1)

omit [CharP K 2] in
@[simp] theorem point_fst (x : K × K) : point a x 0 = x.1 := by simp [point,Step.odd]

omit [CharP K 2] in
@[simp] theorem point_snd (x : K × K) : point a x 1 = x.2 := by simp [point,Step.odd]

omit [CharP K 2] in
theorem point_simple (a : K) (x : K × K) : diff a (point a x) = 0 := by
  funext i
  simp only [diff,point,show (i+2)/2 = i/2+1 by omega,show Step.odd (i+2) = Step.odd i
    from Step.same i 1,pow_succ',mul_assoc,sub_self,Pi.zero_apply]

omit [CharP K 2] in
theorem determine {x y : Col K} (h : diff a x = 0) (k : diff a y = 0)
    (b : x 0 = y 0) (c : x 1 = y 1) : x = y := by
  funext i
  induction i using Nat.twoStepInduction with
  | zero => exact b
  | one => exact c
  | more i e _ =>
    have f : x (i+2) = a*x i := sub_eq_zero.mp (congrFun h _)
    have g : y (i+2) = a*y i := sub_eq_zero.mp (congrFun k _)
    rw [f,g,e]

def Step.apply (s : Step K) (a : K) (x : K × K) :=
  ((s.a false).eval a * x.1 + (s.b false).eval a * x.2,
   a * (s.b true).eval a * x.1 + (s.a true).eval a * x.2)

omit [CharP K 2] in
theorem Step.base (s : Step K) (a : K) (x : K × K) :
    s.run (point a x) = point a (s.apply a x) := by
  have h := point_simple a x
  apply determine (a:=a) (by rw [s.comm,h,map_zero]) (point_simple _ _)
  · simp [Step.at_pos,simple h,Step.odd,Step.apply]
  have e : point a x 2 = a*x.1 := by simp [point,Step.odd]
  simp [Step.at_pos,simple h,Step.odd,Step.apply,e]
  ring

def Fixed (m : ℕ) (x : Col K) := ∀ i, (x i) ^ (2^m) = x i

omit [CharP K 2] in
theorem Fixed.period {m : ℕ} {x : Col K} (ev : m%2 = 0) (h : Fixed m x) (i : ℕ) :
    digit (m+i) x = digit i x := by
  have r : powerCol (m+i) x = powerCol i x := by
    funext n; rw [powerCol,powerCol,pow_add,pow_mul,h n]
  rw [digit,digit,r,show Step.odd (m+i) = Step.odd i by
    unfold Step.odd
    rw [show (m+i)%2 = i%2 by omega]]

omit [CharP K 2] in
theorem Fixed.modulo {m : ℕ} {x : Col K} (ev : m%2 = 0) (h : Fixed m x) (hm : 0 < m) (i : ℕ) :
    digit (i%m) x = digit i x := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases p : i < m
    · rw [Nat.mod_eq_of_lt p]
    rw [Nat.mod_eq_sub_mod (by omega : m ≤ i),ih _ (by omega),
      ← h.period ev (i-m),Nat.add_sub_of_le (by omega : m ≤ i)]

def slide {m : ℕ} (i : Fin m) : Fin m := ⟨(i.val+1)%m,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem slide_inj {m : ℕ} : Function.Injective (slide (m:=m)) := by
  intro i j h
  have p (v : Fin m) : (slide v).val = if v.val+1 < m then v.val+1 else 0 := by
    unfold slide
    split
    · exact Nat.mod_eq_of_lt ‹_›
    simp [show v.val+1 = m by omega]
  have e := congrArg Fin.val h
  rw [p,p] at e
  apply Fin.ext
  split_ifs at e <;> omega

variable {m : ℕ}

def points (x : Col K) (i : Fin m) := digit i.val x

theorem orbit (q : List (Fin m)) (nd : q.Nodup) (all : ∀ i, i ∈ q)
    (ev : m%2 = 0) (ne : a ≠ 0) (inj : Function.Injective (fun i : Fin m => node a i.val))
    {x y : Col K} (hx : diff a x = 0) (hy : diff a y = 0)
    (wedge : Wedge x y = 1) (fixed : Fixed m x) (form : s.Quaternion)
    (ker : s.adj.run x = 0) :
    Orbit q (fun i => node a i.val) (fun i => sign a i.val) (fun i => twist a i.val)
      s (points x) (points y) := by
  refine ⟨nd,inj,fun i => ?_,fun i => at_digit hx _,fun i => at_digit hy _,
    fun i => det_digit hx hy wedge _,?_,slide,?_,?_,?_⟩
  · unfold sign
    split
    · exact pow_ne_zero _ ne
    exact one_ne_zero
  · intro i
    unfold points
    rw [form.adj.digit,ker]
    have z : powerCol i.val (0 : Col K) = 0 := funext fun n => zero_pow (by positivity)
    rw [digit,z]
    split <;> rfl
  · apply (List.perm_ext_iff_of_nodup (nd.map slide_inj) nd).mpr
    intro i
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective slide_inj i
    exact iff_of_true (List.mem_map.mpr ⟨j,all _,rfl⟩) (all _)
  · intro i
    unfold points slide
    rw [fixed.modulo ev (Nat.zero_lt_of_lt i.isLt),shifted hx]
  intro i
  have e : (slide (slide i)).val = (i.val+2)%m := by
    change ((i.val+1)%m+1)%m = _
    rw [Nat.mod_add_mod]
  unfold points
  rw [e,fixed.modulo ev (Nat.zero_lt_of_lt i.isLt),two]


def ratio (I R : List (Fin m)) (a : K) (P : K[X]) (w v : K[X] → K) :=
  (charge I R (fun i => node a i.val) (fun i => sign a i.val) w *
   charge I R (fun i => node a i.val) (fun i => node a i.val * sign a i.val) v) /
  (weight (I++R) (fun i => twist a i.val) * w P * v P)

/-- Paired endpoint comparison. All dependence on the opposite
letter is in the columns. The ratio uses only the root sets, the
fixed norm and the other-node multiplicities of the two flags. -/
theorem comparison {I R : List (Fin m)} (nd : (I++R).Nodup) (all : ∀ i, i ∈ I++R)
    (n : ℕ) (length : m = 2*n) (ne : a ≠ 0)
    (inj : Function.Injective (fun i : Fin m => node a i.val))
    {x y z : Col K} (hx : diff a x = 0) (hy : diff a y = 0)
    (wedge : Wedge x y = 1) (fixed : Fixed m x) (form : s.Quaternion) (shape : s.Shape n)
    (ker : s.adj.run x = 0) (hit : s.adj.run y = z)
    (hl : Factors l w) (hr : Factors r v)
    {P : K[X]} (norm : s.norm = P) (wl : w P ≠ 0) (wr : v P ≠ 0) :
    pairedLists (I.map (points z) ++ l) (I.map (points z) ++ r) =
      ratio I R a P w v *
        pairedLists (R.map (points x) ++ l.map s.run) (R.map (points x) ++ r.map s.run) := by
  have t : (I++R).length = 2*n := by
    rw [← List.toFinset_card_of_nodup nd,
      show (I++R).toFinset = Finset.univ by ext i; exact iff_of_true (List.mem_toFinset.mpr (all i)) (Finset.mem_univ i),Finset.card_univ,
      Fintype.card_fin,length]
  have q := (orbit _ nd all (by omega) ne inj hx hy wedge fixed form ker).both shape t hl hr
  have h : s.adj.run ∘ points (m:=m) y = points z := by
    funext i
    simp only [Function.comp_apply,points,form.adj.digit,hit]
  rw [h,norm] at q
  have u : weight (I++R) (fun i => twist a i.val) ≠ 0 :=
    weight_ne fun i _ => by
      unfold twist
      split
      · exact one_ne_zero
      exact pow_ne_zero _ ne
  unfold ratio
  rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero (mul_ne_zero u wl) wr),mul_comm]
  exact q.symm


theorem Factors.rows {α : Type} (q : List α) (b : α → List (Col K)) (x : α → K[X] → K)
    (good : ∀ i, Factors (b i) (x i)) (hl : Factors l w) :
    Factors (stack q b l) (fun p => weight q (fun i => x i p) * w p) := by
  induction q with
  | nil => simpa [stack,weight] using hl
  | cons i q ih =>
    rw [stack_cons]
    simpa [weight,mul_assoc] using (good i).join ih

theorem Factors.points {x : Col K} (h : diff a x = 0) (q : List (Fin m)) :
    Factors (q.map (Sequence.points x)) (fun p => weight q (fun i => p.eval (node a i.val))) := by
  induction q with
  | nil => simpa [weight] using (Factors.empty (K:=K))
  | cons i q ih =>
    rw [List.map_cons]
    simpa [weight,mul_comm,Sequence.points] using ih.simple (at_digit h i.val)

theorem Factors.thick {α : Type} (q : List α) (a : α → K) (n : ℕ)
    {x : α → ℕ → Col K} (s : ∀ i, Strand (a i) (x i)) (hl : Factors l w) :
    Factors (stack q (fun i => JetFlags.block (x i) n) l)
      (fun p => weight q (fun i => p.eval (a i) ^ n) * w p) :=
  Factors.rows q _ (fun i p => p.eval (a i) ^ n) (fun i => Factors.block (s i) n) hl


end Sequence

/-! ## Choosing the half-orbit

If the weight is (2^n-1)h with 1 ≤ h ≤ 2^n, take one index
from each opposite pair. The high indices are exactly the bits
of h-1. This also identifies the complementary digits with one
half-turn of the coordinate field.
-/
namespace Pick

variable {n : ℕ}

def pos (b : Bool) (i : Fin n) : Fin (n+n) :=
  if b then ⟨n+i.val,by omega⟩ else ⟨i.val,by omega⟩

theorem disjoint {i j : Fin n} {a b : Bool} :
    pos a i = pos b j ↔ i = j ∧ a = b := by
  cases a <;> cases b <;> simp [pos,Fin.ext_iff] <;> omega

def index (f : Fin n → Bool) (i : Fin n) := pos (f i) i

def first (f : Fin n → Bool) := (List.finRange n).map (index f)
def second (f : Fin n → Bool) := (List.finRange n).map (index (fun i => !(f i)))

theorem injective (f : Fin n → Bool) : Function.Injective (index f) :=
  fun _ _ e => (disjoint.mp e).1

theorem distinct (f : Fin n → Bool) : (first f ++ second f).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map (injective _),
    (List.nodup_finRange _).map (injective _),?_⟩
  intro a ha b hb eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨rfl,v⟩ := disjoint.mp eq
  simp at v

theorem all (f : Fin n → Bool) (i : Fin (n+n)) : i ∈ first f ++ second f := by
  have h (j : Fin n) (b : Bool) : pos b j ∈ first f ++ second f := by
    apply List.mem_append.mpr
    by_cases a : f j = b
    · exact Or.inl (List.mem_map.mpr ⟨j,List.mem_finRange _,by rw [index,a]⟩)
    exact Or.inr (List.mem_map.mpr ⟨j,List.mem_finRange _,by
      unfold index; simp [show (!f j) = b by cases e : f j <;> cases b <;> simp_all]⟩)
  by_cases p : i.val < n
  · exact h ⟨i.val,p⟩ false
  let j : Fin n := ⟨i.val-n,by omega⟩
  have b : pos true j = i := Fin.ext (Nat.add_sub_of_le (by omega))
  exact b ▸ h j true

def count {m : ℕ} (I : List (Fin m)) : ℕ := (I.map fun i => 2^i.val).sum

theorem encode (p : ℕ) (le : p < 2^n) :
    ∃ f : Fin n → Bool, (∑ i : Fin n, if f i then 2^i.val else 0) = p := by
  induction n generalizing p with
  | zero =>
    exact ⟨fun _ => false,by simp; omega⟩
  | succ n ih =>
    rw [pow_succ] at le
    obtain ⟨f,r⟩ := ih (p/2) (by omega)
    refine ⟨Fin.cons (decide (p%2 = 1)) f,?_⟩
    rw [Fin.sum_univ_succ]
    have u (i : Fin n) :
        (if f i then (2:ℕ)^i.succ.val else 0) = 2 * (if f i then 2^i.val else 0) := by
      split <;> simp [pow_succ']
    simp only [Fin.cons_zero,Fin.cons_succ,decide_eq_true_eq,Fin.val_zero,pow_zero,
      u,← Finset.mul_sum,r]
    split <;> omega

theorem geom (n : ℕ) : (∑ i : Fin n, (2:ℕ)^i.val) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,pow_succ]
    simp only [Fin.val_castSucc,Fin.val_last]
    omega

theorem value (f : Fin n → Bool) :
    count (first f) = (2^n-1) * ((∑ i : Fin n, if f i then 2^i.val else 0)+1) := by
  have u (i : Fin n) : (2:ℕ)^(index f i).val =
      2^i.val + (2^n-1)*(if f i then 2^i.val else 0) := by
    unfold index pos
    cases f i
    · simp
    simp only [ite_true,pow_add,Nat.sub_mul,one_mul]
    have e : 1 * 2^i.val ≤ (2:ℕ)^n * 2^i.val :=
      Nat.mul_le_mul_right _ (one_le_pow₀ (by decide))
    rw [one_mul] at e
    omega
  rw [count,first,List.map_map]
  simp only [Function.comp_def,u,← Fin.sum_univ_def,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Nat.mul_add,Nat.mul_one,add_comm]
  have t := geom n
  omega

theorem choose {h : ℕ} (lo : 1 ≤ h) (hi : h ≤ 2^n) :
    ∃ f : Fin n → Bool, count (first f) = (2^n-1)*h := by
  obtain ⟨f,r⟩ := encode (n:=n) (h-1) (by omega)
  exact ⟨f,by rw [value,r,Nat.sub_add_cancel lo]⟩


theorem select {q g : ℕ} (positive : 0 < q) (ratio : q+1 ∣ 2^n+1)
    (size : (q+1)*g+1 = 2^n * 2^n) :
    ∃ f : Fin n → Bool, count (first f) = g := by
  obtain ⟨h,r⟩ := ratio
  have a : 1 ≤ h := by
    by_contra! t
    rw [show h = 0 by omega,mul_zero] at r
    exact Nat.succ_ne_zero _ r
  have b : h ≤ 2^n := by
    rw [Nat.add_mul,one_mul] at r
    have : 1 ≤ q*h := Nat.mul_pos positive a
    omega
  have e : (2^n-1)*h = g := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q+1 by omega)
    rw [mul_left_comm,← r,Nat.sub_mul,one_mul,Nat.mul_add,mul_one]
    omega
  rw [← e]
  exact choose a b

theorem opposite (i : Fin n) (f : Fin n → Bool) :
    (index (fun j => !(f j)) i).val = ((index f i).val + n) % (n+n) := by
  suffices ∀ b : Bool, (pos (!b) i).val = ((pos b i).val + n) % (n+n) from this (f i)
  intro b
  cases b
  · exact (Nat.add_comm n i.val).trans (Nat.mod_eq_of_lt (show i.val+n < n+n by omega)).symm
  change i.val = (n+i.val+n) % (n+n)
  rw [show n+i.val+n = i.val + (n+n) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem conjugate (i : Fin n) (f : Fin n → Bool) (a : K) (fixed : a ^ (2^(n+n)) = a) :
    a ^ (2^(index (fun j => !(f j)) i).val) =
      (a^(2^n)) ^ (2^(index f i).val) := by
  rw [opposite,← pow_mul,← pow_add,add_comm n (index f i).val]
  let j := (index f i).val
  by_cases h : j+n < n+n
  · rw [Nat.mod_eq_of_lt h]
  have l : j < n+n := (index f i).isLt
  change a ^ (2^((j+n)%(n+n))) = a ^ (2^(j+n))
  rw [Nat.mod_eq_sub_mod (by omega : n+n ≤ j+n),Nat.mod_eq_of_lt (by omega)]
  conv => rhs; rw [show j+n = n+n+(j+n-(n+n)) by omega,pow_add,pow_mul,fixed]

end Pick

namespace Sequence
open Polynomial

variable [CharP K 2] {U J : Type} {n : ℕ}

structure Chart (s z : U → K) (x : U → K × K) : Prop where
  linear : ∃ p q : K[X], p.natDegree ≤ 1 ∧ q.natDegree ≤ 1 ∧
    ∀ u, (x u).1 = s u * p.eval (z u) ∧ (x u).2 = s u * q.eval (z u)

def Homogeneous (s z : U → K) (d : ℕ) (v : U → K) :=
  ∃ p : K[X], p.natDegree ≤ d ∧ ∀ u, v u = s u ^ d * p.eval (z u)

variable {s z : U → K} {x : U → K × K}

theorem multilinear (ch : Chart s z x) (l : List (Col K)) (I : List J) (d : J → ℕ)
    (v : U → J → Col K) (c : ∀ j, ∃ a b : Col K, ∀ u,
      v u j = (x u).1 ^ d j • a + (x u).2 ^ d j • b) :
    Homogeneous s z (I.map d).sum (fun u => D (I.map (v u) ++ l)) := by
  obtain ⟨p,q,hp,hq,he⟩ := ch.linear
  induction I generalizing l with
  | nil => exact ⟨C 1 * C (D l),by simp,fun u => by simp⟩
  | cons i I ih =>
    obtain ⟨a,b,e⟩ := c i
    obtain ⟨f,hf,vf⟩ := ih (a::l)
    obtain ⟨g,hg,vg⟩ := ih (b::l)
    dsimp only at vf vg
    let j := (I.map d).sum
    have deg {p f : K[X]} (r : p.natDegree ≤ 1) (l₀ : f.natDegree ≤ j) :
        (p ^ d i * f).natDegree ≤ d i + j := by
      refine natDegree_mul_le.trans (Nat.add_le_add ?_ l₀)
      rw [natDegree_pow]
      exact (Nat.mul_le_mul_left _ r).trans (by rw [mul_one])
    refine ⟨p ^ d i * f + q ^ d i * g,
      (natDegree_add_le _ _).trans (max_le (deg hp hf) (deg hq hg)),?_⟩
    intro u
    dsimp only
    rw [List.map_cons,List.map_cons,List.sum_cons,List.cons_append,e,JetFlags.add,
      scale,scale,← cycle,← cycle _ b,vf,vg,(he u).1,(he u).2,eval_add,eval_mul,
      eval_mul,eval_pow,eval_pow,pow_add,mul_pow,mul_pow]
    ring

omit [CharP K 2] in
theorem split_point (a : K) (x : K × K) (i : ℕ) :
    digit i (point a x) =
      x.1 ^ (2^i) • digit i (point a (1,0)) +
      x.2 ^ (2^i) • digit i (point a (0,1)) := by
  have v (j : ℕ) : powerCol i (point a x) j =
      x.1 ^ (2^i) * powerCol i (point a (1,0)) j +
      x.2 ^ (2^i) * powerCol i (point a (0,1)) j := by
    cases b : Step.odd j <;> simp [powerCol,point,b,mul_pow,mul_comm]
  funext j
  rw [digit,digit,digit]
  split
  · exact v (j+1)
  exact v j

/-- A determinant on either half with arbitrary additional columns.
The degree is the sum of the chosen binary digits, even if a flag
ends with a single row. -/
theorem half (ch : Chart s z x) (a : K) (f : Fin n → Bool)
    (g : Fin n → Bool) (y : U → K × K)
    (powers : ∀ i u, (y u).1^(2^(Pick.index g i).val) = (x u).1^(2^(Pick.index f i).val) ∧
      (y u).2^(2^(Pick.index g i).val) = (x u).2^(2^(Pick.index f i).val))
    (l : List (Col K)) (A : Module.End K (Col K)) :
    Homogeneous s z (Pick.count (Pick.first f)) (fun u =>
      D (((Pick.first g).map (points (point a (y u)))).map A ++ l)) := by
  have t := multilinear ch l (List.finRange n) (fun i => 2^(Pick.index f i).val)
    (fun u i => A (digit (Pick.index g i).val (point a (y u)))) (by
      intro i
      refine ⟨A (digit (Pick.index g i).val (point a (1,0))),
        A (digit (Pick.index g i).val (point a (0,1))),fun u => ?_⟩
      rw [split_point,(powers i u).1,(powers i u).2,map_add,map_smul,map_smul])
  simpa only [Pick.count,Pick.first,List.map_map,Function.comp_def,points] using t


omit [CharP K 2] in
theorem Homogeneous.product {m : ℕ} {g h : U → K} (p : Homogeneous s z m g)
    (r : Homogeneous s z n h) : Homogeneous s z (m+n) (fun u => g u * h u) := by
  obtain ⟨p,d,e⟩ := p
  obtain ⟨r,k,t⟩ := r
  refine ⟨p*r,natDegree_mul_le.trans (Nat.add_le_add d k),fun u => ?_⟩
  dsimp only
  rw [e,t,eval_mul,pow_add]
  ring

omit [CharP K 2] in
theorem Homogeneous.times {g : U → K} (p : Homogeneous s z n g) (c : K) :
    Homogeneous s z n (fun u => c * g u) := by
  obtain ⟨p,d,e⟩ := p
  refine ⟨C c*p,(natDegree_C_mul_le ..).trans d,fun u => ?_⟩
  dsimp only
  rw [e,eval_mul,eval_C,mul_left_comm]

def follow : Module.End K (Col K) where
  toFun := tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem paired (ch : Chart s z x) (a : K) (f g : Fin n → Bool) (y : U → K × K)
    (powers : ∀ i u, (y u).1^(2^(Pick.index g i).val) = (x u).1^(2^(Pick.index f i).val) ∧
      (y u).2^(2^(Pick.index g i).val) = (x u).2^(2^(Pick.index f i).val))
    (l r : List (Col K)) :
    Homogeneous s z (2*Pick.count (Pick.first f)) (fun u =>
      pairedLists ((Pick.first g).map (points (point a (y u))) ++ l)
        ((Pick.first g).map (points (point a (y u))) ++ r)) := by
  have t := half ch a f g y powers l LinearMap.id
  have d := half ch a f g y powers (r.map tail) follow
  rw [two_mul]
  simpa only [pairedLists,List.map_append,LinearMap.id_coe,List.map_id,
    show (⇑(follow (K:=K))) = tail from rfl] using t.product d

theorem at_zero (ch : Chart s z x) (a : K) (f : Fin n → Bool) (l r : List (Col K)) :
    Homogeneous s z (2*Pick.count (Pick.first f)) (fun u =>
      pairedLists ((Pick.first f).map (points (point a (x u))) ++ l)
        ((Pick.first f).map (points (point a (x u))) ++ r)) :=
  paired ch a f f x (fun _ _ => ⟨rfl,rfl⟩) l r

def conjugated (n : ℕ) (x : K × K) := (x.1 ^ (2^n),x.2 ^ (2^n))

theorem at_one (y : U → K × K) (ch : Chart s z (conjugated n ∘ y))
    (fixed : ∀ u, (y u).1^(2^(n+n)) = (y u).1 ∧ (y u).2^(2^(n+n)) = (y u).2)
    (a : K) (f : Fin n → Bool) (l r : List (Col K)) :
    Homogeneous s z (2*Pick.count (Pick.first f)) (fun u =>
      pairedLists ((Pick.second f).map (points (point a (y u))) ++ l)
        ((Pick.second f).map (points (point a (y u))) ++ r)) :=
  paired ch a f (fun i => !f i) y
    (fun i u => ⟨Pick.conjugate i f _ (fixed u).1,Pick.conjugate i f _ (fixed u).2⟩) l r

/-- A comparison that can be used inside any flag, before or after a
common linear transformation of the columns. -/
def Equivalent (l r : List (Col K)) (c : K) : Prop :=
  ∀ A : Module.End K (Col K), ∀ q, D (l.map A ++ q) = c * D (r.map A ++ q)

namespace Equivalent
variable {l r l' r' : List (Col K)} {c b : K}

omit [CharP K 2] in
theorem refl (l : List (Col K)) : Equivalent l l 1 := by
  intro A q
  rw [one_mul]

theorem of_perm (h : l.Perm r) : Equivalent l r 1 := by
  intro A q
  rw [one_mul]
  exact perm ((h.map A).append_right q)

omit [CharP K 2] in
theorem trans (h : Equivalent l r c) (k : Equivalent r l' b) : Equivalent l l' (c*b) := by
  intro A q
  rw [h,k,mul_assoc]

theorem join (h : Equivalent l r c) (k : Equivalent l' r' b) :
    Equivalent (l++l') (r++r') (c*b) := by
  intro A q
  rw [List.map_append,List.append_assoc,h,← List.append_assoc,
    perm (List.perm_append_comm.append_right q),List.append_assoc,k,
    ← List.append_assoc,perm (List.perm_append_comm.append_right q),
    List.map_append,mul_assoc]

omit [CharP K 2] in
theorem mapped (h : Equivalent l r c) (A : Module.End K (Col K)) :
    Equivalent (l.map A) (r.map A) c := by
  intro B q
  simp only [List.map_map]
  exact h (B.comp A) _

omit [CharP K 2] in
theorem left (h : Equivalent l r c) (q : List (Col K)) :
    D (l ++ q) = c * D (r ++ q) := by
  simpa only [LinearMap.id_coe,List.map_id] using h LinearMap.id q

theorem right (h : Equivalent l r c) (q : List (Col K)) :
    D (q ++ l) = c * D (q ++ r) := by
  rw [perm (List.perm_append_comm (l₁:=q)),h.left,
    perm (List.perm_append_comm (l₁:=r))]

theorem all (q : List J) (x y : J → List (Col K)) (d : J → K)
    (h : ∀ i, Equivalent (x i) (y i) (d i)) :
    Equivalent (q.flatMap x) (q.flatMap y) (weight q d) := by
  induction q with
  | nil => exact refl _
  | cons j q ih => exact (h j).join ih

theorem scaled {m : ℕ} (q : List (Fin m)) (v w : Col K) (x : K) (e : v = x • w) :
    Equivalent (q.map (points v)) (q.map (points w)) (x^Pick.count q) := by
  intro A r
  have d (i : Fin m) : A (points v i) = x^(2^i.val) • A (points w i) := by
    rw [← map_smul,e]
    apply congrArg A
    have b : powerCol i.val (x • w) = x^(2^i.val) • powerCol i.val w := by
      funext k; simp [powerCol,mul_pow]
    simp only [points,digit,b]
    split <;> rfl
  have w₀ : weight q (fun i => x^(2^i.val)) = x^Pick.count q := by
    induction q with
    | nil => simp [weight,Pick.count]
    | cons j q ih =>
      simp only [Pick.count,weight,List.map_cons,List.prod_cons,List.sum_cons,pow_add] at ih ⊢
      rw [ih]
  simp only [List.map_map,Function.comp_def,d]
  rw [← w₀]
  exact factor q _ _ r

theorem paired_eq (hl : Equivalent l r c) (hr : Equivalent l' r' b)
    (p : List (Col K)) :
    pairedLists (p++l) (p++l') = c*b*pairedLists (p++r) (p++r') := by
  unfold pairedLists
  rw [hl.right,List.map_append,List.map_append]
  have t := (hr.mapped follow).right (p.map tail)
  change D (_ ++ l'.map tail) = b * D (_ ++ r'.map tail) at t
  rw [t,mul_mul_mul_comm]

end Equivalent

omit [CharP K 2] in
theorem scale_point (a : K) (v : K × K) (c : K) : point a (c • v) = c • point a v := by
  funext i
  simp only [point,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  split <;> ring

omit [CharP K 2] in
theorem fixed_point {a : K} {v : K × K} {m : ℕ} (b : a^(2^m) = a)
    (h : v.1^(2^m) = v.1 ∧ v.2^(2^m) = v.2) : Fixed m (point a v) := by
  intro i
  rw [point,mul_pow,← pow_mul,mul_comm (i/2),pow_mul,b]
  split <;> simp only [h.1,h.2]

omit [CharP K 2] in
theorem other_vector {a : K} {v : K × K} (h : v ≠ 0) :
    ∃ y, Wedge (point a v) (point a y) = 1 := by
  by_cases t : v.1 = 0
  · have g : v.2 ≠ 0 := fun e => h (Prod.ext t e)
    exact ⟨(v.2⁻¹,0),by simp [Wedge,g]⟩
  exact ⟨(0,v.1⁻¹),by simp [Wedge,t]⟩


/-- The two residue vectors are specified in the order source,
image. This is exactly the rank-one factorization of the old letter. -/
def Adapted (a : K) (s : Step K) (x y : K × K) :=
  ∀ t, s.adj.apply a t = (y.1*t.2 + y.2*t.1) • x

theorem Adapted.comparison {a : K} {V : Step K} {u b : K × K} (ad : Adapted a V u b)
    (f : Fin n → Bool) (ne : a ≠ 0)
    (inj : Function.Injective (fun i : Fin (n+n) => node a i.val))
    (nb : b ≠ 0) (fixed : Fixed (n+n) (point a b))
    (form : V.Quaternion) (shape : V.Shape n)
    {l r : List (Col K)} {w v : K[X] → K} (hl : Factors l w) (hr : Factors r v)
    {P : K[X]} (norm : V.norm = P) (wl : w P ≠ 0) (wr : v P ≠ 0) :
    pairedLists ((Pick.first f).map (points (point a u)) ++ l)
      ((Pick.first f).map (points (point a u)) ++ r) =
    ratio (Pick.first f) (Pick.second f) a P w v *
      pairedLists ((Pick.second f).map (points (point a b)) ++ l.map V.run)
        ((Pick.second f).map (points (point a b)) ++ r.map V.run) := by
  obtain ⟨t,d⟩ := other_vector (a:=a) nb
  refine Sequence.comparison (Pick.distinct f) (Pick.all f) n (by omega) ne inj
    (point_simple _ _) (point_simple _ _) d fixed form shape ?_ ?_ hl hr norm wl wr
  · rw [Step.base,ad,mul_comm b.2 b.1,CharTwo.add_self_eq_zero,zero_smul]
    funext j; simp [point]
  simp only [Wedge,point_fst,point_snd] at d
  rw [Step.base,ad,d,one_smul]

/-- The two stationary thicknesses, and hence the two remaining
lists and all of their factors, may differ. -/
theorem opposite {a : K} (f : Fin n → Bool)
    (ne : a ≠ 0) (fixedA : a^(2^(n+n)) = a)
    (inj : Function.Injective (fun i : Fin (n+n) => node a i.val))
    {V : U → Step K} {y : U → K × K}
    (form : ∀ u, (V u).Quaternion) (shape : ∀ u, (V u).Shape n)
    (ad : ∀ u, Adapted a (V u) (x u) (y u)) (nz : ∀ u, y u ≠ 0)
    (ch : Chart s z (conjugated n ∘ y))
    (fixed : ∀ u, (y u).1^(2^(n+n)) = (y u).1 ∧ (y u).2^(2^(n+n)) = (y u).2)
    {l r : U → List (Col K)} {w v : K[X] → K} (hl : ∀ u, Factors (l u) w)
    (hr : ∀ u, Factors (r u) v)
    {P : K[X]} (norm : ∀ u, (V u).norm = P) (wl : w P ≠ 0) (wr : v P ≠ 0)
    {L R : List (Col K)} {B : U → K} {c d : K}
    (sl : ∀ u, Equivalent ((l u).map (V u).run) L (c * B u))
    (sr : ∀ u, Equivalent ((r u).map (V u).run) R (d * B u)) :
    ∃ p : K[X], p.natDegree ≤ 2*Pick.count (Pick.first f) ∧ ∀ u,
      pairedLists ((Pick.first f).map (points (point a (x u))) ++ l u)
        ((Pick.first f).map (points (point a (x u))) ++ r u) =
      B u ^ 2 * s u ^ (2*Pick.count (Pick.first f)) * p.eval (z u) := by
  let A := ratio (Pick.first f) (Pick.second f) a P w v
  obtain ⟨p,hp,e⟩ := (at_one y ch fixed a f L R).times (A*c*d)
  refine ⟨p,hp,fun u => ?_⟩
  rw [(ad u).comparison f ne inj (nz u) (fixed_point fixedA (fixed u)) (form u) (shape u)
    (hl u) (hr u) (norm u) wl wr,(sl u).paired_eq (sr u),mul_assoc (B u ^ 2),← e]
  dsimp only [A]
  ring


/-- Explicitly compute the effect of a changed walking matrix
on the selected columns at every other place. -/
theorem transport {m : ℕ} (I : List (Fin m)) (a : K) (p q : K × K)
    (V : Step K) (h : V.Quaternion) (c : K) (t : V.apply a p = c • q) :
    Equivalent ((I.map (points (point a p))).map V.run)
      (I.map (points (point a q))) (c^Pick.count I) := by
  have e : V.run ∘ points (m:=m) (point a p) = points (point a (V.apply a p)) := by
    funext i
    simp only [points,Function.comp_apply,h.digit,V.base]
  rw [List.map_map,e,t]
  exact Equivalent.scaled _ _ _ _ (scale_point _ _ _)

omit [CharP K 2] in
theorem affine (p q : K) : ∃ f : K[X], f.natDegree ≤ 1 ∧
    ∀ b x : K, b ≠ 0 → p*b + q*x = b * f.eval (x/b) := by
  refine ⟨C p + C q*X,(natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le ..).trans (by simp))),?_⟩
  intro b x hb
  rw [eval_add,eval_mul,eval_C,eval_C,eval_X]
  field_simp

omit [CharP K 2] in
theorem Chart.of_inverse {y : U → K × K} (L : Matrix (Fin 2) (Fin 2) K)
    (inv : ∀ u, x u = (L 0 0 * (y u).1 + L 0 1 * (y u).2,
      L 1 0 * (y u).1 + L 1 1 * (y u).2)) (nz : ∀ u, (y u).1 ≠ 0) :
    Chart (fun u => (y u).1) (fun u => (y u).2/(y u).1) x := by
  obtain ⟨p,l,a⟩ := affine (L 0 0) (L 0 1)
  obtain ⟨q,r,b⟩ := affine (L 1 0) (L 1 1)
  refine ⟨p,q,l,r,fun u => ?_⟩
  rw [inv]
  exact ⟨a _ _ (nz _),b _ _ (nz _)⟩

end Sequence
end FTQC.JetFlags
end
end
