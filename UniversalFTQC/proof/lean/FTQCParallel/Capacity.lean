module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-! State and channel complexity. Finite inequalities with explicit integer rounding.
All proof parameters are ordinary real amplitudes, including realified purifications. -/
@[expose] public section
noncomputable section
namespace Capacity
open scoped Classical BigOperators
open Finset

variable {I J X Y T R U V : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [Fintype T] [Fintype R] [Fintype U] [Fintype V]

def sq (f : I → ℝ) := ∑ i, f i ^ 2
theorem sq_pos (f : I → ℝ) : 0 ≤ sq f := sum_nonneg fun _ _ => sq_nonneg _

def coll (f g : X → Y) : ℝ := ∑ x, if f x = g x then (1:ℝ) else 0

def mass (v : X → Y → R → ℝ) : ℝ := ∑ x, ∑ y, sq (v x y)
def score (f : X → Y) (v : X → Y → R → ℝ) : ℝ :=
  ∑ r, (∑ x, v x (f x) r)^2
def prob (f : X → Y) (v : X → Y → R → ℝ) : ℝ :=
  score f v / ((Fintype.card X:ℝ) * mass v)

theorem mass_pos (v : X → Y → R → ℝ) : 0 ≤ mass v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_pos _

omit [Fintype Y] in
theorem score_bound (f : X → Y) (v : X → Y → R → ℝ) :
    score f v ≤ (∑ x, Real.sqrt (sq (v x (f x))))^2 := by
  let w := fun x => v x (f x)
  unfold score
  change (∑ r, (∑ x, w x r)^2) ≤ _
  simp only [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  have h := sum_mul_sq_le_sq_mul_sq univ (w y) (w x)
  change _ ≤ Real.sqrt (sq (w y)) * Real.sqrt (sq (w x))
  rw [← Real.sqrt_mul (sq_pos _)]
  exact Real.le_sqrt_of_sq_le h

theorem bounds (f : X → Y) (v : X → Y → R → ℝ) :
    0 ≤ prob f v ∧ prob f v ≤ 1 := by
  have ps : 0 ≤ score f v := sum_nonneg fun _ _ => sq_nonneg _
  have m := mass_pos v
  have p : 0 ≤ (Fintype.card X:ℝ) * mass v := by positivity
  refine ⟨div_nonneg ps p,?_⟩
  unfold prob
  rcases p.eq_or_lt with h|h
  · simp [← h]
  rw [div_le_iff₀ h, one_mul]
  apply (score_bound f v).trans
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ))
    (fun x => Real.sqrt (sq (v x (f x))))
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (sq_pos _)] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity))
  exact single_le_sum (f:=fun y => sq (v x y)) (fun _ _ => sq_pos _) (mem_univ (f x))

def freq (F : T → X → Y) (S : Finset T) (x : X) (y : Y) : ℝ :=
  ∑ i ∈ S, if F i x = y then (1:ℝ) else 0

omit [Fintype T] in
theorem energy (F : T → X → Y) (S : Finset T) :
    (∑ z : X × Y, freq F S z.1 z.2 ^ 2) = ∑ i ∈ S, ∑ j ∈ S, coll (F i) (F j) := by
  rw [Fintype.sum_prod_type]
  unfold freq coll
  simp only [pow_two, sum_mul, mul_sum]
  conv_rhs => enter [2,i]; rw [sum_comm]
  conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp [eq_comm]

omit [Fintype T] in
theorem aggregate (F : T → X → Y) (v : X → Y → R → ℝ) (S : Finset T) :
    (∑ i ∈ S, ∑ x, Real.sqrt (sq (v x (F i x))))^2 ≤
      (∑ i ∈ S, ∑ j ∈ S, coll (F i) (F j)) * mass v := by
  have e := sum_mul_sq_le_sq_mul_sq univ (fun z : X × Y => freq F S z.1 z.2)
    (fun z => Real.sqrt (sq (v z.1 z.2)))
  rw [energy] at e
  simp only [Fintype.sum_prod_type, Real.sq_sqrt (sq_pos _),freq,sum_mul] at e
  convert e using 2
  case e'_4 => simp only [mass,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp [ite_mul]

def tail (F : T → X → Y) (a B : ℝ) : Prop :=
  ∀ i, ((univ.filter fun j => a * Fintype.card X < coll (F i) (F j)).card : ℝ) ≤ B

theorem sumBound (S : Finset T) (f : T → ℝ) {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : ∀ i, f i ≤ b)
    (hc : ((univ.filter fun i => a < f i).card : ℝ) ≤ c) :
    ∑ i ∈ S, f i ≤ S.card * a + c * b := by
  let A := univ.filter fun i => a < f i
  calc
    _ ≤ ∑ i ∈ S, (a + if i ∈ A then b else 0) := by
      refine sum_le_sum fun i _ => ?_
      simp only [A, mem_filter,mem_univ,true_and]
      split
      · linarith [h i]
      · linarith
    _ = S.card * a + ((S ∩ A).card : ℝ) * b := by
      simp [sum_add_distrib,sum_ite_mem]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hc) hb)

theorem graph_bound [Nonempty X] (F : T → X → Y) (v : X → Y → R → ℝ)
    {a B : ℝ} (ha : 0 < a) (hb : 0 ≤ B) (h : tail F a B)
    (S : Finset T) (pass : ∀ i ∈ S, 2*a ≤ prob (F i) v) :
    (S.card:ℝ)*a ≤ B := by
  rcases S.eq_empty_or_nonempty with e | ⟨t,ht⟩
  · simpa [e]
  let n : ℝ := Fintype.card X
  let m := mass v
  have hn : 0 < n := by unfold n; positivity
  have hm : 0 < m := by
    rcases (mass_pos v).eq_or_lt with e|e
    · have y := pass t ht
      simp [prob,← e] at y
      linarith
    · exact e
  have hs : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨t,ht⟩
  have low : ((S.card:ℝ)*Real.sqrt (2*a*(n*m)))^2 ≤
      (∑ i ∈ S, ∑ x, Real.sqrt (sq (v x (F i x))))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => by positivity,?_⟩
    exact ((le_div_iff₀ (mul_pos hn hm)).mp (pass i hi)).trans (score_bound _ _)
  have high : (∑ i ∈ S, ∑ j ∈ S, coll (F i) (F j)) ≤
      (S.card:ℝ)*((S.card:ℝ)*(a*n) + B*n) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i _ => sumBound S _ (mul_pos ha hn).le hn.le (fun j => ?_) (h i)
    unfold coll
    apply le_trans (b:=∑ _ : X, (1:ℝ))
    · apply sum_le_sum; intros; split <;> norm_num
    simp [n]
  have y := low.trans ((aggregate F v S).trans (mul_le_mul_of_nonneg_right high hm.le))
  rw [mul_pow,Real.sq_sqrt (by positivity)] at y
  apply le_of_mul_le_mul_right _ (show 0 < (S.card:ℝ)*n*m by positivity)
  change _ ≤ _ * m at y
  linarith only [y]

/-! A leverage estimate by removing one coordinate function at a time. -/
omit [Fintype I] in
theorem leverage (s : Finset I) (f : I → T → ℝ) :
    ∃ L : T → ℝ, (∀ j, 0 ≤ L j) ∧ (∑ j, L j) ≤ s.card ∧
    ∀ c : I → ℝ, ∀ j, (∑ i ∈ s, c i * f i j)^2 ≤ L j * sq (fun z => ∑ i ∈ s, c i * f i z) := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨fun _ => 0,fun _ => le_rfl, by simp, by simp⟩
  | @insert i s hi ih =>
    by_cases zero : ∀ j, f i j = 0
    · obtain ⟨L,p,b,q⟩ := ih f
      refine ⟨L,p,b.trans ?_,fun c j => ?_⟩
      · simp [card_insert_of_notMem hi]
      simpa [sum_insert hi,zero] using q c j
    let w := f i
    let D := sq w
    have h : 0 < D := by
      obtain ⟨j,hj⟩ := not_forall.mp zero
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
    let b := fun t => (∑ x, w x * f t x) / D
    let r := fun t x => f t x - b t * w x
    have ortho (t) : ∑ x, w x * r t x = 0 := by
      simp only [r,mul_sub,sum_sub_distrib,mul_left_comm (w _) (b _),← mul_sum]
      simp_rw [← pow_two]
      change _ - (_ / D) * D = 0
      rw [div_mul_cancel₀ _ h.ne',sub_self]
    obtain ⟨L,p,cost,q⟩ := ih r
    refine ⟨fun j => L j + w j ^ 2 / D,fun j => add_nonneg (p _) (by positivity),?_,?_⟩
    · simp only [div_eq_mul_inv,sum_add_distrib,← sum_mul]
      rw [show (∑ j, w j^2) = D from rfl,mul_inv_cancel₀ h.ne',
        card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact add_le_add cost le_rfl
    intro c j
    let u := fun x => ∑ t ∈ s, c t * r t x
    let a := c i + ∑ t ∈ s, c t * b t
    have eq (x) : ∑ t ∈ insert i s, c t * f t x = u x + a*w x := by
      simp only [sum_insert hi,u,r,mul_sub,sum_sub_distrib,a,add_mul,sum_mul,mul_assoc,w]
      ring
    have z : ∑ x, w x * u x = 0 := by
      simp only [u,mul_sum]
      rw [sum_comm]
      exact sum_eq_zero fun t _ => by simp_rw [mul_left_comm (w _) (c t),← mul_sum,ortho,mul_zero]
    have en : sq (fun x => u x + a*w x) = sq u + a^2*D := by
      simp only [sq,D,add_sq,mul_pow,sum_add_distrib]
      have mid : ∑ x, 2*u x*(a*w x) = 0 := by
        convert congrArg (fun y : ℝ => 2*a*y) z using 1
        · rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        · ring
      rw [mid,add_zero,← mul_sum]
    simp_rw [eq]
    rw [en]
    have hl : u j ^ 2 ≤ L j * sq u := q c j
    apply le_of_mul_le_mul_left _ h
    have e' := mul_le_mul_of_nonneg_left hl (show 0 ≤ D by positivity)
    have e'' := mul_le_mul_of_nonneg_left hl (sq_nonneg (a*D))
    rw [← mul_assoc D (L j + _),mul_add D (L j) _,mul_div_cancel₀ _ h.ne']
    have diff := sq_nonneg (a*D*u j - w j*sq u)
    rcases (sq_pos u).eq_or_lt with h0|h0
    · have uz : u j = 0 := by rw [← h0,mul_zero] at hl; nlinarith
      rw [← h0,uz]
      nlinarith [mul_nonneg (p j) (sq_nonneg (a*D))]
    · apply le_of_mul_le_mul_right _ h0
      linarith only [diff, mul_le_mul_of_nonneg_right e' h0.le,
        e'']

/-! A fixed sequence of local supports. One parameter per local real matrix unit.
K w is the output for the list of matrix units w, with all sources, spectator
wires, and the final isometry fixed. No bound on the resulting entries or norm. -/
abbrev Vec (X Y R : Type) := X → Y → R → ℝ
abbrev Network (I J X Y R : Type) := (I → J) → Vec X Y R

def run (K : Network I J X Y R) (p : I → J → ℝ) : Vec X Y R :=
  fun x y r => ∑ w, (∏ i, p i (w i)) * K w x y r

def kernel (K : Network I J X Y R) (f : X → Y) (u : (I → J) × (I → J)) :=
  ∑ r, (∑ x, K u.1 x (f x) r) * (∑ x, K u.2 x (f x) r)

omit [Fintype Y] in
theorem expand (K : Network I J X Y R) (p : I → J → ℝ) (f : X → Y) :
    score f (run K p) =
    ∑ u : (I → J) × (I → J), (∏ i, p i (u.1 i) * p i (u.2 i)) * kernel K f u := by
  let a := fun w : I → J => ∏ i, p i (w i)
  let b := fun (w : I → J) r => ∑ x, K w x (f x) r
  have e (r) : ∑ x, run K p x (f x) r = ∑ w, a w * b w r := by
    unfold run a b; rw [sum_comm]; simp only [mul_sum]
  unfold score
  simp_rw [e]
  rw [Fintype.sum_prod_type]
  have h (u : (I → J) × (I → J)) : kernel K f u = ∑ r, b u.1 r * b u.2 r := rfl
  simp only [pow_two,prod_mul_distrib,h,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun _ _ => by unfold a; ring

def index {k : ℕ} (w : Fin k → I → J) (i : I) (j : J) : Fin (k+1) :=
  ⟨(univ.filter fun a => w a i = j).card,Nat.lt_succ_of_le (by simpa using
    (card_filter_le (univ : Finset (Fin k)) fun a => w a i = j))⟩

abbrev Hist (I J : Type) (k : ℕ) := (I → J → Fin (k+1)) × (I → J → Fin (k+1))
abbrev Choice (I J : Type) (k : ℕ) := Fin k → ((I → J) × (I → J))

def count {k : ℕ} (u : Choice I J k) : Hist I J k :=
  (index fun a => (u a).1, index fun a => (u a).2)

def mono {k : ℕ} (p : I → J → ℝ) (w : I → J → Fin (k+1)) :=
  ∏ i, ∏ j, p i j ^ (w i j).val

theorem gather {k : ℕ} (p : I → J → ℝ) (w : Fin k → I → J) :
    (∏ a, ∏ i, p i (w a i)) = mono p (index w) := by
  rw [prod_comm]
  apply prod_congr rfl
  intro i _
  rw [← prod_fiberwise univ (fun a => w a i)]
  apply prod_congr rfl
  intro j _
  simp only [index]
  rw [← prod_const]
  apply prod_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2]

def coeff {k : ℕ} (K : Network I J X Y R) (F : T → X → Y) (h : Hist I J k) (t : T) :=
  ∑ u : Choice I J k with count u = h, ∏ a, kernel K (F t) (u a)

omit [Fintype T] in
theorem power (K : Network I J X Y R) (F : T → X → Y) (p : I → J → ℝ) (k : ℕ) :
    ∃ c : Hist I J k → ℝ, ∀ t, prob (F t) (run K p)^k = ∑ h, c h * coeff K F h t := by
  let D := ((Fintype.card X:ℝ) * mass (run K p))^k
  refine ⟨fun h => (mono p h.1 * mono p h.2) * D⁻¹,?_⟩
  intro t
  rw [prob, div_pow, div_eq_mul_inv,expand]
  conv_lhs => lhs; rw [← Fintype.card_fin k,← card_univ,← prod_const]
  rw [Fintype.prod_sum (κ:=fun _ : Fin k => (I → J) × (I → J))]
  simp only [sum_mul]
  unfold coeff
  simp_rw [mul_sum]
  rw [← sum_fiberwise univ (count (I:=I) (J:=J) (k:=k))]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro u hu
  obtain rfl := (mem_filter.mp hu).2
  simp only [prod_mul_distrib,count,← gather]
  change _ * D⁻¹ = _
  ring

theorem dimension (k : ℕ) : Fintype.card (Hist I J k) =
    (k+1) ^ (2 * Fintype.card I * Fintype.card J) := by
  simp only [Hist,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [← pow_mul,← pow_two,← pow_mul]
  congr 1
  ring

def expense (K : Network I J X Y R) (F : T → X → Y) (a : ℝ) (t : T) :=
  ∃ p, a ≤ prob (F t) (run K p)

theorem high_power [Nonempty X] {a B : ℝ} (ha : 0 < a) (hb : 0 ≤ B)
    {F : T → X → Y} (h : tail F (a/4) B) (v : Vec X Y R) (k : ℕ) :
    sq (fun j => prob (F j) v ^ k) ≤
      Fintype.card T * ((a/2)^k)^2 + 4*B/a := by
  let f := fun j => (prob (F j) v ^ k)^2
  let A := univ.filter fun i => ((a/2)^k)^2 < f i
  have c : (A.card:ℝ) * (a/4) ≤ B := by
    refine graph_bound F v (by positivity) hb h A fun i hi => ?_
    have he := (mem_filter.mp hi).2
    by_contra! l
    have l' : prob (F i) v ≤ a/2 := by linarith
    exact he.not_ge (pow_le_pow_left₀ (pow_nonneg (bounds _ _).1 k)
      (pow_le_pow_left₀ (bounds _ _).1 l' _) _)
  have hs : (A.card:ℝ) ≤ 4*B/a := (le_div_iff₀ ha).mpr (by linarith)
  simpa only [card_univ,mul_one,sq,f] using sumBound univ f (by positivity : 0 ≤ ((a/2)^k)^2)
    (by norm_num : (0:ℝ) ≤ 1) (fun i => pow_le_one₀
      (pow_nonneg (bounds _ _).1 _) (pow_le_one₀ (bounds _ _).1 (bounds _ _).2)) hs

theorem continuous [Nonempty X] {a B : ℝ} (ha : 0 < a) (hb : 0 ≤ B)
    {F : T → X → Y} (h : tail F (a/4) B) (K : Network I J X Y R) (k : ℕ) :
    (((univ.filter (expense K F a)).card:ℝ) * (a^k)^2) ≤
    (((k+1) ^ (2 * Fintype.card I * Fintype.card J):ℕ):ℝ) *
      (Fintype.card T * ((a/2)^k)^2 + 4*B/a) := by
  obtain ⟨L,pos,bound,major⟩ := leverage univ (coeff (k:=k) K F)
  rw [card_univ,dimension] at bound
  let S := univ.filter (expense K F a)
  let Z := (Fintype.card T:ℝ) * ((a/2)^k)^2 + 4*B/a
  have hz : 0 ≤ Z := by unfold Z; positivity
  have point (t) (ht : t ∈ S) : (a^k)^2 ≤ L t * Z := by
    obtain ⟨p,hp⟩ := (mem_filter.mp ht).2
    obtain ⟨c,eq⟩ := power K F p k
    have m := major c t
    simp_rw [← eq] at m
    exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ ha.le hp k) _).trans
      (m.trans (mul_le_mul_of_nonneg_left (high_power ha hb h _ _) (pos _)))
  have b : ∑ t ∈ S, L t ≤ _ :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => pos i)).trans bound
  simpa only [sum_const,nsmul_eq_mul,← sum_mul] using
    (sum_le_sum point).trans (show ∑ t ∈ S, L t * Z ≤ _ by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right b hz)

def attainable (Ks : U → Network I J X Y R) (F : T → X → Y) (a : ℝ) :=
  univ.filter fun t => ∃ u, expense (Ks u) F a t

theorem menu [Nonempty X] {a B : ℝ} (ha : 0 < a) (hb : 0 ≤ B)
    {F : T → X → Y} (h : tail F (a/4) B) (Ks : U → Network I J X Y R) (k : ℕ) :
    ((attainable Ks F a).card:ℝ) * (a^k)^2 ≤
      ((Fintype.card U * (k+1) ^ (2 * Fintype.card I * Fintype.card J):ℕ):ℝ) *
        (Fintype.card T * ((a/2)^k)^2 + 4*B/a) := by
  let A := fun u => univ.filter (expense (Ks u) F a)
  have same : attainable Ks F a = univ.biUnion A := by ext; simp [attainable,A]
  rw [same]
  have b := sum_le_sum (s:=univ) fun u _ => continuous ha hb h (Ks u) k
  rw [← sum_mul,sum_const,nsmul_eq_mul,card_univ,← mul_assoc] at b
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans b
  exact_mod_cast card_biUnion_le (s:=univ) (t:=A)

/-- Finite form. With at most k bits for the architecture plus the histogram,
the mass of attainable targets is exponentially small. -/
theorem rare [Nonempty X] {a B : ℝ} (ha : 0 < a) (hb : 0 ≤ B)
    {F : T → X → Y} (h : tail F (a/4) B) (Ks : U → Network I J X Y R) (k : ℕ)
    (cap : Fintype.card U * (k+1) ^ (2 * Fintype.card I * Fintype.card J) ≤ 2^k)
    (small : 4*B ≤ (Fintype.card T:ℝ) * ((a/2)^k)^2 * a) :
    (attainable Ks F a).card * 2^k ≤ 2*Fintype.card T := by
  have c : (((Fintype.card U * (k+1) ^ (2 * Fintype.card I * Fintype.card J)):ℕ):ℝ) ≤ 2^k := by
    exact_mod_cast cap
  let z := (Fintype.card T:ℝ) * ((a/2)^k)^2
  have e := (menu ha hb h Ks k).trans (mul_le_mul c
    (add_le_add le_rfl ((div_le_iff₀ ha).mpr small)) (by positivity) (by positivity))
  rw [div_pow,div_pow] at e
  have j := mul_le_mul_of_nonneg_right e (show (0:ℝ) ≤ 2^k by positivity)
  have h' : ((attainable Ks F a).card:ℝ) * 2^k ≤ 2*Fintype.card T := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (a^k)^2 by positivity)
    calc
      _ = _ := (mul_right_comm _ _ _)
      _ ≤ _ := j
      _ = _ := by field_simp; ring
  exact_mod_cast h'

omit [Fintype I] in
theorem select_path (s : Finset I) (p : I → ℝ) (pos : ∀ i, 0 ≤ p i)
    (v : I → Vec X Y R) (f : X → Y) (a : ℝ)
    (live : 0 < ∑ i ∈ s, p i)
    (avg : a * (∑ i ∈ s, p i) ≤ ∑ i ∈ s, p i * prob f (v i)) :
    ∃ i ∈ s, 0 < p i ∧ a ≤ prob f (v i) := by
  by_contra! bad
  have w : ∃ i ∈ s, 0 < p i := by
    by_contra! no
    exact live.not_ge (sum_nonpos no)
  obtain ⟨i,hi,hp⟩ := w
  apply avg.not_gt
  rw [mul_sum]
  apply sum_lt_sum _ ⟨i,hi,by rw [mul_comm a]; exact mul_lt_mul_of_pos_left (bad i hi hp) hp⟩
  intro j hj
  rcases (pos j).eq_or_lt with z|z
  · simp [← z]
  rw [mul_comm a]
  exact mul_le_mul_of_nonneg_left (bad j hj z).le z.le

/-! Label tables. The size M is the block alphabet and q the number of addresses. -/
def agreements (f g : I → J) := (univ.filter fun i => f i = g i).card

theorem moment (f : I → J) (M : ℕ) :
    ∑ g : I → J, M ^ agreements f g ≤ (M + Fintype.card J)^Fintype.card I := by
  let w := fun i j => if f i = j then M else 1
  calc
    _ = ∑ g : I → J, ∏ i, w i (g i) := by
      apply sum_congr rfl; intro g _
      simp only [agreements,w,← prod_filter,prod_const]
    _ = ∏ i, ∑ j, w i j := (Fintype.prod_sum (κ:=fun _ : I => J) w).symm
    _ ≤ ∏ _ : I, (M + Fintype.card J) := by
      refine prod_le_prod fun i _ => ?_
      have y : ∑ j, w i j ≤ ∑ j : J, ((if f i = j then M else 0)+1) := by
        apply sum_le_sum; intro j _; unfold w; split <;> omega
      simpa [sum_add_distrib] using y
    _ = _ := by simp

def read (E : J → X → Y) (t : I → J) (x : I × X) := E (t x.1) x.2

def distant (E : J → X → Y) (a : ℝ) : Prop :=
  ∀ i j, i ≠ j → coll (E i) (E j) ≤ a * Fintype.card X

omit [Fintype J] [Fintype Y] in
theorem split_bound {E : J → X → Y} {a : ℝ} (ha : 0 ≤ a) (sep : distant E a)
    (f g : I → J) :
    coll (read E f) (read E g) ≤
      (a * Fintype.card I + agreements f g) * Fintype.card X := by
  have h : ∀ i, coll (E (f i)) (E (g i)) ≤
      (a + if f i = g i then 1 else 0) * (Fintype.card X:ℝ) := by
    intro i
    split
    next e =>
      simp only [e,coll,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
      nlinarith [mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) (Fintype.card X))]
    next e => simpa using sep _ _ e
  have hs := sum_le_sum (s:=univ) fun i _ => h i
  rw [← sum_mul,sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ] at hs
  simpa only [coll,Fintype.sum_prod_type,read,agreements,nsmul_eq_mul,mul_one,
    mul_comm (Fintype.card I:ℝ) a] using! hs

def listCost (I J : Type) [Fintype I] [Fintype J] (r : ℕ) : ℝ :=
  ((2 * Fintype.card J : ℕ):ℝ)^Fintype.card I / (Fintype.card J:ℝ)^r

omit [Fintype Y] in
theorem read_tail [Nonempty J] [Nonempty X] {E : J → X → Y} {a : ℝ} (ha : 0 ≤ a)
    (sep : distant E (a/8)) (r : ℕ) (hr : (r:ℝ) ≤ a * Fintype.card I/8 + 1) :
    tail (read (I:=I) E) (a/4) (listCost I J r) := by
  intro f
  let S := univ.filter fun g => a/4 * Fintype.card (I × X) < coll (read E f) (read E g)
  have near (g) (hg : g ∈ S) : r ≤ agreements f g := by
    have h := ((mem_filter.mp hg).2).trans_le (split_bound (by positivity) sep f g)
    rw [Fintype.card_prod,Nat.cast_mul,← mul_assoc] at h
    have hx := lt_of_mul_lt_mul_right h (by positivity)
    have j : (r:ℝ) < (agreements f g:ℝ) + 1 := by linarith
    have : r < agreements f g + 1 := by exact_mod_cast j
    omega
  unfold listCost
  rw [le_div_iff₀ (by positivity)]
  have count : S.card * (Fintype.card J)^r ≤ (2 * Fintype.card J)^Fintype.card I := by
    rw [← smul_eq_mul,← sum_const]
    have c := moment f (Fintype.card J)
    rw [← two_mul] at c
    apply le_trans _ c
    exact (sum_le_sum (fun i hi => Nat.pow_le_pow_right Fintype.card_pos (near i hi))).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
  exact_mod_cast count

theorem G [Nonempty J] [Nonempty X] [Nonempty I] {E : J → X → Y} {a : ℝ}
    (ha : 0 < a) (sep : distant E (a/8)) (r : ℕ)
    (hr : (r:ℝ) ≤ a * Fintype.card I/8 + 1) (v : Vec (I × X) Y R) :
    ((univ.filter fun t : I → J => a/2 ≤ prob (read E t) v).card:ℝ) * (a/4)
      ≤ listCost I J r := by
  refine graph_bound _ v (by positivity) (by unfold listCost; positivity)
    (read_tail ha.le sep r hr) _ ?_
  intro i hi
  linarith [(mem_filter.mp hi).2]

theorem H [Nonempty J] [Nonempty X] [Nonempty I] {A D : Type} [Fintype A] [Fintype D]
    {E : J → X → Y} {a : ℝ} (ha : 0 < a) (sep : distant E (a/8)) (r : ℕ)
    (hr : (r:ℝ) ≤ a * Fintype.card I/8 + 1) (Ks : U → Network A D (I × X) Y R) (k : ℕ)
    (cap : Fintype.card U * (k+1) ^ (2 * Fintype.card A * Fintype.card D) ≤ 2^k)
    (small : 4*listCost I J r ≤ (Fintype.card (I → J):ℝ) * ((a/2)^k)^2 * a) :
    (attainable Ks (read E) a).card * 2^k ≤ 2*Fintype.card (I → J) :=
  rare ha (by unfold listCost; positivity) (read_tail ha.le sep r hr) Ks k cap small

/-! Uniform rate from elementary integer inequalities. A test probability of 2^(-p)
is enough. H costs k bits for shape and power features. -/
def tol (p : ℕ) : ℝ := 1 / 2^p
def cutoff (q p : ℕ) := q / 2^(p+3) + 1

theorem cutoff_bound (p : ℕ) (q : ℕ) :
    (cutoff q p:ℝ) ≤ tol p * q/8 + 1 := by
  unfold cutoff tol
  push_cast
  have h : ((q / 2^(p+3) : ℕ):ℝ) * 2^(p+3) ≤ q := by exact_mod_cast Nat.div_mul_le_self q (2^(p+3))
  rw [pow_add (2:ℝ)] at h
  field_simp
  linarith

theorem budget [Nonempty J] {m k p : ℕ} (M : 2^m ≤ Fintype.card J)
    (enough : Fintype.card I + 2 + p + (p+1)*(2*k) ≤ m * cutoff (Fintype.card I) p) :
    4 * listCost I J (cutoff (Fintype.card I) p) ≤
      (Fintype.card (I → J):ℝ) * ((tol p/2)^k)^2 * tol p := by
  let q := Fintype.card I
  let n := Fintype.card J
  let r := cutoff q p
  have e : (2:ℝ)^(q+2+p+(p+1)*(2*k)) ≤ (n:ℝ)^r := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) enough).trans
      (by rw [pow_mul]; exact Nat.pow_le_pow_left M _)
  rw [Fintype.card_fun,listCost,tol,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  change 4 * ((2^q * (n:ℝ)^q) / (n:ℝ)^r) ≤ (n:ℝ)^q * _ * _
  have hp : 0 < (n:ℝ) := by unfold n; positivity
  rw [show (1:ℝ)/2^p/2 = 1/(2^(p+1)) by rw [pow_succ]; field_simp]
  simp only [div_pow,one_pow,← pow_mul]
  rw [pow_add,pow_add,pow_add,mul_comm 2 k,← mul_assoc (p+1) k 2] at e
  field_simp
  linarith

theorem listRate [Nonempty I] [Nonempty J] [Nonempty X] {m k p : ℕ}
    {E : J → X → Y} (sep : distant E (tol p/8))
    (M : 2^m ≤ Fintype.card J)
    (enough : Fintype.card I + 2 + p + (p+1)*(2*k) ≤ m * cutoff (Fintype.card I) p)
    (v : Vec (I × X) Y R) :
    (univ.filter fun t : I → J => tol p/2 ≤ prob (read E t) v).card * 2^(2*k)
      ≤ Fintype.card (I → J) := by
  have u : 0 < tol p := by unfold tol; positivity
  have e := G u sep _ (cutoff_bound p _) v
  have h := budget M enough
  have w : ((tol p/2)^k)^2 * (2:ℝ)^(2*k) ≤ 1 := by
    rw [mul_comm 2 k,pow_mul,← mul_pow,← mul_pow,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact pow_le_one₀ (by positivity)
      (pow_le_one₀ u.le (by unfold tol; exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))))
  have e' := mul_le_mul_of_nonneg_right (show _ ≤ _ from
    (le_trans (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 4)) h)) (show (0:ℝ) ≤ 2^(2*k) by positivity)
  suffices ((univ.filter fun t : I → J => tol p/2 ≤ prob (read E t) v).card:ℝ) * 2^(2*k)
      ≤ Fintype.card (I → J) by exact_mod_cast this
  apply le_of_mul_le_mul_right _ u
  linarith only [e',mul_le_mul_of_nonneg_left w
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (I → J))) u.le)]

theorem postRate [Nonempty I] [Nonempty J] [Nonempty X] {A D : Type} [Fintype A] [Fintype D]
    {m k p : ℕ} {E : J → X → Y} (sep : distant E (tol p/8))
    (M : 2^m ≤ Fintype.card J)
    (enough : Fintype.card I + 2 + p + (p+1)*(2*k) ≤ m * cutoff (Fintype.card I) p)
    (Ks : U → Network A D (I × X) Y R)
    (cap : Fintype.card U * (k+1) ^ (2 * Fintype.card A * Fintype.card D) ≤ 2^k) :
    (attainable Ks (read E) (tol p)).card * 2^k ≤ 2*Fintype.card (I → J) :=
  H (by unfold tol; positivity) sep _ (cutoff_bound _ _) Ks k cap (budget M enough)

/-! Actual alphabets. Simultaneous blocks have disjoint triples since all three
coordinate maps in each shift are injections. -/
abbrev Bit := ZMod 2
abbrev Bits (n : ℕ) := Fin n → Bit
abbrev Block (h b : ℕ) := Fin b → Equiv.Perm (Fin h)
abbrev Data (h : ℕ) := Bits h × Bits h

variable {h b s : ℕ}

def quad [NeZero h] (sh : Fin b ↪ Fin h) (W : Block h b) (x : Data h) (j : Fin h) :=
  ∑ i, x.1 (sh i+j) * x.2 (W i j)

theorem deriv [NeZero h] (sh : Fin b ↪ Fin h) (W : Block h b) (x : Data h)
    (i : Fin b) (j : Fin h) :
    quad sh W (x + (Pi.single (sh i+j) 1,0)) j =
      quad sh W x j + x.2 (W i j) := by
  have e (k : Fin b) : (x.1 + (Pi.single (sh i+j) 1 : Bits h)) (sh k+j) * x.2 (W k j) =
      x.1 (sh k+j) * x.2 (W k j) + if k=i then x.2 (W i j) else 0 := by
    by_cases y : k = i
    · subst k; simp [add_mul]
    have ne : sh k + j ≠ sh i + j := fun h => y (sh.injective (add_right_cancel h))
    simp [y,ne]
  simp only [quad,Prod.fst_add,Prod.snd_add,add_zero,e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem separate [NeZero h] (sh : Fin b ↪ Fin h) : distant (quad sh) (3/4) := by
  intro W V ne
  obtain ⟨i,di⟩ := Function.ne_iff.mp ne
  obtain ⟨j,dj⟩ := Function.ne_iff.mp (show ⇑(W i) ≠ ⇑(V i) from fun h => di (Equiv.ext (congrFun h)))
  let u : Data h := (Pi.single (sh i+j) 1,0)
  let v : Data h := (0,Pi.single (W i j) 1)
  let f := fun x => if quad sh W x = quad sh V x then (1:ℝ) else 0
  have both (y : Data h) (e : quad sh W y = quad sh V y)
      (e' : quad sh W (y+u) = quad sh V (y+u)) : y.2 (W i j) = y.2 (V i j) := by
    have z := congrFun e' j
    unfold u at z
    rw [deriv,deriv,e] at z
    exact add_left_cancel z
  have localB (x : Data h) : f x + f (x+u) + f (x+v) + f (x+v+u) ≤ 3 := by
    have bad : ¬(quad sh W x = quad sh V x ∧ quad sh W (x+u) = quad sh V (x+u) ∧
          quad sh W (x+v) = quad sh V (x+v) ∧ quad sh W (x+v+u) = quad sh V (x+v+u)) := by
      rintro ⟨r₀,r₁,r₂,r₃⟩
      have z := both (x+v) r₂ r₃
      have y := both x r₀ r₁
      simp [v,dj.symm,y] at z
    unfold f
    split_ifs <;> norm_num1
    exact (bad (by tauto)).elim
  have z := sum_le_sum (s:=univ) fun x _ => localB x
  have t (a : Data h) : ∑ x, f (x+a) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight a) f
  simp only [sum_add_distrib,add_assoc,t,sum_const,card_univ,nsmul_eq_mul] at z
  have y : ∑ x, f x ≤ 3/4 * (Fintype.card (Data h):ℝ) := by linarith
  refine le_trans (le_of_eq ?_) y
  exact sum_congr rfl fun x _ => by
    by_cases h₀ : quad sh W x = quad sh V x <;> simp [f,h₀]

def repeatBlock (s : ℕ) (E : J → X → Y) (w : J) (x : Fin s → X) (i : Fin s) := E w (x i)

omit [Fintype J] [Fintype Y] in
theorem amplify {E : J → X → Y} {a : ℝ} (sep : distant E a) (s : ℕ) :
    distant (repeatBlock s E) (a^s) := by
  intro i j ne
  let f := fun x => if E i x = E j x then (1:ℝ) else 0
  have e : coll (repeatBlock s E i) (repeatBlock s E j) = (coll (E i) (E j))^s := by
    have eq := Fintype.prod_sum (κ:=fun _ : Fin s => X) (fun _ x => f x)
    simp only [prod_const,card_univ,Fintype.card_fin] at eq
    unfold coll
    change _ = (∑ x, f x)^s
    rw [eq]
    refine sum_congr rfl fun x _ => ?_
    simp [f,prod_boole,funext_iff,repeatBlock]
  rw [e,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← mul_pow]
  exact pow_le_pow_left₀ (by unfold coll; apply sum_nonneg; intros; split <;> norm_num) (sep i j ne) _

theorem repeated [NeZero h] (sh : Fin b ↪ Fin h) (p : ℕ) :
    distant (repeatBlock (3*(p+3)) (quad sh)) (tol p/8) := by
  intro i j e
  refine (amplify (separate sh) (3*(p+3)) _ _ e).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [pow_mul]
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (3/4)^3) (by norm_num : (3/4:ℝ)^3 ≤ 1/2) (p+3)
  apply b.trans
  rw [div_pow,one_pow,pow_add,tol]
  norm_num
  field_simp
  exact le_rfl

/-- Include arbitrary borrowed inputs and the original target. The graph then
describes the Choi vector up to fixed relabelling and duplicate basis labels. -/
def extend (V : Type) [Add Y] (E : J → X → Y) (i : J) (x : X × Y × V) :=
  x.2.1 + E i x.1

omit [Fintype J] in
theorem extend_sep [AddLeftCancelSemigroup Y] {E : J → X → Y} {a : ℝ} (sep : distant E a) :
    distant (extend V E) a := by
  intro i j ne
  have h := mul_le_mul_of_nonneg_right (sep i j ne) (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Y × V)))
  rw [coll,Fintype.sum_prod_type]
  simp only [extend,add_right_inj,sum_const,card_univ,nsmul_eq_mul]
  rw [Fintype.card_prod (α:=X) (β:=Y × V),Nat.cast_mul,← mul_assoc]
  simpa only [coll,sum_mul,mul_comm (Fintype.card (Y × V):ℝ)] using! h

/-- Truth tables, the alphabet used at saturation. -/
def symbol (j : J) (_x : Unit) := j

omit [Fintype J] in
theorem distinct (p : ℕ) : distant (symbol (J:=J)) (tol p/8) := by
  intro i j ne
  simp [symbol,coll,ne,tol]
  positivity

/-- Convenience specialization to an even bank. -/
theorem blockBits (m b : ℕ) [NeZero m] :
    2^(Nat.log 2 m * m * b) ≤ Fintype.card (Block (2*m) b) := by
  simp only [Block,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin]
  rw [pow_mul,pow_mul,two_mul,← Nat.factorial_mul_ascFactorial]
  apply Nat.pow_le_pow_left
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact (Nat.pow_le_pow_left (le_trans (Nat.pow_log_le_self 2 (NeZero.ne m)) (Nat.le_succ m)) _).trans
    (Nat.pow_succ_le_ascFactorial _ _)

/- Greedy difference representation for arbitrary lookup tables. -/
omit [Fintype I] in
theorem splitData [AddCommGroup J] (s : Finset I) (space : 2 * s.card ≤ Fintype.card J)
    (D : I → J) :
    ∃ P Q : I → J, Set.InjOn P s ∧ Set.InjOn Q s ∧ ∀ i ∈ s, P i - Q i = D i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp,by simp⟩
  | @insert i s fresh ih =>
    rw [card_insert_of_notMem fresh] at space
    obtain ⟨P,Q,hp,hq,h⟩ := ih (by omega)
    have e : ((s.image Q) ∪ s.image (fun j => P j - D i)).card < (univ : Finset J).card := by
      apply lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      rw [card_univ]; omega
    obtain ⟨x,_,good⟩ := exists_mem_notMem_of_card_lt_card e
    simp only [mem_union,mem_image,not_or,not_exists,not_and] at good
    have extn (U : I → J) (u : J) (ok : Set.InjOn U s)
        (avoid : ∀ j ∈ s, U j ≠ u) :
        Set.InjOn (Function.update U i u) (↑(insert i s : Finset I)) := by
      intro a ha b hb eq
      simp only [mem_coe,mem_insert] at ha hb
      have ne (j) (hj : j ∈ s) : j ≠ i := fun z => fresh (z ▸ hj)
      rcases ha with rfl|ha <;> rcases hb with rfl|hb
      · rfl
      · simp [Function.update_of_ne (ne _ hb), (avoid _ hb).symm] at eq
      · simp [Function.update_of_ne (ne _ ha), avoid _ ha] at eq
      · simp only [Function.update_of_ne (ne _ ha),Function.update_of_ne (ne _ hb)] at eq
        exact ok ha hb eq
    have avoid (j) (hj : j ∈ s) : P j ≠ x + D i := by
      intro a
      exact good.2 j hj (by rw [a,add_sub_cancel_right])
    refine ⟨_,_,extn P _ hp avoid,extn Q _ hq good.1,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simp
    have ne : j ≠ i := fun z => fresh (z ▸ hj)
    simpa only [Function.update_of_ne ne] using h j hj

theorem twoBanks [AddCommGroup J] (space : 2 * Fintype.card I ≤ Fintype.card J)
    (D : I → J) :
    ∃ P Q : I ↪ J, ∀ i, P i - Q i = D i := by
  obtain ⟨P,Q,hp,hq,eq⟩ := splitData univ (by simpa) D
  exact ⟨⟨P, fun _ _ e => hp (mem_univ _) (mem_univ _) e⟩,
    ⟨Q,fun _ _ e => hq (mem_univ _) (mem_univ _) e⟩,fun i => eq i (mem_univ i)⟩

end Capacity
end

