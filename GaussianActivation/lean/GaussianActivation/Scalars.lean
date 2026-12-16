module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/- Scalar inequalities and finite iteration for the fixed helper. -/
@[expose] public section
noncomputable section
namespace GaussianActivation

def forward (k r : ℝ) := (1 - r) ^ 2 * (k + k*r/2) / 4
def reverseCost (k r : ℝ) := r ^ 2 * (k + k*r/2) / 4

theorem margin_identity (k r : ℝ) :
    k*r/2 - reverseCost k r - 2*r*forward k r =
      k*r^2/8 * (4-r-2*r^2) := by
  unfold forward reverseCost
  ring

theorem gain_margin {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (hu : r ≤ 1/2) :
    2*r*forward k r < k*r/2 - reverseCost k r := by
  apply sub_pos.mp
  rw [margin_identity]
  have hs : 0 < 4 - r - 2*r^2 := by
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hu)]
  exact mul_pos (by positivity) hs

theorem slack_exists {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (hu : r ≤ 1/2) :
    ∃ η : ℝ, 0 < η ∧ 2*r*(forward k r + η) < k*r/2 - reverseCost k r - η := by
  let η := (k*r/2 - reverseCost k r - 2*r*forward k r)/4
  have hm := gain_margin hk hr hu
  have he : 0 < η := div_pos (sub_pos.mpr hm) (by norm_num)
  refine ⟨η, he, ?_⟩
  have ht : 2*r*η ≤ η := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hu)]
  have hid : 4*η = k*r/2 - reverseCost k r - 2*r*forward k r := by
    unfold η
    ring
  linarith only [he, ht, hid]

/-- Uniform upper bound on the three unwanted forward and three reverse
    log squared-norm exponents at the last step. -/
theorem terminal_margins {a : ℝ} (ha : 0 < a) :
    let d := a/2
    let b := 7*a/4
    let D := b/4
    (-2*b-d ≤ -a/16) ∧ (a-b+d ≤ -a/16) ∧ (a-3*b ≤ -a/16) ∧
      (D-a ≤ -a/16) ∧ (D-d ≤ -a/16) ∧ (D+d-a ≤ -a/16) := by
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem strict_test {h f b : ℝ} (hh : 9/10 ≤ h)
    (hf : 0 ≤ f) (hu : f ≤ 11/10) (hb : 0 ≤ b) (hv : b ≤ 1/10) :
    f^2+b^2 < 2*h^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ h+9/10 by linarith),
    mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 11/10+f by linarith),
    mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 1/10+b by linarith)]

/-- Abstract finite iteration. The application must realize both closure
    arguments with physical blocks of the *same* pair of channels. -/
theorem reach_one (A : ℝ → Prop) (r : ℝ) (hr : 0 < r) (h : A r)
    (lower : ∀ x y : ℝ, 0 < y → y ≤ x → A x → A y)
    (step : ∀ x : ℝ, 0 < x → x ≤ 1/2 → A x → A (2*x)) :
    A 1 := by
  have chain : ∀ n : ℕ, A 1 ∨ A ((n+1 : ℝ)*r) := by
    intro n
    induction n with
    | zero => right; simpa using h
    | succ n ih =>
      rcases ih with done1 | prev
      · exact Or.inl done1
      let x : ℝ := (n+1 : ℝ)*r
      have hx : 0 < x := by unfold x; positivity
      by_cases ht : x ≤ 1/2
      · right
        refine lower (2*x) _ ?_ ?_ (step x hx ht prev)
        · positivity
        · rw [Nat.cast_succ]
          unfold x
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr.le]
      · left
        have half : A (1/2) := lower x _ (by norm_num) (le_of_lt (lt_of_not_ge ht)) prev
        have full := step _ (by norm_num : (0:ℝ) < 1/2) le_rfl half
        norm_num at full
        exact full
  obtain ⟨n, hn⟩ := exists_nat_gt (1/r)
  rcases chain n with done1 | hnA
  · exact done1
  · exact lower ((n+1 : ℝ)*r) 1 (by norm_num) (by linarith [(div_lt_iff₀ hr).mp hn]) hnA

end GaussianActivation

namespace GaussianActivation
open Filter
open scoped Topology

/-- The two real displacements are in units of half the position mean. -/
abbrev Point := ℝ × ℝ

def sq (v : Point) : ℝ := v.1^2 + v.2^2
def rot (v : Point) : Point := (v.2, -v.1)
def act (D v : Point) : Point := D.1 • v + D.2 • rot v
def aim (p : ℝ) : Point := (0,p)
def signal (p : ℝ) : Point := (2*p,0)
def sampleX (θ p : ℝ) : Point := (θ*p/2,p)
def sampleY (D : Point) (θ p : ℝ) : Point :=
  act D (aim p) + sampleX θ p - aim p
def transfer (θ p d : ℝ) : ℝ := (4 - 2*θ)*p^2 - d

inductive Leg
| main | leak | back | cross | cancel | displaced | last
deriving DecidableEq

open Leg

def forwardCap (θ B : ℝ) := θ^2*B/4
def reverseCap (θ B : ℝ) := (1-θ)^2*B/4

/-- Contribution of weighting the two words and of the grouped main channel. -/
def extra (a k weight : ℝ) : Leg → ℝ
  | main => 0
  | leak => weight
  | back => k-weight
  | cross => k
  | cancel => -a
  | displaced => weight
  | last => -weight-a

/-- Squared-norm exponents, before the common normalization. The unit of
    displacement squared is 1 / (1-z²), with z the Schmidt ratio. -/
def bare (z : ℝ) (x y g j : Point) (i : Leg) : ℝ :=
  let Y := z⁻¹ • y
  let J := z⁻¹ • j
  let A := sq (x-J) - sq x
  let A' := sq Y - sq (Y-g)
  match i with
  | main => 0
  | leak => A'
  | back => A
  | cross => A + A'
  | cancel => sq Y - sq x
  | displaced => sq Y - sq (x-g)
  | last => sq Y + A - sq (x+g-J)

/-- Logarithmic normalization for a single centered dyad. At θ = 0 it
    vanishes, including at finite squeezing. -/
def normal (z θ p : ℝ) := 2 / (1+z) * sq (sampleX θ p - aim p)

def cost (a k d θ p : ℝ) (s : ℝ × Point) (o : Point × Point) (i : Leg) : ℝ :=
  normal s.1 θ p + extra a k (transfer θ p d) i +
    bare s.1 (sampleX θ p + o.1) (sampleY s.2 θ p + o.2)
      (signal p) (act s.2 (signal p)) i

def target (a k d θ B : ℝ) : Leg → ℝ
  | main => forwardCap θ B
  | leak => forwardCap θ B - 2*B - d
  | back => forwardCap θ B + k - B + d
  | cross => forwardCap θ B + k - 3*B
  | cancel => reverseCap θ B - a
  | displaced => reverseCap θ B - d
  | last => reverseCap θ B + d - a

def edge : ℝ × Point := (1, 1,-1/2)

theorem table_identity (a k d θ p : ℝ) (i : Leg) :
    cost a k d θ p edge 0 i = target a k d θ (p^2) i := by
  cases i <;>
    simp [cost, normal, extra, transfer, bare, target, forwardCap, reverseCap,
      edge, sq, sampleX, sampleY, act, rot, signal, aim] <;> ring

theorem table_continuous (a k d θ p : ℝ) (i : Leg) :
    ContinuousAt (fun u : (ℝ × Point) × (Point × Point) =>
      cost a k d θ p u.1 u.2 i) (edge,0) := by
  have hz : edge.1 ≠ 0 := one_ne_zero
  have h₁ : 1 + edge.1 ≠ 0 := by norm_num [edge]
  cases i <;>
    simp only [cost, normal, bare, sq, sampleY, act, rot, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> fun_prop

/-- The offset neighborhood can be chosen after fixing the squeezing. -/
theorem table_eventually (a k d θ p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 edge, ∀ᶠ o in 𝓝 (0 : Point × Point),
      ∀ i, cost a k d θ p s o i < target a k d θ (p^2) i + ε := by
  have h (i : Leg) : ∀ᶠ u in 𝓝 (edge,(0 : Point × Point)),
      cost a k d θ p u.1 u.2 i < target a k d θ (p^2) i + ε :=
    (table_continuous a k d θ p i).eventually
      (gt_mem_nhds (by simp only [table_identity]; exact lt_add_of_pos_right _ hε))
  apply Eventually.curry_nhds (p := fun u =>
    ∀ i, cost a k d θ p u.1 u.2 i < target a k d θ (p^2) i + ε)
  filter_upwards [h main,h leak,h back,h cross,h cancel,h displaced,h last]
    with u hm hl hb hc hz hd ht i
  cases i <;> assumption

/-- A finite displacement, once z is fixed in the open unit interval. -/
def scale (z : ℝ) (n : ℕ) := Real.sqrt (n / (1-z^2))

lemma sq_gap {z : ℝ} (hz : 0 < z) (hu : z < 1) : 0 < 1-z^2 := by
  nlinarith

lemma scale_pos {z : ℝ} (hz : 0 < z) (hu : z < 1) {n : ℕ} (hn : 0 < n) :
    0 < scale z n := Real.sqrt_pos.mpr (div_pos (by positivity) (sq_gap hz hu))

lemma scale_cancel {z : ℝ} (hz : 0 < z) (hu : z < 1) (n : ℕ) :
    (1-z^2) * (scale z n)^2 = n := by
  have hg := sq_gap hz hu
  rw [scale, Real.sq_sqrt (by positivity)]
  exact mul_div_cancel₀ _ hg.ne'

def smallOffset (z : ℝ) (h : Point × Point) (n : ℕ) :=
  (scale z n)⁻¹ • h

theorem offsets_vanish {z : ℝ} (hz : 0 < z) (hu : z < 1) (h : Point × Point) :
    Tendsto (smallOffset z h) atTop (𝓝 0) := by
  have hs : Tendsto (scale z) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (sq_gap hz hu))
  unfold smallOffset
  simpa using hs.inv_tendsto_atTop.smul_const h

theorem offset_identity {z : ℝ} (hz : 0 < z) (hu : z < 1) {n : ℕ} (hn : 0 < n)
    (x u : Point) :
    scale z n • (x + (scale z n)⁻¹ • u) = scale z n • x + u := by
  rw [smul_add, smul_inv_smul₀ (scale_pos hz hu hn).ne']

def growth (n : ℕ) (r : ℝ) := Real.exp (n*r/2)
lemma growth_pos (n : ℕ) (r : ℝ) : 0 < growth n r := Real.exp_pos _

lemma growth_mono (n : ℕ) : Monotone (growth n) := by
  intro r s h
  unfold growth
  gcongr

@[simp] lemma growth_zero (n : ℕ) : growth n 0 = 1 := by simp [growth]
lemma growth_add (n : ℕ) (u v : ℝ) :
    growth n (u+v) = growth n u * growth n v := by
  rw [growth, growth, growth, ← Real.exp_add]
  congr 1
  ring

lemma growth_sq (n : ℕ) (r : ℝ) : growth n r ^ 2 = Real.exp (n*r) := by
  rw [growth, pow_two, ← Real.exp_add]
  congr 1
  ring

theorem growth_absorb {r s : ℝ} (h : r < s) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M * growth n r ≤ growth n s := by
  have ht : Tendsto (fun n : ℕ => growth n (s-r)) atTop atTop := by
    unfold growth
    exact Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h)).atTop_div_const
        (by norm_num : (0:ℝ) < 2))
  filter_upwards [ht.eventually (eventually_ge_atTop M)] with n hn
  calc
    _ ≤ growth n (s-r) * growth n r :=
      mul_le_mul_of_nonneg_right hn (growth_pos _ _).le
    _ = _ := by rw [← growth_add, sub_add_cancel]

lemma growth_neg (n : ℕ) (r : ℝ) : growth n (-r) = (growth n r)⁻¹ := by
  simp [growth, mul_neg, neg_div, Real.exp_neg]

lemma growth_small {r δ : ℝ} (h : r < 0) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, growth n r ≤ δ := by
  filter_upwards [growth_absorb h δ⁻¹] with n hp
  rw [growth_zero, inv_mul_le_iff₀ hd, mul_one] at hp
  exact hp

def mass : ℝ := Real.sqrt (5/4)
theorem mass_pos : 0 < mass := by unfold mass; positivity
theorem mass_sq : mass^2 = 5/4 := Real.sq_sqrt (by norm_num)

/-- Inverse local symplectic eigenvalue. This expression is continuous
    through zero position variance. -/
def thermal (w : ℝ) := Real.sqrt (w / (4*(w+mass)*(1+mass*w)))
def ratio (w : ℝ) := Real.sqrt ((1-thermal w)/(1+thermal w))
def alpha (z : ℝ) := (1+z^2)/(2*z)
def shiftD (w : ℝ) : Point :=
  (alpha (ratio w), -alpha (ratio w)/(2*(1+mass*w)))
def setting (w : ℝ) := (ratio w, shiftD w)

theorem thermal_range {w : ℝ} (hw : 0 < w) :
    0 < thermal w ∧ thermal w < 1 := by
  have hm := mass_pos
  have hden : 0 < 4*(w+mass)*(1+mass*w) := by positivity
  have hl : w/(4*(w+mass)*(1+mass*w)) < 1 := by
    rw [div_lt_iff₀ hden, one_mul]
    nlinarith [show 0 < mass * w^2 by positivity, show 0 < mass^2 * w by positivity]
  unfold thermal
  exact ⟨by positivity, by simpa using Real.sqrt_lt_sqrt (by positivity) hl⟩

theorem ratio_range {w : ℝ} (hw : 0 < w) :
    0 < ratio w ∧ ratio w < 1 := by
  obtain ⟨ht,hu⟩ := thermal_range hw
  have hb := sub_pos.mpr hu
  have hl : (1-thermal w)/(1+thermal w) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  unfold ratio
  exact ⟨by positivity, by simpa using Real.sqrt_lt_sqrt (by positivity) hl⟩

@[simp] theorem thermal_zero : thermal 0 = 0 := by simp [thermal]
@[simp] theorem ratio_zero : ratio 0 = 1 := by simp [ratio]
@[simp] theorem setting_zero : setting 0 = edge := by
  norm_num [setting, shiftD, alpha, edge]

theorem squeezing_limit : Tendsto setting (𝓝[>] 0) (𝓝 edge) := by
  have hm := mass_pos
  have ht : ContinuousAt thermal 0 := by
    unfold thermal
    fun_prop (disch := simp; positivity)
  have hr : ContinuousAt ratio 0 := by
    unfold ratio
    fun_prop (disch := simp)
  have hc : ContinuousAt setting 0 := by
    unfold setting shiftD alpha
    fun_prop (disch := simp)
  rw [← setting_zero]
  exact tendsto_nhdsWithin_of_tendsto_nhds hc

/-- Choose the same positive w for every finite list of later offsets.
    For each such list there is one common finite lower block length. -/
theorem choose_scale (a k d θ p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ {I : Type} [Finite I] (h : I → Point × Point),
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ j i,
        cost a k d θ p (setting w) (smallOffset (ratio w) (h j) n) i <
          target a k d θ (p^2) i + ε := by
  obtain ⟨w,hw,ho⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w)
    (squeezing_limit.eventually (table_eventually a k d θ p hε))).exists
  refine ⟨w,hw,?_⟩
  intro I _ h
  obtain ⟨hz,hu⟩ := ratio_range hw
  apply (eventually_gt_atTop 0).and
  rw [eventually_all]
  exact fun j => (offsets_vanish hz hu (h j)).eventually ho

/-- A cost ceiling for the first four and last three summands, plus a
    separate strict loss in the fourth summand for the transition. -/
theorem gain_ceilings {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (hu : r ≤ 1/2) :
    let T := target (k*r) k (k*r/2) (1-r) (k+k*r/2)
    let f := forward k r
    let g := reverseCost k r - k*r/2
    T main ≤ f ∧ T leak ≤ f ∧ T back ≤ f ∧ T cross ≤ f ∧ T cross < 0 ∧
    T cancel ≤ g ∧ T displaced ≤ g ∧ T last ≤ g := by
  have h : (1-r)^2 ≤ 1 := by nlinarith
  have hp : 0 < k+k*r/2 := by positivity
  have ht := mul_le_mul_of_nonneg_right h hp.le
  have he : 0 < k*r := mul_pos hk hr
  simp only [target, forwardCap, reverseCap, forward, reverseCost,
    sub_sub_cancel]
  exact ⟨le_rfl,by linarith,by linarith,by linarith,by linarith,by linarith,
    le_rfl,by linarith⟩

theorem end_ceilings {a : ℝ} (ha : 0 < a) :
    let T := target a a (a/2) 0 (7*a/4)
    T main = 0 ∧ ∀ i, i ≠ main → T i ≤ -a/16 := by
  dsimp only
  constructor
  · simp [target,forwardCap]
  intro i hi
  cases i <;> simp [target,forwardCap,reverseCap] at hi ⊢ <;> linarith

theorem normalized_step {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (hu : r ≤ 1/2) :
    ∃ η ε : ℝ, 0 < ε ∧
    let f := forward k r
    let g := reverseCost k r - k*r/2
    0 < f + η ∧ f + 2*ε < f + η ∧
    g + 2*ε < -(2*r*(f + η)) ∧
    target (k*r) k (k*r/2) (1-r) (k+k*r/2) cross + 2*ε < 0 := by
  obtain ⟨η,he,h⟩ := slack_exists hk hr hu
  obtain ⟨_,_,_,_,hc,_⟩ := gain_ceilings hk hr hu
  let c := target (k*r) k (k*r/2) (1-r) (k+k*r/2) cross
  let ε := min η (-c)/4
  have he' : 0 < ε := by
    have hh : 0 < -c := neg_pos.mpr hc
    unfold ε
    positivity
  have hl : 4*ε ≤ η := by unfold ε; linarith [min_le_left η (-c)]
  have hh : 4*ε ≤ -c := by unfold ε; linarith [min_le_right η (-c)]
  have hf : 0 ≤ forward k r := by unfold forward; positivity
  refine ⟨η, ε, he', add_pos_of_nonneg_of_pos hf he, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · change c + 2 * ε < 0
    linarith

end GaussianActivation
end
