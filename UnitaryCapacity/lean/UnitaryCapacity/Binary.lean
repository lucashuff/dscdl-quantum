module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Local comparisons for finite-dimensional quantum channels. -/
noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder
namespace UnitaryCapacity

/-- Positive order is preserved on the whole tensor space. -/
theorem kron_mono {I J : Type*} [Finite I] [Finite J]
    {A B : Matrix I I ℝ} {C D : Matrix J J ℝ}
    (ha : A.PosSemidef) (hc : C.PosSemidef)
    (hab : A ≤ B) (hcd : C ≤ D) :
    A ⊗ₖ C ≤ B ⊗ₖ D := by
  have hb := (ha.nonneg.trans hab).posSemidef
  rw [Matrix.le_iff]
  have h : B ⊗ₖ D - A ⊗ₖ C = (B - A) ⊗ₖ C + B ⊗ₖ (D - C) := by
    ext
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  rw [h]
  exact ((Matrix.le_iff.mp hab).kronecker hc).add (hb.kronecker (Matrix.le_iff.mp hcd))

namespace Binary
def z : ℝ := 59666 / 100000
def v : ℝ := 84737 / 100000
def a : ℝ := 13128 / 100000
def b : ℝ := 13549 / 100000
def d : ℝ := 261 / 1000
def e : ℝ := 7599 / 100000
def k : ℝ := 57304 / 100000
def q := v ^ 2
def u := v * z
def c := k^2 + 2*k
def w := z^2 + e
def L := u^2 - a
def M := u - v*b
def F := (1-q)*u^2 + q*e

theorem gram_margin : 0 < a*d - b^2 := by norm_num [a,d,b]
theorem shift_margin : 0 < L * (1 - q*d + c*(1-q)) - M^2 := by
  norm_num [L,M,c,k,u,q,a,b,d,v,z]
theorem bias_margin : k^2 * (1+u) < 1-u := by norm_num [k,u,v,z]
theorem fourth_margin : q*e < c*(1-q)*a := by norm_num [q,e,v,c,k,a]
theorem block_margin : z^2 * (a+d) < 125 * (a*d-b^2)*e := by
  norm_num [z,a,d,b,e]
theorem k_pos : 0 < k := by norm_num [k]
theorem c_pos : 0 < c := by norm_num [c,k]
theorem v_pos : 0 < v := by norm_num [v]
theorem v_lt : v < 1 := by norm_num [v]
theorem u_pos : 0 < u := by norm_num [u,v,z]
theorem u_lt : u < 1 := by norm_num [u,v,z]

/-- Remainder after removing the linear Fourier component of a flip. -/
def rem (x y : ℝ) := ((x-y)/2)^2 * (x+2*y) / y^2

theorem rem_id {x y : ℝ} (hy : 0 < y) :
    (x^3/y^2 - x)/4 = (x-y)/2 + rem x y := by
  unfold rem
  field_simp
  ring

theorem rem_bound {x y r : ℝ} (hy : 0 < y) (hr : 0 ≤ r) (h : r*y ≤ x) :
    (r^2 + 2*r) * ((x-y)/2)^2 ≤ x * rem x y := by
  unfold rem
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < y^2)]
  have hp := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ x + r*y + 2*y by linarith [mul_nonneg hr hy.le])
  linear_combination ((x-y)/2)^2 * hp

/-- Weighted AM-GM with signed first Fourier coefficients on two different copies. -/
theorem rem_polarized {x y X Y r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hX : 0 < X) (hY : 0 < Y) (hr : 0 ≤ r) (h : r*y ≤ x) (H : r*Y ≤ X) :
    2*(r^2+2*r)*((x-y)/2)*((X-Y)/2) ≤ rem x y*X + x*rem X Y := by
  apply le_of_mul_le_mul_left _ (show 0 < x*X by positivity)
  have hs := mul_nonneg (show 0 ≤ r^2 + 2*r by positivity)
    (sq_nonneg (((x-y)/2)*X-((X-Y)/2)*x))
  linear_combination X^2 * rem_bound hy hr h + x^2 * rem_bound hY hr H + hs

/-! All numbers below are exact. We parametrize by β; the affine parameter is
(β²−q)/(1−q). The sum of the four entries for fixed input signs is not in
general one. The two input marginals are uniform before conditioning. -/

def sign : Bool → ℝ
  | false => 1
  | true => -1

theorem sign_sq (x : Bool) : sign x ^ 2 = 1 := by cases x <;> norm_num [sign]

def time (β : ℝ) := (β^2 - q) / (1-q)
def A (t : ℝ) := a + L*t
def B (t : ℝ) := v*b + M*t
def D (t : ℝ) := q*d + (1-q*d)*t
def W (t : ℝ) := u^2 + q*e*(1-t)

theorem gap_pos : 0 < 1-q := by norm_num [q,v]
theorem time_start : time v = 0 := by simp [time,q]
theorem time_end : time 1 = 1 := by
  simp [time, gap_pos.ne']

theorem time_mem {β : ℝ} (hβ : β ∈ Set.Icc v 1) : time β ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := hβ
  constructor
  · exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ v_pos.le h₁ 2)) gap_pos.le
  · rw [time, div_le_iff₀ gap_pos, one_mul]
    nlinarith [v_pos]

/-- The four-character pairing in mean and rescaled first coefficient coordinates. -/
def pair (t x r s X R S : ℝ) :=
  r*R + A t*(x*r)*(X*R) + u*((x*s)*R + r*(X*S)) +
  B t*((x*r)*S + s*(X*R)) + D t*s*S + W t*(x*s)*(X*S)

/-- The probability after division by the two uniform input weights.
The input weight convention is p(x)=f(x)/2 per coordinate. -/
def law (β : ℝ) (x y X Y : Bool) :=
  pair (time β) (sign x) 1 (sign y/β) (sign X) 1 (sign Y/β) / 4

theorem law_start (x y X Y : Bool) :
    law v x y X Y = (1 + a*sign x*sign X + z*(sign x*sign y + sign X*sign Y) +
      b*(sign x*sign Y + sign y*sign X) + d*sign y*sign Y +
      w*(sign x*sign y)*(sign X*sign Y))/4 := by
  rw [law, time_start]
  unfold pair A B D W w q u
  have := v_pos
  field_simp
  ring

theorem law_end (x y X Y : Bool) :
    law 1 x y X Y = if y = Y then
      (1+u*sign x*sign y)*(1+u*sign X*sign y)/2 else 0 := by
  rw [law, time_end]
  unfold pair A B D W L M
  cases y <;> cases Y <;> simp [sign] <;> ring

/- Direct homogeneous quartic certificate. Substitute β = (v+t)/(1+t).
The terminal point is handled separately. -/
set_option maxHeartbeats 1800000 in
private theorem polynomial_nonneg (x y X Y : Bool) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ law ((v+t)/(1+t)) x y X Y := by
  have hv := v_pos
  unfold law pair A B D W time L M
  apply div_nonneg _ (by norm_num)
  have hg := gap_pos
  field_simp
  have signs (s : Bool) : sign s = 1 ∨ sign s = -1 := by cases s <;> simp [sign]
  rcases signs x with hx | hx <;> rcases signs y with hy | hy <;>
    rcases signs X with hX | hX <;> rcases signs Y with hY | hY <;>
    rw [hx,hy,hX,hY] <;> norm_num [q,u,v,a,b,d,e,z] <;> ring_nf <;>
    first | positivity | linarith only [ht, sq_nonneg t, pow_nonneg ht 3, pow_nonneg ht 4]

theorem effect_pos {β : ℝ} (hb : β ∈ Set.Icc v 1) (x y : Bool) :
    0 < 1 + β*u*sign x*sign y := by
  have hv := v_pos.trans_le hb.1
  have hu := mul_le_of_le_one_left u_pos.le hb.2
  have ht := mul_pos hv u_pos
  cases x <;> cases y <;> simp [sign] <;> linarith [u_lt]

theorem law_nonneg {β : ℝ} (hb : β ∈ Set.Icc v 1) (x y X Y : Bool) :
    0 ≤ law β x y X Y := by
  rcases hb.2.eq_or_lt with rfl | lt
  · rw [law_end]
    split
    · exact div_nonneg (mul_nonneg (by simpa using (effect_pos hb x y).le)
        (by simpa using (effect_pos hb X y).le)) (by norm_num)
    · exact le_rfl
  have hm : 0 < 1-β := by linarith
  let t := (β-v)/(1-β)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hb.1) hm.le
  have id : (v+t)/(1+t) = β := by
    rw [div_eq_iff (by positivity : 1+t ≠ 0)]
    dsimp [t]
    field_simp
    ring
  exact id ▸ polynomial_nonneg x y X Y ht

variable {ι : Type*} [Finite ι]

theorem psd_weight (f : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.of fun i j => t * f i * f j).PosSemidef := by
  convert (Matrix.posSemidef_vecMulVec_self_star f).smul ht using 1
  ext
  simp [Matrix.vecMulVec, mul_assoc]

theorem psd_start (x y : ι → Bool) :
    (Matrix.of fun i j => law v (x i) (y i) (x j) (y j)).PosSemidef := by
  have ha : 0 < a := by norm_num [a]
  have he : 0 < e := by norm_num [e]
  have hm := gram_margin
  convert (((psd_weight (fun i => 1+z*sign (x i)*sign (y i))
    (show (0:ℝ) ≤ 1/4 by norm_num)).add
    (psd_weight (fun i => sign (x i)*sign (y i)) (show 0 ≤ e/4 by positivity))).add
    (psd_weight (fun i => a*sign (x i)+b*sign (y i))
      (show 0 ≤ 1/(4*a) by positivity))).add
    (psd_weight (fun i => sign (y i)) (show 0 ≤ (a*d-b^2)/(4*a) by positivity)) using 1
  ext
  simp only [Matrix.add_apply, Matrix.of_apply, law_start, w]
  field_simp
  ring

theorem psd_end (x y : ι → Bool) :
    (Matrix.of fun i j => law 1 (x i) (y i) (x j) (y j)).PosSemidef := by
  have h : (0:ℝ) ≤ 1/4 := by norm_num
  convert (psd_weight (fun i => 1+u*sign (x i)*sign (y i)) h).add
    (psd_weight (fun i => sign (y i)+u*sign (x i)) h) using 1
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply, law_end]
  cases y i <;> cases y j <;> simp [sign] <;> ring

theorem psd_prod {α : Type*} (s : Finset α) (g : α → ι → ι → ℝ)
    (h : ∀ t ∈ s, (Matrix.of (g t)).PosSemidef) :
    (Matrix.of fun i j => ∏ t ∈ s, g t i j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (psd_weight (fun _ : ι => (1:ℝ)) (show (0:ℝ) ≤ 1 by norm_num))
  | @insert t s ht ih =>
    have hx := (h t (by simp)).hadamard (ih (fun j hj => h j (mem_insert_of_mem hj)))
    convert hx using 1
    ext
    simp [Finset.prod_insert ht]

omit [Finite ι] in
theorem psd_total [Fintype ι] {K : Matrix ι ι ℝ} (h : K.PosSemidef) :
    0 ≤ ∑ i, ∑ j, K i j := by
  simpa [Matrix.mulVec, dotProduct] using h.dotProduct_mulVec_nonneg (fun _ => 1)


section Shift
def weight (α δ β : ℝ) := (Real.sqrt (α + β*δ))⁻¹

theorem bias_bounds {α δ β : ℝ} (hp : 0 < α) (hd : |δ| ≤ u*α)
    (hb : β ∈ Set.Icc v 1) :
    0 < α + β*δ ∧ 0 < α + β*(-δ) ∧ k^2 * (α + β*δ) ≤ α + β*(-δ) := by
  have hβ := v_pos.trans_le hb.1
  have hf : |β*δ| ≤ u*α := by
    rw [abs_mul, abs_of_pos hβ]
    exact (mul_le_of_le_one_left (abs_nonneg δ) hb.2).trans hd
  obtain ⟨h₁,h₂⟩ := abs_le.mp hf
  have ha := mul_lt_mul_of_pos_right u_lt hp
  refine ⟨by linarith, by linarith, ?_⟩
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg k)
  linarith [mul_lt_mul_of_pos_right bias_margin hp]

theorem weight_pos {α δ β : ℝ} (hp : 0 < α) (hd : |δ| ≤ u*α)
    (hb : β ∈ Set.Icc v 1) : 0 < weight α δ β :=
  inv_pos.mpr (Real.sqrt_pos.mpr (bias_bounds hp hd hb).1)

theorem weight_ratio {α δ β : ℝ} (hp : 0 < α) (hd : |δ| ≤ u*α)
    (hb : β ∈ Set.Icc v 1) : k * weight α (-δ) β ≤ weight α δ β := by
  obtain ⟨hx,hy,hk⟩ := bias_bounds hp hd hb
  have hX := Real.sqrt_pos.mpr hx
  have hY := Real.sqrt_pos.mpr hy
  unfold weight
  rw [← div_eq_mul_inv, div_le_iff₀ hY, inv_mul_eq_div, le_div_iff₀ hX]
  exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]; exact hk) hY.le

theorem weight_deriv {α δ β : ℝ} (hp : 0 < α) (hd : |δ| ≤ u*α)
    (hb : β ∈ Set.Icc v 1) :
    HasDerivAt (weight α δ)
      (((weight α δ β - weight α (-δ) β)/2 + rem (weight α δ β) (weight α (-δ) β))/β) β := by
  obtain ⟨hx,hy,_⟩ := bias_bounds hp hd hb
  have hX := Real.sqrt_pos.mpr hx
  have hY := Real.sqrt_pos.mpr hy
  have hβ := v_pos.trans_le hb.1
  have hd₁ : HasDerivAt (fun b => α+b*δ) δ β := by
    simpa using (((hasDerivAt_id' β).mul_const δ).const_add α)
  have hw : 0 < weight α (-δ) β := inv_pos.mpr hY
  rw [← rem_id (x := weight α δ β) hw]
  convert! ((hd₁.sqrt hx.ne').inv hX.ne') using 1
  unfold weight
  simp only [mul_neg] at hY hy ⊢
  field_simp
  linarith only [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]

def av (f : Bool → ℝ) := (f false + f true)/2
def dif (f : Bool → ℝ) := (f false - f true)/2
def response (α δ β : ℝ) (y : Bool) := weight α (δ*sign y) β
def residual (f : Bool → ℝ) (y : Bool) := rem (f y) (f (!y))

theorem response_deriv {α δ β : ℝ} (hp : 0 < α) (hd : |δ| ≤ u*α)
    (hb : β ∈ Set.Icc v 1) :
    HasDerivAt (fun b => av (response α δ b))
      (av (residual (response α δ β))/β) β ∧
    HasDerivAt (fun b => dif (response α δ b)/b)
      (dif (residual (response α δ β))/β^2) β := by
  have hβ := v_pos.trans_le hb.1
  have h₁ := weight_deriv hp hd hb
  have h₂ := weight_deriv hp (show |-δ| ≤ u*α by simpa using hd) hb
  rw [neg_neg] at h₂
  simp only [av, dif, residual, response, sign, Bool.not_false, Bool.not_true, mul_one, mul_neg]
  constructor
  · convert (h₁.add h₂).div_const 2 using 1
    ring
  · convert ((h₁.sub h₂).div_const 2).div (hasDerivAt_id' β) hβ.ne' using 1
    simp only [Pi.sub_apply]
    field_simp
    ring

def raw (x r s X R S : ℝ) :=
  L*(x*r)*(X*R)+M*((x*r)*S+s*(X*R))+(1-q*d)*s*S-q*e*(x*s)*(X*S)

def tilt (t x r s X R S : ℝ) :=
  raw x r s X R S + c*(1-q)*(1 + A t*x*X)*s*S

def speed (β : ℝ) := 2*β/(1-q)

theorem speed_pos {β : ℝ} (hb : β ∈ Set.Icc v 1) : 0 < speed β :=
  div_pos (mul_pos (by norm_num) (v_pos.trans_le hb.1)) gap_pos

theorem psd_tilt {t : ℝ} (ht : 0 ≤ t) (x r s : ι → ℝ) :
    (Matrix.of fun i j => tilt t (x i) (r i) (s i) (x j) (r j) (s j)).PosSemidef := by
  have hl : 0 < L := by norm_num [L,a,u,v,z]
  have hh : 0 ≤ c*(1-q)*A t - q*e := by
    have hc := mul_pos c_pos gap_pos
    unfold A
    linarith [fourth_margin, mul_nonneg hc.le (mul_nonneg hl.le ht)]
  have hm := shift_margin
  convert ((psd_weight (fun i => L*x i*r i + M*s i)
    (show 0 ≤ 1/L by positivity)).add
    (psd_weight s (show 0 ≤ (L*(1-q*d+c*(1-q))-M^2)/L by positivity))).add
    (psd_weight (fun i => x i*s i) hh) using 1
  ext
  simp only [Matrix.add_apply, Matrix.of_apply, tilt, raw]
  field_simp
  ring

theorem pair_sum (β : ℝ) (x X : Bool) (f g : Bool → ℝ) :
    pair (time β) (sign x) (av f) (dif f/β) (sign X) (av g) (dif g/β) =
      ∑ y, ∑ Y, law β x y X Y * (f y*g Y) := by
  simp only [Fintype.sum_bool, av, dif, sign, law, pair]
  ring

theorem pair_deriv {β x X r' s' R' S' : ℝ} {r s R S : ℝ → ℝ}
    (hr : HasDerivAt r r' β) (hs : HasDerivAt s s' β)
    (hR : HasDerivAt R R' β) (hS : HasDerivAt S S' β) :
    HasDerivAt (fun t => pair (time t) x (r t) (s t) X (R t) (S t))
    (speed β * raw x (r β) (s β) X (R β) (S β) +
      pair (time β) x r' s' X (R β) (S β) +
      pair (time β) x (r β) (s β) X R' S') β := by
  have h : HasDerivAt time (speed β) β := by
    unfold time speed
    simpa using ((((hasDerivAt_id' β).pow 2).sub_const q).div_const (1-q))
  have hA := (h.const_mul L).const_add a
  have hB := (h.const_mul M).const_add (v*b)
  have hD := (h.const_mul (1-q*d)).const_add (q*d)
  have hW := ((h.const_sub 1).const_mul (q*e)).const_add (u^2)
  have h₁ := (hr.mul hR).add ((hA.mul (hr.const_mul x)).mul (hR.const_mul X))
  have h₂ := h₁.add ((((hs.const_mul x).mul hR).add (hr.mul (hS.const_mul X))).const_mul u)
  have h₃ := h₂.add (hB.mul (((hr.const_mul x).mul hS).add (hs.mul (hR.const_mul X))))
  have h₄ := h₃.add ((hD.mul hs).mul hS)
  convert! h₄.add ((hW.mul (hs.const_mul x)).mul (hS.const_mul X)) using 1
  simp only [Pi.mul_apply,Pi.add_apply,pair,raw,A,B,D,W]
  ring

theorem residual_two {β α δ α' δ' : ℝ} (ha : 0 < α) (hd : |δ| ≤ u*α)
    (ha' : 0 < α') (hd' : |δ'| ≤ u*α') (hb : β ∈ Set.Icc v 1) (y Y : Bool) :
    let f := response α δ β
    let g := response α' δ' β
    2*c*dif f*dif g ≤ residual f y*g Y + f y*residual g Y := by
  have facts {a b : ℝ} (ha : 0 < a) (hd : |b| ≤ u*a) (s : Bool) :
      0 < response a b β s ∧ k*response a b β (!s) ≤ response a b β s := by
    cases s <;> simp only [response, sign, Bool.not_true, Bool.not_false, mul_one, mul_neg]
    · exact ⟨weight_pos ha hd hb, weight_ratio ha hd hb⟩
    · have he : |-b| ≤ u*a := by simpa using hd
      exact ⟨weight_pos ha he hb, by simpa using weight_ratio ha he hb⟩
  let f := response α δ β
  let g := response α' δ' β
  have h (p : Bool → ℝ) (i : Bool) : ((p i-p (!i))/2)^2 = dif p ^ 2 := by
    cases i <;> simp [dif]
    ring
  have h1 := rem_bound (facts ha hd (!y)).1 k_pos.le (facts ha hd y).2
  have h2 := rem_bound (facts ha' hd' (!Y)).1 k_pos.le (facts ha' hd' Y).2
  rw [h] at h1 h2
  change 2*c*dif f*dif g ≤ rem (f y) (f (!y))*g Y + f y*rem (g Y) (g (!Y))
  change c*dif f^2 ≤ f y*rem (f y) (f (!y)) at h1
  change c*dif g^2 ≤ g Y*rem (g Y) (g (!Y)) at h2
  apply le_of_mul_le_mul_left _ (mul_pos (facts ha hd y).1 (facts ha' hd' Y).1)
  have hs := mul_nonneg c_pos.le (sq_nonneg (dif f*g Y-dif g*f y))
  linear_combination (g Y)^2 * h1 + (f y)^2 * h2 + hs

theorem residual_pair {β α δ α' δ' : ℝ} (ha : 0 < α) (hd : |δ| ≤ u*α)
    (ha' : 0 < α') (hd' : |δ'| ≤ u*α') (hb : β ∈ Set.Icc v 1) (x X : Bool) :
    let f := response α δ β
    let g := response α' δ' β
    2*c*dif f*dif g*(1+A (time β)*sign x*sign X) ≤
      pair (time β) (sign x) (av (residual f)) (dif (residual f)/β) (sign X) (av g) (dif g/β) +
      pair (time β) (sign x) (av f) (dif f/β) (sign X) (av (residual g)) (dif (residual g)/β) := by
  intro f g
  have hsum : ∑ y, ∑ Y, law β x y X Y = 1+A (time β)*sign x*sign X := by
    simpa [av,dif,mul_assoc,pair] using (pair_sum β x X (fun _ => 1) (fun _ => 1)).symm
  rw [pair_sum, pair_sum, ← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro Y _
  rw [← mul_add, mul_comm _ (law _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (residual_two ha hd ha' hd' hb y Y) (law_nonneg hb x y X Y)

def step (x X : Bool) (α δ α' δ' β : ℝ) :=
  ∑ y, ∑ Y, law β x y X Y * (response α δ β y * response α' δ' β Y)

def lower (x X : Bool) (α δ α' δ' β : ℝ) :=
  let f := response α δ β
  let g := response α' δ' β
  speed β * tilt (time β) (sign x) (av f) (dif f/β) (sign X) (av g) (dif g/β)

theorem step_estimate {β α δ α' δ' : ℝ} (ha : 0 < α) (hd : |δ| ≤ u*α)
    (ha' : 0 < α') (hd' : |δ'| ≤ u*α') (hb : β ∈ Set.Icc v 1) (x X : Bool) :
    DifferentiableAt ℝ (step x X α δ α' δ') β ∧
    lower x X α δ α' δ' β ≤ deriv (step x X α δ α' δ') β := by
  obtain ⟨hr,hs⟩ := response_deriv ha hd hb
  obtain ⟨hR,hS⟩ := response_deriv ha' hd' hb
  have h := pair_deriv (x := sign x) (X := sign X) hr hs hR hS
  simp_rw [pair_sum] at h
  refine ⟨h.differentiableAt, ?_⟩
  unfold step
  rw [h.deriv]
  have hβ := v_pos.trans_le hb.1
  have hgap := gap_pos
  have hres := residual_pair ha hd ha' hd' hb x X
  dsimp only [lower, tilt, speed] at hres ⊢
  apply sub_nonneg.mp
  convert div_nonneg (sub_nonneg.mpr hres) hβ.le using 1
  unfold pair
  field_simp
  ring

variable {J : Type*} [Fintype J]

/-- One varying sign with any finite, doubly nonnegative background.
The rows may be correlated arbitrarily. -/
theorem step_mono (K : Matrix J J ℝ) (hK : K.PosSemidef)
    (hK' : ∀ i j, 0 ≤ K i j) (x : J → Bool) (α δ : J → ℝ)
    (ha : ∀ i, 0 < α i) (hd : ∀ i, |δ i| ≤ u*α i) :
    MonotoneOn (fun β => ∑ i, ∑ j,
      K i j*step (x i) (x j) (α i) (δ i) (α j) (δ j) β) (Set.Icc v 1) := by
  let f i j := step (x i) (x j) (α i) (δ i) (α j) (δ j)
  have h (β : ℝ) (hb : β ∈ Set.Icc v 1) :=
    fun i j => step_estimate (ha i) (hd i) (ha j) (hd j) hb (x i) (x j)
  have hp (β : ℝ) (hb : β ∈ Set.Icc v 1) :
      HasDerivAt (fun β => ∑ i, ∑ j, K i j*f i j β)
        (∑ i, ∑ j, K i j*deriv (f i j) β) β := by
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((h β hb i j).1.hasDerivAt.const_mul (K i j))
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun β => ∑ i, ∑ j, K i j*deriv (f i j) β) (convex_Icc _ _)
    (fun β hb => (hp β hb).continuousAt.continuousWithinAt)
    (fun β hb => (hp β (interior_subset hb)).hasDerivWithinAt) ?_
  intro β hb
  have hβ := interior_subset hb
  let F i := response (α i) (δ i) β
  have H := (psd_tilt (time_mem hβ).1 (fun i => sign (x i))
      (fun i => av (F i)) (fun i => dif (F i)/β)).smul (speed_pos hβ).le
  apply le_trans (psd_total (hK.hadamard H))
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (h β hβ i j).2 (hK' i j)

end Shift

/-! Sequential interpolation on a cube. The law of the signals is arbitrary,
including point masses and laws supported on a proper subset. -/

section Cube
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def smooth (p : J → ℝ) (x : J → I → Bool) (β : I → ℝ) (y : I → Bool) :=
  ∑ i, p i * ∏ t, (1 + β t*u*sign (x i t)*sign (y t))

def test (p : J → ℝ) (x : J → I → Bool) (β : I → ℝ) (y : I → Bool) :=
  (Real.sqrt (smooth p x β y))⁻¹

def cost (p : J → ℝ) (x : J → I → Bool) (β : I → ℝ) (h : (I → Bool) → ℝ) :=
  ∑ i : J × (I → Bool), ∑ j : J × (I → Bool),
    p i.1*p j.1*(∏ t, law (β t) (x i.1 t) (i.2 t) (x j.1 t) (j.2 t))*(h i.2*h j.2)

theorem smooth_sum (p : J → ℝ) (x : J → I → Bool) (β : I → ℝ)
    (hn : ∑ i, p i = 1) : (∑ y, smooth p x β y) = 2 ^ Fintype.card I := by
  unfold smooth
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have prod (i : J) := Fintype.prod_sum (κ := fun _ : I => Bool)
      (fun t y => 1+β t*u*sign (x i t)*sign y)
  simp_rw [← prod]
  have h (i : J) (t : I) : (∑ y : Bool, (1+β t*u*sign (x i t)*sign y)) = 2 := by
    rw [Fintype.sum_bool]
    simp only [sign]
    ring
  simp_rw [h, Finset.prod_const, card_univ, ← Finset.sum_mul, hn, one_mul]

theorem weighted_pos {p : J → ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    {f : J → ℝ} (hf : ∀ i, 0 < f i) : 0 < ∑ i, p i*f i := by
  have pos : 0 < ∑ i, p i := by rw [hn]; norm_num
  obtain ⟨i,hi,hi'⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hp i)).mp pos
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i) (hf i).le)
    ⟨i,hi,mul_pos hi' (hf i)⟩

omit [DecidableEq I] in
theorem smooth_pos {p : J → ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (x : J → I → Bool) {β : I → ℝ} (hb : ∀ t, β t ∈ Set.Icc v 1) (y : I → Bool) :
    0 < smooth p x β y :=
  weighted_pos hp hn (fun _ => Finset.prod_pos fun t _ => effect_pos (hb t) _ _)

theorem test_norm {p : J → ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (x : J → I → Bool) {β : I → ℝ} (hb : ∀ t, β t ∈ Set.Icc v 1) :
    ∑ y, ((test p x β y)⁻¹)^2 = 2 ^ Fintype.card I := by
  rw [← smooth_sum p x β hn]
  apply Finset.sum_congr rfl
  intro y _
  rw [test, inv_inv, Real.sq_sqrt (smooth_pos hp hn x hb y).le]

def replace (t : I) (i : J × (I → Bool)) (y : Bool) : J × (I → Bool) :=
  (i.1, Function.update i.2 t y)

theorem replace_sum (t : I) (f : J × (I → Bool) → ℝ) :
    ∑ i, ∑ y, f (replace t i y) = 2*∑ i, f i := by
  let swap : (J × (I → Bool)) × Bool → (J × (I → Bool)) × Bool :=
    fun q => (replace t q.1 q.2, q.1.2 t)
  have hs : Function.Involutive swap := by
    rintro ⟨⟨i,y⟩,b⟩
    simp [swap, replace]
  have h := Equiv.sum_comp hs.toPerm (fun q => f q.1)
  change (∑ q : (J × (I → Bool)) × Bool, f (replace t q.1 q.2)) = ∑ q : (J × (I → Bool)) × Bool, f q.1 at h
  simpa only [Fintype.sum_prod_type (α₁ := J × (I → Bool)) (α₂ := Bool),
    Fintype.sum_bool, Finset.sum_add_distrib, two_mul] using h

theorem replace_pair (t : I) (f : J × (I → Bool) → J × (I → Bool) → ℝ) :
    ∑ i, ∑ j, ∑ y, ∑ Y, f (replace t i y) (replace t j Y) =
    4*∑ i, ∑ j, f i j := by
  calc
    _ = ∑ i, ∑ y, ∑ j, ∑ Y, f (replace t i y) (replace t j Y) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = 2 * ∑ i, ∑ y, ∑ j, f (replace t i y) j := by
      simp_rw [replace_sum t (f _), Finset.mul_sum]
    _ = _ := by rw [replace_sum t (fun i => ∑ j, f i j)]; ring

def rest (p : J → ℝ) (x : J → I → Bool) (β : I → ℝ)
    (t : I) (y : I → Bool) (i : J) :=
  p i*∏ r ∈ univ.erase t, (1 + β r*u*sign (x i r)*sign (y r))

def offset (p : J → ℝ) (x : J → I → Bool) (β : I → ℝ)
    (t : I) (y : I → Bool) := ∑ i, rest p x β t y i

def bias (p : J → ℝ) (x : J → I → Bool) (β : I → ℝ)
    (t : I) (y : I → Bool) := ∑ i, rest p x β t y i * u * sign (x i t)

theorem offset_bounds {p : J → ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (x : J → I → Bool) {β : I → ℝ} (hb : ∀ t, β t ∈ Set.Icc v 1)
    (t : I) (y : I → Bool) : 0 < offset p x β t y ∧ |bias p x β t y| ≤ u*offset p x β t y := by
  have h (i : J) : 0 < ∏ r ∈ univ.erase t, (1+β r*u*sign (x i r)*sign (y r)) :=
    Finset.prod_pos fun r _ => effect_pos (hb r) _ _
  refine ⟨weighted_pos hp hn h, ?_⟩
  unfold bias offset
  rw [Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  have hr : 0 ≤ rest p x β t y i := mul_nonneg (hp i) (h i).le
  have hs : |sign (x i t)| = 1 := by cases x i t <;> norm_num [sign]
  rw [abs_mul, hs, mul_one, abs_of_nonneg (mul_nonneg hr u_pos.le), mul_comm]

theorem test_update (p : J → ℝ) (x : J → I → Bool) (β : I → ℝ)
    (t : I) (y : I → Bool) (b : ℝ) (s : Bool) :
    test p x (Function.update β t b) (Function.update y t s) =
    response (offset p x β t y) (bias p x β t y) b s := by
  unfold test response weight smooth offset bias
  congr 2
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase _ _ (mem_univ t)]
  simp only [Function.update_self]
  have h : (∏ r ∈ univ.erase t, (1+Function.update β t b r*u*sign (x i r)*
      sign (Function.update y t s r))) =
      (∏ r ∈ univ.erase t, (1+β r*u*sign (x i r)*sign (y r))) := by
    exact Finset.prod_congr rfl fun r hr => by
      simp [Function.update_of_ne (mem_erase.mp hr).1]
  rw [h]
  unfold rest
  ring

def context (p : J → ℝ) (x : J → I → Bool) (β : I → ℝ) (t : I) :
    Matrix (J × (I → Bool)) (J × (I → Bool)) ℝ :=
  Matrix.of fun i j => p i.1*p j.1*∏ r ∈ univ.erase t,
    law (β r) (x i.1 r) (i.2 r) (x j.1 r) (j.2 r)

theorem context_good {p : J → ℝ} (hp : ∀ i, 0 ≤ p i)
    (x : J → I → Bool) {β : I → ℝ} (hb : ∀ t, β t = v ∨ β t = 1)
    (t : I) : (context p x β t).PosSemidef ∧ ∀ i j, 0 ≤ context p x β t i j := by
  have hm (r) : β r ∈ Set.Icc v 1 := by
    rcases hb r with h|h <;> rw [h] <;> exact ⟨by linarith [v_lt],by linarith [v_lt]⟩
  constructor
  · have H := psd_prod (univ.erase t)
      (fun r (i j : J × (I → Bool)) => law (β r) (x i.1 r) (i.2 r) (x j.1 r) (j.2 r))
      (fun r _ => by
        rcases hb r with h|h
        · rw [h]; exact psd_start (fun i : J × (I → Bool) => x i.1 r) (fun i => i.2 r)
        · rw [h]; exact psd_end (fun i : J × (I → Bool) => x i.1 r) (fun i => i.2 r))
    have T := (psd_weight (fun i : J × (I → Bool) => p i.1)
      (show (0:ℝ) ≤ 1 by norm_num)).hadamard H
    convert T using 1
    ext
    simp [context]
  · exact fun i j => mul_nonneg (mul_nonneg (hp i.1) (hp j.1))
      (Finset.prod_nonneg fun r _ => law_nonneg (hm r) _ _ _ _)

theorem cost_step (p : J → ℝ) (x : J → I → Bool) (β : I → ℝ) (t : I) (b : ℝ) :
    4*cost p x (Function.update β t b) (test p x (Function.update β t b)) =
    ∑ i, ∑ j, context p x β t i j * step (x i.1 t) (x j.1 t)
      (offset p x β t i.2) (bias p x β t i.2) (offset p x β t j.2) (bias p x β t j.2) b := by
  unfold cost
  rw [← replace_pair t]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold step
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro Y _
  simp only [replace, test_update, context, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (mem_univ t)]
  simp only [Function.update_self]
  have h : (∏ r ∈ univ.erase t, law (Function.update β t b r) (x i.1 r)
      (Function.update i.2 t y r) (x j.1 r) (Function.update j.2 t Y r)) =
      (∏ r ∈ univ.erase t, law (β r) (x i.1 r) (i.2 r) (x j.1 r) (j.2 r)) := by
    exact Finset.prod_congr rfl fun r hr => by
      simp [Function.update_of_ne (mem_erase.mp hr).1]
  rw [h]
  ring

theorem cost_mono_one {p : J → ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (x : J → I → Bool) {β : I → ℝ} (hb : ∀ t, β t = v ∨ β t = 1)
    (t : I) :
    cost p x (Function.update β t v) (test p x (Function.update β t v)) ≤
    cost p x (Function.update β t 1) (test p x (Function.update β t 1)) := by
  have hm (r) : β r ∈ Set.Icc v 1 := by
    rcases hb r with h | h <;> rw [h] <;> exact ⟨by linarith [v_lt],by linarith [v_lt]⟩
  have facts := offset_bounds hp hn x hm t
  obtain ⟨h₁,h₂⟩ := context_good hp x hb t
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  rw [cost_step, cost_step]
  exact step_mono _ h₁ h₂ (fun i => x i.1 t) (fun i => offset p x β t i.2)
    (fun i => bias p x β t i.2) (fun i => (facts i.2).1) (fun i => (facts i.2).2)
    ⟨le_rfl,v_lt.le⟩ ⟨v_lt.le,le_rfl⟩ v_lt.le

theorem cost_mono {p : J → ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (x : J → I → Bool) :
    cost p x (fun _ => v) (test p x (fun _ => v)) ≤
    cost p x (fun _ => 1) (test p x (fun _ => 1)) := by
  let param (s : Finset I) := fun i => if i ∈ s then (1:ℝ) else v
  have h (s : Finset I) : cost p x (fun _ => v) (test p x (fun _ => v)) ≤
      cost p x (param s) (test p x (param s)) := by
    induction s using Finset.induction_on with
    | empty => simp [param]
    | @insert t s ht ih =>
      have hb (i) : param s i = v ∨ param s i = 1 := by
        unfold param
        split <;> simp
      have h₀ : Function.update (param s) t v = param s := by
        funext i
        by_cases he : i=t
        · subst i; simp [param,ht]
        · rw [Function.update_of_ne he]
      have h₁ : Function.update (param s) t 1 = param (insert t s) := by
        funext i
        by_cases he : i=t
        · subst i; simp [param]
        · simp [param,he]
      have H := cost_mono_one hp hn x hb t
      rw [h₀,h₁] at H
      exact ih.trans H
  simpa [param] using h univ

omit [DecidableEq I] in
theorem terminal_prod (x y X Y : I → Bool) [DecidableEq (I → Bool)] :
    (∏ t, law 1 (x t) (y t) (X t) (Y t)) = if y = Y then
      (∏ t, (1+1*u*sign (x t)*sign (y t))) *
      (∏ t, (1+1*u*sign (X t)*sign (y t))) / 2^Fintype.card I else 0 := by
  split
  · subst Y
    simp [law_end, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  · rename_i h
    obtain ⟨t,ht⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (mem_univ t) (by simp [law_end,ht])

theorem terminal_cost {p : J → ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (x : J → I → Bool) :
    cost p x (fun _ => 1) (test p x (fun _ => 1)) = 1 := by
  let g (y : I → Bool) (i : J) := p i * ∏ t, (1+1*u*sign (x i t)*sign (y t))
  let m := smooth p x (fun _ => 1)
  let h := test p x (fun _ => 1)
  let N : ℝ := 2^Fintype.card I
  have hm (y) : (∑ i, g y i) = m y := rfl
  have hh (y) : m y * (h y*h y) = 1 := by
    have pos : 0 < m y := smooth_pos hp hn x (fun _ => ⟨v_lt.le,le_rfl⟩) y
    change m y * ((Real.sqrt (m y))⁻¹*(Real.sqrt (m y))⁻¹) = 1
    rw [← mul_inv, ← sq, Real.sq_sqrt pos.le, mul_inv_cancel₀ pos.ne']
  calc
    _ = ∑ y, ∑ i, ∑ Y, ∑ j, if y = Y then
        g y i*g y j/N*(h y*h y) else 0 := by
      unfold cost
      simp_rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun j _ => ?_
      rw [terminal_prod]
      split
      · subst Y; dsimp [g,N,h]; ring
      · ring
    _ = ∑ y, m y / N := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
        mem_univ, ite_true]
      simp_rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, hm]
      rw [← Finset.sum_mul, hm]
      linear_combination (m y / N) * hh y
    _ = 1 := by
      rw [← Finset.sum_div]
      exact (div_eq_one_iff_eq (by unfold N; positivity : N ≠ 0)).mpr (smooth_sum p x _ hn)

/-- Binary comparison for any joint mass function and any finite number
of coordinates. The coefficient formula for the law is `law_start`.
Putting J = (I → Bool), x = id and p = f / 2^|I| gives the density form. -/
theorem comparison {p : J → ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (x : J → I → Bool) :
    ∃ h : (I → Bool) → ℝ, (∀ y, 0 < h y) ∧
      (∑ y, (h y)⁻¹ ^ 2) = 2 ^ Fintype.card I ∧
      cost p x (fun _ => v) h ≤ 1 := by
  have hb : ∀ _ : I, v ∈ Set.Icc v 1 := fun _ => ⟨le_rfl, v_lt.le⟩
  exact ⟨test p x (fun _ => v),fun y => inv_pos.mpr
    (Real.sqrt_pos.mpr (smooth_pos hp hn x hb y)),
    test_norm hp hn x hb,(cost_mono hp hn x).trans_eq (terminal_cost hp hn x)⟩

end Cube

end Binary
end UnitaryCapacity
