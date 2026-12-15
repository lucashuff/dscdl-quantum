module

public import UnitaryCapacity.PauliCore

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! From the rational endpoint inequalities to the local path.
The derivatives here are with respect to Q = β². Both adjacent
closed intervals can be used at a knot. -/
namespace UnitaryCapacity.Path
open PauliData Pauli Exact
open scoped ComplexOrder

abbrev Family := Mask → Label → Label → ℝ
abbrev Square := Matrix Label Label ℝ
def atNode (a : Node) : Family := fun d i j => (node a d i j:ℝ)/10^10
def edge (a : Node) := (beta a:ℝ) / 4000
def k (l : Interval) : ℝ := (kNum l:ℝ) / 10^6
def c (l : Interval) := k l ^ 2 + 2*k l
def u : ℝ := 43005/100000

def speed (l : Interval) : Family := fun d i j =>
  4000^2 * (slope l d i j:ℝ) / (10^10 * (gap l:ℝ))

def lower (X : Family) : Family := fun d i j =>
  let q := meet (toggle d (axis i)) (toggle d (axis j))
  let term (s : Mask) := if meet q s = 0 then 0 else X (toggle d s) i j
  term 1 + term 2 + term 4

def raised (l : Interval) (X : Family) : Family :=
  fun d i j => speed l d i j + c l * lower X d i j

def blend (t : ℝ) (A B : Family) : Family :=
  fun d i j => (1-t) * A d i j + t * B d i j

def coord (l : Interval) (b : ℝ) :=
  ((4000*b)^2-(beta (initial l):ℝ)^2)/(gap l:ℝ)

theorem realPsd {I : Type} [Fintype I] {M : Matrix I I ℝ}
    (h : (Matrix.of fun i j => (M i j:ℂ)).PosSemidef) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    have e := congrArg (fun X => X i j) h.1.eq
    simpa using e
  · have hs := h.dotProduct_mulVec_nonneg (fun i => (x i:ℂ))
    rw [← Complex.zero_le_real]
    simpa [dotProduct,Matrix.mulVec] using hs

theorem node_nonneg (a : Node) (d : Mask) : (Matrix.of (atNode a d)).PosSemidef := by
  have hh := realPsd (M := Matrix.of fun i j => (node a d i j:ℝ)) (by
    simpa [blockR] using node_psd a d)
  convert hh.smul (show (0:ℝ) ≤ (10^10)⁻¹ by positivity) using 1
  ext i j
  simp [atNode,div_eq_inv_mul]

theorem blend_psd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (A B : Family) (d : Mask)
    (ha : (Matrix.of (A d)).PosSemidef) (hb : (Matrix.of (B d)).PosSemidef) :
    (Matrix.of (blend t A B d)).PosSemidef := by
  exact (ha.smul (sub_nonneg.mpr ht.2)).add (hb.smul ht.1)

theorem interp (l : Interval) (b : ℝ) :
    H l b = blend (coord l b) (atNode (initial l)) (atNode (terminal l)) := by
  funext d i j
  have hg := (increasing l).2.2
  simp only [H,blend,coord,low,Pauli.slope,atNode,Int.cast_sub,Int.cast_mul,Int.cast_pow]
  field_simp
  simp only [gap,Int.cast_sub,Int.cast_pow]
  ring

theorem coord_range (l : Interval) {b : ℝ}
    (hl : edge (initial l) ≤ b) (hr : b ≤ edge (terminal l)) :
    coord l b ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := increasing l
  unfold edge at hl hr
  have h₄ : (beta (initial l):ℝ) ≤ 4000*b := by linarith
  have h₅ : 4000*b ≤ (beta (terminal l):ℝ) := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ h₁.le h₄ 2)) h₃.le,
    (div_le_one h₃).mpr ?_⟩
  simp only [gap,Int.cast_sub,Int.cast_pow]
  exact sub_le_sub (pow_le_pow_left₀ (h₁.le.trans h₄) h₅ 2) le_rfl

theorem initial_eq (l : Interval) : H l (edge (initial l)) = atNode (initial l) := by
  rw [interp]
  funext d i j
  simp [blend,coord,edge,show ∀ x : ℝ, 4000*(x/4000)=x by intro; ring]

theorem terminal_eq (l : Interval) : H l (edge (terminal l)) = atNode (terminal l) := by
  have h : coord l (edge (terminal l)) = 1 := by
    have hg := (increasing l).2.2.ne'
    rw [coord,div_eq_one_iff_eq hg]
    simp [edge,gap,show ∀ x : ℝ, 4000*(x/4000)=x by intro; ring]
  rw [interp,h]
  funext d i j
  simp [blend]

theorem H_psd (l : Interval) {b : ℝ}
    (hl : edge (initial l) ≤ b) (hr : b ≤ edge (terminal l)) (d : Mask) :
    (Matrix.of (H l b d)).PosSemidef := by
  rw [interp]
  exact blend_psd _ (coord_range l hl hr) _ _ _ (node_nonneg _ _) (node_nonneg _ _)

theorem lower_node (a : Node) (d : Mask) (i j : Label) :
    lower (atNode a) d i j = (lowerSigns a d i j:ℝ) / 10^10 := by
  simp only [lower,atNode,lowerSigns,Int.cast_add,Int.cast_zero,
    apply_ite (fun z : ℤ => (z:ℝ)),add_div,ite_div,zero_div]

theorem raised_node (l : Interval) (a : Node) (d : Mask) (i j : Label) :
    raised l (atNode a) d i j =
      (derivative l a d i j:ℝ)/(10^10*(gap l:ℝ)*10^12) := by
  have hg := (increasing l).2.2
  simp only [raised,lower_node,speed,c,k,derivative,cNum,Pauli.slope,Int.cast_add,Int.cast_sub,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  field_simp
  ring

theorem raised_endpoint (l : Interval) (a : Node) (d : Mask)
    (h : (blockR (derivative l a d)).PosSemidef) :
    (Matrix.of (raised l (atNode a) d)).PosSemidef := by
  have hg := (increasing l).2.2
  have hp := realPsd (M := Matrix.of fun i j => (derivative l a d i j:ℝ)) (by
    simpa [blockR] using h)
  convert hp.smul (show (0:ℝ) ≤ (10^10*(gap l:ℝ)*10^12)⁻¹ by positivity) using 1
  ext i j
  simp only [Matrix.of_apply,raised_node,Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem lower_blend (t : ℝ) (A B : Family) :
    lower (blend t A B) = blend t (lower A) (lower B) := by
  funext d i j
  simp only [lower,blend]
  split_ifs <;> ring

theorem raised_blend (l : Interval) (t : ℝ) (A B : Family) :
    raised l (blend t A B) = blend t (raised l A) (raised l B) := by
  funext d i j
  simp only [raised,lower_blend,blend]
  ring

/-- The derivative condition throughout a closed interval, with the
interval's own affine slope at a knot. -/
theorem raised_psd (l : Interval) {b : ℝ}
    (hl : edge (initial l) ≤ b) (hr : b ≤ edge (terminal l)) (d : Mask) :
    (Matrix.of (raised l (H l b) d)).PosSemidef := by
  rw [interp,raised_blend]
  obtain ⟨_,h₀,h₁⟩ := site_tests l d
  exact blend_psd _ (coord_range l hl hr) _ _ _
    (raised_endpoint _ _ _ h₀) (raised_endpoint _ _ _ h₁)

theorem scale_block (X : Family) (d : Mask) (b : ℝ)
    (h : (Matrix.of (X d)).PosSemidef) :
    (Matrix.of fun i j => X d i j / b^(degree d i j)).PosSemidef := by
  let D : Square := diagonal fun i => (b^(bits (toggle d (axis i))))⁻¹
  convert h.conjTranspose_mul_mul_same D using 1
  ext i j
  simp [D,Matrix.mul_diagonal,Matrix.diagonal_mul,degree,pow_add,div_eq_mul_inv]
  ring

theorem G_psd (l : Interval) {b : ℝ}
    (hl : edge (initial l) ≤ b) (hr : b ≤ edge (terminal l)) (d : Mask) :
    (Matrix.of (G l b d)).PosSemidef :=
  scale_block _ _ _ (H_psd l hl hr d)

theorem H_deriv (l : Interval) (b : ℝ) (d : Mask) (i j : Label) :
    HasDerivAt (fun r : ℝ => H l r d i j) (2*b*speed l d i j) b := by
  unfold H speed
  convert (((((hasDerivAt_id' b).const_mul 4000).pow 2).mul_const
    (slope l d i j:ℝ)).const_add (low l d i j:ℝ)).div_const (10^10*(gap l:ℝ)) using 1
  ring

theorem margins (l : Interval) :
    let x := edge (terminal l)*u
    0 < k l ∧ k l < 1 ∧ 0 < x ∧ 3*x^2 < 1 ∧
      x^2*(1+k l^2)^2 < (1-k l^2)^2*(1-2*x^2) := by
  fin_cases l <;> norm_num [k,kNum,edge,terminal,beta,u]

theorem bias_bound (l : Interval) {b : ℝ} (hb : 0 ≤ b) (hr : b ≤ edge (terminal l)) :
    b*u / Real.sqrt (1-2*(b*u)^2) < (1-k l^2)/(1+k l^2) := by
  obtain ⟨h₁,h₂,_,hx,hm⟩ := margins l
  have hu : 0 ≤ u := by norm_num [u]
  have hle := pow_le_pow_left₀ (mul_nonneg hb hu) (mul_le_mul_of_nonneg_right hr hu) 2
  have hq : 0 < 1-2*(b*u)^2 := by linarith
  have hk : 0 < 1-k l^2 := by nlinarith
  rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hq) (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow (b*u),mul_pow (1-k l^2),Real.sq_sqrt hq.le]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
    (hm.trans_le (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)))

end UnitaryCapacity.Path

