module

public import UnitaryCapacity.Exact

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exact local Pauli data. Sign subsets are masks 0 through 7.
All nodes share the denominator 10^10 and all beta endpoints use 4000.
The key table is checked against the orbit rule before use. -/
namespace UnitaryCapacity.PauliData
open Exact Bernstein
open scoped ComplexOrder

abbrev Mask := Fin 8
abbrev Label := Fin 4
abbrev Interval := Fin 4
abbrev Node := Fin 5
abbrev Block := Label → Label → ℤ

def axis : Label → Mask := ![0,1,2,4]
def bits : Mask → ℕ := ![0,1,1,2,1,2,2,3]
def toggle (d e : Mask) : Mask := Fin.ofNat 8 (d.val ^^^ e.val)
def meet (d e : Mask) : Mask := Fin.ofNat 8 (d.val &&& e.val)
def parity (d y : Mask) : ℤ := if bits (meet d y) % 2 = 0 then 1 else -1

def bit (d : Mask) (i : Label) : Bool := decide (meet d (axis i) ≠ 0)
def orientation (d : Mask) (i : Label) : ℕ :=
  if i=0 then 0 else if bit d i then 2 else 1

def key (d : Mask) (i j : Label) : ℕ :=
  1000*bits d + 100*min (orientation d i) (orientation d j) +
    10*max (orientation d i) (orientation d j) + if i=j then 1 else 0

def keys : Fin 22 → ℕ :=
  ![1,10,111,110,1001,1020,1010,1221,1120,1111,1110,2001,2020,2010,2221,2220,2120,2111,3001,3020,3221,3220]

def orbit : Mask → Label → Label → Fin 22 :=
  ![![![0,1,1,1], ![1,2,3,3], ![1,3,2,3], ![1,3,3,2]],
    ![![4,5,6,6], ![5,7,8,8], ![6,8,9,10], ![6,8,10,9]],
    ![![4,6,5,6], ![6,9,8,10], ![5,8,7,8], ![6,10,8,9]],
    ![![11,12,12,13], ![12,14,15,16], ![12,15,14,16], ![13,16,16,17]],
    ![![4,6,6,5], ![6,9,10,8], ![6,10,9,8], ![5,8,8,7]],
    ![![11,12,13,12], ![12,14,16,15], ![13,16,17,16], ![12,15,16,14]],
    ![![11,13,12,12], ![13,17,16,16], ![12,16,14,15], ![12,16,15,14]],
    ![![18,19,19,19], ![19,20,21,21], ![19,21,20,21], ![19,21,21,20]]]

theorem orbit_correct (d : Mask) (i j : Label) : keys (orbit d i j) = key d i j := by
  have h : every (fun d : Mask => every (fun i : Label => every
      (fun j : Label => decide (keys (orbit d i j) = key d i j)))) = true := by decide +kernel
  simp only [every_true,decide_eq_true_eq] at h
  exact h d i j

def beta : Node → ℤ := ![3000,3280,3540,3776,4000]
def kNum : Interval → ℤ := ![649322,614655,580562,545175]

def data : Interval → Fin 22 → ℤ :=
  ![![100000000,43005000,20183390,17980434,5378699,4767323,1990485,9079574,703332,1842841,469700,10244462,7747056,4439257,8322150,4509778,2977341,2483460,4658360,3535663,3577640,2350015],
    ![100000000,43005000,25349525,18493821,31501732,15803132,15263063,11985015,6583551,11005222,7169411,15441218,9766620,8331183,9145978,4366309,4571195,6443044,4657715,3370856,4488091,1481882],
    ![100000000,43005000,23228322,18494304,55300074,25603155,25641936,14396327,11141510,14893256,11621010,36134647,18059863,18519964,11266759,7878339,8705472,11247097,15358117,7853416,4860575,3916009],
    ![100000000,43005000,20913772,18494303,71790614,32930454,31413631,16102228,14165207,15406188,13635253,56844703,27043185,25748696,13581201,12304921,11996635,13459590,37372708,17728167,8992879,8160997]]

def amp : Label → ℤ := ![100000,43005,43005,43005]

def node (l : Node) (d : Mask) : Block := fun i j =>
  if h : l.val < 4 then 100*data ⟨l.val,h⟩ (orbit d i j)
  else amp i * amp j

def initial (l : Interval) := l.castSucc
def terminal (l : Interval) := l.succ
def gap (l : Interval) := beta (terminal l)^2 - beta (initial l)^2
def cNum (l : Interval) := kNum l^2 + 2000000*kNum l

def degree (d : Mask) (i j : Label) :=
  bits (toggle d (axis i)) + bits (toggle d (axis j))

def realTable (M : Block) : Table 4 := fun i j => (M i j,0)

def blockR (M : Block) : Matrix Label Label ℂ := Matrix.of fun i j => (M i j:ℂ)

theorem table_real (M : Block) : matrix (realTable M) = blockR M := by
  ext i j
  exact real_eval _

theorem degree_le (d : Mask) (i j : Label) : degree d i j ≤ 6 := by
  have h (s : Mask) : bits s ≤ 3 := by fin_cases s <;> decide
  exact Nat.add_le_add (h _) (h _)

def lowerSigns (a : Node) (d : Mask) : Block := fun i j =>
  let q := meet (toggle d (axis i)) (toggle d (axis j))
  let term (s : Mask) := if meet q s = 0 then 0 else node a (toggle d s) i j
  term 1 + term 2 + term 4

/-- Cleared derivative matrix at either endpoint of an interval. -/
def derivative (l : Interval) (a : Node) (d : Mask) : Block := fun i j =>
  4000^2 * 10^12 * (node (terminal l) d i j - node (initial l) d i j) +
    gap l * cNum l * lowerSigns a d i j

def scalarTest (l : Interval) : Bool :=
  let k := kNum l
  let N : ℤ := 10^12
  let x := 43005*beta (terminal l)
  let D : ℤ := 100000*4000
  decide (0 < k ∧ k < 10^6 ∧ 0 < beta (initial l) ∧ beta (initial l) < beta (terminal l) ∧
    3*x^2 < D^2 ∧ (N-k^2)^2 * (D^2-2*x^2) > x^2*(N+k^2)^2)

theorem scalar_tests : every scalarTest = true := by decide +kernel

def siteCheck (l : Interval) (d : Mask) : Bool :=
  check (realTable (node (initial l) d)) &&
  check (realTable (derivative l (initial l) d)) &&
  check (realTable (derivative l (terminal l) d))

set_option maxHeartbeats 600000 in
theorem first_nodes : every (siteCheck 0) = true := by decide +kernel

def tNum (corner : Mask) (i : Label) : ℤ :=
  if bit corner i then 2867*150 else 2867*149

def point (a : Label) (i : Label) : ℤ := if i=a then 1 else 0

def outer (v : Label → ℤ) : Block := fun i j => v i*v j

def mean (i : Label) : ℤ := if i=0 then 745000 else 427183

def excluded (t : Label → ℤ) (a i : Label) : ℤ := if i=0 ∨ i=a then 0 else t i

def scalarPart (t : Label → ℤ) : Block := fun i j =>
  30000000*outer mean i j + 200000*
    (outer (excluded t 1) i j + outer (excluded t 2) i j + outer (excluded t 3) i j)

def singleton (t : Label → ℤ) (a : Label) : Block := fun i j =>
  2449494*outer (fun b => 745000*point a b + t a*point 0 b) i j +
  100000*outer (fun b => 745000*point a b - t a*point 0 b) i j

def pair (t : Label → ℤ) (a b : Label) : Block := fun i j =>
  2449494*outer (fun k => t b*point a k - t a*point b k) i j +
  100000*outer (fun k => t b*point a k + t a*point b k) i j

/-- The matrix of each upper form scaled by 30000000 * 745000^2. -/
def physical (t : Label → ℤ) : Mask → Block :=
  ![scalarPart t,singleton t 1,singleton t 2,pair t 1 2,singleton t 3,pair t 1 3,
    pair t 2 3,fun _ _ => 0]

def cornerGap (corner d : Mask) : Block := fun i j =>
  (30000000*745000^2) * (node 0 d i j * 4^(degree d i j) * 3^(6-degree d i j)) -
  (10^10*3^6) * physical (tNum corner) d i j

def cornerCheck (corner : Mask) : Bool :=
  every (fun d => check (realTable (cornerGap corner d)))

set_option maxHeartbeats 400000 in
theorem corner0 : cornerCheck 0 = true := by decide +kernel

set_option maxHeartbeats 600000 in
theorem second_nodes : every (siteCheck 1) = true := by decide +kernel

set_option maxHeartbeats 600000 in
theorem third_nodes : every (siteCheck 2) = true := by decide +kernel

set_option maxHeartbeats 600000 in
theorem fourth_nodes : every (siteCheck 3) = true := by decide +kernel

theorem site_tests (l : Interval) (d : Mask) :
    (blockR (node (initial l) d)).PosSemidef ∧
    (blockR (derivative l (initial l) d)).PosSemidef ∧
    (blockR (derivative l (terminal l) d)).PosSemidef := by
  have h : every (siteCheck l) = true := by
    fin_cases l
    · exact first_nodes
    · exact second_nodes
    · exact third_nodes
    · exact fourth_nodes
  have h' := (every_true _).mp h d
  simp only [siteCheck,Bool.and_eq_true] at h'
  simp only [← table_real]
  exact ⟨sound h'.1.1,sound h'.1.2,sound h'.2⟩

theorem node_psd (l : Node) (d : Mask) : (blockR (node l d)).PosSemidef := by
  have h4 : (blockR (node 4 d)).PosSemidef := by
    let v (i : Label) := (amp i:ℂ)
    have he : blockR (node 4 d) = vecMulVec v (star v) := by
      ext i j
      simp [blockR,node,vecMulVec_apply,v]
    exact he.symm ▸ Matrix.posSemidef_vecMulVec_self_star v
  fin_cases l
  · exact (site_tests 0 d).1
  · exact (site_tests 1 d).1
  · exact (site_tests 2 d).1
  · exact (site_tests 3 d).1
  · exact h4

set_option maxHeartbeats 400000 in
theorem corner1 : cornerCheck 1 = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem corner2 : cornerCheck 2 = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem corner3 : cornerCheck 3 = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem corner4 : cornerCheck 4 = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem corner5 : cornerCheck 5 = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem corner6 : cornerCheck 6 = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem corner7 : cornerCheck 7 = true := by decide +kernel

theorem all_corners (corner d : Mask) : (blockR (cornerGap corner d)).PosSemidef := by
  have hc : cornerCheck corner=true := by
    fin_cases corner
    · exact corner0
    · exact corner1
    · exact corner2
    · exact corner3
    · exact corner4
    · exact corner5
    · exact corner6
    · exact corner7
  rw [← table_real]
  exact finite_checks (X := fun d => realTable (cornerGap corner d)) hc d

end UnitaryCapacity.PauliData

