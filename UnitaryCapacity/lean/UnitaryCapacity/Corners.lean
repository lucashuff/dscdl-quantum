module

public import UnitaryCapacity.Path

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The physical upper forms in real units. The eight vertex tests
give a bound on the entire box by convexity in the positive semidefinite
order. No independence assumption on the errors is used. -/
namespace UnitaryCapacity.Corners
open Pauli PauliData UnitaryCapacity.Path
open scoped ComplexOrder

abbrev Vec := Label → ℝ
def z : ℝ := 2867/5000
def pMax : ℝ := 1/600
def R : ℝ := 408249/10000000
def upper := z/(1-4*pMax)
def vertex (a : Mask) : Vec := fun i => (tNum a i:ℝ) / 745000
def unit (i : Label) : Vec := fun j => (point i j:ℝ)
def qform (x : Vec) : Square := Matrix.of fun i j => x i * x j
def off (t : Vec) (a : Label) : Vec := fun i => if i=0 ∨ i=a then 0 else t i
def centre : Vec := fun i => if i=0 then 1 else z

def constantBlock (t : Vec) : Square :=
  qform centre + (4*pMax) • (qform (off t 1) + qform (off t 2) + qform (off t 3))
def singleBlock (t : Vec) (a : Label) : Square :=
  (2*R) • qform (unit a + t a • unit 0) + (2*pMax) • qform (unit a - t a • unit 0)
def pairBlock (t : Vec) (a b : Label) : Square :=
  (2*R) • qform (t b • unit a - t a • unit b) +
  (2*pMax) • qform (t b • unit a + t a • unit b)

def B (t : Vec) : Mask → Square :=
  ![constantBlock t,singleBlock t 1,singleBlock t 2,pairBlock t 1 2,
    singleBlock t 3,pairBlock t 1 3,pairBlock t 2 3,0]

theorem centre_scaled (i : Label) : centre i = (mean i:ℝ) / 745000 := by
  unfold centre mean
  split <;> norm_num [z]

theorem off_scaled (a : Mask) (r i : Label) :
    off (vertex a) r i = (excluded (tNum a) r i:ℝ) / 745000 := by
  unfold off vertex excluded
  split <;> simp

theorem constant_scaled (a : Mask) (i j : Label) :
    (30000000*745000^2:ℝ)*constantBlock (vertex a) i j =
      (scalarPart (tNum a) i j:ℝ) := by
  simp only [constantBlock,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,qform,Matrix.of_apply,
    centre_scaled,off_scaled,pMax,scalarPart,outer,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring

theorem single_scaled (a : Mask) (r i j : Label) :
    (30000000*745000^2:ℝ)*singleBlock (vertex a) r i j =
      (PauliData.singleton (tNum a) r i j:ℝ) := by
  simp only [singleBlock,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,qform,Matrix.of_apply,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,unit,vertex,R,pMax,PauliData.singleton,outer,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring

theorem pair_scaled (a : Mask) (r s i j : Label) :
    (30000000*745000^2:ℝ)*pairBlock (vertex a) r s i j =
      (PauliData.pair (tNum a) r s i j:ℝ) := by
  simp only [pairBlock,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,qform,Matrix.of_apply,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,unit,vertex,R,pMax,PauliData.pair,outer,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring

theorem scaled (a d : Mask) (i j : Label) :
    (30000000*745000^2:ℝ)*B (vertex a) d i j = (physical (tNum a) d i j:ℝ) := by
  fin_cases d
  · exact constant_scaled a i j
  · exact single_scaled a 1 i j
  · exact single_scaled a 2 i j
  · exact pair_scaled a 1 2 i j
  · exact single_scaled a 3 i j
  · exact pair_scaled a 1 3 i j
  · exact pair_scaled a 2 3 i j
  · change (30000000*745000^2:ℝ)*0 = ((0:ℤ):ℝ)
    simp

theorem clear_powers {n : ℕ} (hn : n ≤ 6) :
    (3:ℝ)^6 / (3/4:ℝ)^n = 4^n*3^(6-n) := by
  rw [div_pow,div_div_eq_mul_div,div_eq_iff (by positivity : (3:ℝ)^n ≠ 0),
    mul_assoc ((4:ℝ)^n),← pow_add,Nat.sub_add_cancel hn,mul_comm]

theorem clear (a d : Mask) (i j : Label) :
    (cornerGap a d i j:ℝ) = (30000000*745000^2*(10^10*3^6):ℝ) *
      (G 0 (edge 0) d i j - B (vertex a) d i j) := by
  have e : H 0 (edge 0) = atNode 0 := initial_eq 0
  have f : edge 0 = 3/4 := by norm_num [edge,beta]
  have g := clear_powers (degree_le d i j)
  simp only [cornerGap,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← scaled,
    G,e,atNode]
  rw [f]
  linear_combination -(30000000*745000^2:ℝ) * (node 0 d i j:ℝ) * g

theorem corner (a d : Mask) : B (vertex a) d ≤ Matrix.of (G 0 (edge 0) d) := by
  have h := realPsd (M := Matrix.of fun i j => (cornerGap a d i j:ℝ)) (by
    simpa [blockR] using all_corners a d)
  rw [Matrix.le_iff]
  convert h.smul (show (0:ℝ) ≤ (30000000*745000^2*(10^10*3^6))⁻¹ by positivity) using 1
  ext i j
  simp only [Matrix.sub_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,clear]
  ring

theorem qform_psd (v : Vec) : (qform v).PosSemidef := by
  convert Matrix.posSemidef_vecMulVec_self_star v using 1
  ext i j
  simp [qform,vecMulVec_apply]

def convexM (f : Vec → Square) : Prop :=
  ∀ (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 → ∀ x y : Vec,
    f ((1-t) • x + t • y) ≤ (1-t) • f x + t • f y

theorem convex_outer (f : Vec → Vec)
    (hl : ∀ (t : ℝ) (x y : Vec), f ((1-t) • x + t • y) = (1-t) • f x + t • f y) :
    convexM (fun x => qform (f x)) := by
  intro t ht x y
  change qform (f ((1-t) • x + t • y)) ≤ (1-t) • qform (f x) + t • qform (f y)
  rw [hl,Matrix.le_iff]
  convert (qform_psd (f x - f y)).smul (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) using 1
  ext i j
  simp [Matrix.smul_apply,qform]
  ring

theorem convexM.add {f g : Vec → Square} (h : convexM f) (j : convexM g) :
    convexM (fun t => f t + g t) := by
  intro t ht x y
  rw [smul_add,smul_add,add_add_add_comm]
  exact add_le_add (h t ht x y) (j t ht x y)

theorem convexM.smul {r : ℝ} (hr : 0 ≤ r) {f : Vec → Square} (h : convexM f) :
    convexM (fun t => r • f t) := by
  intro t ht x y
  rw [smul_comm (1-t),smul_comm t,← smul_add]
  have hh := h t ht x y
  rw [Matrix.le_iff] at hh ⊢
  rw [← smul_sub]
  exact hh.smul hr

theorem convex_constant : convexM constantBlock := by
  have ho (i : Label) : convexM (fun x => qform (off x i)) := by
    apply convex_outer (fun x => off x i)
    intro t x y
    funext j
    simp only [off,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split <;> simp
  have hc : convexM (fun _ => qform centre) := by
    apply convex_outer (fun _ => centre)
    intro t x y
    rw [← add_smul,sub_add_cancel,one_smul]
  exact hc.add (convexM.smul (by norm_num [pMax] : 0 ≤ 4*pMax) (((ho 1).add (ho 2)).add (ho 3)))

theorem convex_single (a : Label) : convexM (fun t => singleBlock t a) := by
  apply convexM.add
  · apply convexM.smul (by norm_num [R] : 0 ≤ 2*R)
    apply convex_outer (fun t => unit a + t a • unit 0)
    intro t x y
    funext i
    simp
    ring
  · apply convexM.smul (by norm_num [pMax] : 0 ≤ 2*pMax)
    apply convex_outer (fun t => unit a - t a • unit 0)
    intro t x y
    funext i
    simp
    ring

theorem convex_pair (a b : Label) : convexM (fun t => pairBlock t a b) := by
  apply convexM.add
  · apply convexM.smul (by norm_num [R] : 0 ≤ 2*R)
    apply convex_outer (fun t => t b • unit a - t a • unit b)
    intro t x y
    funext i
    simp
    ring
  · apply convexM.smul (by norm_num [pMax] : 0 ≤ 2*pMax)
    apply convex_outer (fun t => t b • unit a + t a • unit b)
    intro t x y
    funext i
    simp
    ring

theorem convex_B (d : Mask) : convexM (fun t => B t d) := by
  fin_cases d
  · exact convex_constant
  · exact convex_single 1
  · exact convex_single 2
  · exact convex_pair 1 2
  · exact convex_single 3
  · exact convex_pair 1 3
  · exact convex_pair 2 3
  · change convexM (fun _ => 0)
    intro t ht x y
    simp

theorem vertices (v : Vec) (h : ∀ i, v i = z ∨ v i = upper) (h₀ : v 0 = z) :
    ∃ a, v = vertex a := by
  have hs : ∀ a b c : Bool, ∃ y, bit y 0 = false ∧ bit y 1 = a ∧
      bit y 2 = b ∧ bit y 3 = c := by decide +kernel
  have he (i : Label) : v i = if decide (v i=upper) then upper else z := by
    by_cases h' : v i=upper
    · simp [h']
    · simp [(h i).resolve_right h']
  have hu : z < upper := by norm_num [z,upper,pMax]
  obtain ⟨a,g₀,g₁,g₂,g₃⟩ := hs (decide (v 1=upper)) (decide (v 2=upper)) (decide (v 3=upper))
  use a
  funext i
  have hs' : bit a i = decide (v i=upper) := by
    fin_cases i
    · simpa [h₀,hu.ne] using g₀
    · exact g₁
    · exact g₂
    · exact g₃
  rw [he i,vertex,tNum,hs']
  split <;> norm_num [upper,pMax,z]

theorem convex_bound {f : Vec → Square} (hf : convexM f) {X : Square}
    (h : ∀ a, f (vertex a) ≤ X) (v : Vec) (h₀ : v 0=z)
    (hv : ∀ i, v i ∈ Set.Icc z upper) : f v ≤ X := by
  have hu : z < upper := by norm_num [z,upper,pMax]
  suffices hh : ∀ s : Finset Label, ∀ w : Vec, w 0=z → (∀ i, w i ∈ Set.Icc z upper) →
      (∀ i, i ∉ s → w i=z ∨ w i=upper) → f w ≤ X from hh univ v h₀ hv (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w h₁ _ h₂
    obtain ⟨a,rfl⟩ := vertices w (by simpa using h₂) h₁
    exact h a
  | @insert a s ha ih =>
    intro w hw hm hx
    by_cases ha₀ : a=0
    · subst a
      refine ih w hw hm (fun i hi => ?_)
      by_cases h' : i=0
      · exact Or.inl (h' ▸ hw)
      · exact hx i (by simp [hi,h'])
    have hc (b : ℝ) (hb : b=z ∨ b=upper) : f (Function.update w a b) ≤ X := by
      apply ih _ (by simp [Ne.symm ha₀,hw])
      · intro i
        by_cases hi : i=a
        · subst i
          rcases hb with rfl|rfl <;> simp [hu.le]
        · simp [hi,hm i]
      · intro i hi
        by_cases hi' : i=a
        · subst i
          simpa using hb
        · simpa [hi'] using hx i (by simp [hi,hi'])
    let t := (w a-z)/(upper-z)
    have ht : t ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr (hm a).1) (sub_pos.mpr hu).le,
        (div_le_one (sub_pos.mpr hu)).mpr (sub_le_sub (hm a).2 le_rfl)⟩
    have hw' : (1-t) • Function.update w a z + t • Function.update w a upper = w := by
      funext i
      by_cases hi : i=a
      · subst i
        simp only [Pi.add_apply,Pi.smul_apply,Function.update_self,smul_eq_mul,t]
        have hu' := sub_pos.mpr hu
        field_simp
        ring
      · simp [hi]
        ring
    have h' := hf t ht (Function.update w a z) (Function.update w a upper)
    rw [hw'] at h'
    have sm {Y : Square} {r : ℝ} (hr : 0 ≤ r) (hy : Y ≤ X) : r • Y ≤ r • X := by
      rw [Matrix.le_iff] at hy ⊢
      rw [← smul_sub]
      exact hy.smul hr
    exact h'.trans ((add_le_add (sm (sub_nonneg.mpr ht.2) (hc z (.inl rfl)))
      (sm ht.1 (hc upper (.inr rfl)))).trans_eq (by rw [← add_smul,sub_add_cancel,one_smul]))

theorem box (t : Vec) (h₀ : t 0=z) (ht : ∀ i, t i ∈ Set.Icc z upper) (d : Mask) :
    B t d ≤ Matrix.of (G 0 (edge 0) d) :=
  convex_bound (convex_B d) (fun a => corner a d) t h₀ ht

end UnitaryCapacity.Corners

