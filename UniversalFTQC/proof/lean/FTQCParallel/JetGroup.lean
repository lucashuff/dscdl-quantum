module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-! # Stationary projective groups

Depth in the projective kernel always retains the scalar ambiguity
of the final depth. Reducing first and then killing the full center of
the smaller ring would lose some diagonal digits.
-/

@[expose] public section
noncomputable section
namespace FTQC.JetGroup
open Matrix Polynomial
open scoped MatrixGroups BigOperators
open scoped Classical

variable {R : Type} [CommRing R]

abbrev Two (R : Type) := Matrix (Fin 2) (Fin 2) R
abbrev Special (R : Type) [CommRing R] := SL(2,R)
abbrev Project (R : Type) [CommRing R] := PSL(2,R)

def proj (R : Type) [CommRing R] : Special R →* Project R :=
  QuotientGroup.mk' (Subgroup.center _)

theorem onto : Function.Surjective (proj R) := QuotientGroup.mk'_surjective _

def reduce (t : R) (i : ℕ) := Ideal.Quotient.mk (Ideal.span {t^i})

def level (t : R) (i : ℕ) : Subgroup (Special R) :=
  (Matrix.SpecialLinearGroup.map (n:=Fin 2) (reduce t i)).ker

instance level_normal (t : R) (i : ℕ) : (level t i).Normal :=
  MonoidHom.normal_ker _

theorem entry {t : R} {i : ℕ} (x y : R) :
    reduce t i x = reduce t i y ↔ t^i ∣ x - y := by
  rw [reduce,Ideal.Quotient.eq,Ideal.mem_span_singleton]

theorem at_level {t : R} {i : ℕ} (A : Special R) :
    A ∈ level t i ↔ ∀ j k, t^i ∣ A j k - (1 : Two R) j k := by
  rw [level,MonoidHom.mem_ker,Matrix.SpecialLinearGroup.ext_iff]
  have id := (Matrix.SpecialLinearGroup.map (n:=Fin 2) (reduce t i)).map_one
  conv_lhs => intro j k; rhs; rw [← id]
  simp only [← entry]
  rfl

def sub (t : R) (i : ℕ) : Subgroup (Project R) := (level t i).map (proj R)

instance sub_normal (t : R) (i : ℕ) : (sub t i).Normal :=
  Subgroup.Normal.map (inferInstanceAs (level t i).Normal) _ onto

abbrev Kernel (t : R) := ↥(sub t 1)

theorem lift {t : R} (x : Kernel t) : ∃ A ∈ level t 1, proj R A = x.val := x.property

def stage (t : R) (i : ℕ) : Kernel t →* Project R ⧸ sub t (i+1) :=
  (QuotientGroup.mk' (sub t (i+1))).comp (sub t 1).subtype

theorem first {t : R} (x y : Kernel t) : stage t 0 x = stage t 0 y := by
  have f (z : Kernel t) : stage t 0 z = 1 := QuotientGroup.eq_one_iff _ |>.mpr z.property
  rw [f,f]

variable {t : R} {i e : ℕ}

theorem stage_eq (x y : Kernel t) :
    stage t i x = stage t i y ↔ x.val * y.val⁻¹ ∈ sub t (i+1) := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul]
  exact QuotientGroup.eq_one_iff _

theorem last (h : t^e = 0) : Function.Injective (stage t e) := by
  intro x y eq
  obtain ⟨A,w,a⟩ := (stage_eq x y).mp eq
  have one : A = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro j k
    have v := (at_level A).mp w j k
    rw [pow_succ,h,zero_mul,zero_dvd_iff,sub_eq_zero] at v
    exact v
  apply Subtype.ext
  rw [one,map_one] at a
  exact mul_inv_eq_one.mp a.symm

theorem reduced (x y : Special R) :
    Matrix.SpecialLinearGroup.map (reduce t i) x = Matrix.SpecialLinearGroup.map (reduce t i) y ↔
    ∀ j k, t^i ∣ x j k - y j k := by
  rw [Matrix.SpecialLinearGroup.ext_iff]
  exact forall_congr' fun j => forall_congr' fun k => entry _ _

theorem commute {A B : Special R} (a : A ∈ level t i) (b : B ∈ level t 1) :
    Matrix.SpecialLinearGroup.map (reduce t (i+1)) (A*B) =
      Matrix.SpecialLinearGroup.map (reduce t (i+1)) (B*A) := by
  let X := A.val - 1
  let Y := B.val - 1
  have s (j k) : t^i ∣ X j k := (at_level A).mp a j k
  have u (j k) : t ∣ Y j k := by simpa only [pow_one] using! (at_level B).mp b j k
  have h : (A*B).val - (B*A).val = X*Y - Y*X := by
    simp only [X,Y,Matrix.SpecialLinearGroup.coe_mul,sub_mul,mul_sub,mul_one,one_mul]
    abel
  apply (reduced _ _).mpr
  intro j k
  change t^(i+1) ∣ ((A*B).val - (B*A).val) j k
  rw [h,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,pow_succ]
  apply dvd_sub
  · exact Finset.dvd_sum fun w _ => mul_dvd_mul (s j w) (u w k)
  rw [mul_comm]
  exact Finset.dvd_sum fun w _ => mul_dvd_mul (u j w) (s w k)

theorem central (x y : Kernel t) (h : stage t i x = stage t i y) (z : Kernel t) :
    Commute (stage t (i+1) (x*y⁻¹)) (stage t (i+1) z) := by
  obtain ⟨A,a,ea⟩ := (stage_eq x y).mp h
  obtain ⟨B,b,eb⟩ := lift z
  change stage _ _ _ * _ = _ * _
  rw [← map_mul,← map_mul,stage_eq]
  change x.val * y.val⁻¹ * z.val * (z.val * (x.val * y.val⁻¹))⁻¹ ∈ _
  rw [← ea,← eb,← map_mul,← map_mul,← map_inv,← map_mul]
  refine ⟨_,?_,rfl⟩
  change A*B*(B*A)⁻¹ ∈ level t (i+1+1)
  rw [level,MonoidHom.mem_ker,map_mul,map_inv,commute a b,mul_inv_cancel]

/-- Only reductions of scalars that exist at full depth are free. -/
theorem scalar_match (A B : Special R) (h : proj R A = proj R B) :
    ∃ c : R, c^2 = 1 ∧ ∀ j k, A j k = c * B j k := by
  have g : A*B⁻¹ ∈ Subgroup.center (Special R) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change proj R (A*B⁻¹) = 1
    rw [map_mul,map_inv,h,mul_inv_cancel]
  obtain ⟨c,p,e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp g
  refine ⟨c,by simpa using p,?_⟩
  have f : A.val = Matrix.scalar (Fin 2) c * B.val := by
    rw [e,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel_right]
  intro j k
  rw [f]
  simp [Matrix.mul_apply,Matrix.scalar_apply,Matrix.diagonal_apply,ite_mul]

def center (c : R) (hc : c^2 = 1) : Special R :=
  ⟨Matrix.scalar (Fin 2) c, by simpa using hc⟩

theorem center_proj {c : R} (h : c^2 = 1) : proj R (center c h) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨c,by simpa using h,rfl⟩

theorem center_act {c : R} (h : c^2 = 1) (B : Special R) (j k) :
    (center c h * B) j k = c * B j k := by
  change (Matrix.scalar (Fin 2) c * B.val) j k = _
  simp [Matrix.mul_apply,Matrix.scalar_apply,Matrix.diagonal_apply,ite_mul]

theorem compare {x y : Kernel t} {A B : Special R} (a : proj R A = x.val)
    (b : proj R B = y.val) :
    stage t i x = stage t i y ↔
      ∃ c : R, c^2 = 1 ∧ ∀ j k, t^(i+1) ∣ A j k - c*B j k := by
  rw [stage_eq,← a,← b]
  constructor
  · rintro ⟨D,h,e⟩
    have E : proj R A = proj R (D*B) := by rw [map_mul,e,inv_mul_cancel_right]
    obtain ⟨c,w,f⟩ := scalar_match A _ E
    refine ⟨c,w,?_⟩
    have m : D ∈ level t (i+1) := h
    rw [level,MonoidHom.mem_ker] at m
    have eq : Matrix.SpecialLinearGroup.map (reduce t (i+1)) (D*B) =
        Matrix.SpecialLinearGroup.map (reduce t (i+1)) B := by rw [map_mul,m,one_mul]
    intro j k
    rw [f,← mul_sub]
    exact dvd_mul_of_dvd_right ((reduced _ _).mp eq j k) _
  · rintro ⟨c,w,f⟩
    let D := center c w * B
    have e : Matrix.SpecialLinearGroup.map (reduce t (i+1)) A =
        Matrix.SpecialLinearGroup.map (reduce t (i+1)) D := by
      apply (reduced _ _).mpr
      intro j k
      simp only [D,center_act]
      exact f j k
    refine ⟨A*D⁻¹,?_,?_⟩
    · change A*D⁻¹ ∈ level t (i+1)
      rw [level,MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
    rw [map_mul,map_inv,show proj R D = proj R B by unfold D; rw [map_mul,center_proj,one_mul]]


variable [CharP R 2]

omit [CharP R 2] in
theorem times (A B : Special R) (i j : Fin 2) :
    (A*B) i j = A i 0 * B 0 j + A i 1 * B 1 j :=
  by change (A.val * B.val) i j = _; rw [Matrix.mul_apply,Fin.sum_univ_two]

def U (x : R) : Special R := ⟨!![1,x;0,1],by simp⟩
def L (x : R) : Special R := ⟨!![1,0;x,1],by simp⟩
def V (x : R) : Special R :=
  ⟨!![1+x,x;x,1+x],by
    rw [Matrix.det_fin_two_of]
    linear_combination x * (CharTwo.two_eq_zero (R:=R))⟩

omit [CharP R 2] in
theorem U_add (x y : R) : U (x+y) = U x * U y := by
  ext i j
  rw [times]
  fin_cases i <;> fin_cases j <;> simp [U,add_comm]

omit [CharP R 2] in
theorem L_add (x y : R) : L (x+y) = L x * L y := by
  ext i j
  rw [times]
  fin_cases i <;> fin_cases j <;> simp [L,add_comm]

theorem V_add (x y : R) : V (x+y) = V x * V y := by
  ext i j
  rw [times]
  fin_cases i <;> fin_cases j <;> simp [V] <;>
    linear_combination -(x*y) * (CharTwo.two_eq_zero (R:=R))

@[simp] theorem V_zero : V (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V]

@[simp] theorem V_sq (x : R) : V x * V x = 1 := by
  rw [← V_add,CharTwo.add_self_eq_zero,V_zero]

omit [CharP R 2] in
theorem U_in {x : R} (h : t ∣ x) : U x ∈ level t 1 := by
  rw [at_level]; intro i j
  fin_cases i <;> fin_cases j <;> simp [U,h]

omit [CharP R 2] in
theorem L_in {x : R} (h : t ∣ x) : L x ∈ level t 1 := by
  rw [at_level]; intro i j
  fin_cases i <;> fin_cases j <;> simp [L,h]

theorem V_in {x : R} (h : t ∣ x) : V x ∈ level t 1 := by
  rw [at_level]; intro i j
  fin_cases i <;> fin_cases j <;> simp [V,h]

/-- Bottom row and one corner of the factorization. -/
theorem bottom (u v w : R) :
    (U u * L v * V w) 1 0 = v + (v+1)*w ∧
    (U u * L v * V w) 1 1 = 1 + (v+1)*w ∧
    (U u * L v * V w) 0 1 = u + w + u*(v+1)*w := by
  simp only [times]
  simp [U,L,V]
  constructor
  · ring
  constructor <;> ring

omit [CharP R 2] in
theorem normalized (A : Special R) (h : A 1 1 = 1) :
    A = U (A 0 1) * L (A 1 0) := by
  have e := A.property
  rw [Matrix.det_fin_two,h,mul_one,sub_eq_iff_eq_add] at e
  ext i j
  rw [times]
  fin_cases i <;> fin_cases j <;>
    simp [U,L,e,h]

theorem right_V (A : Special R) (x : R) :
    (A*V x) 1 1 = A 1 1 + (A 1 0 + A 1 1)*x := by
  rw [times]
  simp [V]
  ring


/-- The square-zero cutoff and a section of the low coefficients. -/
structure Data (t : R) (e c : ℕ) where
  positive : 1 ≤ c
  nil : t^e = 0
  square : ∀ x : R, x^2 = 0 ↔ t^c ∣ x
  low : Set R
  inside : ∀ x ∈ low, t ∣ x
  unique : ∀ x ∈ low, ∀ y ∈ low, t^c ∣ x-y → x = y
  trunc : ∀ x, t ∣ x → ∃ w ∈ low, t^c ∣ x-w

variable {c : ℕ}
namespace Data

variable (D : Data t e c)
include D

omit [CharP R 2] in
theorem unit {x : R} (h : t ∣ x) : IsUnit (x+1) := by
  apply IsNilpotent.isUnit_add_one
  obtain ⟨y,rfl⟩ := h
  exact ⟨e,by rw [mul_pow,D.nil,zero_mul]⟩

theorem scalar (x : R) : x^2 = 1 ↔ t^c ∣ x-1 := by
  rw [← D.square,sub_sq,CharTwo.two_eq_zero (R:=R),zero_mul,zero_mul,sub_zero,one_pow,
    ← eq_neg_iff_add_eq_zero,CharTwo.neg_one_eq_one]

theorem complete (A : Special R) (h : A ∈ level t 1) :
    ∃ u v w : R, t ∣ u ∧ t ∣ v ∧ w ∈ D.low ∧ proj R (U u * L v * V w) = proj R A := by
  have h₀ : t ∣ A 1 0 := by simpa using! (at_level A).mp h 1 0
  have h₁ : t ∣ A 1 1 - 1 := by simpa using! (at_level A).mp h 1 1
  have hu : IsUnit (A 1 0 + A 1 1) := by
    have s := D.unit (dvd_add h₀ h₁)
    rwa [add_assoc,sub_add_cancel] at s
  obtain ⟨a,ha⟩ := hu
  let x := (1 - A 1 1) * (a⁻¹).val
  have hx : t ∣ x := dvd_mul_of_dvd_left (dvd_sub_comm.mp h₁) _
  obtain ⟨w,hw,z⟩ := D.trunc x hx
  let B := A * V w
  have eq : B 1 1 - 1 = (A 1 0 + A 1 1) * (w - x) := by
    have g : (A 1 0 + A 1 1)*x = 1 - A 1 1 := by
      rw [← ha]; unfold x
      rw [mul_left_comm,Units.mul_inv,mul_one]
    rw [mul_sub,g]; unfold B; rw [right_V]; ring
  have b : t^c ∣ B 1 1 - 1 := by
    rw [eq]; exact dvd_mul_of_dvd_right (dvd_sub_comm.mp z) _
  have sq := (D.scalar _).mpr b
  let C := center (B 1 1) sq * B
  have cc (j k) : C j k = B 1 1 * B j k := center_act sq B j k
  have norm : C 1 1 = 1 := by rw [cc,← pow_two,sq]
  have small : B ∈ level t 1 := (level t 1).mul_mem h (V_in (D.inside _ hw))
  have use (i j : Fin 2) (ne : i ≠ j) : t ∣ C i j := by
    rw [cc]
    exact dvd_mul_of_dvd_right (by simpa [Matrix.one_apply,ne] using! (at_level B).mp small i j) _
  refine ⟨_,_,w,use 0 1 (by decide),use 1 0 (by decide),hw,?_⟩
  rw [← normalized C norm]
  unfold C B
  rw [mul_assoc,mul_assoc,V_sq,mul_one,map_mul,center_proj,one_mul]


omit D in
theorem sum (u v w : R) :
    (U u * L v * V w) 1 0 + (U u * L v * V w) 1 1 = v+1 := by
  obtain ⟨a,b,_⟩ := bottom u v w
  rw [a,b,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

omit D in
theorem corner (u v w : R) :
    (U u * L v * V w) 0 1 = u * (U u * L v * V w) 1 1 + w := by
  obtain ⟨_,b,k⟩ := bottom u v w
  rw [k,b]; ring

/-- The same three factors are visible at every filtration step. -/
theorem stable {u v w a b z k : R} {n : ℕ} (hv : t ∣ v) (hw : w ∈ D.low) (hz : z ∈ D.low)
    (hk : k^2 = 1) (h : ∀ i j, t^n ∣ (U u * L v * V w) i j - k*(U a * L b * V z) i j) :
    t^n ∣ u - a ∧ t^n ∣ v - b ∧ t^n ∣ w - z := by
  have agree (m : ℕ) (le : m ≤ n) (i j : Fin 2) :
      reduce t m ((U u * L v * V w) i j) =
      reduce t m k * reduce t m ((U a * L b * V z) i j) := by
    rw [← map_mul,entry]
    exact (pow_dvd_pow t le).trans (h i j)
  have pair (m) (le : m ≤ n) :
      reduce t m (v+1) = reduce t m k * reduce t m (b+1) := by
    rw [← sum u v w,← sum a b z,map_add,map_add,mul_add,agree m le,agree m le]
  have endpt (m) (le : m ≤ n) :
      1 + reduce t m (v+1) * reduce t m w =
        reduce t m k + reduce t m (v+1) * reduce t m z := by
    have E := agree m le 1 1
    rw [(bottom _ _ _).2.1,(bottom _ _ _).2.1,map_add,map_add,map_mul,map_mul,
      map_one,mul_add,mul_one,← mul_assoc,← pair m le] at E
    exact E
  let m := min c n
  have kn : reduce t m k = 1 := by
    rw [← map_one (reduce t m),entry]
    exact (pow_dvd_pow _ (min_le_left c n)).trans ((D.scalar _).mp hk)
  have low : t^m ∣ w-z := by
    have hh := endpt m (min_le_right c n)
    rw [kn] at hh
    have unit := (D.unit hv).map (reduce t m)
    exact (entry _ _).mp (unit.mul_left_cancel (add_left_cancel hh))
  have wz : t^n ∣ w-z := by
    rcases le_total c n with q|q
    · rw [show m = c from min_eq_left q] at low
      rw [D.unique _ hw _ hz low,sub_self]; exact dvd_zero _
    rwa [show m = n from min_eq_right q] at low
  have ez : reduce t n w = reduce t n z := (entry _ _).mpr wz
  have ek : reduce t n k = 1 := by
    have hh := endpt n le_rfl
    rw [ez] at hh
    exact (add_right_cancel hh).symm
  have eb := pair n le_rfl
  rw [ek,one_mul,map_add,map_add] at eb
  refine ⟨?_,(entry _ _).mp (add_right_cancel eb),wz⟩
  have c₀ := agree n le_rfl 0 1
  have c₁ := agree n le_rfl 1 1
  rw [ek,one_mul] at c₁
  rw [corner,corner,ek,one_mul,map_add,map_add,map_mul,map_mul,ez,← c₁] at c₀
  have unit : IsUnit ((U u * L v * V w) 1 1) := by
    rw [(bottom _ _ _).2.1,add_comm]
    exact D.unit (dvd_mul_of_dvd_right (D.inside _ hw) _)
  exact (entry _ _).mp ((unit.map (reduce t n)).mul_right_cancel (add_right_cancel c₀))


end Data

def member (A : Special R) (h : A ∈ level t 1) : Kernel t :=
  ⟨proj R A,⟨A,h,rfl⟩⟩

abbrev Axis (t : R) := {x : R // t ∣ x}

def up (x : Axis t) : Kernel t := member (U x.val) (U_in x.property)
def lo (x : Axis t) : Kernel t := member (L x.val) (L_in x.property)
def turn (x : Axis t) : Kernel t := member (V x.val) (V_in x.property)

namespace Data
variable (D : Data t e c)

abbrev Triple := Axis t × Axis t × D.low

def project (x : D.low) : Axis t := ⟨x.val,D.inside _ x.property⟩

def build (x : D.Triple) : Kernel t := up x.1 * lo x.2.1 * turn (D.project x.2.2)

theorem built (x : D.Triple) :
    proj R (U x.1.val * L x.2.1.val * V x.2.2.val) = (D.build x).val := by
  rw [map_mul,map_mul]; rfl

theorem close {x y : D.Triple} (h : stage t i (D.build x) = stage t i (D.build y)) :
    t^(i+1) ∣ x.1.val - y.1.val ∧ t^(i+1) ∣ x.2.1.val - y.2.1.val ∧
    t^(i+1) ∣ x.2.2.val - y.2.2.val := by
  obtain ⟨k,hk,p⟩ := (compare (D.built x) (D.built y)).mp h
  exact D.stable x.2.1.property x.2.2.property y.2.2.property hk p

theorem bijective : Function.Bijective D.build := by
  constructor
  · intro x y h
    obtain ⟨a,b,c⟩ := D.close (congrArg (stage t e) h)
    simp only [pow_succ,D.nil,zero_mul,zero_dvd_iff,sub_eq_zero] at a b c
    exact Prod.ext (Subtype.ext a) (Prod.ext (Subtype.ext b) (Subtype.ext c))
  intro y
  obtain ⟨A,hA,h⟩ := lift y
  obtain ⟨u,v,w,hu,hv,hw,k⟩ := D.complete A hA
  let x : D.Triple := (⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩)
  exact ⟨x,Subtype.ext ((D.built x).symm.trans (k.trans h))⟩

def split : Kernel t ≃ D.Triple := (Equiv.ofBijective _ D.bijective).symm

theorem recover (x : Kernel t) : D.build (D.split x) = x := D.split.symm_apply_apply _

theorem close_at {x y : Kernel t} (h : stage t i x = stage t i y) :
    t^(i+1) ∣ (D.split x).1.val - (D.split y).1.val ∧
    t^(i+1) ∣ (D.split x).2.1.val - (D.split y).2.1.val ∧
    t^(i+1) ∣ (D.split x).2.2.val - (D.split y).2.2.val := by
  apply D.close
  rw [D.recover,D.recover,h]

def top (x : Kernel t) := up (D.split x).1
def bottom (x : Kernel t) := lo (D.split x).2.1
def last (x : Kernel t) := turn (D.project (D.split x).2.2)

theorem prod (x : Kernel t) : D.top x * D.bottom x * D.last x = x := D.recover x

theorem congruent {x y : Kernel t} (h : stage t i x = stage t i y) :
    stage t i (D.top x) = stage t i (D.top y) ∧
    stage t i (D.bottom x) = stage t i (D.bottom y) ∧
    stage t i (D.last x) = stage t i (D.last y) := by
  obtain ⟨a,b,g⟩ := D.close_at h
  refine ⟨?_,?_,?_⟩
  · apply (compare (A:=U (D.split x).1.val) (B:=U (D.split y).1.val) rfl rfl).mpr
    refine ⟨1,by simp,?_⟩
    intro j k
    fin_cases j <;> fin_cases k <;> simp [U,a]
  · apply (compare (A:=L (D.split x).2.1.val) (B:=L (D.split y).2.1.val) rfl rfl).mpr
    refine ⟨1,by simp,?_⟩
    intro j k
    fin_cases j <;> fin_cases k <;> simp [L,b]
  · apply (compare (A:=V (D.split x).2.2.val) (B:=V (D.split y).2.2.val) rfl rfl).mpr
    refine ⟨1,by simp,?_⟩
    intro j k
    fin_cases j <;> fin_cases k <;> simp [V,g]
end Data


namespace Trunc
variable (F : Type) [Field F] (e : ℕ)

/-- Characteristic two will enter in identifying the center, but is
not needed for positional coordinates in this ring. -/
abbrev A := AdjoinRoot ((X : F[X])^e)
def τ : A F e := AdjoinRoot.root _
abbrev put := AdjoinRoot.mk ((X : F[X])^e)
def half (n : ℕ) := (n+1)/2

theorem Xpow (i : ℕ) : put F e (X^i) = (τ F e)^i := by
  rw [map_pow]
  rfl

theorem nil : τ F e ^ e = 0 := by
  rw [← Xpow]
  exact AdjoinRoot.mk_eq_zero.mpr dvd_rfl

instance [NeZero e] : Nontrivial (A F e) := by
  apply (AdjoinRoot.nontrivial_iff_of_monic (monic_X_pow e)).mpr
  rw [degree_X_pow]
  exact_mod_cast NeZero.pos e

instance [NeZero e] [CharP F 2] : CharP (A F e) 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap F (A F e)) (CharTwo.two_eq_zero (R:=F)))

instance [Finite F] : Finite (A F e) := by
  let := (monic_X_pow (R:=F) e).finite_adjoinRoot
  exact Module.finite_of_finite F

variable {F e} {i : ℕ}

theorem divisibility (hi : i ≤ e) (P : F[X]) :
    τ F e ^ i ∣ put F e P ↔ X^i ∣ P := by
  rw [← Xpow]
  refine ⟨?_,map_dvd _⟩
  rintro ⟨y,hy⟩
  obtain ⟨Q,rfl⟩ := AdjoinRoot.mk_surjective y
  have h : put F e (P - X^i * Q) = 0 := by
    rw [map_sub,map_mul,hy]
    exact sub_self _
  exact (dvd_sub_left (dvd_mul_right (X^i) Q)).mp
    ((pow_dvd_pow X hi).trans (AdjoinRoot.mk_eq_zero.mp h))

theorem cancel_square (e : ℕ) (P : F[X]) :
    X^e ∣ P^2 → X^(half e) ∣ P := by
  induction e using Nat.twoStepInduction generalizing P with
  | zero => simp [half]
  | one =>
    simp only [pow_one,show half 1 = 1 by decide]
    exact prime_X.dvd_of_dvd_pow
  | more e _ _ =>
    intro h
    obtain ⟨Q,rfl⟩ := prime_X.dvd_of_dvd_pow ((dvd_pow_self X (by omega : e+2 ≠ 0)).trans h)
    rw [pow_add,mul_pow,mul_comm (X^e),mul_dvd_mul_iff_left (pow_ne_zero 2 X_ne_zero)] at h
    rw [show half (e+2) = half e + 1 by unfold half; omega,pow_succ',mul_dvd_mul_iff_left X_ne_zero]
    solve_by_elim

variable (F e)

theorem square (x : A F e) : x^2 = 0 ↔ τ F e ^ half e ∣ x := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  change put F e P ^ 2 = 0 ↔ _
  rw [← map_pow,AdjoinRoot.mk_eq_zero,divisibility (by unfold half; omega)]
  refine ⟨cancel_square _ _, fun h => ?_⟩
  exact dvd_trans (pow_dvd_pow X (show e ≤ half e * 2 by unfold half; omega))
    (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h 2)

def low (c : ℕ) : Set (A F e) :=
  {x | ∃ P : F[X], P.degree < (X^c : F[X]).degree ∧ X ∣ P ∧ put F e P = x}

variable {F e} {c : ℕ}

theorem determined (hc : c ≤ e) {P Q : F[X]} (p : P.degree < (X^c : F[X]).degree)
    (q : Q.degree < (X^c : F[X]).degree) (a : τ F e ^ c ∣ put F e P - put F e Q) :
    P = Q := by
  rw [← map_sub,divisibility hc] at a
  have b := modByMonic_eq_of_dvd_sub (monic_X_pow c) a
  rwa [(modByMonic_eq_self_iff (monic_X_pow _)).mpr p,
    (modByMonic_eq_self_iff (monic_X_pow _)).mpr q] at b

theorem truncate (hc : 1 ≤ c) (x : A F e) (hx : τ F e ∣ x) :
    ∃ w ∈ low F e c, τ F e ^ c ∣ x-w := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := AdjoinRoot.mk_surjective y
  let P : F[X] := X * Q
  change ∃ w ∈ low F e c, τ F e ^ c ∣ put F e X * put F e Q - w
  rw [← map_mul]
  have h := dvd_modByMonic_sub P (X^c)
  have a : X ∣ P %ₘ X^c :=
    (dvd_sub_left (show X ∣ P from dvd_mul_right _ _)).mp
      ((dvd_pow_self _ (by omega : c ≠ 0)).trans h)
  refine ⟨_,⟨_,degree_modByMonic_lt _ (monic_X_pow c),a,rfl⟩,?_⟩
  rw [← map_sub,← Xpow]
  exact map_dvd _ (dvd_sub_comm.mp h)

variable (F e)
def data [NeZero e] : Data (τ F e) e (half e) where
  positive := by have := NeZero.pos e; unfold half; omega
  nil := nil F e
  square := square F e
  low := low F e (half e)
  inside := by
    rintro _ ⟨P,_,p,rfl⟩
    exact map_dvd (put F e) p
  unique := by
    rintro _ ⟨P,p,_,rfl⟩ _ ⟨Q,q,_,rfl⟩ h
    rw [determined (by unfold half; omega) p q h]
  trunc := truncate (by have := NeZero.pos e; unfold half; omega)

/-! The two orbit seeds X and X² share the same advancing diagonal.
The i-th row has degree i+1, including the last incomplete pair. -/
def row (i : ℕ) : F[X] := X^(i%2+1) * (X+C 1)^(2*(i/2))

theorem row_monic (i : ℕ) : (row F i).Monic :=
  (monic_X_pow _).mul ((monic_X_add_C _).pow _)

theorem row_degree (i : ℕ) : (row F i).natDegree = i+1 := by
  rw [row,natDegree_mul (monic_X_pow _).ne_zero ((monic_X_add_C _).pow _).ne_zero,
    natDegree_X_pow,natDegree_pow,natDegree_X_add_C]
  omega

theorem row_dvd (i : ℕ) : X ∣ row F i :=
  dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _

theorem row_top (i : ℕ) : (row F i).coeff (i+1) = 1 :=
  row_degree F i ▸ (row_monic F i).coeff_natDegree

variable {F e} {n : ℕ}
def series (x : Fin n → F) : F[X] := ∑ i, C (x i) * row F i.val

theorem series_add (x y : Fin n → F) : series (x+y) = series x + series y := by
  simp [series,add_mul,Finset.sum_add_distrib]

theorem series_dvd (x : Fin n → F) : X ∣ series x :=
  Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (row_dvd F i.val) _

theorem series_lt (x : Fin n → F) :
    (series x).degree < (X^(n+1) : F[X]).degree := by
  rw [degree_X_pow,degree_lt_iff_coeff_zero]
  intro m hm
  rw [series,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [row_degree]; omega),mul_zero]

theorem snoc (x : Fin (n+1) → F) :
    series x = series (fun i : Fin n => x i.castSucc) + C (x (Fin.last n)) * row F n :=
  Fin.sum_univ_castSucc _

theorem read_last (x : Fin (n+1) → F) : (series x).coeff (n+1) = x (Fin.last n) := by
  have h := series_lt (fun i : Fin n => x i.castSucc)
  rw [degree_X_pow,degree_lt_iff_coeff_zero] at h
  rw [snoc,coeff_add,h _ le_rfl,zero_add,coeff_C_mul,row_top,mul_one]

theorem series_inj : Function.Injective (@series F _ n) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro x y h
    have a : x (Fin.last n) = y (Fin.last n) := by rw [← read_last x,h,read_last]
    rw [snoc,snoc y,a,add_left_inj] at h
    exact funext (Fin.lastCases a (fun j => congrFun (ih h) j))

theorem series_full (P : F[X]) (d : P.degree < (X^(n+1) : F[X]).degree)
    (x : X ∣ P) : ∃ y : Fin n → F, series y = P := by
  induction n generalizing P with
  | zero =>
    refine ⟨0,?_⟩
    rw [pow_one] at d
    have h : P = 0 := by
      by_contra ne
      exact (not_le.mpr d) (degree_le_of_dvd x ne)
    simp [h,series]
  | succ n ih =>
    let z := P.coeff (n+1)
    let Q := P - C z * row F n
    have ds : Q.degree < (X^(n+1) : F[X]).degree := by
      rw [degree_X_pow,degree_lt_iff_coeff_zero] at d ⊢
      intro m hm
      unfold Q
      rw [coeff_sub,coeff_C_mul]
      rcases hm.eq_or_lt with h|h
      · subst m
        rw [row_top,mul_one]
        exact sub_self _
      rw [d m h,coeff_eq_zero_of_natDegree_lt (by rw [row_degree]; omega)]
      simp
    obtain ⟨y,hy⟩ := ih Q ds (dvd_sub x (dvd_mul_of_dvd_right (row_dvd F _) _))
    refine ⟨Fin.lastCases z y,?_⟩
    rw [snoc]
    simp only [Fin.lastCases_castSucc,Fin.lastCases_last,hy,Q,sub_add_cancel]

abbrev Label (n : ℕ) := Fin n → ZMod 2
abbrev Binary (F : Type) [Field F] (j : ℕ) := Label j ≃+ F
variable {j : ℕ} (b : Binary F j)

def pack (x : Label (n*j)) (i : Fin n) : F :=
  b (fun k => x (finProdFinEquiv (i,k)))

theorem pack_bijective : Function.Bijective (pack (n:=n) b) := by
  constructor
  · intro x y h
    funext i
    obtain ⟨⟨l,k⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact congrFun (b.injective (congrFun h l)) k
  intro x
  refine ⟨fun i => b.symm (x (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2,?_⟩
  funext i
  simp [pack]

theorem pack_add (x y : Label (n*j)) : pack b (x+y) = pack b x + pack b y :=
  funext fun _ => map_add b _ _

theorem pack_bit (i : Fin n) (k : Fin j) :
    series (pack b (Pi.single (finProdFinEquiv (i,k)) 1)) =
    C (b (Pi.single k 1)) * row F i.val := by
  have a (l : Fin n) :
      pack b (Pi.single (finProdFinEquiv (i,k)) 1) l =
      if l = i then b (Pi.single k 1) else 0 := by
    unfold pack
    split
    next h => subst l; apply congrArg b; funext d; simp [Pi.single_apply]
    next h => rw [← map_zero b]; apply congrArg b; funext d; simp [h]
  rw [series,Finset.sum_eq_single i]
  · simp [a]
  · intro l _ h; simp [a,h]
  simp

variable (e)
def digit (x : Label (n*j)) : A F e := put F e (series (pack b x))

theorem digit_mem (x : Label (n*j)) : digit e b x ∈ low F e (n+1) :=
  ⟨_,series_lt _,series_dvd _,rfl⟩

theorem digit_x (x : Label (n*j)) : τ F e ∣ digit e b x :=
  map_dvd (put F e) (series_dvd _)

theorem digit_add (x y : Label (n*j)) : digit e b (x+y) = digit e b x + digit e b y := by
  simp only [digit,pack_add,series_add,map_add]

theorem digit_inj (h : n+1 ≤ e) : Function.Injective (digit (n:=n) e b) := by
  intro x y a
  apply (pack_bijective b).1
  apply series_inj
  refine determined h (series_lt _) (series_lt _) ?_
  change τ F e ^ (n+1) ∣ digit e b x - digit e b y
  rw [a,sub_self]
  exact dvd_zero _

theorem digit_full {x : A F e} (h : x ∈ low F e (n+1)) :
    ∃ v : Label (n*j), digit e b v = x := by
  obtain ⟨P,d,a,rfl⟩ := h
  obtain ⟨y,rfl⟩ := series_full P d a
  obtain ⟨v,rfl⟩ := (pack_bijective b).2 y
  exact ⟨v,rfl⟩

theorem low_all [NeZero e] : low F e e = {x | τ F e ∣ x} := by
  ext x
  constructor
  · rintro ⟨P,_,p,rfl⟩
    exact map_dvd (put F e) p
  intro hx
  obtain ⟨w,hw,h⟩ := truncate (NeZero.pos e) x hx
  rw [nil,zero_dvd_iff,sub_eq_zero] at h
  exact h.symm ▸ hw

def seed (k : Fin j) (l : ℕ) : A F e :=
  put F e (C (b (Pi.single k 1))) * τ F e ^ (l%2+1)

theorem seed_x (k : Fin j) (l : ℕ) : τ F e ∣ seed e b k l :=
  dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero _)) _

theorem digit_bit (i : Fin n) (k : Fin j) :
    digit e b (Pi.single (finProdFinEquiv (i,k)) 1) =
      seed e b k i.val * (τ F e + 1)^(2*(i.val/2)) := by
  rw [digit,pack_bit,row,map_mul,map_mul,Xpow,map_pow,map_add,map_one,map_one,seed,mul_assoc]
  rfl

end Trunc

/-! Each coordinate advances by the same scalar multiplier, in three
different frames. These are elements of the projective *kernel*. -/
structure Rail (t : R) where
  ray : R → Special R
  inside : ∀ x, t ∣ x → ray x ∈ level t 1
  add : ∀ x y, ray (x+y) = ray x * ray y
  step : Special R
  small : step ∈ level t 1
  scale : ∀ x, step * ray x = ray (x*(t+1)^2) * step

namespace Rail
variable (a : Rail t)
def move : Kernel t := member a.step a.small
def call (x : R) (h : t ∣ x) : Kernel t := member (a.ray x) (a.inside x h)

omit [CharP R 2] in
theorem combine (x y : R) (hx : t ∣ x) (hy : t ∣ y) :
    a.call (x+y) (dvd_add hx hy) = a.call x hx * a.call y hy := by
  apply Subtype.ext
  change proj R (a.ray _) = proj R (a.ray _) * proj R (a.ray _)
  rw [a.add,map_mul]

omit [CharP R 2] in
theorem power (x : R) (m : ℕ) (h : t ∣ x) :
    a.move ^ m * a.call x h =
      a.call (x*(t+1)^(2*m)) (dvd_mul_of_dvd_left h _) * a.move ^ m := by
  have w : a.step ^ m * a.ray x = a.ray (x*(t+1)^(2*m)) * a.step ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_assoc,ih,← mul_assoc,a.scale,mul_assoc,
        Nat.mul_succ,pow_add,← mul_assoc x]
  apply Subtype.ext
  change proj R a.step ^ m * proj R (a.ray x) =
    proj R (a.ray _) * proj R a.step ^ m
  simp only [← map_pow,← map_mul,w]

omit [CharP R 2] in
theorem other {u : R} (h : (t+1)*u = 1) : t ∣ u-1 := by
  use -u
  linear_combination h

def diagSL {x y : R} (h : x*y = 1) : Special R := ⟨!![x,0;0,y],by simp [h]⟩

def upper {u : R} (h : (t+1)*u = 1) : Rail t where
  ray := U
  inside := fun _ => U_in
  add := U_add
  step := diagSL h
  small := by
    rw [at_level]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [diagSL,other h]
  scale := by
    intro x
    ext i j
    rw [times,times]
    fin_cases i <;> fin_cases j <;> simp [diagSL,U]
    linear_combination -(t+1)*x*h

def lower {u : R} (h : (t+1)*u = 1) : Rail t where
  ray := L
  inside := fun _ => L_in
  add := L_add
  step := diagSL ((mul_comm _ _).trans h)
  small := by
    rw [at_level]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [diagSL,other h]
  scale := by
    intro x
    ext i j
    rw [times,times]
    fin_cases i <;> fin_cases j <;> simp [diagSL,L]
    linear_combination -(t+1)*x*h

theorem slant (x : R) : L 1 * U x = V x * L 1 := by
  ext i j
  rw [times,times]
  fin_cases i <;> fin_cases j <;> simp [L,U,V,add_comm] <;>
    linear_combination (-x)*(CharTwo.two_eq_zero (R:=R))

def third {u : R} (h : (t+1)*u = 1) : Rail t where
  ray := V
  inside := fun _ => V_in
  add := V_add
  step := L 1 * (upper h).step * (L 1)⁻¹
  small := (level_normal t 1).conj_mem _ (upper h).small _
  scale := by
    intro x
    have z : (L 1)⁻¹ * V x = U x * (L 1)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,slant,mul_inv_cancel_right]
    rw [mul_assoc,z,← mul_assoc, mul_assoc (L 1) _ (U x)]
    have s : (upper h).step * U x = U (x*(t+1)^2) * (upper h).step := (upper h).scale x
    rw [s,← mul_assoc,slant]
    simp only [mul_assoc]
end Rail

namespace Trunc
variable {F : Type} [Field F] {n j : ℕ} (e : ℕ)
variable (b : Binary F j) (a : Rail (τ F e))

abbrev Key (j : ℕ) := Option (Fin j × Fin 2)

def generator : Key j → Kernel (τ F e)
  | none => a.move⁻¹
  | some (k,l) => a.call _ (seed_x e b k l.val)

def word (x : Label (n*j)) : Kernel (τ F e) := a.call _ (digit_x e b x)

theorem word_add (x y : Label (n*j)) :
    word e b a (x+y) = word e b a x * word e b a y := by
  unfold word
  rw [← a.combine]
  congr 1
  exact digit_add e b x y

def frame (j : ℕ) (m : ℕ) := (a.move⁻¹)^((m-1)/j/2)

theorem initial : frame e a j 0 = 1 := by simp [frame]

theorem advance (i : Fin (n*j)) :
    frame e a j (i.val+1) = frame e a j i.val ∨
    frame e a j (i.val+1) = generator e b a none * frame e a j i.val := by
  have hj : 0 < j := (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt))
  have s := Nat.div_le_div_right (Nat.sub_le i.val 1) (c:=j)
  have v := Nat.div_le_div_right (by omega : i.val ≤ i.val - 1 + j) (c:=j)
  rw [Nat.add_div_right _ hj] at v
  unfold frame
  rw [Nat.add_sub_cancel]
  rcases (by omega : i.val/j/2 = (i.val-1)/j/2 ∨ i.val/j/2 = (i.val-1)/j/2+1) with h|h
  · exact Or.inl (by rw [h])
  exact Or.inr (by rw [h,pow_succ']; rfl)

theorem switch (i : Fin (n*j)) :
    ∃ z : Key j, frame e a j (i.val+1) * word e b a (Pi.single i 1) =
      generator e b a z * frame e a j (i.val+1) := by
  obtain ⟨⟨l,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  let d : Fin 2 := ⟨l.val%2,by omega⟩
  refine ⟨some (k,d),?_⟩
  have o : (finProdFinEquiv (l,k)).val / j = l.val :=
    congrArg (fun p : Fin n × Fin j => p.1.val) (finProdFinEquiv.symm_apply_apply (l,k))
  have h := a.power (seed e b k d.val) (l.val/2) (seed_x e b k d.val)
  have w : word e b a (Pi.single (finProdFinEquiv (l,k)) 1) =
      a.call _ (dvd_mul_of_dvd_left (seed_x e b k d.val) ((τ F e + 1)^(2*(l.val/2)))) := by
    unfold word
    congr 1
    rw [digit_bit]
    simp [seed,d]
  rw [w,frame,Nat.add_sub_cancel,o,inv_pow,inv_mul_eq_iff_eq_mul,← mul_assoc,generator,
    h,mul_inv_cancel_right]

variable [NeZero e] [CharP F 2]

def recip : A F e := ↑((data F e).unit (dvd_refl (τ F e))).unit⁻¹
omit [CharP F 2] in
theorem eq_recip : (τ F e + 1)*recip (F:=F) e = 1 :=
  Units.val_inv ((data F e).unit (dvd_refl (τ F e))).unit

def rail (i : Fin 3) : Rail (τ F e) :=
  ![Rail.upper (eq_recip e),Rail.lower (eq_recip e),Rail.third (eq_recip e)] i

abbrev Letter (j : ℕ) := Option (Bool × Fin 3 × Key j)

def letter : Letter j → Kernel (τ F e)
  | none => 1
  | some (false,i,k) => generator e b (rail e i) k
  | some (true,i,k) => (generator e b (rail e i) k)⁻¹

theorem letter_inv (l : Letter j) : ∃ m, letter e b m = (letter e b l)⁻¹ := by
  rcases l with _|⟨d,i,k⟩
  · exact ⟨none,inv_one.symm⟩
  refine ⟨some (!d,i,k),?_⟩
  cases d <;> simp [letter]

def Link (x y : Kernel (τ F e)) := ∃ i, letter e b i * x = y

theorem loop (x : Kernel (τ F e)) : Link e b x x := ⟨none,one_mul _⟩

theorem symmetric {x y : Kernel (τ F e)} (h : Link e b x y) : Link e b y x := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨k,hk⟩ := letter_inv e b i
  exact ⟨k,by rw [hk,inv_mul_cancel_left]⟩

theorem slide (d : Fin 3) (i : Fin (n*j)) (x : Kernel (τ F e)) :
    Link e b (frame e (rail e d) j i.val * x) (frame e (rail e d) j (i.val+1) * x) := by
  rcases advance e b (rail e d) i with h|h
  · rw [h]; exact loop e b _
  exact ⟨some (false,d,none),by rw [h,mul_assoc]; rfl⟩

theorem edge (d : Fin 3) (i : Fin (n*j)) (x : Kernel (τ F e)) :
    Link e b (frame e (rail e d) j (i.val+1) * x)
      (frame e (rail e d) j (i.val+1) * (word e b (rail e d) (Pi.single i 1) * x)) := by
  obtain ⟨k,h⟩ := switch e b (rail e d) i
  exact ⟨some (false,d,k),by rw [← mul_assoc,← mul_assoc,h]; rfl⟩

abbrev wide (e j : ℕ) := (e-1)*j
abbrev thin (e j : ℕ) := (half e - 1)*j

theorem ends : e-1+1 = e := Nat.sub_add_cancel (NeZero.pos e)
theorem mid : half e-1+1 = half e := by have := NeZero.pos e; unfold half; omega

def broad : Label (wide e j) ≃ Axis (τ F e) :=
  Equiv.ofBijective (fun x => (⟨_,digit_x e b x⟩ : Axis (τ F e))) (by
    constructor
    · intro x y h
      exact digit_inj e b (ends e).le (congrArg Subtype.val h)
    intro x
    have a : x.val ∈ low F e (e-1+1) := by rw [ends,low_all]; exact x.property
    obtain ⟨y,hy⟩ := digit_full e b a
    exact ⟨y,Subtype.ext hy⟩)

def narrow : Label (thin e j) ≃ (data F e).low :=
  Equiv.ofBijective (fun x => (⟨digit e b x,by
    change digit e b x ∈ low F e (half e)
    have h := digit_mem e b x
    rw [mid] at h
    exact h⟩ : (data F e).low)) (by
    constructor
    · intro x y h
      exact digit_inj e b (by rw [mid]; unfold half; omega) (congrArg Subtype.val h)
    intro x
    have a : x.val ∈ low F e (half e-1+1) := by rw [mid]; exact x.property
    obtain ⟨y,hy⟩ := digit_full e b a
    exact ⟨y,Subtype.ext hy⟩)

abbrev Labels (e j : ℕ) := Label (wide e j) × Label (wide e j) × Label (thin e j)

def encode : Labels e j ≃ Kernel (τ F e) :=
  ((broad e b).prodCongr ((broad e b).prodCongr (narrow e b))).trans (data F e).split.symm

theorem encode_eq (v : Labels e j) :
    encode e b v =
    word e b (rail e 0) v.1 * word e b (rail e 1) v.2.1 * word e b (rail e 2) v.2.2 := rfl

theorem decoded (g : Kernel (τ F e)) :
    (data F e).top g = word e b (rail e 0) ((encode e b).symm g).1 ∧
    (data F e).bottom g = word e b (rail e 1) ((encode e b).symm g).2.1 ∧
    (data F e).last g = word e b (rail e 2) ((encode e b).symm g).2.2 := by
  obtain ⟨v,rfl⟩ := (encode e b).surjective g
  rw [Equiv.symm_apply_apply]
  unfold Data.top Data.bottom Data.last
  simp only [encode,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact ⟨rfl,rfl,rfl⟩

theorem faithful :
    Function.Injective (word (n:=e-1) e b (rail e 0)) ∧
    Function.Injective (word (n:=e-1) e b (rail e 1)) ∧
    Function.Injective (word (n:=half e-1) e b (rail e 2)) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h
    have k : encode e b (x,0,0) = encode e b (y,0,0) := by rw [encode_eq,encode_eq]; dsimp; rw [h]
    exact congrArg Prod.fst ((encode e b).injective k)
  · intro x y h
    have k : encode e b (0,x,0) = encode e b (0,y,0) := by rw [encode_eq,encode_eq]; dsimp; rw [h]
    exact congrArg (fun p => p.2.1) ((encode e b).injective k)
  intro x y h
  have k : encode e b (0,0,x) = encode e b (0,0,y) := by rw [encode_eq,encode_eq]; dsimp; rw [h]
  exact congrArg (fun p => p.2.2) ((encode e b).injective k)

def size (e j : ℕ) := 2^(wide e j + (wide e j + thin e j))

include b in
theorem card : Nat.card (Kernel (τ F e)) = size e j := by
  rw [← Nat.card_congr (encode e b),Nat.card_eq_fintype_card]
  simp [size,Labels,Label,ZMod.card,pow_add]

theorem letters (j : ℕ) : Fintype.card (Letter j) = 12*j+7 := by
  simp [Letter,Key]
  omega

def binary (j : ℕ) [NeZero j] : Binary (GaloisField 2 j) j :=
  (Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 j)
    (GaloisField.finrank 2 (NeZero.ne j))).equivFun.symm.toAddEquiv

theorem growth (m j : ℕ) : size (m+1) j ≤ 2^(3*j) * size m j := by
  unfold size wide thin half
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simp only [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  omega

theorem grows (m j : ℕ) (hj : 1 ≤ j) : m ≤ size (m+1) j := by
  have h : m ≤ wide (m+1) j := by
    rw [wide,Nat.add_sub_cancel]
    simpa using Nat.mul_le_mul_left m hj
  exact (Nat.lt_two_pow_self (n:=m)).le.trans (Nat.pow_le_pow_right (by decide)
    (h.trans (Nat.le_add_right _ _)))

def factor (j floor : ℕ) := size (floor+1) j + 2^(3*j)

theorem choose (j floor l : ℕ) (hj : 1 ≤ j) (hl : 1 ≤ l) :
    ∃ e, floor < e ∧ l ≤ size e j ∧ size e j ≤ factor j floor * l := by
  have existsDepth : ∃ e, floor < e ∧ l ≤ size e j :=
    ⟨floor+l+1,by omega,(Nat.le_add_left _ _).trans (grows _ _ hj)⟩
  obtain ⟨f,r⟩ := Nat.find_spec existsDepth
  refine ⟨Nat.find existsDepth,f,r,?_⟩
  generalize h : Nat.find existsDepth = u at *
  rcases u with _|m
  · omega
  rcases (show floor ≤ m by omega).eq_or_lt with a|a
  · subst m
    exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right (factor j floor) hl)
  have w := Nat.find_min existsDepth (m:=m) (by omega)
  exact (growth m j).trans (Nat.mul_le_mul (Nat.le_add_left _ _) (by omega))

/-- Simultaneous choice of the two jet lengths, with no divisibility
condition between the two requested widths. -/
theorem cover (i j d f l r : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hl : 1 ≤ l) (hr : 1 ≤ r) :
    ∃ e g, d < e ∧ f < g ∧ l ≤ size e i ∧ size e i ≤ factor i d * l ∧
      r ≤ size g j ∧ size g j ≤ factor j f * r := by
  obtain ⟨e,u,v,w⟩ := choose i d l hi hl
  obtain ⟨g,x,y,z⟩ := choose j f r hj hr
  exact ⟨e,g,u,x,v,w,y,z⟩
