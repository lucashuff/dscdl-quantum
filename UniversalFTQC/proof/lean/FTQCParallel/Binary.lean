module

public import FTQCParallel.Stars

/-! # Binary checks on one physical degree

The qubits are the bits in exactly one degree of a field complex.
Check ancillas may be padded to the full finite index, including zero
rows. A single dual basis turns the actual binary transpose into the
transpose of that field matrix. This convention is independent of the
cover, the grade, and the basis of each local face space.
-/

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Cube.System
open scoped BigOperators Classical
open Geometry.Transfer

variable {A K : Type} [Field K] [Algebra Bit K] {d : ℕ}
    (B : K ≃ₗ[Bit] Word (Fin d))
    (φ : Module.Dual Bit K)

def functional (z : K) : Module.Dual Bit (Word (Fin d)) where
  toFun v := φ (z * B.symm v)
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp

def mates : K →ₗ[Bit] Word (Fin d) where
  toFun z i := φ (z * B.symm (Pi.single i 1))
  map_add' := by intros; funext i; simp [add_mul]
  map_smul' := by intros; funext i; simp

theorem mate (z x : K) : FTQC.pair (mates B φ z) (B x) = φ (z*x) := by
  have e := pair_dual (functional B φ z) (B x)
  exact e.trans (congrArg (fun r => φ (z*r)) (B.symm_apply_apply x))

variable (unit : φ 1 = 1)

include unit in
theorem perfect : Function.Bijective (mates B φ) := by
  have h : Function.Injective (mates B φ) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z q
    by_contra hz
    have r := mate B φ z z⁻¹
    rw [q,zero_pair,mul_inv_cancel₀ hz,unit] at r
    exact zero_ne_one r
  refine ⟨h,fun w => ?_⟩
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective (h.comp B.symm.injective) w
  exact ⟨_,hx⟩

def dual (unit : φ 1 = 1) : K ≃ₗ[Bit] Word (Fin d) :=
  LinearEquiv.ofBijective _ (perfect B φ unit)

abbrev Whole (A : Type) (d : ℕ) := A × Fin d

def full (A : Type) : Vec A K ≃ₗ[Bit] Word (Whole A d) where
  toFun x v := B (x v.1) v.2
  invFun y i := B.symm (fun j => y (i,j))
  map_add' := by intros; funext i; simp
  map_smul' := by intros; funext i; simp
  left_inv := by intro x; funext i; exact B.symm_apply_apply (x i)
  right_inv := by intro x; funext ⟨i,j⟩; exact congrFun (B.apply_symm_apply (fun t => x (i,t))) j

theorem binary_pair [Fintype A] (u : φ 1 = 1) (z x : Vec A K) :
    FTQC.pair (full (dual B φ u) A z) (full B A x) = φ (z ⬝ᵥ x) := by
  rw [FTQC.pair,Fintype.sum_prod_type,dotProduct,map_sum]
  exact Finset.sum_congr rfl fun i _ => mate B φ (z i) (x i)

variable {D : Type} [DecidableEq D] {P : Letters D} {T : Family P}
    [Fintype A] (C : System T A K) (r : ℕ)

abbrev At := {i : A // C.shape i = r}
abbrev Data (d : ℕ) := At C r × Fin d

def showGrade : Vec A K →ₗ[Bit] Word (Data C r d) where
  toFun x v := B (x v.1.val) v.2
  map_add' := by intros; funext i; simp
  map_smul' := by intros; funext i; simp

def restore : Word (Data C r d) →ₗ[Bit] Vec A K where
  toFun x i := if h : C.shape i = r then B.symm (fun j => x (⟨i,h⟩,j)) else 0
  map_add' := by
    intro x y
    funext i
    simp only [Pi.add_apply]
    split
    · exact map_add B.symm _ _
    simp
  map_smul' := by
    intro a x
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply]
    split
    · exact map_smul B.symm _ _
    simp

theorem restored (x : Word (Data C r d)) : restore B C r x ∈ C.grade r :=
  fun _ n => dite_eq_right n

@[simp] theorem show_restore (x : Word (Data C r d)) : showGrade B C r (restore B C r x) = x := by
  funext ⟨⟨i,h⟩,j⟩
  simp [showGrade,restore,h]

@[simp] theorem restore_show (x : Vec A K) : restore B C r (showGrade B C r x) = C.part r x := by
  funext i
  rw [C.part_at]
  by_cases h : C.shape i = r <;> simp [restore,showGrade,h]

omit [Algebra Bit K] in
theorem whole {x : Vec A K} (h : x ∈ C.grade r) : C.part r x = x := by
  funext i
  rw [C.part_at]; split
  · rfl
  exact (h i ‹_›).symm


theorem graded_pair (u : φ 1 = 1) (z x : Vec A K) (h : z ∈ C.grade r ∨ x ∈ C.grade r) :
    FTQC.pair (showGrade (dual B φ u) C r z) (showGrade B C r x) = φ (z ⬝ᵥ x) := by
  rw [FTQC.pair,Fintype.sum_prod_type,dotProduct,map_sum]
  let f : A → Bit := fun i => φ (z i * x i)
  have q : ∑ i, f i = ∑ i : At C r, f i.val := by
    have e : ∑ i, f i = ∑ i, if C.shape i = r then f i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split
      · rfl
      rename_i n
      rcases h with h|h <;> simp [f,h i n]
    rw [e,← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun i => by simp) _
  refine Eq.trans ?_ q.symm
  exact Finset.sum_congr rfl fun i _ => mate B φ (z i.val) (x i.val)

theorem first (u : φ 1 = 1) (z : Word (Data C r d)) (x : Vec A K) :
    FTQC.pair z (showGrade B C r x) = φ (restore (dual B φ u) C r z ⬝ᵥ x) := by
  rw [← graded_pair B φ C r u _ x (Or.inl (restored _ _ _ _)),show_restore]

theorem second (u : φ 1 = 1) (z : Vec A K) (x : Word (Data C r d)) :
    FTQC.pair (showGrade (dual B φ u) C r z) x = φ (z ⬝ᵥ restore B C r x) := by
  rw [← graded_pair B φ C r u z _ (Or.inr (restored _ _ _ _)),show_restore]

/-- All rows of a measurement may be retained. No independent
basis of the image of the measurement is taken. -/
def test (M : Vec A K →ₗ[K] Vec A K) : Check (Data C r d) (Whole A d) :=
  (full B A).toLinearMap.comp ((M.restrictScalars Bit).comp (restore B C r))

def put (M : Vec A K →ₗ[K] Vec A K) : Check (Whole A d) (Data C r d) :=
  (showGrade B C r).comp ((M.restrictScalars Bit).comp (full B A).symm.toLinearMap)

theorem test_at (M : Vec A K →ₗ[K] Vec A K) (x : Word (Data C r d)) :
    test B C r M x = full B A (M (restore B C r x)) := rfl

theorem put_at (M : Vec A K →ₗ[K] Vec A K) (x : Word (Whole A d)) :
    put B C r M x = showGrade B C r (M ((full B A).symm x)) := rfl

variable [DecidableEq A]

theorem trans_test (u : φ 1 = 1) :
    Check.trans (test B C r C.diff) = put (dual B φ u) C r C.down := by
  apply LinearMap.ext
  intro z
  obtain ⟨y,rfl⟩ := (full (dual B φ u) A).surjective z
  apply pair_ext
  intro x
  rw [Check.paired,test_at,put_at,LinearEquiv.symm_apply_apply,binary_pair,second,
    dotProduct_comm y,C.pair,dotProduct_comm]

theorem trans_put (u : φ 1 = 1) :
    Check.trans (put B C r C.diff) = test (dual B φ u) C r C.down := by
  apply LinearMap.ext
  intro z
  apply pair_ext
  intro x
  obtain ⟨y,rfl⟩ := (full B A).surjective x
  rw [Check.paired,test_at,put_at,LinearEquiv.symm_apply_apply,binary_pair,first,
    dotProduct_comm _ (C.diff y),C.pair,dotProduct_comm]


section Counts
variable [Fintype (Faces T)]

def labels (f : Faces T) := Finset.univ.filter fun i => C.face i = f
def Thin (L : ℕ) : Prop := ∀ f, (C.labels f).card ≤ L

variable {L : ℕ}

omit [DecidableEq A] [Algebra Bit K] in
theorem local_count (p : C.Thin L) (x : Vec A K) :
    (Finset.univ.filter fun i => x i ≠ 0).card ≤ L * C.faceBlocks.count x := by
  classical
  have a : (Finset.univ.filter fun i => x i ≠ 0) ⊆ (C.faceBlocks.support x).biUnion C.labels := by
    intro i m
    exact Finset.mem_biUnion.mpr ⟨C.face i,(C.faceBlocks.live _ _).mpr
      ((C.live _ _).mpr ⟨i,rfl,(Finset.mem_filter.mp m).2⟩),by simp [labels]⟩
  apply (Finset.card_le_card a).trans
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum fun f _ => p f).trans
  rw [Finset.sum_const,smul_eq_mul,mul_comm]
  exact le_rfl

omit [DecidableEq A] in
theorem small (x : Vec A K) : C.faceBlocks.count x ≤ FTQC.weight (full B A x) := by
  let w := full B A x
  have a : C.faceBlocks.support x ⊆ (Finset.univ.filter (fun i => w i ≠ 0)).image
      (fun i => C.face i.1) := by
    intro f hf
    obtain ⟨i,rfl,u⟩ := (C.live x _).mp ((C.faceBlocks.live _ _).mp hf)
    have nz : ¬ ∀ j, B (x i) j = 0 := fun g => u (B.injective ((funext g).trans (map_zero B).symm))
    obtain ⟨j,hj⟩ := not_forall.mp nz
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
  exact (Finset.card_le_card a).trans Finset.card_image_le

omit [DecidableEq A] in
theorem large (p : C.Thin L) (x : Vec A K) :
    FTQC.weight (full B A x) ≤ L*d * C.faceBlocks.count x := by
  let S := Finset.univ.filter fun i => x i ≠ 0
  have a : (Finset.univ.filter fun i => full B A x i ≠ 0) ⊆ S ×ˢ (Finset.univ : Finset (Fin d)) := by
    rintro ⟨i,j⟩ h
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e => ?_⟩,
      Finset.mem_univ _⟩
    exact (Finset.mem_filter.mp h).2 (congrFun ((congrArg B e).trans (map_zero B)) j)
  apply (Finset.card_le_card a).trans
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,mul_right_comm]
  exact Nat.mul_le_mul_right _ (C.local_count p x)

omit [DecidableEq A] in
theorem read_small (x : Word (Data C r d)) :
    C.faceBlocks.count (restore B C r x) ≤ FTQC.weight x := by
  have a : C.faceBlocks.support (restore B C r x) ⊆
      (Finset.univ.filter (fun i => x i ≠ 0)).image (fun v => C.face v.1.val) := by
    intro f hf
    obtain ⟨i,rfl,u⟩ := (C.live _ _).mp ((C.faceBlocks.live _ _).mp hf)
    have hi := of_not_not fun n => u (restored B C r x i n)
    have nz : ¬∀ j, x (⟨i,hi⟩,j) = 0 := by
      intro g
      apply u
      change (if h : C.shape i = r then B.symm (fun j => x (⟨i,h⟩,j)) else 0) = 0
      rw [dite_eq_left hi,show (fun j => x (⟨i,hi⟩,j)) = 0 from funext g,map_zero]
    obtain ⟨j,hj⟩ := not_forall.mp nz
    exact Finset.mem_image.mpr ⟨(⟨i,hi⟩,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
  exact (Finset.card_le_card a).trans Finset.card_image_le

omit [DecidableEq A] [Fintype (Faces T)] in
theorem trim (x : Vec A K) : FTQC.weight (showGrade B C r x) ≤ FTQC.weight (full B A x) := by
  refine Finset.card_le_card_of_injOn (fun v => (v.1.val,v.2)) ?_ ?_
  · exact fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  exact fun _ _ _ _ e => Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2

variable [Fintype D] [∀ i, Fintype (P.Letter i)]

omit [DecidableEq A] [Algebra Bit K] in
theorem close (x : Vec A K) (M : Vec A K →ₗ[K] Vec A K) (h : M = C.diff ∨ M = C.down) :
    C.faceBlocks.count (M x) ≤ fan P * C.faceBlocks.count x := by
  classical
  have p : C.faceBlocks.support (M x) ⊆ (C.faceBlocks.support x).biUnion near := by
    intro f hf
    obtain ⟨i,rfl,u⟩ := (C.live _ _).mp ((C.faceBlocks.live _ _).mp hf)
    rcases h with rfl|rfl
    · rw [C.diff_at] at u
      obtain ⟨j,_,v⟩ := Finset.exists_ne_zero_of_sum_ne_zero u
      have g := C.incidence (left_ne_zero_of_mul v)
      exact Finset.mem_biUnion.mpr ⟨C.face j,(C.faceBlocks.live _ _).mpr
        ((C.live _ _).mpr ⟨j,rfl,right_ne_zero_of_mul v⟩),neighbor g (Under.refl _)⟩
    rw [C.down_at] at u
    obtain ⟨j,_,v⟩ := Finset.exists_ne_zero_of_sum_ne_zero u
    have g := C.incidence (left_ne_zero_of_mul v)
    exact Finset.mem_biUnion.mpr ⟨C.face j,(C.faceBlocks.live _ _).mpr
      ((C.live _ _).mpr ⟨j,rfl,right_ne_zero_of_mul v⟩),neighbor (Under.refl _) g⟩
  apply ((Finset.card_le_card p).trans Finset.card_biUnion_le).trans
  apply (Finset.sum_le_sum fun f _ => near_bound f).trans
  rw [Finset.sum_const,smul_eq_mul,mul_comm]
  exact le_rfl


omit [DecidableEq A] in
theorem spread_test (p : C.Thin L) (M : Vec A K →ₗ[K] Vec A K) (h : M = C.diff ∨ M = C.down) :
    Check.Spread (test B C r M) (L*d * fan P) := by
  intro x
  rw [test_at,mul_assoc]
  exact (large B C p _).trans (Nat.mul_le_mul_left _ ((C.close _ M h).trans
    (Nat.mul_le_mul_left _ (read_small B C r x))))

omit [DecidableEq A] in
theorem spread_put (p : C.Thin L) (M : Vec A K →ₗ[K] Vec A K) (h : M = C.diff ∨ M = C.down) :
    Check.Spread (put B C r M) (L*d * fan P) := by
  intro x
  obtain ⟨x,rfl⟩ := (full B A).surjective x
  rw [put_at,LinearEquiv.symm_apply_apply,mul_assoc]
  exact (trim B C r _).trans ((large B C p _).trans
    (Nat.mul_le_mul_left _ ((C.close _ M h).trans (Nat.mul_le_mul_left _ (small B C _)))))

end Counts

section Lifting
variable [Fintype (Faces T)] {L F : ℕ}

omit [DecidableEq A] in
theorem fills (p : C.Thin L) (M : Vec A K →ₗ[K] Vec A K)
    (h : ∀ x ∈ C.grade r, ∃ y ∈ C.grade r, M y = M x ∧
      C.faceBlocks.count y ≤ F * C.faceBlocks.count (M x)) :
    Check.Fills (test B C r M) (L*d * F) := by
  intro x
  obtain ⟨y,hy,eq,s⟩ := h _ (restored B C r x)
  refine ⟨showGrade B C r y,?_,?_⟩
  · rw [test_at,test_at,restore_show,C.whole r hy,eq]
  rw [test_at,mul_assoc]
  exact (trim B C r _).trans ((large B C p _).trans (Nat.mul_le_mul_left _
    (s.trans (Nat.mul_le_mul_left _ (small B C _)))))

omit [DecidableEq A] in
theorem distance {R : ℕ} (M N : Vec A K →ₗ[K] Vec A K)
    (h : ∀ x ∈ C.grade r, M x = 0 → C.faceBlocks.count x ≤ 2*R → ∃ y, N y = x)
    (x) (hx : test B C r M x = 0) (w : FTQC.weight x ≤ 2*R) :
    x ∈ LinearMap.range (put B C r N) := by
  have hz : M (restore B C r x) = 0 := (full B A).injective (hx.trans (map_zero _).symm)
  obtain ⟨y,e⟩ := h _ (restored B C r x) hz ((read_small B C r x).trans w)
  exact LinearMap.mem_range.mpr ⟨full B A y,by
    rw [put_at,LinearEquiv.symm_apply_apply,e,show_restore]⟩

end Lifting

omit [DecidableEq A] in
theorem test_zero (M : Vec A K →ₗ[K] Vec A K) (x) :
    test B C r M x = 0 ↔ M (restore B C r x) = 0 := by
  rw [test_at,map_eq_zero_iff _ (full B A).injective]

omit [DecidableEq A] in
theorem adjacent (t : ℕ) :
    LinearMap.range (put B C (t+1) C.diff) ≤ LinearMap.ker (test B C (t+1) C.diff) := by
  rintro _ ⟨y,rfl⟩
  rw [LinearMap.mem_ker,test_zero,put_at,restore_show,← C.part_move,C.dd]

/-- An arbitrary pair of nested binary spaces, with no prescribed
logical basis. The representatives can be taken linear. -/
theorem present {I : Type} [Fintype I] (U V : Submodule Bit (Word I)) (h : V ≤ U) :
    ∃ (n : ℕ) (c : CSS I (Word (Fin n))), c.words = U ∧ c.shifts = V ∧
      ∃ f : Check (Fin n) I, c.rep = f := by
  obtain ⟨W,w⟩ := V.exists_isCompl
  let H := U ⊓ W
  let n := Module.finrank Bit H
  let e : Word (Fin n) ≃ₗ[Bit] H := (Module.finBasis Bit H).equivFun.symm
  let f := H.subtype.comp e.toLinearMap
  have ok (x : Word (Fin n)) : f x ∈ H := (e x).property
  refine ⟨n,⟨U,V,h,f,fun x => (ok x).1,?_,?_⟩,rfl,rfl,f,rfl⟩
  · intro x y m
    have g : f x + f y ∈ V ⊓ W := ⟨m,W.add_mem (ok x).2 (ok y).2⟩
    rw [w.inf_eq_bot,Submodule.mem_bot,sum_zero_iff] at g
    exact e.injective (Subtype.ext g)
  intro x hx
  have q : x ∈ V ⊔ W := by rw [w.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp q
  have hz' : z ∈ U := (U.add_mem_iff_right (h hv)).mp hx
  obtain ⟨y,hy⟩ := e.surjective ⟨z,hz',hz⟩
  refine ⟨y,?_⟩
  change v+z+f y ∈ V
  rwa [show f y = z from congrArg Subtype.val hy,add_twice]

theorem additive {I J : Type} {c : CSS I (Word J)}
    (e : ∃ f : Check J I, c.rep = f) : c.Additive := by
  obtain ⟨f,h⟩ := e
  intro x y
  rw [h,map_add,twiceWord]
  exact c.shifts.zero_mem


/-- The two check matrices determine the physical code, with freedom
only to choose its logical coordinates. -/
structure Storage (B : K ≃ₗ[Bit] Word (Fin d)) (C : System T A K) (r : ℕ) where
  n : ℕ
  css : CSS (Data C r d) (Word (Fin n))
  linear : ∃ f : Check (Fin n) (Data C r d), css.rep = f
  checks : Checks css (Whole A d) (Whole A d)
  bit : checks.bit = test B C r C.diff
  phase : checks.phase = Check.trans (put B C r C.diff)

theorem make (t : ℕ) : Nonempty (Storage B C (t+1)) := by
  obtain ⟨n,c,w,s,f⟩ := present _ _ (adjacent B C t)
  refine ⟨⟨n,c,f,⟨test B C (t+1) C.diff,Check.trans (put B C (t+1) C.diff),?_,?_⟩,rfl,rfl⟩⟩
  · intro x; rw [w,LinearMap.mem_ker]
  intro z
  rw [← LinearMap.mem_ker,Check.ker_trans,s]
  rfl

namespace Storage
variable {B C r} (a : Storage B C r)

theorem add : a.css.Additive := additive a.linear

theorem words (x) : x ∈ a.css.words ↔ C.diff (restore B C r x) = 0 := by
  rw [← a.checks.bit_ker,a.bit,test_zero]

theorem shifts : a.css.shifts = LinearMap.range (put B C r C.diff) := by
  have e : perp a.css.shifts = LinearMap.ker a.checks.phase := by
    ext z
    exact (a.checks.phase_ker z).symm
  rw [← perp_perp a.css.shifts,e,a.phase,Check.ker_trans,perp_perp]

theorem boundary (t : ℕ) (a : Storage B C (t+1)) (x) :
    x ∈ a.css.shifts ↔
      ∃ y ∈ C.grade t, C.diff y = restore B C (t+1) x := by
  rw [a.shifts]
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨_,C.part_grade t ((full B A).symm y),?_⟩
    rw [put_at,restore_show,C.part_move]
  rintro ⟨y,_,h⟩
  exact ⟨full B A y,by rw [put_at,LinearEquiv.symm_apply_apply,h,show_restore]⟩

variable [Fintype D] [∀ i, Fintype (P.Letter i)] [Fintype (Faces T)]
  {L F R : ℕ}

omit [Fintype D] [∀ i, Fintype (P.Letter i)] in
theorem protects (u : φ 1 = 1)
    (p : ∀ x ∈ C.grade r, C.diff x = 0 → C.faceBlocks.count x ≤ 2*R → ∃ y, C.diff y = x)
    (q : ∀ z ∈ C.grade r, C.down z = 0 → C.faceBlocks.count z ≤ 2*R → ∃ y, C.down y = z) :
    a.css.Corrects R := by
  constructor
  · intro x hx hw
    rw [a.shifts]
    apply distance B C r C.diff C.diff p x _ hw
    rw [← a.bit]
    exact (a.checks.bit_ker x).mpr hx
  intro z hz hw
  have e := (a.checks.phase_ker z).mpr hz
  rw [a.phase,trans_put B φ C r u] at e
  obtain ⟨y,h⟩ := LinearMap.mem_range.mp (distance _ C r _ _ q _ e hw)
  rw [← trans_test B φ C r u,← a.bit] at h
  intro x hx
  rw [← h,Check.paired,(a.checks.bit_ker x).mpr hx,pair_zero]

/-- The exact input consumed by the finite correction schedule,
including both spreads of both checks and the two class distances. -/
theorem block (u : φ 1 = 1) (t : C.Thin L)
    (p : ∀ x ∈ C.grade r, C.diff x = 0 → C.faceBlocks.count x ≤ 2*R → ∃ y, C.diff y = x)
    (q : ∀ z ∈ C.grade r, C.down z = 0 → C.faceBlocks.count z ≤ 2*R → ∃ y, C.down y = z)
    (f : ∀ x ∈ C.grade r, ∃ y ∈ C.grade r, C.diff y = C.diff x ∧
      C.faceBlocks.count y ≤ F * C.faceBlocks.count (C.diff x))
    (g : ∀ x ∈ C.grade r, ∃ y ∈ C.grade r, C.down y = C.down x ∧
      C.faceBlocks.count y ≤ F * C.faceBlocks.count (C.down x)) :
    Physical.Block a.checks (L*d * fan P) (L*d * F) R := by
  refine ⟨?_,?_,?_,?_,?_,?_,a.protects φ u p q⟩
  · rw [a.bit]; exact spread_test B C r t _ (Or.inl rfl)
  · rw [a.bit,trans_test B φ C r u]; exact spread_put _ C r t _ (Or.inr rfl)
  · rw [a.phase,trans_put B φ C r u]; exact spread_test _ C r t _ (Or.inr rfl)
  · rw [a.phase,Check.trans_trans]; exact spread_put B C r t _ (Or.inl rfl)
  · rw [a.bit]; exact fills B C r t _ f
  rw [a.phase,trans_put B φ C r u]
  exact fills _ C r t _ g

end Storage


/-- One choice works over the entire finite installation. -/
theorem basis (K : Type) [Field K] [Algebra Bit K] [Finite K] :
    ∃ (d : ℕ) (_ : K ≃ₗ[Bit] Word (Fin d)) (φ : Module.Dual Bit K), φ 1 = 1 := by
  let b := (Module.finBasis Bit K).equivFun
  have h : ¬∀ i, b (1:K) i = 0 := fun u => one_ne_zero
    (b.injective ((funext u).trans (map_zero b).symm))
  obtain ⟨i,hi⟩ := not_forall.mp h
  refine ⟨_,b,(LinearMap.proj i).comp b.toLinearMap,?_⟩
  change b (1:K) i = 1
  exact ((by decide : ∀ x : Bit, x = 0 ∨ x = 1) _).resolve_left hi

omit [DecidableEq A] in
theorem zero_test (x : Word (Data C 0 d)) :
    x ∈ LinearMap.ker (test B C 0 C.diff) ↔
    ∃ y ∈ C.grade 0, C.diff y = 0 ∧ showGrade B C 0 y = x := by
  rw [LinearMap.mem_ker,test_zero]
  constructor
  · exact fun h => ⟨_,restored B C 0 x,h,show_restore B C 0 x⟩
  rintro ⟨y,h,e,rfl⟩
  rw [restore_show,C.whole 0 h,e]

end FTQC.Recovery.Cube.System
end
end

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Cube
open scoped Classical BigOperators
open Geometry.Shadow.Cube (upPrice price)

variable {D K Z A : Type} [DecidableEq D] [Fintype D] {P : Letters D}
  [∀ i, Fintype (P.Letter i)] {T : Family P} [Fintype (Faces T)] [Fintype T.Group]
  [Field K] [CharP K 2] [Algebra Bit K] [Fintype A] [DecidableEq A]
  {d L t q k R : ℕ} {C : System T A K} {B : K ≃ₗ[Bit] Word (Fin d)}
  (φ : Module.Dual Bit K)

namespace System

/-- q counts the steps from the adjacent transpose to the top. -/
def reserve (P : Letters D) [∀ i, Fintype (P.Letter i)] (k q : ℕ) :=
  Row.scale P k * (fan P * upPrice (fan P) q + 1) * 2

def factor (P : Letters D) [∀ i, Fintype (P.Letter i)] (k q : ℕ) :=
  Row.bound P k + price (fan P) (q+1) (Row.bound P k)

theorem Solved.store (h : C.Solved k) (u : φ 1 = 1) (thin : C.Thin L)
    (a : Storage B C (t+1)) (degree : t+1+q+1 = Fintype.card D)
    (first : 0 < t) (last : 0 < q)
    (budget : reserve P k q * R ≤ Fintype.card T.Group) :
    Physical.Block a.checks (L*d * fan P) (L*d * factor P k q) R := by
  have r := h.backward degree (Nat.succ_pos _)
  have v := h.backward (p:=t) (d:=q+1) (by omega) first
  have b : Row.scale P k * ((fan P * upPrice (fan P) q + 1) * (2*R)) ≤ Fintype.card T.Group := by
    simpa only [reserve,mul_assoc] using budget
  apply a.block φ u thin
  · intro x hx e w
    have l : Row.scale P k * C.faceBlocks.count x ≤ Fintype.card T.Group := by
      apply le_trans _ b
      exact Nat.mul_le_mul_left _ (w.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    obtain ⟨y,_,eq,_⟩ := h.forward.cycles (j:=t+1) (x:=x) (by omega) hx e l
    exact ⟨_,eq⟩
  · intro x hx e w
    have l : Row.scale P k * (fan P * upPrice (fan P) q * C.faceBlocks.count x) ≤
        Fintype.card T.Group :=
      le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ _) w)) b
    obtain ⟨y,_,eq⟩ := r.2 x hx e l
    exact ⟨_,eq⟩
  · intro x hx
    obtain ⟨y,hy,e,w⟩ := h.forward.fills (j:=t+1) (x:=x) (by omega) hx
    exact ⟨y,hy,e,w.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
  intro x hx
  obtain ⟨y,hy,e,w⟩ := v.1 x hx
  exact ⟨y,hy,e,w.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩

omit [DecidableEq A] in
theorem Solved.raw (h : C.Solved k) (B : K ≃ₗ[Bit] Word (Fin d)) (thin : C.Thin L)
    (dim : 1 < Fintype.card D) :
    Check.Fills (test B C 0 C.diff) (L*d * Row.bound P k) ∧
      ∃ a, ∀ bad radius, Check.Reliable (test B C 0 C.diff) a bad radius
        (2*(L*d * Row.bound P k)) 1 (2*(L*d * Row.bound P k)) := by
  have f := fills B C 0 thin C.diff (F:=Row.bound P k)
    (fun x hx => h.forward.fills (j:=0) (x:=x) dim hx)
  exact ⟨f,Check.nearest _ f⟩

end System

namespace Code
variable [Fintype Z] [DecidableEq (Faces T)] (b : Code T Z K)

omit [Fintype T.Group] [Algebra Bit K] in
theorem thin : b.system.Thin (cap P * Fintype.card Z) := by
  intro f
  have h : b.system.labels f ⊆ Finset.univ.image (fun i : b.Rank f => (⟨f,i⟩ : b.Label)) := by
    rintro ⟨y,i⟩ w
    have e : b.system.face ⟨y,i⟩ = f := by
      simpa only [System.labels,Finset.mem_filter,Finset.mem_univ,true_and] using w
    change y = f at e
    subst y
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans
    (Finset.card_univ.le.trans (b.rank f)))

omit [Algebra Bit K] in
theorem sites (d r : ℕ) :
    Fintype.card (b.system.Data r d) + Fintype.card (System.Whole b.Label d) ≤
      2 * (cap P * Fintype.card Z * cap P * d) * Fintype.card T.Group := by
  have h : Fintype.card (b.system.At r) ≤ Fintype.card b.Label :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  change Fintype.card (b.system.At r × Fin d) + Fintype.card (b.Label × Fin d) ≤ _
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
  exact (Nat.add_le_add (Nat.mul_le_mul_right d (h.trans b.size)) (Nat.mul_le_mul_right d b.size)).trans
    (le_of_eq (by ring))

end Code
end FTQC.Recovery.Cube
end
end
