module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Combinatorics.Hall.Finite

/-! # Finite cuts for universal parallel fault tolerance

All matrices have output index first. A branch denotes an unnormalized linear
map on *all* matrices. No choice of a state, purification or noise distribution
enters the cut calculus. Indices of a tensor are logical, extra, reference.
-/

@[expose] public section
noncomputable section
namespace FTQC

open Matrix
open scoped BigOperators Kronecker ComplexConjugate

abbrev Op (B A : Type) := Matrix B A ℂ
abbrev Mat (A : Type) := Op A A
abbrev Process (A B : Type) := Mat A →ₗ[ℂ] Mat B

variable {A B C D E P Q R Z : Type}

def act [Fintype A] (K : Op B A) : Process A B where
  toFun ρ := K * ρ * Kᴴ
  map_add' ρ σ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

theorem act_apply [Fintype A] (K : Op B A) (ρ : Mat A) : act K ρ = K * ρ * Kᴴ := rfl

theorem act_mul [Fintype A] [Fintype B] (K : Op C B) (J : Op B A) (ρ : Mat A) :
    act K (act J ρ) = act (K * J) ρ := by
  simp only [act_apply, conjTranspose_mul, Matrix.mul_assoc]

def discard (D : Type) [Fintype D] : Process (A × D) A where
  toFun ρ := Matrix.of fun i j => ∑ d, ρ (i,d) (j,d)
  map_add' ρ σ := by ext i j; simp [Finset.sum_add_distrib]
  map_smul' c ρ := by ext i j; simp [Finset.mul_sum]

theorem discard_apply [Fintype D] (ρ : Mat (A × D)) (i j : A) :
    discard D ρ i j = ∑ d, ρ (i,d) (j,d) := rfl

/-- Reference blocks. This definition fixes the order even across a cut
whose extra space changes dimension. -/
def withRef (R : Type) (Φ : Process A B) : Process (A × R) (B × R) where
  toFun ρ := Matrix.of fun i j => Φ (ρ.submatrix (·,i.2) (·,j.2)) i.1 j.1
  map_add' ρ σ := by ext i j; simp [submatrix_add]
  map_smul' c ρ := by ext i j; simp [submatrix_smul]

theorem withRef_apply (Φ : Process A B) (ρ : Mat (A × R)) (i j : B) (r s : R) :
    withRef R Φ ρ (i,r) (j,s) = Φ (ρ.submatrix (·,r) (·,s)) i j := rfl

theorem withRef_act [Fintype A] [Fintype R] [DecidableEq R] (K : Op B A) :
    withRef R (act K) = act (K ⊗ₖ (1 : Mat R)) := by
  ext ρ ⟨i,r⟩ ⟨j,s⟩
  simp [withRef_apply, act_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul, apply_ite (starRingEnd ℂ)]

theorem regroup (U : Op B A) (V : Op E D) (W : Op Q P) :
    (U ⊗ₖ V ⊗ₖ W).submatrix (Equiv.prodAssoc B E Q).symm (Equiv.prodAssoc A D P).symm =
      U ⊗ₖ (V ⊗ₖ W) :=
  Matrix.kronecker_assoc' U V W

def Complete [Fintype B] [Fintype Z] [DecidableEq A] (K : Z → Op B A) : Prop :=
  ∑ z, (K z)ᴴ * K z = (1 : Mat A)

def kraus [Fintype A] [Fintype Z] (K : Z → Op B A) : Process A B :=
  ∑ z, act (K z)

theorem kraus_apply [Fintype A] [Fintype Z] (K : Z → Op B A) (ρ : Mat A) :
    kraus K ρ = ∑ z, act (K z) ρ := by simp [kraus, LinearMap.sum_apply]

/-- One controller-visible report with dependent private alternatives.
Only the sum of all effects is constrained. -/
structure Instrument (A B Z : Type) [DecidableEq A] [Fintype B] [Fintype Z] where
  priv : Z → Type
  [finite : ∀ z, Fintype (priv z)]
  K : ∀ z, priv z → Op B A
  tp : ∑ z, ∑ a, (K z a)ᴴ * K z a = (1 : Mat A)

attribute [instance] Instrument.finite

def Instrument.branch [Fintype A] [DecidableEq A] [Fintype B] [Fintype Z]
    (I : Instrument A B Z) (z : Z) : Process A B := kraus (I.K z)

/-! ## The local tensor calculation, Core §1 I2

An error on an output full code gives one syndrome column, up to its
phase. A sum of such translates has to be taken in the operator span,
with one scalar expansion for the whole logical matrix.
-/

def fibre (J : Op P (A × D)) (d : D) : Op P A :=
  J.submatrix id (·, d)

def Termwise [Fintype B] [Fintype P] (J : Op P (A × D))
    (J' : Op Q (B × E)) (V : Op B A) (K : Op Q P) : Prop :=
  ∀ d, fibre (K * J) d ∈ Submodule.span ℂ (Set.range fun e => fibre J' e * V)

theorem factor [Fintype B] [Fintype E] [Fintype P] {J : Op P (A × D)}
    {J' : Op Q (B × E)} {V : Op B A} {K : Op Q P} (h : Termwise J J' V K) :
    ∃ M : Op E D, K * J = J' * (V ⊗ₖ M) := by
  classical
  choose c hc using fun d => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h d)
  refine ⟨Matrix.of fun e d => c d e, ?_⟩
  ext p ⟨x,d⟩
  change fibre (K * J) d p x = _
  rw [← hc d, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, fibre,
    submatrix_apply, id_eq, kronecker_apply, of_apply]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by ring

/-- A scalar relation can have support only at zero ideal operators. -/
def Independent [Fintype B] [Fintype Z] (V : Z → Op B A) : Prop :=
  ∀ c : Z → ℂ, ∑ z, c z • ((V z)ᴴ * V z) = 0 → ∀ z, V z ≠ 0 → c z = 0

section Normalization
variable [Fintype B] [Fintype E]
  [Fintype P] [Fintype Q] [Fintype Z] [DecidableEq A] [DecidableEq D] [DecidableEq B]
  [DecidableEq E]
  {ι : Z → Type} [∀ z, Fintype (ι z)]
  {J : Op P (A × D)} {J' : ∀ z, ι z → Op Q (B × E)}
  {K : ∀ z, ι z → Op Q P} {M : ∀ z, ι z → Op E D} {V : Z → Op B A}

/-- The output chart may depend on the fine path. No per-path completeness
is assumed. The only completeness hypothesis on K is on the incoming span. -/
theorem normalize
    (out : ∀ z a, (J' z a)ᴴ * J' z a = 1)
    (eqn : ∀ z a, K z a * J = J' z a * (V z ⊗ₖ M z a))
    (tp : ∑ z, ∑ a, (K z a * J)ᴴ * (K z a * J) = 1)
    (ideal : Complete V) (ind : Independent V)
    (z : Z) (nz : V z ≠ 0) : Complete (M z) := by
  have h : ∑ y, ∑ a, ((V y)ᴴ * V y) ⊗ₖ ((M y a)ᴴ * M y a) = (1 : Mat (A × D)) := by
    refine Eq.trans ?_ tp
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
    rw [eqn, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (J' y a)ᴴ, out,
      Matrix.one_mul, conjTranspose_kronecker, ← mul_kronecker_mul]
  unfold Complete
  ext i j
  apply sub_eq_zero.mp
  refine ind (fun y => (∑ a, (M y a)ᴴ * M y a) i j - (1 : Mat D) i j) ?_ z nz
  ext x y
  have hs := congrArg (fun T : Mat (A × D) => T (x,i) (y,j)) h
  rw [← one_kronecker_one, ← show (∑ y, (V y)ᴴ * V y) = 1 from ideal] at hs
  simp only [Matrix.sum_apply, kronecker_apply] at hs
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    Matrix.zero_apply]
  apply sub_eq_zero.mpr
  simp_rw [mul_comm _ (((V _)ᴴ * V _) x y), Finset.mul_sum]
  rw [← Finset.sum_mul]
  exact hs

end Normalization

theorem independent_of_projective [Fintype A] [DecidableEq A] [Fintype B] [Fintype Z]
    {V : Z → Op B A} (tp : Complete V)
    (orth : ∀ z y, z ≠ y → V z * (V y)ᴴ = 0) : Independent V := by
  classical
  intro c hc z nz
  have aux (d : Z → ℂ) :
      V z * (∑ y, d y • ((V y)ᴴ * V y)) = d z • (V z * ((V z)ᴴ * V z)) := by
    rw [Matrix.mul_sum, Finset.sum_eq_single z, Matrix.mul_smul]
    · intro y _ h
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, orth z y (Ne.symm h), Matrix.zero_mul, smul_zero]
    · simp
  have hz := aux (fun _ => 1)
  simp only [one_smul, show ∑ y, (V y)ᴴ * V y = 1 from tp, Matrix.mul_one] at hz
  have h := aux c
  rw [hc, Matrix.mul_zero, ← hz] at h
  exact (smul_eq_zero.mp h.symm).resolve_right nz

theorem trace_kraus [Fintype A] [DecidableEq A] [Fintype B] [Fintype Z]
    {K : Z → Op B A} (h : Complete K) (ρ : Mat A) :
    (kraus K ρ).trace = ρ.trace := by
  rw [kraus_apply, trace_sum]
  simp only [act_apply]
  calc
    _ = ∑ z, ((K z)ᴴ * K z * ρ).trace := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [trace_mul_comm, Matrix.mul_assoc]
    _ = _ := by
      rw [← trace_sum, ← Matrix.sum_mul, show ∑ z, (K z)ᴴ * K z = 1 from h, Matrix.one_mul]

theorem discard_tensor [Fintype D] (X : Mat A) (Y : Mat D) :
    discard D (X ⊗ₖ Y) = Y.trace • X := by
  ext i j
  simp only [discard_apply, kronecker_apply, ← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, mul_comm]

theorem act_tensor [Fintype A] [Fintype D] (V : Op B A) (M : Op E D) (X : Mat A) (Y : Mat D) :
    act (V ⊗ₖ M) (X ⊗ₖ Y) = act V X ⊗ₖ act M Y := by
  rw [act_apply, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  rfl

/-- The channel identity is on all matrix units including cross terms in D. -/
theorem tensor_discard [Fintype A] [Fintype D] [DecidableEq D] [Fintype E] [Fintype Z]
    (V : Op B A) {M : Z → Op E D} (h : Complete M) (ρ : Mat (A × D)) :
    discard E (kraus (fun z => V ⊗ₖ M z) ρ) = act V (discard D ρ) := by
  classical
  rw [matrix_eq_sum_single ρ]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun ⟨x,d⟩ _ => Finset.sum_congr rfl fun ⟨y,e⟩ _ => ?_
  have ht := trace_kraus h (Matrix.single d e (1 : ℂ))
  rw [kraus_apply, trace_sum] at ht
  rw [← mul_one (ρ (x,d) (y,e)), ← single_kronecker_single, kraus_apply, map_sum]
  simp only [act_tensor, discard_tensor, map_smul, ← Finset.sum_smul, ht]

/-- A fixed ideal branch. The zero branch gets no spurious normalization. -/
theorem branch_discard [Fintype A] [Fintype D] [DecidableEq D] [Fintype E] [Fintype Z]
    (V : Op B A) {M : Z → Op E D} (h : V ≠ 0 → Complete M) (ρ : Mat (A × D)) :
    (∑ z, discard E (act (V ⊗ₖ M z) ρ)) = act V (discard D ρ) := by
  by_cases hz : V = 0
  · simp [hz, act_apply]
  simpa only [kraus_apply, map_sum] using tensor_discard V (h hz) ρ

theorem restrict_complete [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq A] [Fintype Z]
    (I : Instrument P Q Z) {J : Op P A} (hJ : Jᴴ * J = 1) :
    ∑ z, ∑ a, (I.K z a * J)ᴴ * (I.K z a * J) = 1 := by
  have hs := congrArg (fun U : Mat P => Jᴴ * U * J) I.tp
  simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_one, hJ, conjTranspose_mul,
    Matrix.mul_assoc] using hs

theorem termwise_sum [Fintype B] [Fintype P] [Fintype Z] {J : Op P (A × D)}
    {J' : Op Q (B × E)} {V : Op B A} {K : Op Q P}
    (T : Z → Op Q A) (s : Z → E) (phase : Z → ℂ)
    (corr : ∀ i, T i = phase i • (fibre J' (s i) * V))
    (raw : ∀ d, ∃ c : Z → ℂ, fibre (K * J) d = ∑ i, c i • T i) :
    Termwise J J' V K := by
  intro d
  obtain ⟨c, hc⟩ := raw d
  rw [hc]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (by
    rw [corr]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s i, rfl⟩))

/- Choice of physical coordinates can vary with the incoming classical sector.
The continuations see the fine result and share a decoded continuation for
each full label. They need not be equal as maps on the full physical space. -/
section Compose
variable [Fintype A] [Fintype B] [Fintype D] [Fintype E]
  [Fintype P] [Fintype Q] [Fintype Z] [DecidableEq A] [DecidableEq D]
  [DecidableEq B] [DecidableEq E] [DecidableEq P]

theorem cut
    (I : Instrument P Q Z) (V : Z → Op B A)
    (J : Op P (A × D)) (J' : ∀ z, I.priv z → Op Q (B × E))
    (hin : Jᴴ * J = 1) (hout : ∀ z a, (J' z a)ᴴ * J' z a = 1)
    (ideal : Complete V) (ind : Independent V)
    (raw : ∀ z a, Termwise J (J' z a) (V z) (I.K z a))
    (G : Z → Process B C) (F : ∀ z, I.priv z → Process Q C)
    (cont : ∀ z a σ, F z a (act (J' z a) σ) = G z (discard E σ))
    (ρ : Mat (A × D)) (z : Z) :
    ∑ a, F z a (act (I.K z a) (act J ρ)) = G z (act (V z) (discard D ρ)) := by
  choose M hm using fun y a => factor (raw y a)
  have hM := normalize hout hm (restrict_complete I hin) ideal ind z
  rw [← branch_discard _ hM, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [act_mul, hm, ← act_mul, cont]

end Compose

/-! ## A cut of a finite adaptive tree

The two process indices are the actual and ideal sums up to a cut, before
decoding. A stopped path contributes the identity once. On a rejected
path we do not need a hypothesis about its future. Both choices leave the
parent's full instrument intact. -/

def follow [Fintype P] [Fintype Q] [DecidableEq P] [Fintype Z]
    (I : Instrument P Q Z) (F : ∀ z, I.priv z → Process Q C) : Process P C :=
  ∑ z, ∑ a, (F z a).comp (act (I.K z a))

def branchSum [Fintype A] [Fintype Z] (V : Z → Op B A) (G : Z → Process B C) : Process A C :=
  ∑ z, (G z).comp (act (V z))

/-- A derivation by local correctability. Only paths reaching the selected
cut have to rejoin the fixed output chart. The physical continuation may
depend on the complete raw history. The ideal one depends on the decoded
label. An inaccessible Kraus index is summed, with identical physical
continuations for its different values in an actual circuit. -/
inductive Cuts {O C T : Type} [Fintype O] [Fintype C] [Fintype T]
    (out : Op O (C × T)) :
    ∀ {P A D : Type} [Fintype P] [Fintype A] [Fintype D],
      Op P (A × D) → Process P O → Process A C → Prop
  | stop : Cuts out out LinearMap.id LinearMap.id
  | skip {P A D : Type} [Fintype P] [Fintype A] [Fintype D]
      (J : Op P (A × D)) : Cuts out J 0 0
  | step {P A D Q B E Z : Type}
      [Fintype P] [Fintype A] [Fintype D] [Fintype Q] [Fintype B] [Fintype E] [Fintype Z]
      [DecidableEq P] [DecidableEq A] [DecidableEq D] [DecidableEq B] [DecidableEq E]
      (I : Instrument P Q Z) (V : Z → Op B A)
      {J : Op P (A × D)} (J' : ∀ z, I.priv z → Op Q (B × E))
      (hin : Jᴴ * J = 1) (hout : ∀ z a, (J' z a)ᴴ * J' z a = 1)
      (ideal : Complete V) (ind : Independent V)
      (raw : ∀ z a, Termwise J (J' z a) (V z) (I.K z a))
      {G : Z → Process B C} {F : ∀ z, I.priv z → Process Q O}
      (next : ∀ z a, Cuts out (J' z a) (F z a) (G z)) :
      Cuts out J (follow I F) (branchSum V G)

section Prefix
variable {O T : Type} [Fintype O] [Fintype C] [Fintype T]
  [Fintype P] [Fintype A] [Fintype D] {out : Op O (C × T)}
  {J : Op P (A × D)} {F : Process P O} {G : Process A C}

/-- One mathematical decoder, tested only on the fixed terminal chart.
There is no branch equality hypothesis. -/
theorem prefix_core (dec : Process O C)
    (endpt : ∀ σ, dec (act out σ) = discard T σ)
    (h : Cuts out J F G) (ρ : Mat (A × D)) :
    dec (F (act J ρ)) = G (discard D ρ) := by
  induction h with
  | stop => exact endpt _
  | skip => simp
  | @step P A D Q B E Z _ _ _ _ _ _ _ _ _ _ _ _ I V J J' hin hout hi ind raw G F _ ih =>
    simp only [follow, branchSum, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    exact Finset.sum_congr rfl fun z _ =>
      cut I V J J' hin hout hi ind raw G (fun y a => dec.comp (F y a)) ih ρ z

/-- The arbitrary-reference instrument equality for an arbitrary prefix cut,
including a cut at the root. G can be replaced using a separate ideal circuit
identity. The two processes here include no action on the reference. -/
theorem «prefix» (dec : Process O C) (endpt : ∀ σ, dec (act out σ) = discard T σ)
    (h : Cuts out J F G) (ρ : Mat ((A × D) × R)) :
    withRef R (dec.comp (F.comp (act J))) ρ =
      withRef R (G.comp (discard D)) ρ := by
  have he : dec.comp (F.comp (act J)) = G.comp (discard D) :=
    LinearMap.ext fun σ => prefix_core dec endpt h σ
  rw [he]

end Prefix

/-! ## A total decoder and the full-product read

There is no physical syndrome measurement at a mathematical boundary.
The extra Kraus operators on the complement use ordinary coordinate bras.
-/

section Decoder
variable [Fintype A] [Fintype D] [Fintype P] [DecidableEq A] [DecidableEq D] [DecidableEq P]

def decodeK (J : Op P (A × D)) (a : A) : D ⊕ P → Op A P
  | .inl d => (fibre J d)ᴴ
  | .inr p => Matrix.single a p (1 : ℂ) * (1 - J * Jᴴ)

theorem decode_complete {J : Op P (A × D)} (h : Jᴴ * J = 1) (a : A) :
    Complete (decodeK J a) := by
  have h1 : ∑ d, fibre J d * (fibre J d)ᴴ = J * Jᴴ := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      conjTranspose_apply, fibre, submatrix_apply, id_eq]
    rw [Finset.sum_comm]
  let W : Mat P := 1 - J * Jᴴ
  have h2 (p : P) : (Matrix.single a p (1 : ℂ) * W)ᴴ * (Matrix.single a p (1 : ℂ) * W) =
      Wᴴ * Matrix.single p p (1 : ℂ) * W := by
    rw [conjTranspose_mul, conjTranspose_single, star_one, ← Matrix.mul_assoc,
      Matrix.mul_assoc Wᴴ, single_mul_single_same, one_mul]
  have hw : W * J = 0 := by
    dsimp [W]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  have hp : Wᴴ * W = W := by
    have he : Wᴴ = W := by simp [W]
    rw [he]
    change W * (1 - J * Jᴴ) = W
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hw, Matrix.zero_mul, sub_zero]
  unfold Complete
  rw [Fintype.sum_sum_type]
  change (∑ d, ((fibre J d)ᴴ)ᴴ * (fibre J d)ᴴ) +
    (∑ p, (Matrix.single a p (1 : ℂ) * W)ᴴ * (Matrix.single a p (1 : ℂ) * W)) = 1
  simp only [conjTranspose_conjTranspose, h1, h2, ← Matrix.sum_mul, ← Matrix.mul_sum,
    sum_single_one, Matrix.mul_one, hp]
  dsimp only [W]
  rw [add_comm, sub_add_cancel]

theorem decode_image {J : Op P (A × D)} (h : Jᴴ * J = 1) (a : A) (ρ : Mat (A × D)) :
    kraus (decodeK J a) (act J ρ) = discard D ρ := by
  have hw : (1 - J * Jᴴ) * J = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  rw [kraus_apply, Fintype.sum_sum_type]
  have hz (p : P) : act (decodeK J a (.inr p)) (act J ρ) = 0 := by
    rw [act_mul, decodeK, Matrix.mul_assoc, hw, Matrix.mul_zero]
    simp [act_apply]
  simp only [hz, Finset.sum_const_zero, add_zero]
  calc
    _ = discard D (act Jᴴ (act J ρ)) := by
      ext i j
      rw [discard_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [decodeK, act_apply, conjTranspose_conjTranspose, Matrix.mul_apply,
        conjTranspose_apply, fibre, submatrix_apply, id_eq]
    _ = _ := by rw [act_mul, h]; simp [act_apply]

end Decoder

/-- Destructive computational read of a tensor factor on its full domain.
Basis conversion, when used, is part of the preceding isometry. -/
def read (B : Type) [DecidableEq B] [DecidableEq Z] (z : Z) : Op B (Z × B) :=
  Matrix.of fun b i => if i.1 = z then (1 : Mat B) b i.2 else 0

theorem read_full [Fintype Z] [DecidableEq Z] [Fintype B] [DecidableEq B] :
    Complete (read (Z := Z) B) ∧ Independent (read (Z := Z) B) := by
  classical
  have ht : Complete (read (Z := Z) B) := by
    unfold Complete
    ext ⟨z,i⟩ ⟨y,j⟩
    by_cases h : z = y
    · subst y
      simp [Matrix.sum_apply, Matrix.mul_apply, read, one_apply, apply_ite (starRingEnd ℂ),
        mul_ite, eq_comm]
    simp [Matrix.sum_apply, Matrix.mul_apply, read, one_apply, apply_ite (starRingEnd ℂ),
      mul_ite, h]
  refine ⟨ht, independent_of_projective ht ?_⟩
  intro z y h
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, read, apply_ite (starRingEnd ℂ), ite_mul, mul_ite, Ne.symm h]


/-! ## Binary words, phase-free Paulis and CSS shifts

Use XᵘZᵛ. Replacing Y by XZ changes only an absorbable scalar in a
memory coefficient. Weight counts a site once, even with both bits set.
-/

abbrev Bit := ZMod 2
abbrev Word (I : Type) := I → Bit
abbrev Error (I : Type) := Word I × Word I

variable {I L : Type}

theorem twiceWord (x : Word I) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero _

theorem twiceError (p : Error I) : p + p = 0 := by
  exact Prod.ext (twiceWord _) (twiceWord _)

def sites [Fintype I] (p : Error I) : Finset I :=
  Finset.univ.filter fun i => p.1 i ≠ 0 ∨ p.2 i ≠ 0

def wt [Fintype I] (p : Error I) : ℕ := (sites p).card

def weight [Fintype I] (x : Word I) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

theorem wt_add [Fintype I] (p q : Error I) : wt (p + q) ≤ wt p + wt q := by
  classical
  apply le_trans _ (Finset.card_union_le (sites p) (sites q))
  apply Finset.card_le_card
  intro i
  simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, Finset.mem_union]
  contrapose!
  rintro ⟨⟨a,b⟩,c,d⟩
  simp [a,b,c,d]

theorem wt_parts [Fintype I] (p : Error I) : weight p.1 ≤ wt p ∧ weight p.2 ≤ wt p := by
  constructor
  · exact Finset.card_le_card fun i h => Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, Or.inl (Finset.mem_filter.mp h).2⟩
  · exact Finset.card_le_card fun i h => Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, Or.inr (Finset.mem_filter.mp h).2⟩

def sgn (b : Bit) : ℂ := if b = 0 then 1 else -1

@[simp] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]
theorem sgn_add (x y : Bit) : sgn (x + y) = sgn x * sgn y := by
  have cases : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  rcases cases x with rfl | rfl <;> rcases cases y with rfl | rfl <;>
    simp [sgn, show (1 : Bit) + 1 = 0 by decide]

@[simp] theorem sgn_star (b : Bit) : star (sgn b) = sgn b := by simp [sgn, apply_ite star]

def pair [Fintype I] (x y : Word I) : Bit := ∑ i, x i * y i

theorem pair_add [Fintype I] (x y z : Word I) : pair x (y + z) = pair x y + pair x z := by
  simp [pair, mul_add, Finset.sum_add_distrib]

theorem add_pair [Fintype I] (x y z : Word I) : pair (x + y) z = pair x z + pair y z := by
  simp [pair, add_mul, Finset.sum_add_distrib]

@[simp] theorem pair_zero [Fintype I] (x : Word I) : pair x 0 = 0 := by simp [pair]
@[simp] theorem zero_pair [Fintype I] (x : Word I) : pair 0 x = 0 := by simp [pair]

section Pauli
variable [Fintype I] [DecidableEq I]

def pauli (p : Error I) : Mat (Word I) :=
  Matrix.of fun y x => if x = y + p.1 then sgn (pair p.2 x) else 0

theorem pauli_apply (p : Error I) (J : Op (Word I) L) (y : Word I) (l : L) :
    (pauli p * J) y l = sgn (pair p.2 (y + p.1)) * J (y + p.1) l := by
  simp [pauli, Matrix.mul_apply, ite_mul]

omit [DecidableEq I] in
@[simp] theorem pauli_zero : pauli (0 : Error I) = 1 := by
  ext x y
  simp [pauli, Matrix.one_apply, eq_comm]

theorem pauli_mul (p q : Error I) :
    pauli p * pauli q = sgn (pair p.2 q.1) • pauli (p + q) := by
  ext y x
  rw [pauli_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [pauli, of_apply, Prod.fst_add, Prod.snd_add, ← add_assoc, mul_ite, mul_zero]
  split
  · subst x
    rw [← sgn_add, ← sgn_add, add_pair, pair_add p.2 (y + p.1), ← add_assoc, add_left_comm,
      CharTwo.add_self_eq_zero, add_zero]
  · rfl

omit [DecidableEq I] in
theorem pauli_adjoint (p : Error I) : (pauli p)ᴴ = sgn (pair p.2 p.1) • pauli p := by
  ext x y
  have h : x = y + p.1 ↔ y = x + p.1 := by
    constructor <;> intro he <;> simp [he, add_assoc, twiceWord]
  simp only [conjTranspose_apply, pauli, of_apply, h, apply_ite star, sgn_star, star_zero,
    Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]
  split
  · rename_i he
    rw [he, pair_add, sgn_add, ← mul_assoc, mul_comm (sgn (pair p.2 p.1)), mul_assoc,
      ← sgn_add, CharTwo.add_self_eq_zero, sgn_zero, mul_one]
  · rfl

@[simp] theorem pauli_isometry (p : Error I) : (pauli p)ᴴ * pauli p = 1 := by
  rw [pauli_adjoint, Matrix.smul_mul, pauli_mul, smul_smul, ← sgn_add, CharTwo.add_self_eq_zero,
    sgn_zero, one_smul, twiceError, pauli_zero]

end Pauli

/-- Concrete CSS presentation with one representative per class. The label
index need not be implemented as a quotient. -/
structure CSS (I L : Type) where
  words : Submodule Bit (Word I)
  shifts : Submodule Bit (Word I)
  sub : shifts ≤ words
  rep : L → Word I
  word : ∀ l, rep l ∈ words
  distinct : ∀ l l', rep l + rep l' ∈ shifts → l = l'
  onto : ∀ x ∈ words, ∃ l, x + rep l ∈ shifts

def kills [Fintype I] (B : Submodule Bit (Word I)) (v : Word I) : Prop :=
  ∀ x ∈ B, pair v x = 0

namespace CSS

variable [Fintype I] (c : CSS I L)
open scoped Classical

/-- The two class distances in the inclusive, integer form required at a cut. -/
def Corrects (r : ℕ) : Prop :=
  (∀ x ∈ c.words, weight x ≤ 2*r → x ∈ c.shifts) ∧
  (∀ z, kills c.shifts z → weight z ≤ 2*r → kills c.words z)

def norm : ℂ := ((Real.sqrt (Nat.card c.shifts) : ℝ) : ℂ)⁻¹

def encode : Op (Word I) L :=
  Matrix.of fun y x => if y + c.rep x ∈ c.shifts then c.norm else 0

omit [Fintype I] in
theorem encode_shift (b : Word I) (hb : b ∈ c.shifts) (y : Word I) (x : L) :
    c.encode (y + b) x = c.encode y x := by
  have he : y + b + c.rep x ∈ c.shifts ↔ y + c.rep x ∈ c.shifts := by
    rw [add_right_comm]
    exact c.shifts.add_mem_iff_left hb
  simp only [encode, of_apply, he]

theorem norm_sq [DecidableEq I] : (Fintype.card c.shifts : ℂ) * (star c.norm * c.norm) = 1 := by
  have hp : 0 < (Fintype.card c.shifts : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : (Real.sqrt (Fintype.card c.shifts) : ℂ) ^ 2 = (Fintype.card c.shifts : ℂ) := by
    exact_mod_cast Real.sq_sqrt hp.le
  simp only [norm, Nat.card_eq_fintype_card, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← sq, inv_pow, hr]
  exact mul_inv_cancel₀ (show (Fintype.card c.shifts : ℂ) ≠ 0 by exact_mod_cast (Fintype.card_pos (α := ↥c.shifts)).ne')

theorem encode_isometry [DecidableEq I] [DecidableEq L] : c.encodeᴴ * c.encode = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl, ← c.norm_sq]
    let f : Word I → ℂ := fun u => if u ∈ c.shifts then star c.norm * c.norm else 0
    calc
      _ = ∑ u, f u := Fintype.sum_equiv (Equiv.addRight (c.rep x)) _ _ (by
        intro u
        simp only [Equiv.coe_addRight, f, conjTranspose_apply, encode, of_apply]
        split <;> simp)
      _ = _ := by
        dsimp only [f]
        have ht : Fintype.card c.shifts = (Finset.univ.filter fun x => x ∈ c.shifts).card :=
          @Fintype.card_subtype (Word I) _ (fun x => x ∈ c.shifts) (inferInstanceAs (Fintype ↥c.shifts)) _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← ht]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : u + c.rep x ∈ c.shifts
    · have hv : u + c.rep y ∉ c.shifts := by
        intro hv
        apply h
        apply c.distinct
        have hb := c.shifts.add_mem hu hv
        rwa [add_add_add_comm, twiceWord, zero_add] at hb
      simp [encode, hv]
    simp [encode, hu]



end CSS

theorem pair_dual [Fintype I] [DecidableEq I] (φ : Module.Dual Bit (Word I)) (w : Word I) :
    pair (fun i => φ (Pi.single i 1)) w = φ w := by
  have hv : ∑ i, w i • (Pi.single i (1 : Bit)) = w := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_rhs => rw [← hv, map_sum]
  simp only [pair, map_smul, smul_eq_mul, mul_comm]

/-- Double-annihilator test, using the actual parity pairing. -/
theorem annihilator [Fintype I] (U : Submodule Bit (Word I)) (w : Word I) :
    (∀ z, kills U z → pair z w = 0) ↔ w ∈ U := by
  classical
  refine ⟨fun h => ?_, fun hw z hz => hz w hw⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (K := Bit) (V := Word I) U w).mp
  intro φ hφ
  rw [← pair_dual φ w]
  apply h
  intro x hx
  rw [pair_dual]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ x hx

theorem bit_add_zero (x y : Bit) : x + y = 0 ↔ x = y := by
  rw [← CharTwo.sub_eq_add, sub_eq_zero]

namespace CSS
open scoped Classical
variable [Fintype I] (c : CSS I L)

def syn (p : Error I) : ({z : Word I // kills c.words z} → Bit) × (↥c.shifts → Bit) :=
  (fun z => pair z.val p.1, fun b => pair p.2 b.val)

theorem same (p q : Error I) :
    c.syn p = c.syn q ↔ (p + q).1 ∈ c.words ∧ kills c.shifts (p + q).2 := by
  rw [← annihilator]
  simp only [syn, Prod.mk.injEq, funext_iff, Subtype.forall, Prod.fst_add, Prod.snd_add,
    kills, pair_add, add_pair, bit_add_zero]

omit [Fintype I] in
theorem supported (y : Word I) (x : L) (h : c.encode y x ≠ 0) : y ∈ c.words := by
  by_cases hy : y + c.rep x ∈ c.shifts
  · exact (c.words.add_mem_iff_left (c.word x)).mp (c.sub hy)
  simp [encode, hy] at h

variable [DecidableEq I]

theorem fixes {p : Error I} (hu : p.1 ∈ c.shifts) (hv : kills c.words p.2) :
    pauli p * c.encode = c.encode := by
  ext y x
  rw [pauli_apply, c.encode_shift p.1 hu]
  by_cases h : c.encode y x = 0
  · simp [h]
  rw [hv _ (c.words.add_mem (c.supported y x h) (c.sub hu)), sgn_zero, one_mul]

theorem equal_ray {r : ℕ} (dist : c.Corrects r) {p q : Error I} (hp : wt p ≤ r)
    (hq : wt q ≤ r) (he : c.syn p = c.syn q) :
    pauli p * c.encode = sgn (pair q.2 (p + q).1) • (pauli q * c.encode) := by
  obtain ⟨hu,hv⟩ := (c.same p q).mp he
  have h := wt_add p q
  obtain ⟨a,b⟩ := wt_parts (p + q)
  have hf := c.fixes (p := p+q) (dist.1 _ hu (by omega)) (dist.2 _ hv (by omega))
  have ht : q + (p+q) = p := by rw [add_left_comm, twiceError, add_zero]
  have heq := congrArg (fun X : Op (Word I) L => pauli q * X) hf
  rw [← Matrix.mul_assoc, pauli_mul, ht, Matrix.smul_mul] at heq
  rw [← heq, smul_smul, ← sgn_add, CharTwo.add_self_eq_zero, sgn_zero, one_smul]


/-- A separating check, independent of any chosen generating list. -/
theorem orthogonal {p q : Error I} (h : c.syn p ≠ c.syn q) :
    (pauli p * c.encode)ᴴ * (pauli q * c.encode) = 0 := by
  let t := p + q
  have hcheck : ∃ s : Error I, pauli s * c.encode = c.encode ∧
      pauli t * pauli s = -(pauli s * pauli t) := by
    rw [Ne, c.same] at h
    by_cases hu : t.1 ∈ c.words
    · have hv : ¬kills c.shifts t.2 := fun hv => h ⟨hu,hv⟩
      unfold kills at hv
      push Not at hv
      obtain ⟨b,hb,hn⟩ := hv
      refine ⟨(b,0), c.fixes hb (fun x _ => zero_pair x), ?_⟩
      rw [pauli_mul, pauli_mul, add_comm t]
      simp [sgn, hn]
    · rw [← annihilator] at hu
      push Not at hu
      obtain ⟨v,hv,hn⟩ := hu
      refine ⟨(0,v), c.fixes c.shifts.zero_mem hv, ?_⟩
      rw [pauli_mul, pauli_mul, add_comm t]
      simp [sgn, hn]
  obtain ⟨s,hs,ha⟩ := hcheck
  have hg : c.encodeᴴ * (pauli t * c.encode) = 0 := by
    have he : -(c.encodeᴴ * (pauli t * c.encode)) = c.encodeᴴ * (pauli t * c.encode) := by
      calc
        _ = -((pauli s * c.encode)ᴴ * (pauli t * (pauli s * c.encode))) := by rw [hs]
        _ = _ := by
          rw [← Matrix.mul_assoc (pauli t), ha, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
            conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc (pauli s),
            ← Matrix.mul_assoc (pauli s)ᴴ, pauli_isometry, Matrix.one_mul]
    ext x y
    exact neg_eq_self.mp (congrArg (fun X : Mat L => X x y) he)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pauli p)ᴴ, pauli_adjoint,
    Matrix.smul_mul, pauli_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, hg, smul_zero, smul_zero]

/-- An attained syndrome, specified by all parity tests. The representative
is chosen before radii, noise and any logical subspace are specified. -/
abbrev Syndrome : Type := ↥(Set.range c.syn)

theorem min_exists (s : c.Syndrome) :
    ∃ p, c.syn p = s.val ∧ ∀ q, c.syn q = s.val → wt p ≤ wt q := by
  let S := Finset.univ.filter fun p => c.syn p = s.val
  have hs : S.Nonempty := by
    obtain ⟨p,hp⟩ := s.property
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  obtain ⟨p,hp,hm⟩ := S.exists_min_image wt hs
  exact ⟨p, (Finset.mem_filter.mp hp).2, fun q hq => hm q
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩)⟩

def leader (s : c.Syndrome) : Error I := (c.min_exists s).choose

theorem leader_spec (s : c.Syndrome) :
    c.syn (c.leader s) = s.val ∧ ∀ q, c.syn q = s.val → wt (c.leader s) ≤ wt q :=
  (c.min_exists s).choose_spec

def syndrome (p : Error I) : c.Syndrome := ⟨c.syn p,p,rfl⟩

@[simp] theorem leader_zero : c.leader (c.syndrome 0) = 0 := by
  let p := c.leader (c.syndrome 0)
  have h : wt p ≤ wt 0 := (c.leader_spec _).2 0 rfl
  have he : sites p = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by
    simpa [wt, sites] using h))
  have ha (i : I) : p.1 i = 0 ∧ p.2 i = 0 := by
    have hn : i ∉ sites p := by simp [he]
    simpa [sites] using hn
  exact Prod.ext (funext fun i => (ha i).1) (funext fun i => (ha i).2)

abbrev Active (r : ℕ) : Type := {s : c.Syndrome // wt (c.leader s) ≤ r}

def label {p : Error I} {r : ℕ} (hp : wt p ≤ r) : c.Active r :=
  ⟨c.syndrome p, le_trans ((c.leader_spec _).2 p rfl) hp⟩

def embedding (r : ℕ) : Op (Word I) (L × c.Active r) :=
  Matrix.of fun y ls => (pauli (c.leader ls.2.val) * c.encode) y ls.1

theorem column (r : ℕ) (s : c.Active r) :
    fibre (c.embedding r) s = pauli (c.leader s.val) * c.encode := rfl

theorem nested {r t : ℕ} (h : r ≤ t) (s : c.Active r) :
    fibre (c.embedding r) s = fibre (c.embedding t) ⟨s.val, le_trans s.property h⟩ := rfl

theorem translates {r : ℕ} (dist : c.Corrects r) {p : Error I} (hp : wt p ≤ r) :
    ∃ b : Bit, pauli p * c.encode = sgn b • fibre (c.embedding r) (c.label hp) := by
  let s := c.label hp
  exact ⟨pair (c.leader s.val).2 (p + c.leader s.val).1,
    c.equal_ray dist hp s.property (c.leader_spec s.val).1.symm⟩

theorem embedding_isometry [DecidableEq L] (r : ℕ) :
    (c.embedding r)ᴴ * c.embedding r = 1 := by
  ext ⟨x,s⟩ ⟨y,t⟩
  change ((pauli (c.leader s.val) * c.encode)ᴴ * (pauli (c.leader t.val) * c.encode)) x y = _
  by_cases h : s = t
  · subst t
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pauli _)ᴴ,
      pauli_isometry, Matrix.one_mul, c.encode_isometry]
    simp [Matrix.one_apply]
  · have hn : c.syn (c.leader s.val) ≠ c.syn (c.leader t.val) := by
      rw [(c.leader_spec _).1, (c.leader_spec _).1]
      exact fun he => h (Subtype.ext (Subtype.ext he))
    rw [c.orthogonal hn]
    simp [h]

end CSS

open scoped Classical

/-- I1, with one fixed minimum representative at every smaller radius.
Isometry itself needs no distance hypothesis. It is distance that places
every allowed translate in the displayed column. -/
theorem syndromeEmbedding [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    (c : CSS I L) (r : ℕ) (dist : c.Corrects r) (a : L) :
    (c.embedding r)ᴴ * c.embedding r = 1 ∧
    (∀ p : Error I, ∀ hp : wt p ≤ r, ∃ b : Bit,
      pauli p * c.encode = sgn b • fibre (c.embedding r) (c.label hp)) ∧
    Complete (decodeK (c.embedding r) a) ∧
    ∀ ρ, kraus (decodeK (c.embedding r) a) (act (c.embedding r) ρ) = discard (c.Active r) ρ :=
  ⟨c.embedding_isometry r, fun _ hp => c.translates dist hp,
    decode_complete (c.embedding_isometry r) a, decode_image (c.embedding_isometry r) a⟩

/-! ## Subspace promises and idle factors

The same map K occurs in the span condition and in the cut. The work
basis includes arbitrary memory and can also carry retained readouts.
-/

def promise [Fintype B] [Fintype D] [DecidableEq D] (J : Op P (B × D)) (U : Op B A) :
    Op P (A × D) := J * (U ⊗ₖ (1 : Mat D))

theorem promise_isometry [Fintype P] [Fintype B] [Fintype D]
    [DecidableEq B] [DecidableEq A] [DecidableEq D]
    {J : Op P (B × D)} {U : Op B A} (hJ : Jᴴ * J = 1) (hU : Uᴴ * U = 1) :
    (promise J U)ᴴ * promise J U = 1 := by
  rw [promise, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul,
    conjTranspose_kronecker, ← mul_kronecker_mul, hU, conjTranspose_one, Matrix.one_mul,
    one_kronecker_one]

theorem promise_fibre [Fintype B] [Fintype D] [DecidableEq D]
    (J : Op P (B × D)) (U : Op B A) (d : D) :
    fibre (promise J U) d = fibre J d * U := by
  ext y x
  simp [fibre, promise, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite]

def ket [DecidableEq E] (U : Op Q A) (e : E) : Op (Q × E) A :=
  Matrix.of fun q a => if q.2 = e then U q.1 a else 0

def carry (E : Type) [DecidableEq E] (J : Op Q (A × D)) : Op (Q × E) (A × (D × E)) :=
  Matrix.of fun q x => ket (fibre J x.2.1) x.2.2 q x.1

theorem carry_fibre [DecidableEq E] (J : Op Q (A × D)) (s : D × E) :
    fibre (carry E J) s = ket (fibre J s.1) s.2 := rfl

theorem ket_mul [Fintype B] [DecidableEq E] (U : Op Q B) (V : Op B A) (e : E) :
    ket (U * V) e = ket U e * V := by
  ext ⟨q,d⟩ a
  by_cases h : d = e <;> simp [ket, Matrix.mul_apply, h]

theorem carry_isometry [Fintype E] [Fintype Q] [DecidableEq A] [DecidableEq D]
    [DecidableEq E] {J : Op Q (A × D)} (hJ : Jᴴ * J = 1) :
    (carry E J)ᴴ * carry E J = 1 := by
  ext ⟨a,d,e⟩ ⟨b,s,f⟩
  by_cases h : e = f
  · subst f
    have h0 := congrArg (fun X : Mat (A × D) => X (a,d) (b,s)) hJ
    simpa [carry, ket, fibre, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      apply_ite (starRingEnd ℂ), ite_mul] using h0
  simp [carry, ket, Matrix.mul_apply, Fintype.sum_prod_type,
    apply_ite (starRingEnd ℂ), ite_mul, h, Ne.symm h]

abbrev Ball (I : Type) [Fintype I] (r : ℕ) : Type := {p : Error I // wt p ≤ r}

/-- Equation (1.2) with a simultaneous expansion in all logical columns.
The outgoing radius in the actual expansion becomes the next input radius. -/
theorem from_raw [Fintype I] [DecidableEq I] [Fintype L] [Fintype B] [Fintype E]
    [DecidableEq E] [Fintype P] (c : CSS I L) {r : ℕ} (dist : c.Corrects r)
    (J : Op P (A × D)) (U : Op L B) (V : Op B A) (K : Op (Word I × E) P)
    (raw : ∀ d, ∃ coeff : Ball I r × E → ℂ,
      fibre (K * J) d = ∑ i, coeff i • ket (pauli i.1.val * c.encode * U * V) i.2) :
    Termwise J (carry E (promise (c.embedding r) U)) V K := by
  choose b hb using fun p : Ball I r => c.translates dist p.property
  apply termwise_sum (fun i : Ball I r × E => ket (pauli i.1.val * c.encode * U * V) i.2)
    (fun i => (c.label i.1.property,i.2)) (fun i => sgn (b i.1)) _ raw
  intro i
  rw [carry_fibre, promise_fibre, hb i.1, Matrix.smul_mul, Matrix.smul_mul, ← ket_mul]
  ext ⟨q,e⟩ a
  simp [ket, mul_ite]


/-! ## The private marginal lemma

At an outcome, the reset bath still belongs to the ideal output. The
joint Kraus matrices may retain all ordinary records in the second
output factor. The starting memory is never fixed to a pure state.
-/

theorem on_unit [Fintype A] [DecidableEq A] (V : Op B A) (x y : A) (i j : B) :
    act V (Matrix.single x y 1) i j = V i x * star (V j y) := by
  simp [act_apply, Matrix.mul_apply, Matrix.single_apply, mul_ite, ite_mul,
    ite_and]

theorem rank_one [Fintype Z] (u : Z → A → ℂ) (v : A → ℂ)
    (h : ∀ i j, ∑ z, u z i * star (u z j) = v i * star (v j)) :
    ∀ z, ∃ c : ℂ, ∀ i, u z i = c * v i := by
  have kill (i j : A) (a b : ℂ) (hz : a * v i + b * v j = 0) (z : Z) :
      a * u z i + b * u z j = 0 := by
    let f : Z → ℂ := fun y => a * u y i + b * u y j
    have he : ∑ y, Complex.normSq (f y) = 0 := by
      apply Complex.ofReal_eq_zero.mp
      rw [Complex.ofReal_sum]
      calc
        _ = ∑ y, (a * star a * (u y i * star (u y i)) +
                  a * star b * (u y i * star (u y j)) +
                  b * star a * (u y j * star (u y i)) +
                  b * star b * (u y j * star (u y j))) := by
          apply Finset.sum_congr rfl
          intro y _
          simp only [Complex.normSq_eq_conj_mul_self, f, Complex.star_def, map_add, map_mul]
          ring
        _ = (a * v i + b * v j) * star (a * v i + b * v j) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h, star_add, star_mul]
          ring
        _ = 0 := by rw [hz, zero_mul]
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp he z
        (Finset.mem_univ _))
  intro z
  by_cases hn : ∃ j, v j ≠ 0
  · obtain ⟨j,hj⟩ := hn
    refine ⟨u z j / v j, fun i => ?_⟩
    have e := kill i j (v j) (-v i) (by ring) z
    rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero] at e
    rw [div_mul_eq_mul_div, eq_div_iff hj, mul_comm, e, mul_comm]
  · push Not at hn
    exact ⟨0, fun i => by simpa using kill i i 1 0 (by simp [hn]) z⟩

/-- Collect one coefficient for each input and output memory entry. On
nonzero V the *same* coefficients give a complete auxiliary channel. -/
theorem purified [Fintype A] [Fintype D] [DecidableEq D] [Fintype E] [Fintype Z]
    (K : Z → Op (B × E) (A × D)) (V : Op B A)
    (marginal : ∀ ρ, discard E (kraus K ρ) = act V (discard D ρ)) :
    ∃ M : Z → Op E D, (∀ z, K z = V ⊗ₖ M z) ∧ (V ≠ 0 → Complete M) := by
  let u (d : D) (t : Z × E) (i : B × A) := K t.1 (i.1,t.2) (i.2,d)
  let v (i : B × A) := V i.1 i.2
  have g (d : D) (i j : B × A) :
      ∑ t, u d t i * star (u d t j) = v i * star (v j) := by
    obtain ⟨i,x⟩ := i
    obtain ⟨j,y⟩ := j
    have hd : discard D (Matrix.single (x,d) (y,d) 1) = Matrix.single x y 1 := by
      rw [← one_mul (1 : ℂ), ← single_kronecker_single, discard_tensor]
      simp
    have ht := marginal (Matrix.single (x,d) (y,d) 1)
    rw [kraus_apply, map_sum, hd] at ht
    have he := congrArg (fun X : Mat B => X i j) ht
    simpa only [Fintype.sum_prod_type, Matrix.sum_apply, discard_apply, on_unit,
      u, v] using he
  choose c hc using fun d => rank_one (u d) v (g d)
  let M := fun z => Matrix.of fun e d => c d (z,e)
  have eqn (z : Z) : K z = V ⊗ₖ M z := by
    ext ⟨i,e⟩ ⟨x,d⟩
    exact (hc d (z,e) (i,x)).trans (mul_comm _ _)
  refine ⟨M, eqn, fun hn => ?_⟩
  have ne : ∃ i x, V i x ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  obtain ⟨i,x,hx⟩ := ne
  let X := Matrix.single x x (1 : ℂ)
  have hX : act V X ≠ 0 := by
    intro e
    have he := congrArg (fun W : Mat B => W i i) e
    simp [X, on_unit, hx] at he
  have tr (Y : Mat D) : (kraus M Y).trace = Y.trace := by
    have h := marginal (X ⊗ₖ Y)
    rw [kraus_apply, map_sum, discard_tensor, map_smul] at h
    simp only [eqn, act_tensor, discard_tensor, ← Finset.sum_smul] at h
    rw [kraus_apply, trace_sum]
    exact smul_left_injective ℂ hX h
  have ht (Y : Mat D) : ((∑ z, (M z)ᴴ * M z) * Y).trace = ((1 : Mat D) * Y).trace := by
    rw [Matrix.one_mul, ← tr Y, kraus_apply, Matrix.sum_mul, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [act_apply, trace_mul_comm (M z * Y), Matrix.mul_assoc]
  unfold Complete
  ext d e
  simpa only [trace_mul_single, MulOpposite.op_one, one_smul] using ht (Matrix.single e d 1)

/-! ## Basis injections and recorded partitions -/

def wire [DecidableEq B] (f : A → B) : Op B A :=
  Matrix.of fun y x => if y = f x then 1 else 0

theorem wire_mul_entry [Fintype B] [DecidableEq B] (K : Op C B) (f : A → B) (i : C) (x : A) :
    (K * wire f) i x = K i (f x) := by
  simp [wire, Matrix.mul_apply, mul_ite]

theorem wire_mul [Fintype B] [DecidableEq B] [DecidableEq C] (g : B → C) (f : A → B) :
    wire g * wire f = wire (g ∘ f) := by
  ext i x
  exact wire_mul_entry _ _ _ _

theorem wire_isometry [Fintype B] [DecidableEq B] [DecidableEq A]
    {f : A → B} (hf : Function.Injective f) : (wire f)ᴴ * wire f = 1 := by
  ext x y
  rw [wire_mul_entry]
  simp [wire, hf.eq_iff, Matrix.one_apply, eq_comm]

def record [DecidableEq B] [DecidableEq Z] (f : A → B) (tag : A → Z) (z : Z) : Op B A :=
  Matrix.of fun y x => if tag x = z then wire f y x else 0

theorem record_complete [Fintype B] [Fintype Z] [DecidableEq A] [DecidableEq B]
    [DecidableEq Z] {f : A → B} {tag : A → Z}
    (h : Function.Injective fun x => (f x,tag x)) : Complete (record f tag) := by
  unfold Complete
  ext x y
  by_cases e : x = y
  · subst y
    simp [Matrix.sum_apply, Matrix.mul_apply, record, wire, apply_ite (starRingEnd ℂ)]
  rw [Matrix.one_apply, ite_eq_right e, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro z _
  apply Finset.sum_eq_zero
  intro b _
  by_cases hx : tag x = z ∧ b = f x
  · have hy : ¬(tag y = z ∧ b = f y) :=
      fun hy => e (h (Prod.ext (hx.2.symm.trans hy.2) (hx.1.trans hy.1.symm)))
    by_cases ht : tag y = z
    · simp [record, wire, ht, show b ≠ f y from fun h => hy ⟨ht,h⟩]
    simp [record,ht]
  by_cases ht : tag x = z
  · simp [record, wire, ht, show b ≠ f x from fun h => hx ⟨ht,h⟩]
  simp [record,ht]

theorem single_isometry [Fintype A] [DecidableEq A] [Fintype B] {V : Op B A}
    (h : Vᴴ * V = 1) : Complete (fun _ : Unit => V) ∧ Independent (fun _ : Unit => V) := by
  have t : Complete (fun _ : Unit => V) := by simp [Complete,h]
  exact ⟨t, independent_of_projective t (by intros; contradiction)⟩

/-- A private channel. The label type can depend on the public history.
It cannot appear in the input of the next controller instruction. -/
structure Channel (A B : Type) [DecidableEq A] [Fintype B] where
  index : Type
  [finite : Fintype index]
  K : index → Op B A
  tp : Complete K

attribute [instance] Channel.finite

def Channel.run [DecidableEq A] [Fintype A] [Fintype B] (T : Channel A B) : Process A B :=
  kraus T.K

/-- This includes the case of an impossible public result. The extra
channel for that case can be chosen independently. -/
theorem private_channel [Fintype A] [Fintype D] [DecidableEq D] [Fintype E] [Nonempty E]
    [Fintype Z] (K : Z → Op (B × E) (A × D)) (V : Op B A)
    (marginal : ∀ ρ, discard E (kraus K ρ) = act V (discard D ρ)) :
    ∃ M : Channel D E, kraus K = kraus (fun i => V ⊗ₖ M.K i) := by
  obtain ⟨M,heq,ht⟩ := purified K V marginal
  by_cases h : V = 0
  · let e : E := Classical.arbitrary E
    have hc : Complete (record (fun _ : D => e) id) :=
      record_complete (fun _ _ hp => congrArg Prod.snd hp)
    refine ⟨⟨D,record (fun _ : D => e) id,hc⟩, ?_⟩
    ext ρ
    simp [kraus_apply, heq, h, act_apply]
  exact ⟨⟨Z,M,ht h⟩, congrArg kraus (funext heq)⟩

/-! ## The reset, retained read and feedback test (I5) -/

def rootHalf : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

@[simp] theorem rootHalf_sq : star rootHalf * rootHalf = (2 : ℂ)⁻¹ := by
  have hr : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [rootHalf, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← sq, inv_pow, hr]

namespace Reset

abbrev AB := Bit × Bit

/-- A is initialized to zero then put through H. Old A is in the last
coordinate and not supplied to the feedback rule. -/
def prepare : Op (Bit × AB) AB :=
  Matrix.of fun y x => if y.2 = x.swap then rootHalf else 0

theorem prepare_iso : prepareᴴ * prepare = 1 := by
  ext ⟨a,b⟩ ⟨x,y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : (a,b) = (x,y)
  · cases Prod.mk.inj h
    subst x y
    simp only [conjTranspose_apply, prepare, of_apply, Prod.swap_prod_mk, apply_ite star, star_zero,
      ite_mul, zero_mul, ite_true, Matrix.one_apply,
      Finset.sum_ite_eq', Finset.mem_univ, rootHalf_sq]
    norm_num [Bit, ZMod.card]
  · rw [Matrix.one_apply, ite_eq_right h]
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro w _
    by_cases e : w = (b,a)
    · have e' : w ≠ (y,x) := fun h' => h (congrArg Prod.swap (e.symm.trans h'))
      simp [prepare,e']
    simp [prepare,e]

def shift (z : Bit) (b : Bit) : AB := (z,b + z)

def put (z : Bit) : Op (AB × Bit) AB := wire fun x => (shift z x.1,x.2)

def finish (z : Bit) : Op (AB × Bit) (Bit × AB) := put z * read AB z

theorem free_read : Complete finish ∧ Independent finish := by
  have hp (z : Bit) : (put z)ᴴ * put z = 1 := by
    apply wire_isometry
    rintro ⟨b,a⟩ ⟨y,x⟩
    simp [shift]
  have h (z : Bit) : (finish z)ᴴ * finish z = (read AB z)ᴴ * read AB z := by
    rw [finish, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (put z)ᴴ, hp,
      Matrix.one_mul]
  simp only [Complete, Independent, h]
  obtain ⟨ht,hi⟩ := read_full (B := AB) (Z := Bit)
  exact ⟨ht, fun c hc z hn => hi c hc z (fun he => hn (by simp [finish,he]))⟩

def path (z : Bit) := finish z * prepare

theorem path_eq (z : Bit) :
    path z = rootHalf • (put z * wire Prod.swap) := by
  have he : read AB z * prepare = rootHalf • wire (Prod.swap : AB → AB) := by
    ext i x
    simp [Matrix.mul_apply, Fintype.sum_prod_type, read, Matrix.one_apply, ite_mul,
      prepare, wire, mul_ite]
  rw [path, finish, Matrix.mul_assoc, he, Matrix.mul_smul]

theorem put_eq (z : Bit) : put z = wire (shift z) ⊗ₖ (1 : Mat Bit) := by
  ext ⟨y,a⟩ ⟨b,x⟩
  by_cases h : a = x <;> simp [put, wire, h]

theorem pulled (z : Bit) :
    (path z)ᴴ * path z = (2 : ℂ)⁻¹ • (1 : Mat AB) := by
  have ht : Function.Injective (shift z) := by intro x y; simp [shift]
  rw [path_eq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, rootHalf_sq,
    put_eq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (wire _ ⊗ₖ _),
    conjTranspose_kronecker, ← mul_kronecker_mul, wire_isometry ht, conjTranspose_one,
    Matrix.one_mul, one_kronecker_one, Matrix.one_mul, wire_isometry (f := Prod.swap) (Equiv.prodComm Bit Bit).injective]

/-- The original two effects are equal even though both outcomes occur. -/
theorem dependent : ¬Independent path := by
  intro h
  have ht : path 0 ≠ 0 := by
    intro e
    have he := congrArg (fun U : Mat AB => U (0,0) (0,0)) (pulled 0)
    norm_num [e, Matrix.one_apply] at he
  have hsum : ∑ z : Bit, sgn z • ((path z)ᴴ * path z) = 0 := by
    have hu : (Finset.univ : Finset Bit) = {0,1} := by decide
    rw [hu, Finset.sum_pair (by decide : (0 : Bit) ≠ 1)]
    simp [pulled, sgn]
  simpa using h sgn hsum 0 ht

/-- Trace old A in its own factor. There is no read of that factor. -/
def traceA : Process AB Bit := (discard Bit).comp (act (wire (Prod.swap : AB → AB)))

theorem marginal (z : Bit) (ρ : Mat AB) :
    discard Bit (act (path z) ρ) = (2 : ℂ)⁻¹ • act (wire (shift z)) (traceA ρ) := by
  have aux (K : Op (AB × Bit) AB) :
      act (rootHalf • K) ρ = (2 : ℂ)⁻¹ • act K ρ := by
    rw [act_apply, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, rootHalf_sq, act_apply]
  rw [path_eq, aux, map_smul, ← act_mul, put_eq]
  have he := tensor_discard (wire (shift z))
    (single_isometry (V := (1 : Mat Bit)) (by simp)).1 (act (wire (Prod.swap : AB → AB)) ρ)
  simpa [kraus_apply, traceA] using congrArg ((2 : ℂ)⁻¹ • ·) he

end Reset

/-- Select one outcome, establishing completeness on *all* raw outcomes
before choosing this branch. -/
theorem Cuts.pick [Fintype A] [Fintype D] [Fintype B] [Fintype E] [Fintype P] [Fintype Q]
    [Fintype Z] [DecidableEq P] [DecidableEq A] [DecidableEq D] [DecidableEq B] [DecidableEq E]
    (I : Instrument P Q Z) (V : Z → Op B A) {J : Op P (A × D)} {out : Op Q (B × E)}
    (hin : Jᴴ * J = 1) (hout : outᴴ * out = 1)
    (full : Complete V ∧ Independent V)
    (raw : ∀ z a, Termwise J out (V z) (I.K z a)) (z : Z) :
    Cuts out J (I.branch z) (act (V z)) := by
  let F := fun y (a : I.priv y) => if y = z then (LinearMap.id : Process Q Q) else 0
  let G := fun y => if y = z then (LinearMap.id : Process B B) else 0
  have hc : ∀ y a, Cuts out out (F y a) (G y) := by
    intro y a
    by_cases h : y = z
    · simpa [F,G,h] using (Cuts.stop (out := out))
    · simpa [F,G,h] using (Cuts.skip (out := out) out)
  have h := Cuts.step I V (fun _ _ => out) hin (fun _ _ => hout)
    full.1 full.2 raw hc
  have hf : follow I F = I.branch z := by
    rw [follow, Finset.sum_eq_single z]
    · simp [F, Instrument.branch, kraus]
    · intro y _ h
      simp [F,h]
    · simp
  have hg : branchSum V G = act (V z) := by
    rw [branchSum, Finset.sum_eq_single z]
    · simp [G]
    · intro y _ h
      simp [G,h]
    · simp
  rwa [hf,hg] at h

/-- I5 on arbitrary logical, memory and reference inputs. There are two
physical instruments. The second can vary by the incoming fine sector.
The ideal pulled-back effects are dependent (Reset.dependent). Only the
effects on the full free-read domain enter the proof. -/
theorem resetTest {O T : Type}
    [Fintype D] [Fintype E] [Fintype T] [Fintype P] [Fintype Q] [Fintype O]
    [DecidableEq D] [DecidableEq E] [DecidableEq T] [DecidableEq P] [DecidableEq Q]
    (prep : Instrument P Q Unit) (rd : ∀ u, prep.priv u → Instrument Q O Bit)
    {J : Op P (Reset.AB × D)} (M : ∀ u, prep.priv u → Op Q ((Bit × Reset.AB) × E))
    {out : Op O ((Reset.AB × Bit) × T)}
    (hin : Jᴴ * J = 1) (hm : ∀ u i, (M u i)ᴴ * M u i = 1) (hout : outᴴ * out = 1)
    (hp : ∀ u i, Termwise J (M u i) Reset.prepare (prep.K u i))
    (hr : ∀ u i y j, Termwise (M u i) out (Reset.finish y) ((rd u i).K y j))
    (dec : Process O (Reset.AB × Bit)) (hd : ∀ σ, dec (act out σ) = discard T σ)
    (z : Bit) (ρ : Mat ((Reset.AB × D) × R)) :
    withRef R ((discard Bit).comp
      (dec.comp ((follow prep fun u i => (rd u i).branch z).comp (act J)))) ρ =
    (2 : ℂ)⁻¹ • withRef R ((act (wire (Reset.shift z))).comp
      (Reset.traceA.comp (discard D))) ρ := by
  obtain ⟨a,b⟩ := single_isometry Reset.prepare_iso
  have hc := Cuts.step prep (fun _ => Reset.prepare) M hin hm a b hp
    (G := fun _ => act (Reset.finish z))
    (F := fun u i => (rd u i).branch z)
    (fun u i => Cuts.pick (rd u i) Reset.finish (hm u i) hout Reset.free_read (hr u i) z)
  ext ⟨x,r⟩ ⟨y,s⟩
  rw [Matrix.smul_apply, smul_eq_mul, withRef_apply, withRef_apply]
  simp only [LinearMap.comp_apply, prefix_core dec hd hc]
  simp only [branchSum, Fintype.sum_unique, LinearMap.comp_apply, act_mul]
  rw [show Reset.finish z * Reset.prepare = Reset.path z from rfl,
    Reset.marginal, Matrix.smul_apply, smul_eq_mul]

/-! ## Concrete layers and the permitted elementary gates

The row predicates distinguish the requested list and the list allowed
on hardware. A gate list is in time order. Its pairwise disjointness is
part of the type of a single layer, with no constraint on adjacent layers.
-/

inductive Row
  | real
  | complex
  | cliffordT
  | dyadic (levelMinusTwo : ℕ)
  deriving DecidableEq

inductive Gate (I : Type)
  | had (i : I)
  | rot (k : ℕ) (i : I)
  | cx (i t : I) (ne : i ≠ t)
  | ccx (i j t : I) (ij : i ≠ j) (it : i ≠ t) (jt : j ≠ t)

structure Hardware (I : Type) where
  adj : I → I → Bool
  symm : ∀ i j, adj i j = adj j i
  simple : ∀ i, adj i i = false

def Hardware.bounded [Fintype I] (g : Hardware I) (C : ℕ) : Prop :=
  ∀ i, (Finset.univ.filter fun j => g.adj i j).card ≤ C

def Gate.onSites [DecidableEq I] : Gate I → Finset I
  | .had i | .rot _ i => {i}
  | .cx i t _ => {i,t}
  | .ccx i j t _ _ _ => {i,j,t}

def Gate.allowed (row : Row) (physical : Bool) : Gate I → Prop
  | .had _ | .cx .. => True
  | .ccx .. => row ≠ .cliffordT ∨ physical = false
  | .rot k _ =>
    match row with
    | .real => False
    | .complex => k = 2
    | .cliffordT => k = 3 ∨ physical = false ∧ k = 2
    | .dyadic t => k = t + 2

def Gate.local [DecidableEq I] (g : Hardware I) (u : Gate I) : Prop :=
  ∀ i ∈ u.onSites, ∀ j ∈ u.onSites, i ≠ j → g.adj i j

abbrev Mask (I : Type) := I → Bool
abbrev Report (s : Mask I) := Word {i // s i = true}

structure Layer (I : Type) [DecidableEq I] where
  reset : Mask I
  gates : List (Gate I)
  disjoint : gates.Pairwise (fun u v => Disjoint u.onSites v.onSites)
  observe : Mask I

def Layer.logical [DecidableEq I] (r : Row) (l : Layer I) : Prop :=
  ∀ u ∈ l.gates, u.allowed r false

def Layer.physical [DecidableEq I] (r : Row) (g : Hardware I) (l : Layer I) : Prop :=
  ∀ u ∈ l.gates, u.allowed r true ∧ u.local g

def project (s : Mask I) (x : Word I) : Report s := fun i => x i.val

def clear (s : Mask I) (x : Word I) : Word I := fun i => if s i then 0 else x i

def resetK [Fintype I] (s : Mask I) := record (clear s) (project s)

def readK [Fintype I] (s : Mask I) := record id (project s)

theorem reset_tp [Fintype I] [DecidableEq I] (s : Mask I) : Complete (resetK s) := by
  apply record_complete
  intro x y he
  ext i
  by_cases h : s i = true
  · exact congrFun (congrArg Prod.snd he) ⟨i,h⟩
  · simpa [clear,h] using congrFun (congrArg Prod.fst he) i

theorem read_tp [Fintype I] [DecidableEq I] (s : Mask I) : Complete (readK s) :=
  record_complete fun _ _ h => congrArg Prod.fst h

def omegaPhase (k : ℕ) : ℂ := Complex.exp (((2 * Real.pi : ℝ) / 2^k : ℝ) * Complex.I)

theorem omegaPhase_unit (k : ℕ) : star (omegaPhase k) * omegaPhase k = 1 := by
  rw [omegaPhase, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_add_cancel, Complex.exp_zero]

section Gates
variable [Fintype I] [DecidableEq I]

def controller (t : I) (ctrl : Word I → Bit) (x : Word I) : Word I :=
  x + Pi.single t (ctrl x)

theorem controller_iso {t : I} {ctrl : Word I → Bit}
    (h : ∀ x a, ctrl (x + Pi.single t a) = ctrl x) :
    (wire (controller t ctrl))ᴴ * wire (controller t ctrl) = 1 := by
  apply wire_isometry
  apply Function.Involutive.injective
  intro x
  simp only [controller, h, add_assoc, twiceWord, add_zero]

def rotK (k : ℕ) (i : I) : Mat (Word I) :=
  Matrix.diagonal fun x => if x i = 0 then 1 else omegaPhase k

theorem rot_iso (k : ℕ) (i : I) : (rotK k i)ᴴ * rotK k i = 1 := by
  rw [rotK, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  by_cases h : x i = 0 <;> simp [h]
  exact omegaPhase_unit _

def hadK (i : I) : Mat (Word I) :=
  rootHalf • (pauli (Pi.single i 1,0) + pauli (0,Pi.single i 1))

theorem had_iso (i : I) : (hadK i)ᴴ * hadK i = 1 := by
  let u : Word I := Pi.single i 1
  let X : Error I := (u,0)
  let Z : Error I := (0,u)
  have hp : pair u u = 1 := by simp [u, pair, Pi.single_apply]
  have h : (pauli Z)ᴴ * pauli X = -((pauli X)ᴴ * pauli Z) := by
    rw [pauli_adjoint, pauli_adjoint, Matrix.smul_mul, Matrix.smul_mul, pauli_mul, pauli_mul,
      add_comm Z X]
    simp [Z,X,hp,sgn]
  change (rootHalf • (pauli X + pauli Z))ᴴ * _ = _
  rw [hadK, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, rootHalf_sq,
    conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  change (2 : ℂ)⁻¹ • ((pauli X)ᴴ * pauli X + (pauli X)ᴴ * pauli Z +
    ((pauli Z)ᴴ * pauli X + (pauli Z)ᴴ * pauli Z)) = _
  rw [h, pauli_isometry, pauli_isometry, ← add_assoc, add_neg_cancel_right, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

def Gate.op : Gate I → Mat (Word I)
  | .had i => hadK i
  | .rot k i => rotK k i
  | .cx i t _ => wire (controller t (fun x => x i))
  | .ccx i j t _ _ _ => wire (controller t (fun x => x i * x j))

theorem Gate.isometry (u : Gate I) : u.opᴴ * u.op = 1 := by
  cases u with
  | had i => exact had_iso i
  | rot k i => exact rot_iso k i
  | cx i t h => exact controller_iso (by intros; simp [h])
  | ccx i j t _ a b =>
    exact controller_iso (by intros; simp [a,b])

def gatesOp : List (Gate I) → Mat (Word I)
  | [] => 1
  | u :: us => gatesOp us * u.op

theorem gates_iso (us : List (Gate I)) : (gatesOp us)ᴴ * gatesOp us = 1 := by
  induction us with
  | nil => simp [gatesOp]
  | cons u us ih =>
    rw [gatesOp, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (gatesOp us)ᴴ,
      ih, Matrix.one_mul, u.isometry]

end Gates

/-! ## The actual physical instrument

There is no bound on the number of summands with distinct supports.
Kraus labels and old reset values are hidden. Only the retained
computational result indexes the physical continuation.
-/

theorem Complete.on_input [Fintype A] [DecidableEq A] [Fintype B] [Fintype Z]
    {W : Z → Op B A} (ht : Complete W) (J : Op A C) :
    ∑ z, (W z * J)ᴴ * (W z * J) = Jᴴ * J := by
  have h := congrArg (fun X : Mat A => Jᴴ * X * J) (show ∑ z, (W z)ᴴ * W z = 1 from ht)
  simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_one, conjTranspose_mul,
    Matrix.mul_assoc] using h

theorem Complete.serial [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq A]
    [Fintype D] [Fintype Z] {V : D → Op B A} {W : Z → Op C B}
    (hv : Complete V) (hw : Complete W) :
    Complete (fun i : D × Z => W i.2 * V i.1) := by
  unfold Complete
  rw [Fintype.sum_prod_type]
  simp only [hw.on_input]
  exact hv

theorem Complete.memory [Fintype B] [DecidableEq A] [Fintype E] [DecidableEq E]
    [Fintype Z] {V : Z → Op B A} (hv : Complete V) :
    Complete (fun z => V z ⊗ₖ (1 : Mat E)) := by
  unfold Complete
  simp only [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul]
  rw [← one_kronecker_one]
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [← show ∑ z, (V z)ᴴ * V z = 1 from hv]
  simp only [Matrix.sum_apply, kronecker_apply, Finset.sum_mul]

def measureAfter [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [Fintype Z] [Fintype D] {V : D → Op B A} {W : Z → Op C B}
    (hv : Complete V) (hw : Complete W) : Instrument A C Z where
  priv _ := D
  K z d := W z * V d
  tp := by
    rw [Finset.sum_comm]
    simp only [hw.on_input]
    exact hv

structure Fault (I E : Type) [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] (p : ℕ)
    extends Channel (Word I × E) (Word I × E) where
  small : ∀ a, ∃ B : Ball I p → Mat E, K a = ∑ q, pauli q.val ⊗ₖ B q

namespace Layer
variable [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] {p : ℕ}

def pre (l : Layer I) (a : Report l.reset) : Mat (Word I) := gatesOp l.gates * resetK l.reset a

theorem pre_tp (l : Layer I) : Complete l.pre := by
  unfold Complete
  simp only [pre, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (gatesOp l.gates)ᴴ,
    gates_iso, Matrix.one_mul]
  exact reset_tp l.reset

def ideal (l : Layer I) : Instrument (Word I) (Word I) (Report l.observe) :=
  measureAfter l.pre_tp (read_tp l.observe)

/-- The last fault is paid even if the layer has empty gate support.
Only the computational read comes after it. -/
def actual (l : Layer I) (F : Fault I E p) :
    Instrument (Word I × E) (Word I × E) (Report l.observe) :=
  measureAfter (l.pre_tp.memory.serial F.tp) (read_tp l.observe).memory

theorem actual_eq (l : Layer I) (F : Fault I E p) (z : Report l.observe)
    (a : Report l.reset) (b : F.index) :
    (l.actual F).K z (a,b) =
    (readK l.observe z ⊗ₖ (1 : Mat E)) *
      (F.K b * ((gatesOp l.gates * resetK l.reset a) ⊗ₖ (1 : Mat E))) := rfl

end Layer

/-! ## Finite adaptive programs and their complete instruments -/

namespace Instrument

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  [DecidableEq A] [DecidableEq B]

/-- Group fine reports only after composing the actual Kraus operators.
The next instruction sees the report but neither private index. -/
def bind (I : Instrument A B D) (J : D → Instrument B C Z) : Instrument A C Z where
  priv z := Σ d, I.priv d × (J d).priv z
  K z i := (J i.1).K z i.2.2 * I.K i.1 i.2.1
  tp := by
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ I.tp
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    let K := I.K d a
    have h := congrArg (fun X : Mat B => Kᴴ * X * K) (J d).tp
    simpa only [K, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_one, conjTranspose_mul,
      Matrix.mul_assoc] using h

def pure (A : Type) [Fintype A] [DecidableEq A] (v : Z) : Instrument A A Z where
  priv _ := Unit
  K z _ := if z = v then 1 else 0
  tp := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro y _ h
      simp [h]
    · simp

theorem bind_branch (I : Instrument A B D) (J : D → Instrument B C Z) (z : Z) :
    (I.bind J).branch z = follow I (fun d _ => (J d).branch z) := by
  apply LinearMap.ext
  intro ρ
  rw [branch, kraus_apply]
  change (∑ i : Σ d, I.priv d × (J d).priv z,
    act ((J i.1).K z i.2.2 * I.K i.1 i.2.1) ρ) = _
  simp only [branch, kraus_apply, Fintype.sum_sigma, Fintype.sum_prod_type, follow,
    LinearMap.sum_apply, LinearMap.comp_apply, act_mul]

theorem pure_branch (z : Z) :
    (pure A z).branch z = LinearMap.id := by
  apply LinearMap.ext
  intro ρ
  rw [branch, kraus_apply]
  change (∑ _ : Unit, act (if z = z then (1 : Mat A) else 0) ρ) = _
  simp [act_apply]

end Instrument

inductive Program (I Z : Type) [DecidableEq I] where
  | done (value : Z)
  | ask (l : Layer I) (next : Report l.observe → Program I Z)

abbrev Event (I : Type) [DecidableEq I] := Σ l : Layer I, Report l.observe
abbrev Past (I : Type) [DecidableEq I] := List (Event I)

namespace Program
variable [DecidableEq I]

def bind (π : Program I Z) (k : Z → Program I D) : Program I D :=
  match π with
  | .done z => k z
  | .ask l next => .ask l fun a => (next a).bind k

def Every (P : Layer I → Prop) : Program I Z → Prop
  | .done _ => True
  | .ask l next => P l ∧ ∀ z, (next z).Every P

/-- A cut can stop at any internal vertex including the root. -/
inductive Reaches : Program I Z → Past I → Prop
  | stop (π) : Reaches π []
  | step (l) (next) (z : Report l.observe) (tail : Past I) (h : Reaches (next z) tail) :
    Reaches (.ask l next) (⟨l,z⟩ :: tail)

variable [Fintype I]

def depth : Program I Z → ℕ
  | .done _ => 0
  | .ask _ next => Finset.univ.sup (fun z => (next z).depth) + 1

/-- A vertex may use the whole preceding physical report history. The
most recent event is first in the environment argument. -/
abbrev Noise (I E : Type) [DecidableEq I] [Fintype I] [Fintype E] [DecidableEq E] (p : ℕ) :=
  Past I → Layer I → Fault I E p

variable [Fintype E] [DecidableEq E] {p : ℕ} [Fintype Z]

def execute (π : Program I Z) (noise : Noise I E p) (h : Past I) :
    Instrument (Word I × E) (Word I × E) Z :=
  match π with
  | .done z => .pure _ z
  | .ask l next =>
    (l.actual (noise h l)).bind fun z => (next z).execute noise (⟨l,z⟩ :: h)

theorem complete (π : Program I Z) (noise : Noise I E p) (h : Past I) :
    ∑ z, ∑ a, ((π.execute noise h).K z a)ᴴ * (π.execute noise h).K z a = 1 :=
  (π.execute noise h).tp

end Program


/-! ## The installation and the exact goal

The strategy has a fixed classical state type. A first call can perform
startup. Stopping at the empty cut performs just the input fault. Each
output of a call is the labelled result of that request together with the
new state. Thus the next request can depend on the whole public past.
-/

structure Strategy (L I : Type) [DecidableEq L] [DecidableEq I] where
  State : Type
  start : State
  step : State → (l : Layer L) → Program I (Report l.observe × State)

namespace Strategy
variable [DecidableEq I] [DecidableEq L] (s : Strategy L I)

def compile (state : s.State) (tree : Program L Unit) : Program I Unit :=
  match tree with
  | .done _ => .done ()
  | .ask l next => (s.step state l).bind fun x => compile x.2 (next x.1)

/-- The same transducer as in compile, stopped at a public prefix. The
false leaf short-circuits a rejected history. It is kept in the total
instrument, so one cannot condition a fault channel on a future answer. -/
def cutAt (state : s.State) (path : Past L) : Program I Bool :=
  match path with
  | [] => .done true
  | ⟨l,z⟩ :: t => (s.step state l).bind fun x =>
    if x.1 = z then cutAt x.2 t else .done false

end Strategy

def requested [Fintype L] [DecidableEq L] : Past L → Process (Word L) (Word L)
  | [] => LinearMap.id
  | ⟨l,z⟩ :: t => (requested t).comp (l.ideal.branch z)

abbrev Bits (n : ℕ) := Word (Fin n)

/-- A finite port partition, a real CSS encoding, its linear labelling
modulo shifts, a fixed data-only decoder and the online controller. -/
structure Installation (l n : ℕ) where
  graph : Hardware (Fin n)
  k : ℕ
  work : ℕ
  ports : Fin n ≃ Fin k ⊕ Fin work
  code : CSS (Fin k) (Bits l)
  linear : ∀ x y, code.rep (x + y) + (code.rep x + code.rep y) ∈ code.shifts
  decoder : Channel (Bits k) (Bits l)
  strategy : Strategy (Fin l) (Fin n)

namespace Installation
variable {l n : ℕ} (m : Installation l n)

def splitPorts : Bits n ≃ Bits m.k × Bits m.work :=
  (m.ports.arrowCongr (Equiv.refl Bit)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def input : Op (Bits n) (Bits l) := wire m.splitPorts.symm * ket m.code.encode (0 : Bits m.work)

theorem input_iso : m.inputᴴ * m.input = 1 := by
  rw [input, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (wire _)ᴴ,
    wire_isometry m.splitPorts.symm.injective, Matrix.one_mul]
  ext x y
  have he := congrArg (fun U : Mat (Bits l) => U x y) m.code.encode_isometry
  simpa [Matrix.mul_apply, ket, Fintype.sum_prod_type, apply_ite (starRingEnd ℂ), ite_mul] using he

def output : Process (Bits n) (Bits l) :=
  m.decoder.run.comp ((discard (Bits m.work)).comp (act (wire m.splitPorts)))

variable {E : Type} [Fintype E] [DecidableEq E] {p : ℕ}

/-- The physical unnormalized map at z, including the initial slot.
Program.execute is constructed by summing all fine report paths and
private labels. The accepting branch is a cut, not a sum over leaves
below z. -/
def physicalMap (z : Past (Fin l)) (initial : Fault (Fin n) E p)
    (noise : Program.Noise (Fin n) E p) : Process (Bits l × E) (Bits n × E) :=
  (((m.strategy.cutAt m.strategy.start z).execute noise []).branch true).comp
    (initial.run.comp (act (m.input ⊗ₖ (1 : Mat E))))

/-- Equality of maps, hence in particular of every matrix unit, with
an arbitrary untouched reference last. -/
def CorrectAt (z : Past (Fin l)) (initial : Fault (Fin n) E p)
    (noise : Program.Noise (Fin n) E p) (R : Type) : Prop :=
  withRef R (m.output.comp ((discard E).comp (m.physicalMap z initial noise))) =
    withRef R ((requested z).comp (discard E))

/-- The quantifiers are downstream from the installation. Even a
tree of depth zero contains the empty prefix. -/
def Simulates (row : Row) (C overhead : ℕ) : Prop :=
  m.graph.bounded C ∧
  ∀ tree : Program (Fin l) Unit, tree.Every (Layer.logical row) →
    let π := m.strategy.compile m.strategy.start tree
    π.Every (Layer.physical row m.graph) ∧
    π.depth ≤ C * (1 + tree.depth) * overhead ∧
    ∀ z, tree.Reaches z → ∀ p : ℕ, p * C ≤ n →
      ∀ (E R : Type) [Fintype E] [DecidableEq E] [Nonempty E] [Fintype R] [Nonempty R]
        (initial : Fault (Fin n) E p) (noise : Program.Noise (Fin n) E p),
        m.CorrectAt z initial noise R

end Installation

theorem root_exists {m : ℕ} (hm : 2 ≤ m) (l : ℕ) :
    ∃ b : ℕ, 1 ≤ b ∧ l ≤ b^m :=
  ⟨l+1, Nat.succ_pos _, le_trans (Nat.le_succ _) (Nat.le_self_pow (by omega) _)⟩

def rootScale (m l : ℕ) : ℕ :=
  if h : 2 ≤ m then Nat.find (root_exists h l) else l

def divUp (a b : ℕ) : ℕ := (a + b - 1) / b

def Fits (row : Row) (C l r overhead : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ l * r ≤ C * n ∧ n ≤ C * l * r ∧
    ∃ install : Installation l n, install.Simulates row C overhead

/-- The commissioned integer endpoint. This is a proposition to prove.
It does not form part of the data of an installation. -/
def Installed (row : Row) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℕ, 1 ≤ C ∧ ∀ l r : ℕ, 1 ≤ l → 1 ≤ r →
    Fits row C l r (divUp (rootScale m l ^ 2) r)

def Parallel (row : Row) : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C : ℕ, 1 ≤ C ∧
    ∀ l r : ℕ, 1 ≤ l → 1 ≤ r → r ≤ ⌈(l : ℝ)^α⌉₊ →
    Fits row C l r ⌈(l : ℝ)^α / (r : ℝ)⌉₊

abbrev CliffordTTarget : Prop := Installed .cliffordT


/-! ## Converting the integer target without changing the installation -/

theorem divUp_le {a b c : ℕ} (hb : 0 < b) : divUp a b ≤ c ↔ a ≤ c * b := by
  rw [divUp, Nat.div_le_iff_le_mul hb]
  omega

theorem root_bound {α : ℝ} (ha : 0 < α) {m l : ℕ} (hm : 2 ≤ m)
    (hm' : 2 / α ≤ (m : ℝ)) (hl : 1 ≤ l) :
    (rootScale m l : ℝ)^2 ≤ 4 * (l : ℝ)^α := by
  let x := (l : ℝ) ^ (α/2)
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hx : 1 ≤ x := Real.one_le_rpow hl' (by positivity)
  have hp : 0 ≤ x := le_trans zero_le_one hx
  have he : (1 : ℝ) ≤ (α/2) * (m : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul, mul_comm]
    exact (div_le_iff₀ ha).mp hm'
  have hy : l ≤ ⌈x⌉₊ ^ m := by
    have hr : (l : ℝ) ≤ (⌈x⌉₊ : ℝ)^m := calc
      _ = (l : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (l : ℝ) ^ ((α/2) * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hl' he
      _ = x ^ m := Real.rpow_mul_natCast (by positivity) _ _
      _ ≤ _ := pow_le_pow_left₀ hp (Nat.le_ceil x) _
    exact_mod_cast hr
  have hr : rootScale m l ≤ ⌈x⌉₊ := by
    rw [rootScale, dite_eq_left hm]
    exact Nat.find_min' _ ⟨Nat.ceil_pos.mpr (zero_lt_one.trans_le hx),hy⟩
  have hs : (rootScale m l : ℝ) ≤ 2 * x := by
    rw [two_mul]
    exact le_trans (Nat.cast_le.mpr hr) ((Nat.ceil_lt_add_one hp).le.trans
      (add_le_add_right hx x))
  calc
    _ ≤ (2*x)^2 := pow_le_pow_left₀ (by positivity) hs _
    _ = 4 * (l : ℝ)^α := by
      have h2 : x^2 = (l : ℝ)^α := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ l), div_mul_cancel₀ _ (by norm_num)]
      rw [mul_pow, h2]
      norm_num

theorem Fits.enlarge {row : Row} {C C' l r a b : ℕ} (h : Fits row C l r a)
    (hc : C ≤ C') (hd : C * a ≤ C' * b) : Fits row C' l r b := by
  obtain ⟨n,hn,hlo,hhi,M,hg,hs⟩ := h
  refine ⟨n,hn,hlo.trans (Nat.mul_le_mul_right _ hc),
    hhi.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)), M,
    fun i => (hg i).trans hc, ?_⟩
  intro tree ht
  obtain ⟨hw,hdepth,hex⟩ := hs tree ht
  refine ⟨hw,hdepth.trans ?_,fun z hz p hp =>
    hex z hz p ((Nat.mul_le_mul_left _ hc).trans hp)⟩
  rw [mul_right_comm C, mul_right_comm C']
  exact Nat.mul_le_mul_right _ hd

/-- The real exponent need never be evaluated by the transducer.
This is a reduction from the full integer statement with the same
adversarial quantifiers. -/
theorem parallel_of_installed {row : Row} (h : Installed row) : Parallel row := by
  intro α ha _
  obtain ⟨m,hm⟩ := exists_nat_ge (max (2 : ℝ) (2 / α))
  have hm2 : 2 ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  obtain ⟨C,hC,H⟩ := h m hm2
  refine ⟨4*C, by omega, ?_⟩
  intro l r hl hr _
  apply (H l r hl hr).enlarge (by omega)
  rw [mul_comm 4 C, mul_assoc]
  apply Nat.mul_le_mul_left
  apply (divUp_le hr).mpr
  let b := ⌈(l : ℝ)^α / (r : ℝ)⌉₊
  have hv : (l : ℝ)^α ≤ (b : ℝ) * r :=
    (div_le_iff₀ (by exact_mod_cast hr : (0 : ℝ) < r)).mp (Nat.le_ceil _)
  have he := (root_bound ha hm2 ((le_max_right _ _).trans hm) hl).trans
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 4))
  rw [← mul_assoc] at he
  exact_mod_cast he

theorem endpoints {row : Row} (h : Parallel row) {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ l : ℕ, 1 ≤ l →
      Fits row C l 1 ⌈(l : ℝ)^α⌉₊ ∧ Fits row C l ⌈(l : ℝ)^α⌉₊ 1 := by
  obtain ⟨C,hc,H⟩ := h α ha ha'
  refine ⟨C,hc,fun l hl => ?_⟩
  have hp : 0 < (l : ℝ)^α := Real.rpow_pos_of_pos (by exact_mod_cast hl) _
  have ht : 1 ≤ ⌈(l : ℝ)^α⌉₊ := Nat.ceil_pos.mpr hp
  constructor
  · simpa only [Nat.cast_one, div_one] using H l 1 hl le_rfl ht
  apply (H l _ hl ht le_rfl).enlarge le_rfl
  apply Nat.mul_le_mul_left
  apply Nat.ceil_le.mpr
  rw [Nat.cast_one, div_le_iff₀ (hp.trans_le (Nat.le_ceil _)), one_mul]
  exact Nat.le_ceil _

/-! ## Interval boundaries

A boundary groups the continuing sites as one binary CSS code. Its
work factor may contain the entire memory and records. The subspace U,
the positions, code and representatives are fixed across all radii.
-/

theorem iso_mul [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
    {U : Op C B} {V : Op B A} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (U * V)ᴴ * (U * V) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul, hv]

theorem fibre_mul [Fintype B] (U : Op C B) (V : Op B (A × D)) (d : D) :
    fibre (U * V) d = U * fibre V d := rfl

theorem wire_inv [Fintype A] [DecidableEq A] [DecidableEq B] (e : A ≃ B) :
    wire e * wire e.symm = 1 := by
  rw [wire_mul]
  ext x y
  simp [wire,Matrix.one_apply]

theorem wire_adjoint [DecidableEq A] [DecidableEq B] (e : A ≃ B) :
    (wire e)ᴴ = wire e.symm := by
  ext x y
  simp [wire, apply_ite (starRingEnd ℂ), Equiv.eq_symm_apply, eq_comm]

theorem Termwise.after [Fintype P] [Fintype Q] [Fintype B]
    {J : Op P (A × D)} {J' : Op Q (B × E)} {K : Op Q P} {V : Op B A}
    (h : Termwise J J' V K) (W : Op C Q) :
    Termwise J (W * J') V (W * K) := by
  intro d
  rw [Matrix.mul_assoc, fibre_mul]
  let M : Submodule ℂ (Op Q A) :=
    (Submodule.span ℂ (Set.range fun e => fibre (W * J') e * V)).comap
      ({ toFun := fun X => W * X
         map_add' := fun X Y => Matrix.mul_add W X Y
         map_smul' := fun c X => Matrix.mul_smul W c X } : Op Q A →ₗ[ℂ] Op C A)
  have hs : Submodule.span ℂ (Set.range fun e => fibre J' e * V) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    change W * (fibre J' e * V) ∈ Submodule.span _ _
    exact Submodule.subset_span ⟨e, Matrix.mul_assoc W (fibre J' e) V⟩
  exact hs (h d)

structure Boundary (P A : Type) where
  Site : Type
  Label : Type
  Work : Type
  [fSite : Fintype Site]
  [dSite : DecidableEq Site]
  [fLabel : Fintype Label]
  [dLabel : DecidableEq Label]
  [fWork : Fintype Work]
  [dWork : DecidableEq Work]
  code : CSS Site Label
  split : P ≃ Word Site × Work
  U : Op Label A
  iso : ∀ [DecidableEq A], Uᴴ * U = 1

attribute [instance] Boundary.fSite Boundary.dSite Boundary.fLabel Boundary.dLabel
  Boundary.fWork Boundary.dWork

namespace Boundary
variable (b : Boundary P A)

abbrev Extra (r : ℕ) := b.code.Active r × b.Work

variable [DecidableEq P]

def chart (r : ℕ) : Op P (A × b.Extra r) :=
  wire b.split.symm * carry b.Work (promise (b.code.embedding r) b.U)

theorem isometry [Fintype P] [DecidableEq A] (r : ℕ) : (b.chart r)ᴴ * b.chart r = 1 :=
  iso_mul (wire_isometry b.split.symm.injective)
    (carry_isometry (promise_isometry (b.code.embedding_isometry r) b.iso))

theorem column (r : ℕ) (d : b.Extra r) :
    fibre (b.chart r) d =
      wire b.split.symm * ket (fibre (b.code.embedding r) d.1 * b.U) d.2 := by
  rw [chart, fibre_mul, carry_fibre, promise_fibre]

theorem nested {r t : ℕ} (h : r ≤ t) :
    ∃ f : b.Extra r → b.Extra t, Function.Injective f ∧
      ∀ d, fibre (b.chart r) d = fibre (b.chart t) (f d) := by
  refine ⟨fun d => (⟨d.1.val,le_trans d.1.property h⟩,d.2), ?_, ?_⟩
  · intro x y he
    exact Prod.ext (Subtype.ext (congrArg (fun p => p.1.val) he)) (congrArg (fun p : b.Extra t => p.2) he)
  · intro d
    rw [b.column, b.column]
    rfl

/-- Raw output condition for one Kraus operator, with the actual fresh
radius. There is no assertion of probabilities or of a decoded map. -/
def Raw [Fintype Q] [Fintype A] (r : ℕ) (J : Op Q (B × D)) (V : Op A B) (K : Op P Q)
    [Fintype P] : Prop :=
  ∀ d, ∃ coeff : Ball b.Site r × b.Work → ℂ,
    fibre (wire b.split * K * J) d = ∑ i, coeff i •
      ket (pauli i.1.val * b.code.encode * b.U * V) i.2

theorem raw_termwise [Fintype Q] [Fintype A] [Fintype P] {r : ℕ}
    {J : Op Q (B × D)} {V : Op A B} {K : Op P Q} (dist : b.code.Corrects r)
    (raw : b.Raw r J V K) : Termwise J (b.chart r) V K := by
  have ht := (from_raw b.code dist J b.U V (wire b.split * K) raw).after (wire b.split.symm)
  have h : wire b.split.symm * wire b.split = 1 := wire_inv b.split.symm
  rw [← Matrix.mul_assoc (wire b.split.symm) (wire b.split), h, Matrix.one_mul] at ht
  exact ht

end Boundary


theorem CSS.Corrects.mono {c : CSS I L} [Fintype I] {r t : ℕ} (h : c.Corrects t)
    (le : r ≤ t) : c.Corrects r :=
  ⟨fun x a b => h.1 x a (b.trans (Nat.mul_le_mul_left _ le)),
    fun z a b => h.2 z a (b.trans (Nat.mul_le_mul_left _ le))⟩

/-- Grafting complete cuts does not multiply the mass at a stopping
vertex. This permits several full-product reads inside one interval. -/
theorem Cuts.graft {O T X Y S : Type}
    [Fintype O] [Fintype C] [Fintype T] [Fintype X] [Fintype Y] [Fintype S]
    [Fintype P] [Fintype A] [Fintype D]
    {mid : Op O (C × T)} {out : Op X (Y × S)} {J : Op P (A × D)}
    {F : Process P O} {G : Process A C} {H : Process O X} {K : Process C Y}
    (h : Cuts mid J F G) (k : Cuts out mid H K) :
    Cuts out J (H.comp F) (K.comp G) := by
  induction h with
  | stop => simpa using k
  | skip J => simpa using (Cuts.skip (out := out) J)
  | @step P A D Q B E Z _ _ _ _ _ _ _ _ _ _ _ _ I V J J' hin hout hi ind raw G F _ ih =>
    have he := Cuts.step (out := out) I V J' hin hout hi ind raw
      (F := fun z a => H.comp (F z a)) (G := fun z => K.comp (G z)) ih
    have hf : H.comp (follow I F) = follow I (fun z a => H.comp (F z a)) := by
      apply LinearMap.ext
      intro ρ
      simp only [follow, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    have hg : K.comp (branchSum V G) = branchSum V (fun z => K.comp (G z)) := by
      apply LinearMap.ext
      intro ρ
      simp only [branchSum, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    rwa [hf,hg]

theorem Boundary.enlarge [Fintype P] [Fintype A] [DecidableEq P] [DecidableEq A]
    (B : Boundary P A) {r t : ℕ} (h : r ≤ t) :
    Cuts (B.chart t) (B.chart r) LinearMap.id LinearMap.id := by
  obtain ⟨f,_,hf⟩ := B.nested h
  have hv := single_isometry (V := (1 : Mat A)) (by simp)
  have hw : ∀ z a, Termwise (B.chart r) (B.chart t) (1 : Mat A)
      ((Instrument.pure P ()).K z a) := by
    intro z a d
    apply Submodule.subset_span
    refine ⟨f d, ?_⟩
    simp only [Instrument.pure, Subsingleton.elim z (), ite_true, Matrix.one_mul,
      Matrix.mul_one, hf]
  have hc := Cuts.pick (Instrument.pure P ()) (fun _ => (1 : Mat A))
    (B.isometry r) (B.isometry t) hv hw ()
  have ha : act (1 : Mat A) = LinearMap.id := LinearMap.ext fun ρ => by simp [act_apply]
  rwa [Instrument.pure_branch,ha] at hc

/-! ## Fresh exits, Core (1.4)

A segment may contain any tree of internal cuts. A split uses a single
full instrument in the given sector and keeps separate continuations.
In both cases the outgoing chart in the raw proof is literally the chart
expected at entrance to the rest of the computation. It is indexed by
b times the fresh budget alone. The final test is the zero interval.
-/

inductive Intervals {O C : Type} [Fintype O] [Fintype C] [DecidableEq O]
    (out : Boundary O C) (b cap : ℕ) :
    ∀ {P A : Type} [Fintype P] [Fintype A] [DecidableEq P],
      Boundary P A → ℕ → Process P O → Process A C → Prop
  | finish {src : Boundary O C} (prev : ℕ) (last : b * prev ≤ cap)
      (settle : Cuts (out.chart cap) (src.chart (b * prev)) LinearMap.id LinearMap.id) :
      Intervals out b cap src prev LinearMap.id LinearMap.id
  | reject {P A : Type} [Fintype P] [Fintype A] [DecidableEq P] (src : Boundary P A) (prev : ℕ) :
      Intervals out b cap src prev 0 0
  | segment {P A Q B : Type} [Fintype P] [Fintype A] [Fintype Q] [Fintype B]
      [DecidableEq P] [DecidableEq Q]
      {src : Boundary P A} {dst : Boundary Q B} {prev fresh : ℕ}
      {F : Process P Q} {G : Process A B} {H : Process Q O} {K : Process B C}
      (entrance : b * prev + fresh ≤ cap) (exit : b * fresh ≤ cap)
      (localCut : ∀ w, w + fresh ≤ cap → Cuts (dst.chart (b * fresh)) (src.chart w) F G)
      (tail : Intervals out b cap dst fresh H K) :
      Intervals out b cap src prev (H.comp F) (K.comp G)
  | split {P A Q B Z : Type} [Fintype P] [Fintype A] [Fintype Q] [Fintype B] [Fintype Z]
      [DecidableEq P] [DecidableEq Q] [DecidableEq A] [DecidableEq B]
      {src : Boundary P A} {dst : Boundary Q B} {prev fresh : ℕ}
      (entrance : b * prev + fresh ≤ cap) (exit : b * fresh ≤ cap)
      (dist : dst.code.Corrects cap) (I : Instrument P Q Z) (V : Z → Op B A)
      (ideal : Complete V) (ind : Independent V)
      (raw : ∀ w, w + fresh ≤ cap → ∀ z a,
        dst.Raw (b * fresh) (src.chart w) (V z) (I.K z a))
      {G : Z → Process B C} {F : ∀ z, I.priv z → Process Q O}
      (tail : ∀ z a, Intervals out b cap dst fresh (F z a) (G z)) :
      Intervals out b cap src prev (follow I F) (branchSum V G)

theorem Intervals.cuts {O : Type} [Fintype O] [Fintype C] [DecidableEq O]
    [Fintype P] [Fintype A] [DecidableEq P] {out : Boundary O C} {src : Boundary P A}
    {b cap prev : ℕ} {F : Process P O} {G : Process A C}
    (h : Intervals out b cap src prev F G) :
    Cuts (out.chart cap) (src.chart (b * prev)) F G := by
  induction h with
  | finish _ _ h => exact h
  | reject _ _ => exact .skip _
  | segment entrance _ localCut _ ih => exact (localCut _ entrance).graft ih
  | @split P A Q B Z _ _ _ _ _ _ _ _ _ src dst prev fresh entrance exit dist
      I V hv hi raw G F _ ih =>
    exact .step I V (fun _ _ => dst.chart (b * fresh)) (src.isometry _)
      (fun _ _ => dst.isometry _) hv hi
      (fun z a => dst.raw_termwise (dist.mono exit) (raw _ entrance z a)) ih

/-! ## The fixed ports, initial coherent channel and decoder -/

theorem wire_left [Fintype A] [DecidableEq B] (e : A ≃ B) (V : Op A C) (x : B) (y : C) :
    (wire e * V) x y = V (e.symm x) y := by
  simp [wire, Matrix.mul_apply, ite_mul, ← Equiv.symm_apply_eq e]

theorem act_wire [Fintype A] [DecidableEq A] [DecidableEq B] (e : A ≃ B) (ρ : Mat A)
    (x y : B) : act (wire e) ρ x y = ρ (e.symm x) (e.symm y) := by
  rw [act_apply, wire_adjoint, wire_mul_entry, wire_left]

theorem as_carry [Fintype A] [Fintype D] [Fintype E] [DecidableEq A] [DecidableEq D]
    [DecidableEq E] (J : Op P (A × D)) :
    carry E J = (J ⊗ₖ (1 : Mat E)) * wire (Equiv.prodAssoc A D E).symm := by
  ext ⟨p,i⟩ ⟨x,d,j⟩
  rw [wire_mul_entry]
  simp [carry, ket, fibre,Matrix.one_apply,mul_ite]

theorem discard_carry [Fintype A] [Fintype D] [Fintype E] [DecidableEq A] [DecidableEq D]
    [DecidableEq E] (J : Op P (A × D)) (ρ : Mat (A × D × E)) :
    discard E (act (carry E J) ρ) =
      act J (discard E (act (wire (Equiv.prodAssoc A D E).symm) ρ)) := by
  rw [as_carry, ← act_mul]
  simpa only [kraus_apply, Fintype.sum_unique] using tensor_discard J
    (single_isometry (V := (1 : Mat E)) (by simp)).1
    (act (wire (Equiv.prodAssoc A D E).symm) ρ)

theorem wt_restrict {J : Type} [Fintype I] [Fintype J] (f : J ↪ I) (q : Error I) :
    wt (q.1 ∘ f, q.2 ∘ f) ≤ wt q := by
  rw [wt, ← Finset.card_map f, wt]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩

theorem id_iso (A : Type) [d : DecidableEq A] [Fintype A] :
    let U := (1 : Mat A)
    ∀ [DecidableEq A], Uᴴ * U = 1 := by
  intro U e
  have h : e = d := Subsingleton.elim _ _
  subst e
  simp [U]

namespace Installation
variable {l n : ℕ} (m : Installation l n)

def boundary (E : Type) [Fintype E] [DecidableEq E] : Boundary (Bits n × E) (Bits l) where
  Site := Fin m.k
  Label := Bits l
  Work := Bits m.work × E
  code := m.code
  split := (m.splitPorts.prodCongr (Equiv.refl E)).trans (Equiv.prodAssoc _ _ _)
  U := 1
  iso := by
    let d := (inferInstance : DecidableEq (Bits l))
    intro e
    have he : e = d := Subsingleton.elim _ _
    subst e
    simp [d]

def onData (q : Error (Fin n)) : Error (Fin m.k) :=
  ((m.splitPorts q.1).1, (m.splitPorts q.2).1)

theorem data_weight (q : Error (Fin n)) : wt (m.onData q) ≤ wt q :=
  wt_restrict ⟨fun i => m.ports.symm (.inl i), fun _ _ h =>
    Sum.inl.inj (m.ports.symm.injective h)⟩ q

theorem pair_ports (x y : Bits n) :
    pair x y = pair (m.splitPorts x).1 (m.splitPorts y).1 +
               pair (m.splitPorts x).2 (m.splitPorts y).2 := by
  rw [pair, ← Equiv.sum_comp m.ports.symm, Fintype.sum_sum_type]
  rfl

theorem input_translate (q : Error (Fin n)) :
    pauli q * m.input = wire m.splitPorts.symm *
      ket (pauli (m.onData q) * m.code.encode) (m.splitPorts q.1).2 := by
  ext y x
  rw [pauli_apply, input, wire_left, wire_left, Equiv.symm_symm, m.pair_ports]
  have hs : m.splitPorts (y + q.1) =
      ((m.splitPorts y).1 + (m.splitPorts q.1).1, (m.splitPorts y).2 + (m.splitPorts q.1).2) := rfl
  have hz : ∀ a b : Bits m.work, a + b = 0 ↔ a = b := by
    intro a b
    constructor
    · intro h
      have t := congrArg (· + b) h
      simpa [add_assoc,twiceWord] using t
    · rintro rfl
      exact twiceWord _
  rw [hs]
  simp only [ket, of_apply, hz, pauli_apply, onData]
  split
  · rename_i h
    rw [h,twiceWord,pair_zero,add_zero]
  · rw [mul_zero]

variable {E : Type} [Fintype E] [DecidableEq E] {p r : ℕ}

theorem port_column (s : m.code.Active r) (w : Bits m.work) (e : E) :
    fibre ((m.boundary E).chart r) (s,w,e) =
      ket (wire m.splitPorts.symm * ket (fibre (m.code.embedding r) s) w) e := by
  rw [Boundary.column]
  ext ⟨y,i⟩ x
  rw [wire_left, Equiv.symm_symm]
  change (if ((m.splitPorts y).2,i) = (w,e) then
    (fibre (m.code.embedding r) s * (1 : Mat (Bits l))) (m.splitPorts y).1 x else 0) = _
  rw [Matrix.mul_one]
  by_cases h : i = e <;> simp [ket,h,wire_left]

/-- F₀ is not a promise about the noise action. Expand a single coherent
Kraus operator against the actual input, keeping memory coefficients
inside the operator sum and restricting weight only to the data ports. -/
theorem initial_raw (F : Fault (Fin n) E p) (a : F.index)
    (dist : m.code.Corrects r) (hr : p ≤ r) :
    Termwise (m.input ⊗ₖ (1 : Mat E)) ((m.boundary E).chart r) (1 : Mat (Bits l)) (F.K a) := by
  obtain ⟨B,hB⟩ := F.small a
  let t := fun q : Ball (Fin n) p => m.onData q.val
  have h (q : Ball (Fin n) p) : wt (t q) ≤ r :=
    (m.data_weight q.val).trans (q.property.trans hr)
  choose v hv using fun q => m.code.translates dist (h q)
  apply termwise_sum
    (fun i : Ball (Fin n) p × E => ket (pauli i.1.val * m.input) i.2)
    (fun i => (m.code.label (h i.1), (m.splitPorts i.1.val.1).2, i.2))
    (fun i => sgn (v i.1))
  · intro i
    rw [Matrix.mul_one]
    refine Eq.trans ?_ (congrArg (sgn (v i.1) • ·)
      (m.port_column (m.code.label (h i.1)) (m.splitPorts i.1.val.1).2 i.2).symm)
    rw [m.input_translate]
    have he : pauli (m.onData i.1.val) * m.code.encode = _ := hv i.1
    rw [he]
    ext ⟨y,e⟩ x
    simp [ket,wire_left,mul_ite]
  · intro e
    refine ⟨fun i => B i.1 i.2 e, ?_⟩
    rw [hB, Matrix.sum_mul, Fintype.sum_prod_type]
    ext ⟨y,j⟩ x
    simp only [fibre, submatrix_apply, id_eq, Matrix.sum_apply,
      ← mul_kronecker_mul, Matrix.mul_one, kronecker_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [ket,mul_ite,mul_comm]

/-- The installed decoder can be fixed once at the cap. -/
def standardDecoder (t : ℕ) : Channel (Bits m.k) (Bits l) where
  index := m.code.Active t ⊕ Bits m.k
  K := decodeK (m.code.embedding t) 0
  tp := decode_complete (m.code.embedding_isometry t) 0


/-- Erasing the memory and work on opposite sides of the port permutation. -/
theorem erase_ports [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] (u : P ≃ A × D) (σ : Mat (A × D × E)) :
    discard D (act (wire u) (discard E (act
      (wire ((u.prodCongr (Equiv.refl E)).trans (Equiv.prodAssoc _ _ _)).symm) σ))) =
    discard (D × E) σ := by
  ext i j
  rw [discard_apply, discard_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [act_wire,discard_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [act_wire,Equiv.symm_symm]
  change σ ((u (u.symm (i,w))).1,(u (u.symm (i,w))).2,d)
    ((u (u.symm (j,w))).1,(u (u.symm (j,w))).2,d) = _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem decode_product [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] {J : Op P (A × D)}
    (hJ : Jᴴ * J = 1) (a : A) (ρ : Mat (A × D × E)) :
    kraus (decodeK J a) (discard E (act (carry E J) ρ)) =
      discard (D × E) ρ := by
  rw [discard_carry,decode_image hJ]
  ext x y
  rw [discard_apply, discard_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [discard_apply]
  exact Finset.sum_congr rfl fun w _ => by rw [act_wire]; rfl

theorem output_ports (t : ℕ) (hd : m.decoder = m.standardDecoder t)
    (ρ : Mat (Bits l × m.code.Active t × Bits m.work × E)) :
    m.output (discard E (act
      (wire ((m.splitPorts.prodCongr (Equiv.refl E)).trans (Equiv.prodAssoc _ _ _)).symm *
        carry (Bits m.work × E) (m.code.embedding t)) ρ)) =
      discard (m.code.Active t × Bits m.work × E) ρ := by
  rw [output, LinearMap.comp_apply, LinearMap.comp_apply, ← act_mul, erase_ports, hd]
  exact decode_product (m.code.embedding_isometry t) 0 ρ

theorem output_boundary (t : ℕ) (hd : m.decoder = m.standardDecoder t)
    (ρ : Mat (Bits l × (m.boundary E).Extra t)) :
    m.output (discard E (act ((m.boundary E).chart t) ρ)) =
      discard ((m.boundary E).Extra t) ρ := by
  change m.output (discard E (act
    (wire ((m.splitPorts.prodCongr (Equiv.refl E)).trans (Equiv.prodAssoc _ _ _)).symm *
      carry (Bits m.work × E) (promise (m.code.embedding t) (1 : Mat (Bits l)))) ρ)) =
    discard (m.code.Active t × Bits m.work × E) ρ
  rw [promise,one_kronecker_one,Matrix.mul_one]
  exact m.output_ports t hd ρ

end Installation

def Channel.hidden [DecidableEq P] [Fintype Q] (K : Channel P Q) : Instrument P Q Unit where
  priv _ := K.index
  K _ := K.K
  tp := by rw [Fintype.sum_unique]; exact K.tp

theorem Cuts.prepend {O T : Type} [Fintype O] [Fintype C] [Fintype T]
    [Fintype P] [Fintype Q] [Fintype A] [Fintype D] [Fintype E]
    [DecidableEq P] [DecidableEq A] [DecidableEq D] [DecidableEq E]
    {out : Op O (C × T)} {J : Op P (A × D)} {mid : Op Q (A × E)}
    {F : Process Q O} {G : Process A C} (h : Cuts out mid F G)
    (K : Channel P Q) (hin : Jᴴ * J = 1) (hm : midᴴ * mid = 1)
    (raw : ∀ a, Termwise J mid (1 : Mat A) (K.K a)) :
    Cuts out J (F.comp K.run) G := by
  have hi := single_isometry (V := (1 : Mat A)) (by simp)
  have hc := (Cuts.pick K.hidden (fun _ => (1 : Mat A)) hin hm hi (fun _ => raw) ()).graft h
  have ha : act (1 : Mat A) = LinearMap.id := LinearMap.ext fun ρ => by simp [act_apply]
  rw [ha, LinearMap.comp_id] at hc
  exact hc

namespace Installation
variable {l n : ℕ} (m : Installation l n)
variable {E : Type} [Fintype E] [DecidableEq E] {p b cap : ℕ}

/-- The local hypotheses required for (0.3) refer to the actual branch
of the compiled prefix. G is a separate proof target on the ideal side.
The initial fault is discharged here, not included in the hypotheses. -/
theorem correct_of_intervals (hb : 1 ≤ b) (hp : b * p ≤ cap)
    (hd : m.decoder = m.standardDecoder cap) (dist : m.code.Corrects cap)
    (z : Past (Fin l)) (initial : Fault (Fin n) E p) (noise : Program.Noise (Fin n) E p)
    {G : Process (Bits l) (Bits l)}
    (windows : Intervals (m.boundary E) b cap (m.boundary E) p
      (((m.strategy.cutAt m.strategy.start z).execute noise []).branch true) G)
    (ideal : G = requested z) (R : Type) :
    m.CorrectAt z initial noise R := by
  have hi : (m.input ⊗ₖ (1 : Mat E))ᴴ * (m.input ⊗ₖ (1 : Mat E)) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, m.input_iso, conjTranspose_one,
      Matrix.one_mul, one_kronecker_one]
  have hh : p ≤ b * p := by simpa only [one_mul] using Nat.mul_le_mul_right p hb
  have cuts := windows.cuts.prepend initial.toChannel hi ((m.boundary E).isometry _)
    (fun a => m.initial_raw initial a (dist.mono hp) hh)
  unfold CorrectAt
  apply congrArg (withRef R)
  apply LinearMap.ext
  intro ρ
  rw [← ideal]
  exact prefix_core (m.output.comp (discard E)) (m.output_boundary cap hd) cuts ρ

/-- Even before the first physical request, the installation must
correct a coherent noise operator on the data, all work and memory. -/
theorem correct_empty (hp : p ≤ cap)
    (hd : m.decoder = m.standardDecoder cap) (dist : m.code.Corrects cap)
    (initial : Fault (Fin n) E p) (noise : Program.Noise (Fin n) E p) (R : Type) :
    m.CorrectAt [] initial noise R := by
  apply m.correct_of_intervals (b := 1) le_rfl (by simpa) hd dist [] initial noise
    (G := LinearMap.id) _ rfl
  rw [Strategy.cutAt, Program.execute, Instrument.pure_branch]
  exact .finish p (by simpa) ((m.boundary E).enlarge (by simpa))

end Installation

/-! ## Local certificates on the online transducer

Run a program with an arbitrary continuation indexed by its returned
value and actual history. The continuation does not see any hidden
Kraus index. Physical maps can vary over fine pasts even at one fixed
public result. The cost and legality proofs also use this same bind.
-/

namespace Program
variable [DecidableEq I]

theorem every_bind {π : Program I Z} {k : Z → Program I D} {P : Layer I → Prop}
    (h : π.Every P) (f : ∀ z, (k z).Every P) : (π.bind k).Every P := by
  induction π with
  | done z => exact f z
  | ask l next ih => exact ⟨h.1,fun z => ih z (h.2 z)⟩

variable [Fintype I]

theorem depth_bind (π : Program I Z) {k : Z → Program I D} {a : ℕ}
    (hf : ∀ z, (k z).depth ≤ a) : (π.bind k).depth ≤ π.depth + a := by
  induction π with
  | done z => simpa [bind, depth] using hf z
  | ask l next ih =>
    rw [bind,depth,depth,add_right_comm _ 1 a]
    apply Nat.succ_le_succ
    apply Finset.sup_le
    intro z _
    exact (ih z).trans (Nat.add_le_add_right (Finset.le_sup (f := fun y => (next y).depth) (Finset.mem_univ z)) a)

variable [Fintype E] [DecidableEq E] {p : ℕ}

def runWith (π : Program I Z) (noise : Noise I E p) (h : Past I)
    (k : Z → Past I → Process (Word I × E) Q) : Process (Word I × E) Q :=
  match π with
  | .done z => k z h
  | .ask l next =>
    follow (l.actual (noise h l)) fun z _ => (next z).runWith noise (⟨l,z⟩ :: h) k

theorem execute_bind [Fintype D] (π : Program I Z) (k : Z → Program I D)
    (noise : Noise I E p) (h : Past I) (d : D) :
    ((π.bind k).execute noise h).branch d =
      π.runWith noise h (fun z h' => ((k z).execute noise h').branch d) := by
  induction π generalizing h with
  | done => rfl
  | ask l next ih =>
    rw [bind, execute, Instrument.bind_branch, runWith]
    simp only [ih]

theorem rejected (noise : Noise I E p) (h : Past I) :
    ((Program.done false).execute noise h).branch true = 0 := by
  apply LinearMap.ext
  intro ρ
  rw [execute, Instrument.branch, kraus_apply]
  simp [Instrument.pure,act_apply]

end Program

namespace Strategy
variable [DecidableEq L] [DecidableEq I] [Fintype I] [Fintype L] (s : Strategy L I)

theorem compile_cost {row : Row} {g : Hardware I} {a : ℕ}
    (localCost : ∀ state l, l.logical row →
      (s.step state l).Every (Layer.physical row g) ∧ (s.step state l).depth ≤ a)
    {tree : Program L Unit} (ht : tree.Every (Layer.logical row)) (state : s.State) :
    (s.compile state tree).Every (Layer.physical row g) ∧
      (s.compile state tree).depth ≤ a * tree.depth := by
  induction tree generalizing state with
  | done v => simp [compile, Program.Every, Program.depth]
  | ask l next ih =>
    rw [compile,Program.depth]
    obtain ⟨h1,h2⟩ := localCost state l ht.1
    constructor
    · exact Program.every_bind h1 (fun z => (ih z.1 (ht.2 z.1) z.2).1)
    · rw [Nat.mul_add, Nat.mul_one, add_comm]
      refine le_trans (Program.depth_bind _ (a := a * Finset.univ.sup (fun y => (next y).depth))
        ?_) (Nat.add_le_add_right h2 _)
      intro z
      exact (ih z.1 (ht.2 z.1) z.2).2.trans
        (Nat.mul_le_mul_left _ (Finset.le_sup (f := fun y => (next y).depth) (Finset.mem_univ z.1)))

variable [Fintype E] [DecidableEq E] {p : ℕ}

def select (z : Z) (K : s.State → Past I → Process (Word I × E) (Word I × E))
    (x : Z × s.State) (h : Past I) : Process (Word I × E) (Word I × E) :=
  if x.1 = z then K x.2 h else 0

theorem cut_cons (state : s.State) (l : Layer L) (z : Report l.observe)
    (t : Past L) (noise : Program.Noise I E p) (h : Past I) :
    ((s.cutAt state (⟨l,z⟩ :: t)).execute noise h).branch true =
    (s.step state l).runWith noise h (s.select z
      (fun y h' => ((s.cutAt y t).execute noise h').branch true)) := by
  rw [cutAt, Program.execute_bind]
  apply congrArg ((s.step state l).runWith noise h)
  funext x h'
  by_cases e : x.1 = z
  · simp [select,e]
  · simp [select,e,Program.rejected]

end Strategy

namespace Installation

variable {l n : ℕ} (m : Installation l n)

/-- One local proof obligation, on arbitrary continuations. These are
derivations in the raw interval calculus, not assertions about a decoded
state. A live chart may carry a protected catalyst across calls. At stop
it must fit the fixed decoder by a zero-operation cut. The rule consumes
the actual physical program for this one instruction, on every incoming
fine history. Its logical index is supplied separately. -/
def LocalSteps (row : Row) (E : Type) [Fintype E] [DecidableEq E] (p b cap bound : ℕ)
    (idealStep : (u : Layer (Fin l)) → Report u.observe → Process (Bits l) (Bits l)) : Prop :=
  ∃ live : m.strategy.State → Boundary (Bits n × E) (Bits l),
    live m.strategy.start = m.boundary E ∧
    (∀ state f, f ≤ bound → Cuts ((m.boundary E).chart cap)
      ((live state).chart (b * f)) LinearMap.id LinearMap.id) ∧
    ∀ (state : m.strategy.State) (u : Layer (Fin l)), u.logical row →
    ∀ (z : Report u.observe) (noise : Program.Noise (Fin n) E p) (h : Past (Fin n))
      (prev : ℕ), prev ≤ bound →
    ∀ (F : m.strategy.State → Past (Fin n) → Process (Bits n × E) (Bits n × E))
      (G : Process (Bits l) (Bits l)),
      (∀ s h' f, f ≤ bound →
        Intervals (m.boundary E) b cap (live s) f (F s h') G) →
      Intervals (m.boundary E) b cap (live state) prev
        ((m.strategy.step state u).runWith noise h (m.strategy.select z F))
        (G.comp (idealStep u z))

/-- All prefixes from a single instruction rule. The physical past
supplied at the next induction call may depend on the individual raw
record. The logical tail can depend on the public result z. -/
theorem all_prefixes {row : Row} {E : Type} [Fintype E] [DecidableEq E]
    {p b cap bound : ℕ} (hb : 1 ≤ b) (h0 : p ≤ bound) (hcap : b * bound ≤ cap)
    (hd : m.decoder = m.standardDecoder cap) (dist : m.code.Corrects cap)
    (idealStep : (u : Layer (Fin l)) → Report u.observe → Process (Bits l) (Bits l))
    (correct : ∀ u, u.logical row → ∀ z, idealStep u z = u.ideal.branch z)
    (localSteps : m.LocalSteps row E p b cap bound idealStep)
    {tree : Program (Fin l) Unit} (ht : tree.Every (Layer.logical row))
    {path : Past (Fin l)} (hz : tree.Reaches path)
    (initial : Fault (Fin n) E p) (noise : Program.Noise (Fin n) E p) (R : Type) :
    m.CorrectAt path initial noise R := by
  obtain ⟨live,start,stop,step⟩ := localSteps
  have safe (f : ℕ) (hf : f ≤ bound) : b * f ≤ cap := (Nat.mul_le_mul_left _ hf).trans hcap
  have aux : ∀ s h f, f ≤ bound →
      Intervals (m.boundary E) b cap (live s) f
        (((m.strategy.cutAt s path).execute noise h).branch true) (requested path) := by
    induction hz with
    | stop π =>
      intro s h f hf
      rw [Strategy.cutAt, Program.execute, Instrument.pure_branch,requested]
      exact .finish f (safe f hf) (stop s f hf)
    | step u next z t h ih =>
      intro s history f hf
      rw [m.strategy.cut_cons,requested, ← correct u ht.1 z]
      exact step s u ht.1 z noise history f hf _ (requested t) (ih (ht.2 z))
  have h := aux m.strategy.start [] p h0
  rw [start] at h
  exact m.correct_of_intervals hb (safe _ h0) hd dist path initial noise h rfl R

/-- Conditional reduction to one local interval proof per supplied
instruction, including all reset, gate and read layers and their costs.
The factor h is a worst-case slot count, including idles. -/
theorem simulates_of_local {row : Row} {C overhead b cap h : ℕ}
    (hb : 1 ≤ b) (hh : 1 ≤ h)
    (degree : m.graph.bounded C)
    (cost : ∀ state u, u.logical row →
      (m.strategy.step state u).Every (Layer.physical row m.graph) ∧
      (m.strategy.step state u).depth ≤ C * overhead)
    (hd : m.decoder = m.standardDecoder cap) (dist : m.code.Corrects cap)
    (margin : ∀ p : ℕ, p * C ≤ n → b * (h*p) + h*p ≤ cap)
    (idealStep : (u : Layer (Fin l)) → Report u.observe → Process (Bits l) (Bits l))
    (correct : ∀ u, u.logical row → ∀ z, idealStep u z = u.ideal.branch z)
    (steps : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (p : ℕ), p * C ≤ n →
      m.LocalSteps row E p b cap (h*p) idealStep) :
    m.Simulates row C overhead := by
  refine ⟨degree, fun tree ht => ?_⟩
  obtain ⟨hw,hdp⟩ := m.strategy.compile_cost cost ht m.strategy.start
  refine ⟨hw,hdp.trans ?_, ?_⟩
  · rw [mul_right_comm C]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (Nat.le_add_left _ _))
  · intro z hz p hp E R _ _ _ _ _ initial noise
    have h0 : p ≤ h * p := by simpa using Nat.mul_le_mul_right p hh
    have he : b * (h*p) ≤ cap := (Nat.le_add_right _ _).trans (margin p hp)
    exact m.all_prefixes hb h0 he hd dist idealStep correct (steps E p hp)
      ht hz initial noise R

end Installation

/-! ## Report repair, Core §2 R1–R2

The reported syndrome can be corrupted even when the underlying
word is dense. The answer is a total function of the report. A short
difference filling is a proof witness only, never an argument supplied
to the controller.
-/

abbrev Check (I J : Type) := Word I →ₗ[Bit] Word J

variable {J K : Type}

@[simp] theorem weight_zero [Fintype I] : weight (0 : Word I) = 0 := by simp [weight]

@[simp] theorem wt_zero [Fintype I] : wt (0 : Error I) = 0 := by simp [wt, sites]

theorem weight_le [Fintype I] (x : Word I) : weight x ≤ Fintype.card I :=
  Finset.card_filter_le _ _

theorem weight_add [Fintype I] (x y : Word I) : weight (x + y) ≤ weight x + weight y := by
  simpa [wt, weight, sites] using wt_add (x,0) (y,0)

theorem wt_le_parts [Fintype I] (p : Error I) : wt p ≤ weight p.1 + weight p.2 := by
  have h := wt_add (p.1,0) (0,p.2)
  rw [show (p.1,(0 : Word I)) + (0,p.2) = p by simp] at h
  simpa [wt,sites,weight] using h

theorem add_twice {X : Type} (x y : Word X) : x + y + y = x := by
  rw [add_assoc,twiceWord,add_zero]

theorem sum_zero_iff {X : Type} (x y : Word X) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (· + y) h
    simpa only [add_twice,zero_add] using e
  · rintro rfl
    exact twiceWord _

namespace Check
variable [Fintype I] [Fintype J] [Fintype K]

def Fills (M : Check I J) (C : ℕ) : Prop :=
  ∀ x, ∃ y, M y = M x ∧ weight y ≤ C * weight (M x)

def Spread (M : Check I J) (D : ℕ) : Prop := ∀ x, weight (M x) ≤ D * weight x

/-- Algorithm contract only on reports with a short preimage. -/
def Small (M : Check I J) (trial : Word J → Word I) (radius C : ℕ) : Prop :=
  ∀ x, weight x ≤ radius → M (trial (M x)) = M x ∧ weight (trial (M x)) ≤ C * weight (M x)

/-- The selected report is M applied to the controller answer.
U controls the hidden difference filling. X,Y control the actual
Pauli applied, and only when the input is small as well. -/
def Reliable (M : Check I J) (answer : Word J → Word I)
    (bad radius U X Y : ℕ) : Prop :=
  ∀ x d, weight d ≤ bad →
    ∃ u, M (answer (M x + d)) = M x + M u ∧ weight u ≤ U * weight d ∧
      (weight x + U * weight d ≤ radius →
        weight (answer (M x + d)) ≤ X * weight x + Y * weight d)

def checked (M : Check I J) (base trial : Word J → Word I) (z : Word J) : Word I :=
  if M (trial z) = z then trial z else if M (base z) = z then base z else 0

def correct (M : Check I J) (N : Check J K) (base trial : Word J → Word I)
    (next : Word K → Word J) (q : Word J) : Word I :=
  checked M base trial (q + next (N q))

/-- The second arrow is used on the noise d, not on the unknown word x.
All tests have a total fallback even on inputs outside either promise. -/
theorem repair (M : Check I J) (N : Check J K) (base trial : Word J → Word I)
    (next : Word K → Word J) {D Cf Cs bad radius : ℕ}
    (chain : ∀ x, N (M x) = 0) (sectionM : ∀ x, M (base (M x)) = M x)
    (fill : Fills M Cf) (spread : Spread M D) (spreadN : Spread N D)
    (sm : Small M trial radius Cs) (sn : Small N next bad Cs)
    (cycles : ∀ v, N v = 0 → weight v ≤ (1+Cs*D)*bad → ∃ u, M u = v) :
    Reliable M (correct M N base trial next) bad radius
      (Cf*(1+Cs*D)) (Cs*D) (Cs*(1+Cs*D)) := by
  intro x d hd
  let e := next (N d)
  obtain ⟨he,hwe⟩ := sn d hd
  have he' : N (d + e) = 0 := by rw [map_add, show N e = N d from he, twiceWord]
  have hw : weight (d+e) ≤ (1+Cs*D) * weight d := by
    rw [add_mul,one_mul,mul_assoc]
    exact (weight_add d e).trans
      (Nat.add_le_add_left (hwe.trans (Nat.mul_le_mul_left _ (spreadN d))) _)
  obtain ⟨v,hv⟩ := cycles _ he' (hw.trans (Nat.mul_le_mul_left _ hd))
  obtain ⟨u,hu,hwu⟩ := fill v
  rw [hv] at hu hwu
  have hw' : weight u ≤ Cf * (1+Cs*D) * weight d := by
    rw [mul_assoc]
    exact hwu.trans (Nat.mul_le_mul_left _ hw)
  have hz : M x + d + next (N (M x + d)) = M (x + u) := by
    rw [map_add,chain,zero_add,map_add,hu,add_assoc]
  refine ⟨u, ?_,hw',?_⟩
  · rw [correct,hz,← map_add, checked]
    split
    · assumption
    · rw [ite_eq_left (sectionM _),sectionM]
  intro hs
  obtain ⟨hy,hy'⟩ := sm (x+u) ((weight_add x u).trans ((Nat.add_le_add_left hw' _).trans hs))
  rw [correct,hz,checked,ite_eq_left hy]
  apply hy'.trans
  rw [map_add,hu]
  calc
    _ ≤ Cs * (D * weight x + (1+Cs*D) * weight d) :=
      Nat.mul_le_mul_left _ ((weight_add _ _).trans (Nat.add_le_add (spread x) hw))
    _ = _ := by ring

/-- Existence-only controller. First minimize report disagreement and
then the weight of a preimage of the selected report. -/
theorem nearest (M : Check I J) {Cf : ℕ} (fill : Fills M Cf) :
    ∃ a : Word J → Word I, ∀ bad radius, Reliable M a bad radius (2*Cf) 1 (2*Cf) := by
  have h (q : Word J) : ∃ c, (∀ x, weight (M c + q) ≤ weight (M x + q)) ∧
      ∀ y, M y = M c → weight c ≤ weight y := by
    obtain ⟨v,_,hv⟩ := Finset.univ.exists_min_image (fun x => weight (M x + q))
      Finset.univ_nonempty
    let S := Finset.univ.filter fun x => M x = M v
    obtain ⟨c,hc,hm⟩ := S.exists_min_image weight
      ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    have he := (Finset.mem_filter.mp hc).2
    exact ⟨c, fun x => by rw [he]; exact hv _ (Finset.mem_univ x),
      fun y hy => hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy.trans he⟩)⟩
  choose a ha using h
  refine ⟨a, fun _ _ x d _ => ?_⟩
  let q := M x + d
  have hw : weight (M (a q) + q) ≤ weight d := by
    simpa only [q, ← add_assoc,twiceWord,zero_add] using (ha q).1 x
  have hd : weight (M (a q + x)) ≤ weight d + weight d := by
    rw [show M (a q + x) = (M (a q) + q) + d by rw [map_add,add_assoc]; simp only [q,add_twice]]
    exact (weight_add _ _).trans (Nat.add_le_add_right hw _)
  obtain ⟨u,hu,hwu⟩ := fill (a q + x)
  have h' : weight u ≤ 2*Cf*weight d := by
    apply hwu.trans
    exact (Nat.mul_le_mul_left Cf hd).trans (by rw [← two_mul]; exact le_of_eq (by ring))
  have he : M x + M u = M (a q) := by rw [hu,map_add,add_left_comm,twiceWord,add_zero]
  refine ⟨u, he.symm,h',fun _ => ?_⟩
  rw [one_mul]
  exact ((ha q).2 (x+u) (by rw [map_add,he])).trans
    ((weight_add x u).trans (Nat.add_le_add_left h' _))

end Check

namespace CSS
variable (c : CSS I L)

def classOf (y : Word I) : L :=
  if h : y ∈ c.words then (c.onto y h).choose else (c.onto 0 c.words.zero_mem).choose

theorem rep_class {y : Word I} (hy : y ∈ c.words) :
    y + c.rep (c.classOf y) ∈ c.shifts := by
  rw [classOf, dite_eq_left hy]
  exact (c.onto y hy).choose_spec

theorem class_eq {y : Word I} {l : L} (hy : y + c.rep l ∈ c.shifts) :
    c.classOf y = l := by
  have h := (c.words.add_mem_iff_left (c.word l)).mp (c.sub hy)
  have hf := c.shifts.add_mem (c.rep_class h) hy
  rw [add_add_add_comm,twiceWord,zero_add] at hf
  exact c.distinct _ _ hf

theorem same_shift {x y : Word I} (h : x + y ∈ c.shifts) :
    x ∈ c.shifts ↔ y ∈ c.shifts := by
  constructor
  · intro hx
    exact (c.shifts.add_mem_iff_right hx).mp h
  · intro hy
    exact (c.shifts.add_mem_iff_left hy).mp h

def addLabel (u : Word I) (l : L) : L := c.classOf (u + c.rep l)

theorem label_involution {u : Word I} (hu : u ∈ c.words) :
    Function.Involutive (c.addLabel u) := by
  intro l
  apply c.class_eq
  rw [add_right_comm]
  exact c.rep_class (c.words.add_mem hu (c.word l))

variable [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

/-- The explicit logical Pauli on the entire quotient. No assumptions
on small weight enter its action. -/
def logical (q : Error I) : Mat L :=
  wire (c.addLabel q.1) * Matrix.diagonal (fun l => sgn (pair q.2 (c.rep l)))

theorem normalizer {q : Error I} (hu : q.1 ∈ c.words) (hv : kills c.shifts q.2) :
    pauli q * c.encode = c.encode * c.logical q := by
  ext y l
  rw [pauli_apply,logical, ← Matrix.mul_assoc, Matrix.mul_diagonal, wire_mul_entry]
  have ht : (y + q.1 + c.rep l) + (y + c.rep (c.addLabel q.1 l)) ∈ c.shifts := by
    rw [add_assoc y q.1,add_add_add_comm,twiceWord,zero_add]
    exact c.rep_class (c.words.add_mem hu (c.word l))
  simp only [encode,of_apply, c.same_shift ht]
  split
  · rename_i h
    have e := hv _ ((c.same_shift ht).mpr h)
    rw [pair_add,bit_add_zero] at e
    rw [e,mul_comm]
  · rw [mul_zero,zero_mul]

theorem trivial_logical {q : Error I} (hu : q.1 ∈ c.shifts) (hv : kills c.words q.2) :
    c.logical q = 1 := by
  have he := c.normalizer (q := q) (c.sub hu) (fun b hb => hv b (c.sub hb))
  rw [c.fixes hu hv] at he
  have hh := congrArg (fun U : Op (Word I) L => c.encodeᴴ * U) he
  rw [← Matrix.mul_assoc, c.encode_isometry, Matrix.one_mul] at hh
  exact hh.symm

end CSS

/-- Paired checks on a single block. Redundant rows are unrestricted. -/
structure Checks [Fintype I] (c : CSS I L) (J K : Type) where
  bit : Check I J
  phase : Check I K
  bit_ker : ∀ x, bit x = 0 ↔ x ∈ c.words
  phase_ker : ∀ z, phase z = 0 ↔ kills c.shifts z

namespace Checks
variable [Fintype I] [Fintype J] [Fintype K] {c : CSS I L} (M : Checks c J K)

def syndrome (p : Error I) : Word J × Word K := (M.bit p.1, M.phase p.2)

def correction (ax : Word J → Word I) (az : Word K → Word I)
    (p : Error I) (d : Word J × Word K) : Error I :=
  (ax (M.bit p.1 + d.1), az (M.phase p.2 + d.2))

def faults (d : Word J × Word K) : ℕ := weight d.1 + weight d.2

omit [Fintype J] [Fintype K] in
theorem same_syndrome (p q : Error I) : M.syndrome p = M.syndrome q ↔ c.syn p = c.syn q := by
  rw [c.same, syndrome, syndrome, Prod.mk.injEq, ← sum_zero_iff, ← sum_zero_iff (M.phase p.2),
    ← map_add, ← map_add, M.bit_ker,M.phase_ker]
  rfl

variable {ax : Word J → Word I} {az : Word K → Word I} {bad radius U X Y : ℕ}

/-- Compare a computed Pauli with the incoming one. A small filling
of the report discrepancy, not the applied correction, is charged
to the fresh error. The zero-syndrome comparison has an independent
bound for the small entrance regime. -/
theorem compare (hx : Check.Reliable M.bit ax bad radius U X Y)
    (hz : Check.Reliable M.phase az bad radius U X Y)
    (p : Error I) (d : Word J × Word K) (hd : faults d ≤ bad) :
    ∃ u : Error I, wt u ≤ U * faults d ∧
      let q := M.correction ax az p d + p + u
      M.syndrome q = 0 ∧
      (wt p + U * faults d ≤ radius → wt q ≤ (1+2*X)*wt p + (Y+U)*faults d) := by
  unfold faults at hd ⊢
  obtain ⟨v,hv,hvw,hax⟩ := hx p.1 d.1 (by omega)
  obtain ⟨w,hw,hww,haz⟩ := hz p.2 d.2 (by omega)
  have hu : wt (v,w) ≤ U * (weight d.1 + weight d.2) := by
    rw [mul_add]
    exact (wt_le_parts _).trans (Nat.add_le_add hvw hww)
  refine ⟨(v,w),hu,?_,?_⟩
  · simp only [syndrome,correction,Prod.fst_add,Prod.snd_add,map_add,hv,hw]
    rw [add_right_comm (M.bit p.1), add_right_comm (M.phase p.2)]
    simp only [twiceWord,zero_add]
    rfl
  · intro hs
    obtain ⟨hp,hp'⟩ := wt_parts p
    rw [mul_add] at hs
    have h1 := (hax (by omega)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left X hp) _)
    have h2 := (haz (by omega)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left X hp') _)
    have hc := (wt_le_parts (M.correction ax az p d)).trans (Nat.add_le_add h1 h2)
    refine (wt_add _ _).trans ((Nat.add_le_add
      ((wt_add _ _).trans (Nat.add_le_add_right hc _)) hu).trans ?_)
    exact le_of_eq (by ring)

variable [DecidableEq I] [Fintype L] [DecidableEq L]

/-- R3 on one Pauli term after propagation. The same u supplies both
the matrix identity and the fresh-only bound. The logical Pauli is
specified on the full quotient even outside the small entrance regime. -/
theorem refresh (hx : Check.Reliable M.bit ax bad radius U X Y)
    (hz : Check.Reliable M.phase az bad radius U X Y)
    {r : ℕ} (dist : c.Corrects r)
    (p fresh : Error I) (d : Word J × Word K) (hd : faults d ≤ bad) :
    ∃ (res q : Error I) (s : Bit), wt res ≤ wt fresh + U * faults d ∧
      M.syndrome q = 0 ∧
      pauli (fresh + (M.correction ax az p d + p)) * c.encode =
        sgn s • (pauli res * c.encode * c.logical q) ∧
      (wt p + U * faults d ≤ radius →
        (1+2*X)*wt p + (Y+U)*faults d ≤ 2*r → c.logical q = 1) := by
  obtain ⟨u,hu,hq,hsmall⟩ := M.compare hx hz p d hd
  let q := M.correction ax az p d + p + u
  have h1 := (M.bit_ker q.1).mp (congrArg Prod.fst hq)
  have h2 := (M.phase_ker q.2).mp (congrArg Prod.snd hq)
  refine ⟨fresh+u,q,pair (fresh+u).2 q.1,
    (wt_add _ _).trans (Nat.add_le_add_left hu _), hq, ?_, ?_⟩
  · have he : fresh + u + q = fresh + (M.correction ax az p d + p) := by
      unfold q
      rw [add_assoc,add_left_comm u,twiceError,add_zero]
    rw [Matrix.mul_assoc, ← c.normalizer (q := q) h1 h2, ← Matrix.mul_assoc,pauli_mul,he,
      Matrix.smul_mul,smul_smul,← sgn_add,CharTwo.add_self_eq_zero,sgn_zero,one_smul]
  · intro hrad hdist
    have hs : wt q ≤ 2*r := (hsmall hrad).trans hdist
    exact c.trivial_logical (dist.1 _ h1 ((wt_parts _).1.trans hs))
      (dist.2 _ h2 ((wt_parts _).2.trans hs))

/-- Direct read on one fixed raw string. A zero row stays zero. In every
nonzero term the class is decoded from b alone. -/
def readLabel (trial : Word J → Word I) (b : Word I) : L :=
  c.classOf (b + trial (M.bit b))

omit [Fintype K] [Fintype L] in
theorem read_bra {trial : Word J → Word I} {D Cs r : ℕ}
    (hs : Check.Small M.bit trial radius Cs) (spread : Check.Spread M.bit D)
    (dist : c.Corrects r) (p : Error I)
    (h1 : weight p.1 ≤ radius) (h2 : (1+Cs*D) * weight p.1 ≤ 2*r)
    (b : Word I) (l : L) :
    (pauli p * c.encode) b l =
      if b + p.1 ∈ c.words ∧ l = M.readLabel trial b
      then sgn (pair p.2 (b+p.1)) * c.norm else 0 := by
  have he : b + p.1 + c.rep l ∈ c.shifts ↔
      b + p.1 ∈ c.words ∧ l = M.readLabel trial b := by
    by_cases h : b+p.1 ∈ c.words
    · have heq : M.bit b = M.bit p.1 := by
        have e := (M.bit_ker _).mpr h
        rwa [map_add,sum_zero_iff] at e
      obtain ⟨ht,hw⟩ := hs p.1 h1
      have hc : p.1 + trial (M.bit b) ∈ c.shifts := by
        rw [heq]
        apply dist.1
        · rw [← M.bit_ker,map_add,ht,twiceWord]
        refine (weight_add _ _).trans (le_trans ?_ h2)
        rw [add_mul,one_mul,mul_assoc]
        exact Nat.add_le_add_left (hw.trans (Nat.mul_le_mul_left _ (spread _))) _
      have hd : b + p.1 + c.rep (M.readLabel trial b) ∈ c.shifts := by
        have hv : b + trial (M.bit b) ∈ c.words := by
          rw [← M.bit_ker,map_add,heq,ht,twiceWord]
        have hy := c.shifts.add_mem (c.rep_class hv) hc
        rw [add_right_comm, add_assoc b, add_left_comm (trial _), twiceWord,add_zero] at hy
        exact hy
      constructor
      · exact fun hl => ⟨h, (c.class_eq hl).symm.trans (c.class_eq hd)⟩
      · rintro ⟨_,rfl⟩
        exact hd
    · exact iff_of_false (fun g => h ((c.words.add_mem_iff_left (c.word l)).mp (c.sub g)))
        (fun g => h g.1)
  rw [pauli_apply]
  simp only [CSS.encode, of_apply, he, mul_ite,mul_zero]

end Checks


/-! ## Binary duality and dependent parity checks -/

theorem pair_comm [Fintype I] (x y : Word I) : pair x y = pair y x := by
  simp [pair,mul_comm]

theorem pair_smul [Fintype I] (a : Bit) (x y : Word I) : pair (a • x) y = a * pair x y := by
  simp [pair, Finset.mul_sum, mul_assoc]

theorem pair_single [Fintype I] [DecidableEq I] (x : Word I) (i : I) :
    pair x (Pi.single i 1) = x i := by simp [pair,Pi.single_apply,mul_ite]

theorem pair_ext [Fintype I] {x y : Word I} (h : ∀ z, pair x z = pair y z) : x = y := by
  funext i
  simpa only [pair_single] using h (Pi.single i 1)

def perp [Fintype I] (U : Submodule Bit (Word I)) : Submodule Bit (Word I) where
  carrier := {v | kills U v}
  zero_mem' := fun _ _ => zero_pair _
  add_mem' := fun ha hb x hx => by rw [add_pair,ha x hx,hb x hx,add_zero]
  smul_mem' := fun a _ h x hx => by rw [pair_smul,h x hx,mul_zero]

@[simp] theorem perp_perp [Fintype I] (U : Submodule Bit (Word I)) : perp (perp U) = U := by
  ext x
  rw [← annihilator U x]
  constructor
  · intro h z hz
    rw [pair_comm]
    exact h z hz
  · intro h z hz
    rw [pair_comm]
    exact h z hz

theorem perp_anti [Fintype I] {U V : Submodule Bit (Word I)} (h : U ≤ V) :
    perp V ≤ perp U := fun _ hz x hx => hz x (h hx)

namespace Check

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def trans (M : Check I J) : Check J I where
  toFun z i := pair z (M (Pi.single i 1))
  map_add' a b := funext fun _ => add_pair a b _
  map_smul' a z := funext fun _ => pair_smul a z _

omit [DecidableEq J] in
theorem paired (M : Check I J) (z : Word J) (x : Word I) :
    pair (trans M z) x = pair z (M x) := by
  let φ : Module.Dual Bit (Word I) :=
    { toFun := fun y => pair z (M y)
      map_add' := fun a b => by rw [map_add,pair_add]
      map_smul' := fun a b => by rw [map_smul,pair_comm,pair_smul,pair_comm _ z]; rfl }
  exact pair_dual φ x

@[simp] theorem trans_trans (M : Check I J) : trans (trans M) = M := by
  apply LinearMap.ext
  intro x
  apply pair_ext
  intro z
  rw [paired,pair_comm,paired,pair_comm]

omit [DecidableEq J] in
theorem ker_trans (M : Check I J) : LinearMap.ker (trans M) = perp (LinearMap.range M) := by
  ext z
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hy
    rw [← paired,show trans M z = 0 from h,zero_pair]
  · intro h
    apply pair_ext
    intro x
    rw [paired,zero_pair]
    exact h _ (LinearMap.mem_range.mpr ⟨x,rfl⟩)

theorem range_trans (M : Check I J) : LinearMap.range (trans M) = perp (LinearMap.ker M) := by
  have he := ker_trans (trans M)
  rw [trans_trans] at he
  rw [he,perp_perp]

end Check

namespace CSS

theorem sub_word (x y : Word I) : x - y = x + y := by
  ext i
  exact CharTwo.sub_eq_add _ _

/-- A presentation for any nested binary pair. Fix one representative
per quotient class once, then use that same choice in both directions. -/
def quotient (U V : Submodule Bit (Word I)) (h : V ≤ U) :
    CSS I ↥(U.map V.mkQ) where
  words := U
  shifts := V
  sub := h
  rep z := z.property.choose
  word z := z.property.choose_spec.1
  distinct z w hz := by
    apply Subtype.ext
    rw [← z.property.choose_spec.2, ← w.property.choose_spec.2, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq]
    simpa only [sub_word] using hz
  onto x hx := by
    let z : ↥(U.map V.mkQ) := ⟨V.mkQ x, x, hx, rfl⟩
    refine ⟨z, ?_⟩
    have e : V.mkQ x = V.mkQ z.property.choose := z.property.choose_spec.2.symm
    rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,sub_word] at e
    exact e

variable [Fintype I] (c : CSS I L)

def DualTo (d : CSS I A) : Prop := d.words = perp c.shifts ∧ d.shifts = perp c.words

def dual := quotient (perp c.shifts) (perp c.words) (perp_anti c.sub)

theorem dual_spec : c.DualTo c.dual := ⟨rfl,rfl⟩

theorem DualTo.symm {c : CSS I L} {d : CSS I A} (h : c.DualTo d) : d.DualTo c := by
  simp only [DualTo,h.1,h.2,perp_perp,and_self]

theorem DualTo.distance {c : CSS I L} {d : CSS I A} (h : c.DualTo d)
    {r : ℕ} (hr : c.Corrects r) : d.Corrects r := by
  constructor
  · rw [h.1,h.2]
    exact hr.2
  · have hw : perp d.shifts = c.words := h.symm.1.symm
    have hs : perp d.words = c.shifts := h.symm.2.symm
    change ∀ x ∈ perp d.shifts, weight x ≤ 2*r → x ∈ perp d.words
    rw [hw,hs]
    exact hr.1

end CSS

/-! ## Fourier sums with arbitrary kernels -/

theorem sign_cancel {X : Type} [Fintype X] (f : X → ℂ) (e : X ≃ X)
    (neg : ∀ i, f (e i) = -f i) : ∑ i, f i = 0 := by
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv e _ _ (fun i => (neg i).symm)

theorem character_sum [Fintype I] [DecidableEq I] (U : Submodule Bit (Word I)) (z : Word I) :
    ∑ x : U, sgn (pair z x.val) = if kills U z then (Fintype.card U : ℂ) else 0 := by
  by_cases h : kills U z
  · have ht (x : U) : pair z x.val = 0 := h _ x.property
    simp [h,ht]
  rw [ite_eq_right h]
  unfold kills at h
  push Not at h
  obtain ⟨v,hv,hn⟩ := h
  apply sign_cancel _ (Equiv.addRight (⟨v,hv⟩ : U))
  intro i
  change sgn (pair z (i.val + v)) = _
  rw [pair_add,sgn_add,show sgn (pair z v) = -1 by simp [sgn,hn],mul_neg_one]

theorem walsh_sum [Fintype I] [DecidableEq I] (z : Word I) :
    ∑ x, sgn (pair z x) = if z = 0 then (Fintype.card (Word I) : ℂ) else 0 := by
  by_cases h : z = 0
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply sign_cancel _ (Equiv.addRight (Pi.single i 1))
  intro j
  rw [Equiv.coe_addRight,pair_add,pair_single,sgn_add,
    show sgn (z i) = -1 by simp [sgn,show z i ≠ 0 from hi],mul_neg_one]

def amp (n : ℕ) : ℂ := ((Real.sqrt n : ℝ) : ℂ)⁻¹

theorem amp_norm {n : ℕ} (hn : 0 < n) : amp n * amp n * (n : ℂ) = 1 := by
  have hr : (Real.sqrt n : ℂ)^2 = (n : ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
  unfold amp
  rw [← sq,inv_pow,hr, inv_mul_cancel₀ (by exact_mod_cast hn.ne')]

@[simp] theorem amp_star (n : ℕ) : star (amp n) = amp n := by
  simp [amp]

theorem amp_ne {n : ℕ} (hn : 0 < n) : amp n ≠ 0 := by
  intro h
  have hh := amp_norm hn
  simp [h] at hh

def fourier (I : Type) [Fintype I] [DecidableEq I] : Mat (Word I) :=
  Matrix.of fun z x => amp (Fintype.card (Word I)) * sgn (pair z x)

theorem fourier_adjoint [Fintype I] [DecidableEq I] : (fourier I)ᴴ = fourier I := by
  ext x y
  rw [conjTranspose_apply]
  simp only [fourier,of_apply,star_mul,sgn_star,amp_star,pair_comm y x,mul_comm]

theorem fourier_sq [Fintype I] [DecidableEq I] : fourier I * fourier I = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  let a := amp (Fintype.card (Word I))
  calc
    _ = (a*a) * ∑ t, sgn (pair (x+y) t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp only [a, fourier,of_apply,pair_comm t y,add_pair,sgn_add]
      ring
    _ = _ := by
      simp only [walsh_sum,sum_zero_iff]
      split
      · exact amp_norm Fintype.card_pos
      · rw [mul_zero]

theorem fourier_pauli [Fintype I] [DecidableEq I] (p : Error I) :
    fourier I * pauli p = sgn (pair p.2 p.1) • (pauli p.swap * fourier I) := by
  ext z x
  rw [Matrix.smul_apply,smul_eq_mul,pauli_apply,Matrix.mul_apply]
  have ht (y : Word I) : x = y + p.1 ↔ y = x + p.1 := by
    constructor <;> intro h <;> rw [h,add_twice]
  simp only [pauli, of_apply, ht, mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Prod.fst_swap,Prod.snd_swap,fourier]
  rw [pair_add,pair_add p.1,add_pair,pair_comm z p.1,pair_comm p.2 p.1]
  simp only [sgn_add]
  have h : sgn (pair p.1 p.2) * sgn (pair p.1 p.2) = 1 := by
    rw [← sgn_add,CharTwo.add_self_eq_zero,sgn_zero]
  linear_combination -amp (Fintype.card (Word I)) * sgn (pair z x) *
    sgn (pair p.1 z) * sgn (pair p.2 x) * h

theorem sum_on [Fintype I] [DecidableEq I] (U : Submodule Bit (Word I)) (f : Word I → ℂ) :
    (∑ x, if x ∈ U then f x else 0) = ∑ x : U, f x := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun x => by simp) _

theorem sum_fibre [Fintype I] [DecidableEq I] (M : Check I J)
    (f : Word I → ℂ) (x : Word I) :
    (∑ y, if M y = M x then f y else 0) = ∑ b : LinearMap.ker M, f (b.val + x) := by
  rw [← sum_on (LinearMap.ker M) (fun b => f (b+x))]
  symm
  apply Fintype.sum_equiv (Equiv.addRight x)
  intro i
  simp [LinearMap.mem_ker]

namespace CSS
variable [Fintype I] [DecidableEq I] (c : CSS I L)

theorem norm_ne : c.norm ≠ 0 := by
  intro h
  have e := c.norm_sq
  simp [h] at e

/-- Transform the entire uniform coset, including a possible vanishing
coefficient. The indicator tests the annihilator of the actual shifts. -/
theorem fourier_row (z : Word I) (l : L) :
    (fourier I * c.encode) z l =
      if kills c.shifts z then
        amp (Fintype.card (Word I)) * c.norm * (Fintype.card c.shifts : ℂ) *
          sgn (pair z (c.rep l)) else 0 := by
  let a := amp (Fintype.card (Word I))
  let b := c.rep l
  rw [Matrix.mul_apply]
  calc
    _ = ∑ x : Word I, if x ∈ c.shifts then
        a * sgn (pair z (x+b)) * c.norm else 0 := by
      apply Fintype.sum_equiv (Equiv.addRight b)
      intro x
      simp [fourier,encode,a,b,mul_ite,add_twice]
    _ = (a*c.norm*sgn (pair z b)) * ∑ x : c.shifts, sgn (pair z x.val) := by
      rw [sum_on c.shifts (fun x => a * sgn (pair z (x+b)) * c.norm), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pair_add,sgn_add]
      ring
    _ = _ := by
      rw [character_sum]
      dsimp only [a,b]
      split <;> ring

variable [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A] (d : CSS I A)

def classFourier : Op A L :=
  Matrix.of fun y x =>
    (amp (Fintype.card (Word I)) * c.norm * (Fintype.card c.shifts : ℂ) / d.norm) *
      sgn (pair (d.rep y) (c.rep x))

omit [Fintype L] [DecidableEq L] [DecidableEq A] in
theorem fourier_classes (dual : c.DualTo d) :
    fourier I * c.encode = d.encode * c.classFourier d := by
  ext z x
  rw [c.fourier_row,Matrix.mul_apply]
  by_cases hz : z ∈ d.words
  · have hk : kills c.shifts z := by rw [dual.1] at hz; exact hz
    rw [ite_eq_left hk, Finset.sum_eq_single (d.classOf z)]
    · have hb := d.rep_class hz
      have hq : kills c.words (z + d.rep (d.classOf z)) := by
        rw [dual.2] at hb
        exact hb
      have ht := hq _ (c.word x)
      rw [add_pair,bit_add_zero] at ht
      simp only [classFourier, encode, of_apply, ite_eq_left hb, ht]
      field_simp [d.norm_ne]
    · intro y _ hy
      have hn : z + d.rep y ∉ d.shifts := fun h => hy (d.class_eq h).symm
      simp [encode,hn]
    · simp
  · have hk : ¬kills c.shifts z := by rw [dual.1] at hz; exact hz
    rw [ite_eq_right hk]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    have hn : z + d.rep y ∉ d.shifts := fun h =>
      hz ((d.words.add_mem_iff_left (d.word y)).mp (d.sub h))
    simp [encode,hn]

omit [Fintype L] in
theorem classFourier_iso (dual : c.DualTo d) : (c.classFourier d)ᴴ * c.classFourier d = 1 := by
  have h := iso_mul (U := fourier I) (by rw [fourier_adjoint,fourier_sq]) c.encode_isometry
  rw [c.fourier_classes d dual,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc d.encodeᴴ,
    d.encode_isometry,Matrix.one_mul] at h
  exact h

end CSS

/-! ## Computational and phase syndrome extraction -/

namespace Check

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (M : Check I J)

def observe : Word J → Mat (Word I) := record id M

def observePhase (s : Word J) : Mat (Word I) := fourier I * (observe M s * fourier I)

theorem observe_full : Complete (observe M) ∧ Independent (observe M) := by
  have ht : Complete (observe M) := record_complete fun _ _ h => congrArg Prod.fst h
  refine ⟨ht,independent_of_projective ht ?_⟩
  intro s t h
  ext x y
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases he : M z = s
  · simp [observe,record,he,h]
  simp [observe,record,he]

theorem phase_full : Complete (observePhase M) ∧ Independent (observePhase M) := by
  have he (s : Word J) : (observePhase M s)ᴴ * observePhase M s =
      fourier I * ((observe M s)ᴴ * observe M s) * fourier I := by
    rw [observePhase,conjTranspose_mul,conjTranspose_mul,fourier_adjoint,Matrix.mul_assoc,
      ← Matrix.mul_assoc (fourier I),fourier_sq,Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  obtain ⟨ht,hi⟩ := observe_full M
  constructor
  · unfold Complete at ht ⊢
    simp only [he, ← Matrix.sum_mul, ← Matrix.mul_sum, ht, Matrix.mul_one,fourier_sq]
  · intro c hc s hs
    have h := congrArg (fun X : Mat (Word I) => fourier I * X * fourier I) hc
    have hs' : observe M s ≠ 0 := fun hn => hs (by simp [observePhase,hn])
    apply hi c _ s hs'
    simp only [he,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul, Matrix.mul_zero,
      Matrix.zero_mul] at h
    simpa only [← Matrix.mul_assoc, fourier_sq,Matrix.one_mul, Matrix.mul_assoc _ (fourier I),
      Matrix.mul_one] using h

omit [DecidableEq J] in
theorem observe_apply (s : Word J) (U : Op (Word I) A) (y : Word I) (x : A) :
    (observe M s * U) y x = if M y = s then U y x else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single y]
  · simp [observe,record,wire,ite_mul]
  · intro j _ h
    simp [observe,record,wire,Ne.symm h]
  · simp

theorem phase_sum (s : Word J) :
    observePhase M s = (Fintype.card (Word J) : ℂ)⁻¹ •
      ∑ t : Word J, sgn (pair s t) • pauli (trans M t, 0) := by
  suffices h : observe M s * fourier I =
      fourier I * ((Fintype.card (Word J) : ℂ)⁻¹ •
        ∑ t : Word J, sgn (pair s t) • pauli (trans M t, 0)) by
    rw [observePhase,h,← Matrix.mul_assoc,fourier_sq,Matrix.one_mul]
  ext y x
  rw [observe_apply,Matrix.mul_smul,Matrix.mul_sum,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  have he (t : Word J) :
      (fourier I * (sgn (pair s t) • pauli (trans M t,0))) y x =
        sgn (pair (s+M y) t) * fourier I y x := by
    rw [Matrix.mul_smul, fourier_pauli, Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,pauli_apply]
    simp only [Prod.fst_swap,Prod.snd_swap,zero_pair,sgn_zero,one_mul,add_zero,paired,
      pair_comm t (M y),add_pair,sgn_add,mul_assoc]
  simp only [he, ← Finset.sum_mul, walsh_sum, sum_zero_iff]
  by_cases h : M y = s
  · subst s
    rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := Word J)).ne'), one_mul]
  simp [h,Ne.symm h]

end Check

namespace Checks
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {c : CSS I L} (M : Checks c J K)

omit [Fintype K] [DecidableEq K] [DecidableEq J] in
theorem bit_extract (s : Word J) (p : Error I) :
    Check.observe M.bit s * (pauli p * c.encode) =
      if M.bit p.1 = s then pauli p * c.encode else 0 := by
  ext y x
  rw [Check.observe_apply]
  by_cases h : c.encode (y + p.1) x = 0
  · split <;> split <;> simp [pauli_apply,h]
  have h' := (M.bit_ker _).mpr (c.supported _ _ h)
  rw [map_add, sum_zero_iff] at h'
  rw [h']
  split <;> rfl

omit [Fintype J] [DecidableEq J] [DecidableEq K] in
theorem phase_extract (s : Word K) (p : Error I) :
    Check.observePhase M.phase s * (pauli p * c.encode) =
      if M.phase p.2 = s then pauli p * c.encode else 0 := by
  have hd : Check.observe M.phase s * (fourier I * (pauli p * c.encode)) =
      if M.phase p.2 = s then fourier I * (pauli p * c.encode) else 0 := by
    ext y x
    rw [Check.observe_apply,← Matrix.mul_assoc (fourier I),fourier_pauli,
      Matrix.smul_mul,Matrix.mul_assoc (pauli _)]
    by_cases h : kills c.shifts (y + p.2)
    · have he := (M.phase_ker _).mpr h
      rw [map_add,sum_zero_iff] at he
      rw [he]
      split <;> rfl
    split <;> split <;> simp [pauli_apply,c.fourier_row,h]
  rw [Check.observePhase,Matrix.mul_assoc,Matrix.mul_assoc,hd]
  split
  · rw [← Matrix.mul_assoc,fourier_sq,Matrix.one_mul]
  · rw [Matrix.mul_zero]

end Checks

namespace Check

def lift (M : Check I J) (q : Word J) : Word I :=
  if h : q ∈ LinearMap.range M then (LinearMap.mem_range.mp h).choose else 0

theorem lift_eq (M : Check I J) {q : Word J} (hq : q ∈ LinearMap.range M) :
    M (lift M q) = q := by
  rw [lift,dite_eq_left hq]
  exact (LinearMap.mem_range.mp hq).choose_spec

theorem lift_image (M : Check I J) (x : Word I) : M (lift M (M x)) = M x :=
  lift_eq _ (LinearMap.mem_range.mpr ⟨x,rfl⟩)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- A single character on a joint fibre of a linear system. This also
applies to an overcomplete list of parity checks or simultaneous
constraints, without choosing independent rows. -/
theorem fibre_character (M : Check I J) (b : Word J) (z : Word I) :
    (∑ y, if M y = b then sgn (pair z y) else 0) =
      if b ∈ LinearMap.range M ∧ kills (LinearMap.ker M) z
      then (Fintype.card (LinearMap.ker M) : ℂ) * sgn (pair z (lift M b)) else 0 := by
  by_cases h : b ∈ LinearMap.range M
  · have eq : (∑ y, if M y = b then sgn (pair z y) else 0) =
        ∑ u : LinearMap.ker M, sgn (pair z (u.val + lift M b)) := by
      simpa only [lift_eq M h] using sum_fibre M (fun t => sgn (pair z t)) (lift M b)
    rw [eq]
    simp only [pair_add,sgn_add,← Finset.sum_mul,character_sum,h,true_and,ite_mul,zero_mul]
  · rw [ite_eq_right (fun hv => h hv.1)]
    apply Finset.sum_eq_zero
    intro y _
    exact ite_eq_right fun he => h (LinearMap.mem_range.mpr ⟨y,he⟩)

/-- Expansion on an initial zero word. Character cancellation on the
kernel of the transpose eliminates every impossible syndrome. -/
theorem phase_on_zero (M : Check I J) (s : Word J) (y : Word I) :
    observePhase M s y 0 =
      if y ∈ LinearMap.range (trans M) ∧ s ∈ LinearMap.range M
      then ((Fintype.card (Word J) : ℂ)⁻¹ * Fintype.card (LinearMap.ker (trans M))) *
        sgn (pair (lift M s) y) else 0 := by
  have he : observePhase M s y 0 = (Fintype.card (Word J) : ℂ)⁻¹ *
      ∑ t : Word J, if trans M t = y then sgn (pair s t) else 0 := by
    rw [phase_sum,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
    apply congrArg ((Fintype.card (Word J) : ℂ)⁻¹ * ·)
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Matrix.smul_apply,smul_eq_mul,pauli,of_apply,pair_zero,sgn_zero]
    have h : (0 : Word I) = y + trans M t ↔ trans M t = y := by
      rw [eq_comm,sum_zero_iff,eq_comm]
    simp only [h,mul_ite,mul_one,mul_zero]
  rw [he,fibre_character]
  have hp : kills (LinearMap.ker (trans M)) s ↔ s ∈ LinearMap.range M := by
    change s ∈ perp (LinearMap.ker (trans M)) ↔ _
    rw [ker_trans,perp_perp]
  simp only [hp]
  split
  · rename_i h
    have hpair : pair s (lift (trans M) y) = pair (lift M s) y := by
      rw [pair_comm (lift M s) y]
      have e := paired M (lift (trans M) y) (lift M s)
      rw [lift_eq _ h.1,lift_eq _ h.2,pair_comm _ s] at e
      exact e.symm
    rw [hpair,mul_assoc]
  · rw [mul_zero]

end Check

namespace CSS

theorem zero_entry (c : CSS I L) (y : Word I) :
    c.encode y (c.classOf 0) = if y ∈ c.shifts then c.norm else 0 := by
  have h := c.rep_class c.words.zero_mem
  rw [zero_add] at h
  simp only [encode,of_apply,c.shifts.add_mem_iff_left h]

end CSS

namespace Checks

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {c : CSS I L} (M : Checks c J K)

def preparationFactor : ℂ :=
  ((Fintype.card (Word K) : ℂ)⁻¹ * Fintype.card (LinearMap.ker (Check.trans M.phase))) / c.norm

omit [Fintype J] [DecidableEq J] in
theorem phase_range : LinearMap.range (Check.trans M.phase) = c.shifts := by
  have he : LinearMap.ker M.phase = perp c.shifts := by
    ext x
    exact M.phase_ker x
  rw [Check.range_trans,he,perp_perp]

omit [Fintype J] [DecidableEq J] in
/-- At an attainable report, *any* filling works in the phase.
The common scalar is the actual multiplicity of the dependent check
list divided by its size and the CSS normalization. -/
theorem prepare_zero (a : Word I) (y : Word I) :
    Check.observePhase M.phase (M.phase a) y 0 =
      M.preparationFactor * sgn (pair a y) * c.encode y (c.classOf 0) := by
  rw [Check.phase_on_zero, M.phase_range,c.zero_entry]
  have hm : M.phase a ∈ LinearMap.range M.phase := LinearMap.mem_range.mpr ⟨a,rfl⟩
  by_cases h : y ∈ c.shifts
  · have hx := (M.phase_ker (Check.lift M.phase (M.phase a) + a)).mp
      (by rw [map_add, Check.lift_image,twiceWord])
    have he := hx y h
    rw [add_pair,bit_add_zero] at he
    rw [ite_eq_left ⟨h,hm⟩, ite_eq_left h,he,preparationFactor]
    field_simp [c.norm_ne]
  simp [h]

omit [Fintype J] [DecidableEq J] in
theorem corrected_zero {answer : Word K → Word I} {bad radius U X Y : ℕ}
    (ok : Check.Reliable M.phase answer bad radius U X Y)
    (a : Word I) (d : Word K) (hd : weight d ≤ bad) :
    ∃ u, weight u ≤ U * weight d ∧ ∀ y,
      (pauli (0, answer (M.phase a + d)) * Check.observePhase M.phase (M.phase a)) y 0 =
        M.preparationFactor * sgn (pair u y) * c.encode y (c.classOf 0) := by
  obtain ⟨u,hu,hw,_⟩ := ok a d hd
  let v := answer (M.phase a + d)
  have hk : kills c.shifts (v + a + u) := by
    apply (M.phase_ker _).mp
    rw [map_add,map_add,show M.phase v = _ from hu,add_right_comm,add_twice,twiceWord]
  refine ⟨u,hw,fun y => ?_⟩
  rw [pauli_apply,add_zero,M.prepare_zero]
  by_cases h : y ∈ c.shifts
  · have he := hk y h
    rw [add_pair,bit_add_zero,add_pair] at he
    rw [← he,sgn_add]
    change sgn (pair v y) * _ = _
    ring
  simp [c.zero_entry,h]

end Checks

namespace CSS
variable [Fintype I] [DecidableEq I] {c : CSS I L} {d : CSS I A}

def dualChecks (h : c.DualTo d) (M : Checks c J K) : Checks d K J where
  bit := M.phase
  phase := M.bit
  bit_ker := by rw [h.1]; exact M.phase_ker
  phase_ker x := by rw [M.bit_ker,h.symm.1]; rfl

omit [DecidableEq I] in
theorem zero_pairing (h : c.DualTo d) (y : A) :
    pair (d.rep y) (c.rep (c.classOf 0)) = 0 := by
  have hz := c.rep_class c.words.zero_mem
  rw [zero_add] at hz
  have hy := d.word y
  rw [h.1] at hy
  exact hy _ hz

variable [Fintype A] [DecidableEq A] [DecidableEq L]

/-- Exact positive normalization. Obtain it from the norm of the zero
column once both encodings and the full Fourier action are proved. -/
theorem class_scale (h : c.DualTo d) :
    amp (Fintype.card (Word I)) * c.norm * (Fintype.card c.shifts : ℂ) / d.norm =
      amp (Fintype.card A) := by
  let a : ℝ := (Real.sqrt (Fintype.card (Word I)))⁻¹ * (Real.sqrt (Nat.card c.shifts))⁻¹ *
    Fintype.card c.shifts / (Real.sqrt (Nat.card d.shifts))⁻¹
  let e : ℝ := (Real.sqrt (Fintype.card A))⁻¹
  have ha : (a : ℂ) = amp (Fintype.card (Word I)) * c.norm *
      (Fintype.card c.shifts : ℂ) / d.norm := by simp [a,amp,norm]
  have he : (e : ℂ) = amp (Fintype.card A) := by simp [e,amp]
  have h0 (y : A) : c.classFourier d y (c.classOf 0) = a := by
    simp [classFourier,zero_pairing h,ha]
  have hn := congrArg (fun T : Mat L => T (c.classOf 0) (c.classOf 0)) (c.classFourier_iso d h)
  have hsq : (a : ℂ) * a * (Fintype.card A : ℂ) = 1 := by
    simpa only [Matrix.mul_apply,conjTranspose_apply,h0,Complex.star_def,Complex.conj_ofReal,
      Matrix.one_apply,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] using hn
  have hp : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨d.classOf 0⟩
  have hu : (a : ℂ) * a = (e : ℂ) * e := by
    rw [he]
    exact mul_right_cancel₀ (show (Fintype.card A : ℂ) ≠ 0 by exact_mod_cast hp.ne')
      (hsq.trans (amp_norm hp).symm)
  have h' : a^2 = e^2 := by
    rw [sq,sq]
    exact_mod_cast hu
  have ht : a = e := (sq_eq_sq₀ (by unfold a; positivity) (by unfold e; positivity)).mp h'
  rw [← ha, ← he,ht]

theorem class_entry (h : c.DualTo d) (x : L) (y : A) :
    c.classFourier d y x = amp (Fintype.card A) * sgn (pair (d.rep y) (c.rep x)) := by
  rw [classFourier,of_apply,class_scale h]

end CSS

theorem swap_phase [Fintype I] [DecidableEq I] (v : Word I) :
    fourier I * pauli (0,v) = pauli (v,0) * fourier I := by
  rw [fourier_pauli]
  simp

namespace Checks
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {c : CSS I L} {d : CSS I A} (M : Checks c J K)

omit [Fintype K] [DecidableEq K] in
theorem corrected_plus [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]
    (dual : c.DualTo d) {answer : Word J → Word I} {bad radius U X Y : ℕ}
    (ok : Check.Reliable M.bit answer bad radius U X Y)
    (a : Word I) (err : Word J) (hd : weight err ≤ bad) :
    ∃ u : Word I, weight u ≤ U * weight err ∧ ∀ y,
      (pauli (answer (M.bit a + err),0) * Check.observe M.bit (M.bit a) * fourier I) y 0 =
        (CSS.dualChecks dual M).preparationFactor *
          ∑ l, (pauli (u,0) * c.encode) y l * amp (Fintype.card L) := by
  obtain ⟨u,hu,he⟩ := (CSS.dualChecks dual M).corrected_zero ok a err hd
  let v := answer (M.bit a + err)
  let s := M.bit a
  let a₀ := (CSS.dualChecks dual M).preparationFactor
  have h (x : Word I) :
      (pauli (0,v) * Check.observePhase M.bit s) x 0 =
        a₀ * (pauli (0,u) * d.encode) x (d.classOf 0) := by
    rw [pauli_apply (0,u),add_zero,← mul_assoc]
    exact he x
  have hv : pauli (v,0) * Check.observe M.bit s * fourier I =
      fourier I * (pauli (0,v) * Check.observePhase M.bit s) := by
    rw [← Matrix.mul_assoc (fourier I),swap_phase,Check.observePhase,
      Matrix.mul_assoc,Matrix.mul_assoc (pauli (v,0)), ← Matrix.mul_assoc (fourier I),
      fourier_sq,Matrix.one_mul]
  refine ⟨u,hu,fun y => ?_⟩
  calc
    _ = a₀ * (fourier I * (pauli (0,u) * d.encode)) y (d.classOf 0) := by
      change (pauli (v,0) * Check.observe M.bit s * fourier I) y 0 = _
      rw [hv,Matrix.mul_apply]
      conv_rhs => rw [Matrix.mul_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [h,mul_left_comm]
    _ = _ := by
      rw [← Matrix.mul_assoc,swap_phase,Matrix.mul_assoc,
        d.fourier_classes c dual.symm, ← Matrix.mul_assoc,Matrix.mul_apply]
      simp only [CSS.class_entry dual.symm,CSS.zero_pairing dual.symm,sgn_zero,mul_one]
      rfl

omit [Fintype J] [DecidableEq J] [DecidableEq K] in
theorem read_phase [Fintype A] [DecidableEq A] (dual : c.DualTo d)
    {trial : Word K → Word I} {D Cs r radius : ℕ}
    (hs : Check.Small M.phase trial radius Cs) (spread : Check.Spread M.phase D)
    (dist : c.Corrects r) (p : Error I)
    (h1 : weight p.2 ≤ radius) (h2 : (1+Cs*D)*weight p.2 ≤ 2*r)
    (b : Word I) (l : L) :
    (fourier I * (pauli p * c.encode)) b l =
      if b + p.2 ∈ d.words then
        sgn (pair p.2 p.1) * (sgn (pair p.1 (b+p.2)) * d.norm *
          c.classFourier d ((CSS.dualChecks dual M).readLabel trial b) l)
      else 0 := by
  have ht := (CSS.dualChecks dual M).read_bra hs spread (dual.distance dist) p.swap h1 h2 b
  rw [← Matrix.mul_assoc,fourier_pauli,Matrix.smul_mul,Matrix.mul_assoc,
    c.fourier_classes d dual, ← Matrix.mul_assoc, Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  by_cases h : b + p.2 ∈ d.words <;> simp [ht,h,ite_mul]

end Checks

/-! ## Binary shears, their transpose and support propagation

The literal additions used below act both on data with a check target
and on two live ports. Fourier conversion gives the reverse map. The
same identities hold if the shear has a different circuit realization.
-/

def addPair (f : Word I → Word J) : Equiv.Perm (Word I × Word J) where
  toFun x := (x.1,x.2 + f x.1)
  invFun x := (x.1,x.2 + f x.1)
  left_inv _ := Prod.ext rfl (add_twice _ _)
  right_inv _ := Prod.ext rfl (add_twice _ _)

def reversePair (f : Word J → Word I) : Equiv.Perm (Word I × Word J) where
  toFun x := (x.1 + f x.2,x.2)
  invFun x := (x.1 + f x.2,x.2)
  left_inv _ := Prod.ext (add_twice _ _) rfl
  right_inv _ := Prod.ext (add_twice _ _) rfl

section Shears
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def shear (f : Word I → Word J) := wire (addPair f)
def reverseShear (f : Word J → Word I) := wire (reversePair f)

theorem shear_iso (f : Word I → Word J) : (shear f)ᴴ * shear f = 1 :=
  wire_isometry (addPair f).injective

theorem shear_fourier (M : Check I J) :
    (fourier I ⊗ₖ fourier J) * shear M =
      reverseShear (Check.trans M) * (fourier I ⊗ₖ fourier J) := by
  ext ⟨y,w⟩ ⟨x,z⟩
  rw [shear,reverseShear,wire_mul_entry,wire_left]
  simp only [kronecker_apply,fourier,of_apply,addPair,reversePair,Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk,pair_add,add_pair,Check.paired,sgn_add]
  ring

/-- Conjugating through all gates of an addition, with both inputs live. -/
theorem shear_pauli (M : Check I J) (p : Error I) (q : Error J) :
    shear M * (pauli p ⊗ₖ pauli q) =
    (pauli (p.1,p.2 + Check.trans M q.2) ⊗ₖ pauli (q.1 + M p.1,q.2)) * shear M := by
  ext ⟨y,b⟩ ⟨x,a⟩
  rw [shear,wire_left,wire_mul_entry]
  change pauli p y x * pauli q (b + M y) a =
    pauli (p.1,p.2 + Check.trans M q.2) y x * pauli (q.1 + M p.1,q.2) b (a + M x)
  by_cases h : x = y + p.1
  · subst x
    have e : a + M (y+p.1) = b + (q.1 + M p.1) ↔ a = b + M y + q.1 := by
      rw [map_add, ← add_assoc, ← add_assoc b, add_left_inj,← add_left_inj (a := M y),
        add_twice,add_right_comm b q.1]
    simp only [pauli,of_apply, ite_true,e]
    split
    · rw [add_pair,Check.paired,pair_add q.2 a,sgn_add,sgn_add]
      have ht : sgn (pair q.2 (M (y + p.1))) * sgn (pair q.2 (M (y+p.1))) = 1 := by
        rw [← sgn_add,CharTwo.add_self_eq_zero,sgn_zero]
      linear_combination -sgn (pair p.2 (y+p.1)) * sgn (pair q.2 a) * ht
    · simp
  simp [pauli,h]

omit [DecidableEq J] in
theorem shear_weight (M : Check I J) (p : Error I) (q : Error J) {D : ℕ}
    (hr : Check.Spread (Check.trans M) D) (hc : Check.Spread M D) :
    wt (p.1,p.2 + Check.trans M q.2) + wt (q.1 + M p.1,q.2) ≤
      (1+D) * (wt p + wt q) := by
  have hx : wt (p.1,p.2 + Check.trans M q.2) ≤ wt p + D * wt q := by
    have h := wt_add p (0,Check.trans M q.2)
    have he : wt (0,Check.trans M q.2) = weight (Check.trans M q.2) := by simp [weight,wt,sites]
    rw [he] at h
    have hv := h.trans (Nat.add_le_add_left
      ((hr q.2).trans (Nat.mul_le_mul_left D (wt_parts q).2)) _)
    change wt (p.1 + 0,p.2 + Check.trans M q.2) ≤ _ at hv
    simpa only [add_zero] using hv
  have hz : wt (q.1 + M p.1,q.2) ≤ wt q + D * wt p := by
    have h := wt_add q (M p.1,0)
    have he : wt (M p.1,0) = weight (M p.1) := by simp [weight,wt,sites]
    rw [he] at h
    have hv := h.trans (Nat.add_le_add_left
      ((hc p.1).trans (Nat.mul_le_mul_left D (wt_parts p).1)) _)
    change wt (q.1 + M p.1,q.2 + 0) ≤ _ at hv
    simpa only [add_zero] using hv
  exact (Nat.add_le_add hx hz).trans (le_of_eq (by ring))

end Shears

/-! ## Actual check ancillas and contraction of a fine record

The same addition extracts a computational parity into zero targets,
or in reverse uses plus controls followed by Fourier conversion. Read
values are explicit. Extra phases remain inside the Kraus amplitude.
-/

def attach (A : Type) [DecidableEq A] [DecidableEq B] (b : B) : Op (A × B) A :=
  wire fun x => (x,b)

theorem attach_contract [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (T : Op (A × B) C) (b : B) (i : A) (x : C) :
    ((attach A b)ᴴ * T) i x = T (i,b) x := by
  simp [attach,wire,Matrix.mul_apply,apply_ite (starRingEnd ℂ),ite_mul]

theorem attach_comm [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (T : Mat A) (b : B) :
    (T ⊗ₖ (1 : Mat B)) * attach A b = attach A b * T := by
  ext ⟨i,j⟩ x
  rw [attach,wire_mul_entry]
  by_cases h : j = b <;> simp [wire,Matrix.mul_apply,h,ite_mul]

section Extraction
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def ancillaX (M : Check I J) :=
  ((1 : Mat (Word I)) ⊗ₖ fourier J) *
    (reverseShear (Check.trans M) * ((1 : Mat (Word I)) ⊗ₖ fourier J))

theorem ancillaX_eq (M : Check I J) :
    ancillaX M = (fourier I ⊗ₖ (1 : Mat (Word J))) *
      (shear M * (fourier I ⊗ₖ (1 : Mat (Word J)))) := by
  have h := shear_fourier M
  have h1 : (fourier I ⊗ₖ fourier J) * (fourier I ⊗ₖ (1 : Mat (Word J))) =
      ((1 : Mat (Word I)) ⊗ₖ fourier J) := by
    rw [← mul_kronecker_mul,fourier_sq,Matrix.mul_one]
  have h2 : ((1 : Mat (Word I)) ⊗ₖ fourier J) * (fourier I ⊗ₖ fourier J) =
      (fourier I ⊗ₖ (1 : Mat (Word J))) := by
    rw [← mul_kronecker_mul,fourier_sq,Matrix.one_mul]
  rw [ancillaX, ← h2, Matrix.mul_assoc, ← Matrix.mul_assoc (fourier I ⊗ₖ fourier J), h,
    Matrix.mul_assoc (reverseShear _),h2,h1]

theorem computational_probe (M : Check I J) (s : Word J) :
    (attach (Word I) s)ᴴ * (shear M * attach (Word I) (0 : Word J)) = Check.observe M s := by
  ext y x
  rw [attach_contract,attach,wire_mul_entry, shear]
  by_cases he : y = x
  · subst x
    simp [wire,addPair,Check.observe,record,eq_comm]
  simp [wire,addPair,Check.observe,record,he]

theorem phase_probe (M : Check I J) (s : Word J) :
    (attach (Word I) s)ᴴ * (ancillaX M * attach (Word I) (0 : Word J)) =
      Check.observePhase M s := by
  have he : (attach (Word I) s)ᴴ * (fourier I ⊗ₖ (1 : Mat (Word J))) =
      fourier I * (attach (Word I) s)ᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,fourier_adjoint]
      using congrArg Matrix.conjTranspose (attach_comm (fourier I) s)
  rw [ancillaX_eq,Matrix.mul_assoc,Matrix.mul_assoc (shear M),attach_comm,
    ← Matrix.mul_assoc (attach (Word I) s)ᴴ,he,Matrix.mul_assoc,← Matrix.mul_assoc (shear M),
    ← Matrix.mul_assoc (attach (Word I) s)ᴴ,computational_probe, Check.observePhase]

/-- Ancillas are contracted at the observed value. A retained measured
copy can equivalently be kept using ket on the output. -/
def probe (U : Mat (Word I × Word J)) (data : Error I) (aux : Error J) (s : Word J) :
    Mat (Word I) :=
  (attach (Word I) s)ᴴ * ((pauli data ⊗ₖ pauli aux) *
    (U * attach (Word I) (0 : Word J)))

theorem probe_error (U : Mat (Word I × Word J)) (data : Error I) (aux : Error J) (s : Word J) :
    probe U data aux s = sgn (pair aux.2 (s+aux.1)) •
      (pauli data * ((attach (Word I) (s+aux.1))ᴴ * (U * attach (Word I) (0 : Word J)))) := by
  ext y x
  rw [probe,attach_contract, Matrix.smul_apply,smul_eq_mul,pauli_apply,attach_contract,
    Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [kronecker_apply,pauli,of_apply,ite_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  ring

end Extraction

/-- One term in the expansion of both probes and the correction.
The first data residual is present during the second probe. -/
structure RecoveryFault (I J K : Type) where
  first : Error I
  zMeter : Error J
  second : Error I
  xMeter : Error K
  final : Error I

namespace RecoveryFault
variable [Fintype I] [Fintype J] [Fintype K] {c : CSS I L}
  (M : Checks c J K) (f : RecoveryFault I J K)

def charge : ℕ := wt f.first + wt f.zMeter + wt f.second + wt f.xMeter + wt f.final

def data : Error I := f.final + (f.second + f.first)

def noise : Word J × Word K := (f.zMeter.1, M.phase f.first.2 + f.xMeter.1)

theorem data_bound : wt f.data ≤ f.charge := by
  have h := wt_add f.final (f.second + f.first)
  have t := wt_add f.second f.first
  unfold charge data
  omega

theorem noise_bound {D : ℕ} (h : Check.Spread M.phase D) :
    Checks.faults (f.noise M) ≤ (1+D) * f.charge := by
  have hp := (wt_parts f.zMeter).1
  have hq := (wt_parts f.xMeter).1
  have he : weight f.first.2 ≤ f.charge :=
    (wt_parts _).2.trans (by unfold charge; omega)
  have hw := (weight_add (M.phase f.first.2) f.xMeter.1).trans
    (Nat.add_le_add ((h _).trans (Nat.mul_le_mul_left D he)) hq)
  rw [add_mul,one_mul]
  simp only [Checks.faults,noise]
  have hd : wt f.zMeter + wt f.xMeter ≤ f.charge := by unfold charge; omega
  omega

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

def actual (ax : Word J → Word I) (az : Word K → Word I) (s : Word J × Word K) :
    Mat (Word I) :=
  pauli f.final * (pauli (ax s.1,az s.2) * (probe (ancillaX M.phase) f.second f.xMeter s.2 *
    probe (shear M.bit) f.first f.zMeter s.1))

/-- At a fixed fine record, recover the actual noisy report used by the
controller. False reports yield the zero map on this term. -/
theorem path (ax : Word J → Word I) (az : Word K → Word I) (p : Error I)
    (s : Word J × Word K) :
    ∃ t : ℂ, f.actual M ax az s * (pauli p * c.encode) =
      t • (pauli (f.data + (M.correction ax az p (f.noise M) + p)) * c.encode) := by
  rw [actual, Matrix.mul_assoc, Matrix.mul_assoc (pauli (ax _,az _)), Matrix.mul_assoc (probe _ _ _ s.2),
    probe_error (shear M.bit), computational_probe, Matrix.smul_mul,Matrix.mul_assoc (pauli f.first),
    M.bit_extract]
  split
  case isFalse => exact ⟨0,by simp⟩
  rename_i hx
  have hx' : s.1 = M.bit p.1 + f.zMeter.1 := by rw [hx,add_twice]
  rw [← Matrix.mul_assoc (pauli f.first),pauli_mul,Matrix.smul_mul,
    Matrix.mul_smul (probe _ _ f.xMeter _), Matrix.mul_smul (probe _ _ f.xMeter _),
    probe_error (ancillaX M.phase),phase_probe,Matrix.smul_mul,Matrix.mul_assoc (pauli f.second),
    M.phase_extract]
  split
  case isFalse => exact ⟨0,by simp⟩
  rename_i hz
  have hz' : s.2 = M.phase p.2 + (M.phase f.first.2 + f.xMeter.1) := by
    rw [Prod.snd_add,map_add,add_comm (M.phase f.first.2)] at hz
    rw [← add_assoc,hz,add_twice]
  have he : (ax s.1,az s.2) = M.correction ax az p (f.noise M) := by
    rw [hx',hz']
    rfl
  let q := M.correction ax az p (f.noise M)
  have e : f.final + (q + (f.second + (f.first+p))) = f.data + (q+p) := by
    unfold data
    rw [add_left_comm q,add_left_comm q f.first,add_assoc f.final,add_assoc f.second]
  rw [he]
  simp only [Matrix.mul_smul,← Matrix.mul_assoc (pauli f.second) (pauli _),
    pauli_mul, Matrix.smul_mul, ← Matrix.mul_assoc (pauli _) (pauli _), smul_smul]
  rw [show f.final + (M.correction ax az p (f.noise M) + (f.second + (f.first+p))) = _ from e]
  exact ⟨_,rfl⟩

variable [Fintype L] [DecidableEq L]
  {ax : Word J → Word I} {az : Word K → Word I} {bad radius U X Y D r : ℕ}

/-- The physical map on every expanded path through the two checks.
The residual weight is independent of the entrance weight under the
displayed margins. A zero term is included in the same bound. -/
theorem fresh_exit (hx : Check.Reliable M.bit ax bad radius U X Y)
    (hz : Check.Reliable M.phase az bad radius U X Y)
    (spread : Check.Spread M.phase D) (dist : c.Corrects r)
    (p : Error I) (s : Word J × Word K)
    (hm : (1+D)*f.charge ≤ bad)
    (hs : wt p + U*((1+D)*f.charge) ≤ radius)
    (hc : (1+2*X)*wt p + (Y+U)*((1+D)*f.charge) ≤ 2*r) :
    ∃ q : Error I, wt q ≤ (1+U*(1+D))*f.charge ∧
      ∃ a : ℂ, f.actual M ax az s * (pauli p * c.encode) = a • (pauli q * c.encode) := by
  have hd := f.noise_bound M spread
  obtain ⟨t,he⟩ := f.path M ax az p s
  obtain ⟨res,q,z,hw,_,hf,hq⟩ := M.refresh hx hz dist p f.data (f.noise M) (hd.trans hm)
  have hi := hq ((Nat.add_le_add_left (Nat.mul_le_mul_left U hd) _).trans hs)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left (Y+U) hd) _).trans hc)
  refine ⟨res, hw.trans ?_,t * sgn z, ?_⟩
  · rw [add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add f.data_bound (Nat.mul_le_mul_left U hd)
  · rw [he,hf,hi,Matrix.mul_one,smul_smul]

end RecoveryFault

theorem tensor_ket [Fintype P] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (U : Op Q P) (W : Op E D) (J : Op P A) (d : D) :
    (U ⊗ₖ W) * ket J d = ∑ e, W e d • ket (U * J) e := by
  ext ⟨q,e⟩ x
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    ket,of_apply,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    kronecker_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Promote expanded *operator* identities to (1.2) at a common report,
before taking a density operator. The memory matrices need not commute
or factor over sites or time steps. -/
theorem CSS.coherent [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    [Fintype B] [Fintype Z] (c : CSS I A) (d : CSS J B) {w r : ℕ}
    (dist : d.Corrects r) (V : Op B A) (T : Z → Op (Word J) (Word I)) (W : Z → Op E D)
    (terms : ∀ i p, wt p ≤ w →
        ∃ q : Error J, wt q ≤ r ∧ ∃ a : ℂ, T i * (pauli p * c.encode) =
          a • (pauli q * d.encode * V)) :
    Termwise (carry D (c.embedding w)) (carry E (d.embedding r)) V
      (∑ i, T i ⊗ₖ W i) := by
  rintro ⟨s,e⟩
  rw [fibre_mul,carry_fibre,c.column,Matrix.sum_mul]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨q,hq,a,ht⟩ := terms i (c.leader s.val) s.property
  obtain ⟨v,hv⟩ := d.translates dist hq
  rw [tensor_ket,ht,hv,Matrix.smul_mul]
  apply Submodule.sum_mem
  intro y _
  apply Submodule.smul_mem
  have he : ket (a • (sgn v • (fibre (d.embedding r) (d.label hq) * V))) y =
      (a * sgn v) • (fibre (carry E (d.embedding r)) (d.label hq,y) * V) := by
    rw [carry_fibre,← ket_mul,smul_smul]
    ext ⟨u,e'⟩ x
    simp [ket,mul_ite]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(d.label hq,y),rfl⟩)

/-- Actual two-probe recovery on a fixed report for a coherent fault
expansion. All summands use the same controller, CSS presentation and
report. The next radius depends only on the bound on the fresh terms. -/
theorem refresh [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] [Fintype Z]
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {c : CSS I L} (M : Checks c J K)
    {ax : Word J → Word I} {az : Word K → Word I} {bad radius U X Y deg w f r : ℕ}
    (hx : Check.Reliable M.bit ax bad radius U X Y)
    (hz : Check.Reliable M.phase az bad radius U X Y)
    (spread : Check.Spread M.phase deg) (dist : c.Corrects r)
    (s : Word J × Word K) (terms : Z → RecoveryFault I J K) (W : Z → Op E D)
    (fresh : ∀ i, (terms i).charge ≤ f)
    (hm : (1+deg)*f ≤ bad) (hs : w + U*((1+deg)*f) ≤ radius)
    (hc : (1+2*X)*w + (Y+U)*((1+deg)*f) ≤ 2*r)
    (exit : (1+U*(1+deg))*f ≤ r) :
    Termwise (carry D (c.embedding w)) (carry E (c.embedding ((1+U*(1+deg))*f)))
      (1 : Mat L) (∑ i, (terms i).actual M ax az s ⊗ₖ W i) := by
  apply c.coherent c (dist.mono exit) (1 : Mat L) (fun i => (terms i).actual M ax az s) W
  intro i p hp
  have h := Nat.mul_le_mul_left (1+deg) (fresh i)
  obtain ⟨q,hq,a,ha⟩ := (terms i).fresh_exit M hx hz spread dist p s
    (h.trans hm)
    ((Nat.add_le_add hp (Nat.mul_le_mul_left _ h)).trans hs)
    ((Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ h)).trans hc)
  exact ⟨q,hq.trans (Nat.mul_le_mul_left _ (fresh i)),a,by rw [Matrix.mul_one,ha]⟩

/-! ## The physical equation calculus, Core §3

Every map below acts on the whole stated domain. The witness equation
M x = N y can encode several simultaneous equations with one common y.
Neither of the two maps has to be injective.
-/

namespace CSS
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (c : CSS I A) (d : CSS J B)

theorem full_shear (M : Check I J)
    (hw : ∀ x ∈ c.words, M x ∈ d.words) (hs : ∀ x ∈ c.shifts, M x ∈ d.shifts) :
    shear M * (c.encode ⊗ₖ d.encode) =
      (c.encode ⊗ₖ d.encode) * wire (fun v : A × B =>
        (v.1, d.addLabel (M (c.rep v.1)) v.2)) := by
  ext ⟨x,y⟩ ⟨a,b⟩
  rw [shear,wire_left,wire_mul_entry]
  change c.encode x a * d.encode (y + M x) b =
    c.encode x a * d.encode y (d.addLabel (M (c.rep a)) b)
  by_cases hx : x + c.rep a ∈ c.shifts
  · have hu := hs _ hx
    rw [map_add] at hu
    have hv := d.rep_class (d.words.add_mem (hw _ (c.word a)) (d.word b))
    let l := d.addLabel (M (c.rep a)) b
    have ht : (y + M x + d.rep b) + (y + d.rep l) ∈ d.shifts := by
      rw [add_assoc y,add_add_add_comm,twiceWord,zero_add]
      have he : M x + d.rep b + d.rep l =
          (M x + M (c.rep a)) + (M (c.rep a) + d.rep b + d.rep l) := by
        rw [add_assoc (M (c.rep a)),← add_assoc,add_twice,add_assoc]
      rw [he]
      exact d.shifts.add_mem hu hv
    apply congrArg (c.encode x a * ·)
    simp only [encode,of_apply,d.same_shift ht,l]
  simp [encode,hx]

/-- A sign or other diagonal operation must have the claimed value
on every actual representative of each class. -/
theorem descends (f : Word I → ℂ) (g : A → ℂ)
    (h : ∀ x a, x + c.rep a ∈ c.shifts → f x = g a) :
    Matrix.diagonal f * c.encode = c.encode * Matrix.diagonal g := by
  ext x a
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h' : x + c.rep a ∈ c.shifts
  · rw [h x a h',mul_comm]
  simp [encode,h']

end CSS

namespace Equation

def image (M : Check I K) (N : Check J K) : Submodule Bit (Word I) :=
  (LinearMap.range N).comap M

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] (M : Check I K) (N : Check J K)

omit [DecidableEq K] in
/-- Dual description of the projected system. The result is membership
in a projected space, not a requirement that the entire dual output vanish. -/
theorem annihilator_image :
    perp (image M N) = (LinearMap.ker (Check.trans N)).map (Check.trans M) := by
  have he : perp ((LinearMap.ker (Check.trans N)).map (Check.trans M)) = image M N := by
    ext x
    change kills _ x ↔ M x ∈ LinearMap.range N
    rw [← annihilator]
    constructor
    · intro h z hz
      have hk : z ∈ LinearMap.ker (Check.trans N) := by rw [Check.ker_trans]; exact hz
      rw [← Check.paired,pair_comm]
      exact h _ ⟨z,hk,rfl⟩
    · intro h y hy
      obtain ⟨z,hz,rfl⟩ := hy
      rw [pair_comm,Check.paired]
      apply h
      rw [Check.ker_trans] at hz
      exact hz
  rw [← he,perp_perp]

def pull (z : Word J) : Word I := Check.trans M (Check.lift (Check.trans N) z)

/-- Fourier read of the entire auxiliary variable, followed by the
character of an extension on the visible register. No fibre choice
or index is shared with a different system of equations. -/
theorem project (z : Word J) (x : Word I) :
    sgn (pair (pull M N z) x) * (∑ y : Word J,
      if N y = M x then fourier J z y else 0) =
        if x ∈ image M N ∧ z ∈ perp (LinearMap.ker N) then
          amp (Fintype.card (Word J)) * Fintype.card (LinearMap.ker N) else 0 := by
  have hs : (∑ y : Word J, if N y = M x then fourier J z y else 0) =
      amp (Fintype.card (Word J)) *
      (∑ y, if N y = M x then sgn (pair z y) else 0) := by
    simp only [fourier,of_apply,Finset.mul_sum,mul_ite,mul_zero]
  rw [hs, Check.fibre_character]
  by_cases h : M x ∈ LinearMap.range N ∧ kills (LinearMap.ker N) z
  · have hz : z ∈ LinearMap.range (Check.trans N) := by rw [Check.range_trans]; exact h.2
    have hp : pair (pull M N z) x = pair z (Check.lift N (M x)) := by
      rw [pull,Check.paired]
      have ha := Check.paired N (Check.lift (Check.trans N) z) (Check.lift N (M x))
      rwa [Check.lift_eq _ hz, Check.lift_eq _ h.1, eq_comm] at ha
    rw [ite_eq_left h, ite_eq_left (show x ∈ image M N ∧ z ∈ perp (LinearMap.ker N) from h),hp]
    rw [← mul_assoc, mul_comm (sgn _),mul_assoc, mul_left_comm _ _ (sgn _)]
    ring_nf
    simp [sq, ← sgn_add,CharTwo.add_self_eq_zero]
  rw [ite_eq_right h,ite_eq_right (show ¬(x ∈ image M N ∧ z ∈ perp (LinearMap.ker N)) from h),
    mul_zero,mul_zero]

end Equation

namespace Equation
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Put a joint ket on the first and third factors, retaining the input
in the middle. g is the entire ket, with its normalization. -/
def join (g : Word I → Word J → ℂ) : Op (Word I × Word I × Word J) (Word I) :=
  Matrix.of fun p x => (1 : Mat (Word I)) p.2.1 x * g p.1 p.2.2

def couple : Equiv.Perm (Word I × Word I × Word J) where
  toFun p := (p.1+p.2.1,p.2)
  invFun p := (p.1+p.2.1,p.2)
  left_inv _ := Prod.ext (add_twice _ _) rfl
  right_inv _ := Prod.ext (add_twice _ _) rfl

def shift (b : Word J) : Equiv.Perm (Word I × Word J) where
  toFun p := (p.1,p.2+b)
  invFun p := (p.1,p.2+b)
  left_inv _ := Prod.ext rfl (add_twice _ _)
  right_inv _ := Prod.ext rfl (add_twice _ _)

/-- The graph procedure uses the actual measured first component b.
The second component is translated by a preselected lift of b. -/
def branch (g : Word I → Word J → ℂ) (b : Word I) (u : Word J) :
    Op (Word I × Word J) (Word I) :=
  wire (shift u) * (read (Word I × Word J) b * (wire couple * join g))

theorem branch_entry (g : Word I → Word J → ℂ) (b : Word I) (u : Word J)
    (x y : Word I) (z : Word J) :
    branch g b u (y,z) x = (1 : Mat (Word I)) y x * g (b+y) (z+u) := by
  rw [branch,wire_left,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [read,of_apply,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change (∑ t : Word I × Word J, (1 : Mat (Word I × Word J)) (y,z+u) t *
    (wire (couple (I := I) (J := J)) * join g) (b,t) x) = _
  rw [show (∑ t : Word I × Word J, (1 : Mat (Word I × Word J)) (y,z+u) t *
    (wire (couple (I := I) (J := J)) * join g) (b,t) x) = (wire (couple (I := I) (J := J)) * join g) (b,y,z+u) x by
      simp [Matrix.one_apply,ite_mul],wire_left]
  rfl

variable [Fintype K]

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] in
/-- Joint relation, permitting many lifts or a singular linear map.
A scalar common to the whole ket is retained without division. -/
theorem relation_values (M : Check I K) (N : Check J K) (b x : Word I) (u z : Word J)
    (hu : N u = M b) : N (z+u) = M (b+x) ↔ N z = M x := by
  rw [map_add,hu,map_add,add_comm (M b),add_left_inj]

theorem relation (M : Check I K) (N : Check J K) (a : ℂ)
    (b : Word I) (u : Word J) (hu : N u = M b) (x y : Word I) (z : Word J) :
    branch (fun v w => if N w = M v then a else 0) b u (y,z) x =
      (1 : Mat (Word I)) y x * (if N z = M x then a else 0) := by
  rw [branch_entry]
  by_cases h : y = x
  · subst x
    simp only [relation_values M N _ _ _ _ hu]
  simp [h]

/-- The graph ket has exactly one term per input. The branch creates a
completed label even when M has a kernel. -/
theorem graph (M : Check I J) (b : Word I) :
    branch (fun t y => if y = M t then amp (Fintype.card (Word I)) else 0) b (M b) =
      amp (Fintype.card (Word I)) • wire (fun x => (x,M x)) := by
  ext ⟨y,z⟩ x
  rw [branch_entry,Matrix.smul_apply,smul_eq_mul, map_add,add_comm (M b)]
  by_cases e : y = x <;> simp [Matrix.one_apply,wire,e]

end Equation

section Erase
variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Erase the exact temporary word f x by a Fourier read. corr must
pull back the measured character from that very word, including all
invisible kernel coordinates. The retained map may have a live target. -/
theorem erase_label (f : B → Word I) (g : B → A) (z : Word I) (corr : A → Bit)
    (hc : ∀ x, corr (g x) = pair z (f x)) :
    (Matrix.diagonal fun y => sgn (corr y)) * (read A z *
      ((fourier I ⊗ₖ (1 : Mat A)) * wire (fun x => (f x,g x)))) =
      amp (Fintype.card (Word I)) • wire g := by
  ext a x
  rw [Matrix.diagonal_mul,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.smul_apply,smul_eq_mul]
  simp only [read,of_apply,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,wire_mul_entry,kronecker_apply]
  by_cases he : a = g x
  · subst a
    simp [Matrix.one_apply,ite_mul,wire,fourier,hc]
    rw [mul_left_comm, ← sgn_add,CharTwo.add_self_eq_zero,sgn_zero,mul_one]
  simp [Matrix.one_apply,ite_mul,wire,he]

end Erase

/-- The unknown input and the old target both survive. The only
amplitude of the refined branch is from the two free measurements. -/
theorem graph_shear [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Check I J) (z : Word J) :
    (Matrix.diagonal fun v : Word I × Word J => sgn (pair (Check.trans M z) v.1)) *
      (read (Word I × Word J) z *
        ((fourier J ⊗ₖ (1 : Mat (Word I × Word J))) *
          wire (fun v : Word I × Word J => (M v.1,(v.1,v.2+M v.1))))) =
      amp (Fintype.card (Word J)) • shear M :=
  erase_label (fun v => M v.1) (addPair M) z
    (fun v => pair (Check.trans M z) v.1) (fun v => Check.paired M z v.1)

theorem wire_tensor [DecidableEq B] [DecidableEq C] (f : A → B) :
    wire f ⊗ₖ (1 : Mat C) = wire (fun p : A × C => (f p.1,p.2)) := by
  ext ⟨b,c⟩ ⟨x,y⟩
  by_cases h : b = f x <;> simp [wire,h,Matrix.one_apply]

namespace Equation
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- Read a whole system of linear equations on a uniform register.
Translate by any simultaneous solution for the reported syndrome. -/
theorem impose (M : Check I J) (b : Word J) (a : Word I) (ha : M a = b) (x : Word I) :
    (wire (Equiv.addRight a) * (Check.observe M b * fourier I)) x 0 =
      if M x = 0 then amp (Fintype.card (Word I)) else 0 := by
  rw [wire_left,Check.observe_apply]
  have he : (Equiv.addRight a).symm x = x+a :=
    (Equiv.symm_apply_eq _).mpr (add_twice x a).symm
  rw [he,map_add,ha]
  simp [fourier]

/-- A completed graph followed by an addition into an occupied target
and the Fourier erasure. Both measurement results are arbitrary. -/
theorem live (M : Check I J) (b : Word I) (z : Word J) :
    (Matrix.diagonal fun v : Word I × Word J => sgn (pair (Check.trans M z) v.1)) *
      (read (Word I × Word J) z *
       ((fourier J ⊗ₖ (1 : Mat (Word I × Word J))) *
        (wire (fun p : (Word I × Word J) × Word J => (p.1.2,p.1.1,p.2+p.1.2)) *
         (branch (fun t y => if y = M t then amp (Fintype.card (Word I)) else 0) b (M b)
             ⊗ₖ (1 : Mat (Word J)))))) =
        (amp (Fintype.card (Word I)) * amp (Fintype.card (Word J))) • shear M := by
  rw [graph,smul_kronecker,wire_tensor,Matrix.mul_smul,wire_mul,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_smul,← smul_smul]
  exact congrArg (amp (Fintype.card (Word I)) • ·) (graph_shear M z)

end Equation

namespace Equation
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

/-- A coherent operation on arbitrary data, controlled by the retained
input and an entire second lift. For each lift the first input stays
available for the correction. This form includes nonunitary branches. -/
def useLift (U : Word I → Word J → Op B A) (S : Op (Word I × Word J) (Word I))
    (z : Word J) (corr : Word I) : Op (Word I × B) (Word I × A) :=
  Matrix.of fun y x => sgn (pair corr y.1) *
    ∑ v, fourier J z v * (S (y.1,v) x.1 * U y.1 v y.2 x.2)

/-- Joint witnesses are drawn once. A joint operation which agrees on
each fibre can be followed by an erasure with its original character.
The formula includes the impossible Fourier records. -/
theorem fibre_live (M : Check I K) (N : Check J K) (surj : ∀ x, M x ∈ LinearMap.range N)
    (U : Word I → Word J → Op B A) (V : Word I → Op B A)
    (h : ∀ x y, N y = M x → U x y = V x)
    (b : Word I) (u z : Word J) (hu : N u = M b) (a : ℂ) :
    useLift U (branch (fun v w => if N w = M v then a else 0) b u) z (pull M N z) =
      (if z ∈ perp (LinearMap.ker N) then
        amp (Fintype.card (Word J)) * Fintype.card (LinearMap.ker N) * a else 0) •
        (Matrix.of fun y x => (1 : Mat (Word I)) y.1 x.1 * V x.1 y.2 x.2 :
           Op (Word I × B) (Word I × A)) := by
  ext ⟨y,i⟩ ⟨x,j⟩
  simp only [useLift,of_apply,relation M N a b u hu,Matrix.smul_apply,smul_eq_mul]
  by_cases e : y = x
  · subst y
    have hx : x ∈ image M N := surj x
    have hc := project M N z x
    simp only [hx,true_and] at hc
    have hsum : (∑ v, fourier J z v *
        ((1 : Mat (Word I)) x x * (if N v = M x then a else 0) * U x v i j)) =
        (∑ v, if N v = M x then fourier J z v else 0) * (a * V x i j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : N v = M x
      · simp [hv,h x v hv]
      simp [hv]
    rw [hsum,← mul_assoc,hc]
    split <;> simp [mul_assoc]
  simp [e]

end Equation

/-! ## A complete disjoint layer as two partial transforms and one diagonal

Both CX and CCX targets are Fourier coordinates of the same intermediate
array. Single Hadamards enter on the input side only. No ordering of the
controlled operations is imposed on successive layers.
-/

namespace Grouped
variable [Fintype I] [DecidableEq I]

def Agree (S : Finset I) (y x : Word I) : Prop := ∀ i ∉ S, y i = x i

instance (S : Finset I) (x y : Word I) : Decidable (Agree S y x) := by
  unfold Agree
  infer_instance

def H (S : Finset I) : Mat (Word I) :=
  Matrix.of fun y x => if Agree S y x then
    rootHalf ^ S.card * sgn (∑ i ∈ S, y i * x i) else 0

@[simp] theorem H_empty : H (∅ : Finset I) = 1 := by
  ext y x
  simp [H, Agree, Matrix.one_apply, funext_iff]

theorem rootHalf_star : star rootHalf = rootHalf := by simp [rootHalf]

theorem H_adjoint (S : Finset I) : (H S)ᴴ = H S := by
  ext y x
  have h : Agree S x y ↔ Agree S y x := by simp only [Agree,eq_comm]
  simp only [conjTranspose_apply,H,of_apply,apply_ite star,star_zero,star_mul,
    star_pow,rootHalf_star,sgn_star,h,mul_comm]

theorem had_adjoint (i : I) : (hadK i)ᴴ = hadK i := by
  rw [hadK,conjTranspose_smul,rootHalf_star,conjTranspose_add,pauli_adjoint,pauli_adjoint]
  simp

theorem had_right (K : Op A (Word I)) (i : I) (a : A) (x : Word I) :
    (K * hadK i) a x = rootHalf * (K a (x + Pi.single i 1) + K a x * sgn (x i)) := by
  have h : ∀ z : Word I, x = z + Pi.single i 1 ↔ z = x + Pi.single i 1 := by
    intro z
    constructor <;> intro e <;> rw [e,add_twice]
  have hp : pair (Pi.single i 1) x = x i := by rw [pair_comm,pair_single]
  rw [hadK,Matrix.mul_smul,Matrix.mul_add,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
  simp [Matrix.mul_apply,pauli,h,hp,mul_ite]


theorem H_insert {S : Finset I} {i : I} (hi : i ∉ S) : H (insert i S) = H S * hadK i := by
  ext y x
  have test (b : Bit) : Agree S y (x + Pi.single i b) ↔
      Agree (insert i S) y x ∧ y i = x i + b := by
    constructor
    · intro h
      refine ⟨fun j hj => ?_,by simpa using h i hi⟩
      simp only [Finset.mem_insert,not_or] at hj
      simpa [hj.1] using h j hj.2
    rintro ⟨h,e⟩ j hj
    by_cases hji : j = i
    · simp [hji,e]
    simp [hji,h j (by simp [hji,hj])]
  have orig : Agree S y x ↔ Agree (insert i S) y x ∧ y i = x i := by
    simpa using test 0
  have hs : (∑ j ∈ S, y j * (x + Pi.single i 1 : Word I) j) = ∑ j ∈ S, y j * x j := by
    apply Finset.sum_congr rfl
    intro j hj
    have n : j ≠ i := by rintro rfl; contradiction
    simp [n]
  rw [had_right]
  simp only [H,of_apply,Finset.card_insert_of_notMem hi,Finset.sum_insert hi,
    sgn_add,test,orig,hs,pow_succ]
  by_cases ha : Agree (insert i S) y x
  · have bit : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
    generalize sgn (∑ j ∈ S, y j * x j) = t
    simp only [ha,true_and,ite_true]
    rcases bit (y i) with u | u <;> rcases bit (x i) with v | v <;>
      simp [u,v,show (1 : Bit) + 1 = 0 by decide] <;> ring
  simp [ha]

theorem H_prepend {S : Finset I} {i : I} (hi : i ∉ S) : H (insert i S) = hadK i * H S := by
  simpa only [H_adjoint,conjTranspose_mul,had_adjoint] using
    congrArg Matrix.conjTranspose (H_insert hi)

theorem H_sq (S : Finset I) : H S * H S = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    calc
      _ = (hadK i * H S) * (H S * hadK i) := congrArg₂ (· * ·) (H_prepend hi) (H_insert hi)
      _ = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (H S),ih,one_mul]
        simpa only [had_adjoint] using had_iso i

theorem H_all : H (Finset.univ : Finset I) = fourier I := by
  have hc : Fintype.card (Word I) = 2 ^ Fintype.card I := by
    simp [Word,Bit,ZMod.card]
  have hpow (n : ℕ) : Real.sqrt (2 ^ n) = (Real.sqrt 2)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_comm,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),ih,pow_succ,mul_comm]
  ext y x
  simp [H,Agree,fourier,hc,pair,rootHalf,amp,hpow]

theorem H_shift {S : Finset I} {i : I} (hi : i ∈ S) (b : Bit) (y x : Word I) :
    H S y (x + Pi.single i b) = sgn (y i * b) * H S y x := by
  have ha : Agree S y (x + Pi.single i b) ↔ Agree S y x := by
    unfold Agree
    exact forall_congr' fun j => forall_congr' fun hj => by
      have h : j ≠ i := fun e => hj (e.symm ▸ hi)
      simp [h]
  by_cases e : Agree S y x
  · simp [H,ha,e,Pi.single_apply,mul_ite,mul_add,Finset.sum_add_distrib,hi,sgn_add,mul_left_comm,mul_comm]
  simp [H,ha,e]

def target : Gate I → Finset I
  | .cx _ t _ | .ccx _ _ t .. => {t}
  | _ => ∅

def solo : Gate I → Finset I
  | .had i => {i}
  | _ => ∅

def light (f : Gate I → Finset I) (us : List (Gate I)) := us.foldr (fun u S => S ∪ f u) ∅

def phase : Gate I → Word I → ℂ
  | .had _, _ => 1
  | .rot k i, x => if x i = 0 then 1 else omegaPhase k
  | .cx i t _, x => sgn (x t * x i)
  | .ccx i j t .., x => sgn (x t * (x i * x j))

def ready (S : Finset I) (u : Gate I) := ∀ i ∈ u.onSites, i ∈ S ↔ i ∈ target u

theorem stage {S : Finset I} {u : Gate I} (h : ready S u) :
    H S * u.op = diagonal (phase u) * H (S ∪ solo u) := by
  cases u with
  | had i =>
    have hi : i ∉ S := fun hi => by simpa [target] using (h i (by simp [Gate.onSites])).mp hi
    rw [show diagonal (phase (.had i)) = 1 from diagonal_one]
    simp [solo,Gate.op,H_insert hi]
  | rot k i =>
    have hi : i ∉ S := fun hi => by simpa [target] using (h i (by simp [Gate.onSites])).mp hi
    ext y x
    simp only [solo,Finset.union_empty,Gate.op,rotK,mul_diagonal,diagonal_mul,phase]
    by_cases a : Agree S y x
    · rw [a i hi,mul_comm]
    simp [H,a]
  | cx i t ne =>
    have ht : t ∈ S := (h t (by simp [Gate.onSites])).mpr (by simp [target])
    have hi : i ∉ S := fun hi => by simpa [target,ne] using (h i (by simp [Gate.onSites])).mp hi
    ext y x
    simp only [solo,Finset.union_empty,Gate.op,wire_mul_entry,controller,diagonal_mul,phase,H_shift ht]
    by_cases a : Agree S y x
    · rw [a i hi]
    simp [H,a]
  | ccx i j t _ it jt =>
    have ht : t ∈ S := (h t (by simp [Gate.onSites])).mpr (by simp [target])
    have hi : i ∉ S := fun hi => by simpa [target,it] using (h i (by simp [Gate.onSites])).mp hi
    have hj : j ∉ S := fun hj => by simpa [target,jt] using (h j (by simp [Gate.onSites])).mp hj
    ext y x
    simp only [solo,Finset.union_empty,Gate.op,wire_mul_entry,controller,diagonal_mul,phase,H_shift ht]
    by_cases a : Agree S y x
    · rw [a i hi,a j hj]
    simp [H,a]

omit [Fintype I] in
theorem lit (f : Gate I → Finset I) (us : List (Gate I)) (i : I) :
    i ∈ light f us ↔ ∃ u ∈ us, i ∈ f u := by
  induction us with
  | nil => simp [light]
  | cons u us ih =>
    change i ∈ light f us ∪ f u ↔ _
    simp [ih, or_comm]

omit [Fintype I] in
theorem within (u : Gate I) : target u ⊆ u.onSites ∧ solo u ⊆ u.onSites := by
  cases u <;> simp [target,solo,Gate.onSites]

def chord (us : List (Gate I)) (x : Word I) : ℂ := (us.map fun u => phase u x).prod

theorem diagonalize (S : Finset I) (us : List (Gate I))
    (dis : us.Pairwise fun u v => Disjoint u.onSites v.onSites)
    (r : ∀ u ∈ us, ready S u) :
    H S * gatesOp us = diagonal (chord us) * H (S ∪ light solo us) := by
  induction us with
  | nil =>
    rw [show diagonal (chord ([] : List (Gate I))) = 1 from diagonal_one]
    simp [gatesOp,light]
  | cons u us ih =>
    obtain ⟨d,e⟩ := List.pairwise_cons.mp dis
    have a : ready (S ∪ light solo us) u := by
      intro i hi
      have off : i ∉ light solo us := by
        intro he
        obtain ⟨v,hv,hh⟩ := (lit _ _ _).mp he
        exact Finset.disjoint_left.mp (d v hv) hi ((within v).2 hh)
      simpa only [Finset.mem_union,off,or_false] using r u (List.mem_cons_self) i hi
    have hc : chord (u::us) = chord us * phase u := by
      funext x
      simp [chord,mul_comm]
    rw [gatesOp,← Matrix.mul_assoc,ih e (fun v hv => r v (List.mem_cons_of_mem _ hv)),
      Matrix.mul_assoc,stage a,← Matrix.mul_assoc,diagonal_mul_diagonal,hc]
    change _ = _ * H (S ∪ (light solo us ∪ solo u))
    rw [Finset.union_assoc]
    rfl

theorem grouped (us : List (Gate I)) (dis : us.Pairwise fun u v => Disjoint u.onSites v.onSites) :
    gatesOp us = H (light target us) * (diagonal (chord us) *
      H (light target us ∪ light solo us)) := by
  have r : ∀ u ∈ us, ready (light target us) u := by
    intro u hu i hi
    rw [lit]
    refine ⟨?_,fun ht => ⟨u,hu,ht⟩⟩
    rintro ⟨v,hv,ht⟩
    by_cases e : u = v
    · exact e.symm ▸ ht
    let : Std.Symm (fun a b : Gate I => Disjoint a.onSites b.onSites) := ⟨fun _ _ h => h.symm⟩
    have h := dis.forall hu hv e
    exact False.elim (Finset.disjoint_left.mp h hi ((within v).1 ht))
  rw [← diagonalize _ _ dis r,← Matrix.mul_assoc,H_sq,one_mul]


/-- A single coherent sign on two live labels. -/
def bilinear [Fintype J] [DecidableEq J] (M : Check I J) :=
  diagonal fun p : Word I × Word J => sgn (pair (M p.1) p.2)

theorem add_via_sign [Fintype J] [DecidableEq J] (M : Check I J) :
    ((1 : Mat (Word I)) ⊗ₖ fourier J) *
      (bilinear M * ((1 : Mat (Word I)) ⊗ₖ fourier J)) = shear M := by
  have h : ((1 : Mat (Word I)) ⊗ₖ fourier J) * shear M =
      bilinear M * ((1 : Mat (Word I)) ⊗ₖ fourier J) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    rw [shear,wire_mul_entry,bilinear,diagonal_mul]
    by_cases he : a = c
    · subst c
      simp [addPair,fourier,pair_add,sgn_add,pair_comm b (M a),mul_left_comm,mul_comm,mul_assoc]
    simp [addPair,he]
  rw [← h,← Matrix.mul_assoc,← mul_kronecker_mul,fourier_sq,one_mul,one_kronecker_one,one_mul]

def part (S : Finset I) : Check I I where
  toFun x := fun i => if i ∈ S then x i else 0
  map_add' x y := by ext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i ∈ S <;> simp [h]

omit [Fintype I] in
@[simp] theorem part_apply (S : Finset I) (x : Word I) (i : I) :
    part S x i = if i ∈ S then x i else 0 := rfl

theorem part_split (S : Finset I) (x : Word I) : part S x + part Sᶜ x = x := by
  ext i
  by_cases h : i ∈ S <;> simp [h]

theorem part_pair (S : Finset I) (x y : Word I) :
    pair (part S x) y = ∑ i ∈ S, x i * y i := by
  simp [pair,ite_mul]

theorem part_self (S : Finset I) (x y : Word I) :
    pair (part S x) y = pair x (part S y) := by
  simp [pair,ite_mul,mul_ite]

theorem part_other (S : Finset I) (x : Word I) : part Sᶜ (part S x) = 0 := by
  ext i
  by_cases h : i ∈ S <;> simp [h]

theorem agree_iff (S : Finset I) (y x : Word I) : Agree S y x ↔ part Sᶜ y = part Sᶜ x := by
  constructor
  · intro h
    ext i
    by_cases e : i ∈ S
    · simp [e]
    simp [e,h i e]
  intro h i hi
  simpa [hi] using congrFun h i

omit [Fintype I] in
theorem part_keep (S : Finset I) (x : Word I) : part S (part S x) = part S x := by
  ext i
  by_cases h : i ∈ S <;> simp [h]

theorem amp_all : amp (Fintype.card (Word I)) = rootHalf ^ Fintype.card I := by
  simpa [H,Agree,fourier] using congrArg (fun M : Mat (Word I) => M 0 0)
    (H_all (I:=I)).symm

/-- A full complementary copy and read, with correction even on
impossible words. This is a preparation column, not a claim on a live ket. -/
theorem prepare (S : Finset I) (w y : Word I) :
    (pauli (w,0) * (Check.observe (part Sᶜ) w * fourier I)) y 0 =
      (if part Sᶜ w = w then rootHalf ^ (Sᶜ).card else 0) * H S y 0 := by
  rw [pauli_apply,Check.observe_apply]
  by_cases hw : part Sᶜ w = w
  · simp only [fourier,of_apply,pair_zero,zero_pair,sgn_zero,H,agree_iff,map_zero,map_add,hw,
      amp_all,ite_true,mul_one,one_mul]
    by_cases he : part Sᶜ y = 0
    · simp [he,← pow_add,Finset.card_compl_add_card]
    simp [he]
  have off : part Sᶜ (y+w) ≠ w := fun h => hw (by rw [← h,part_keep])
  simp only [off,hw,ite_false,mul_zero,zero_mul]

def receive (S : Finset I) (h : Word I) :=
  pauli (part S h,part Sᶜ h) * (read (Word I) h * ((fourier I ⊗ₖ (1 : Mat (Word I))) *
    (bilinear (part S) * (shear (part Sᶜ) *
      (((1 : Mat (Word I)) ⊗ₖ H S) * attach (Word I) (0 : Word I))))))

theorem fourier_read [Fintype B] [DecidableEq B] (h : Word I)
    (T : Op (Word I × B) A) (y : B) (x : A) :
    (read B h * ((fourier I ⊗ₖ (1 : Mat B)) * T)) y x =
      ∑ z, fourier I h z * T (z,y) x := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [read,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,ite_mul,mul_ite]

theorem receive_entry (S : Finset I) (h y x : Word I) :
    receive S h y x =
      sgn (pair (part Sᶜ h) (y + part S h)) * (fourier I h x *
        (sgn (pair (part S x) (y + part S h)) * H S (y + part S h + part Sᶜ x) 0)) := by
  rw [receive,pauli_apply,fourier_read]
  simp only [bilinear,diagonal_mul,shear,wire_left,addPair,Equiv.coe_fn_symm_mk,
    attach,wire_mul_entry,kronecker_apply,Matrix.one_apply,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem teleport (S : Finset I) (h : Word I) :
    receive S h = amp (Fintype.card (Word I)) • H S := by
  ext y x
  rw [receive_entry,Matrix.smul_apply,smul_eq_mul]
  have hc : pair (part Sᶜ h) (y + part S h) = pair (part Sᶜ h) y := by
    rw [pair_add,part_self Sᶜ h (part S h),part_other,pair_zero,add_zero]
  have hd : pair (part S x) (y + part S h) =
      pair (part S y) x + pair (part S h) x := by
    rw [pair_add,part_self S x (part S h),part_keep,pair_comm x (part S h),
      part_self S x y,pair_comm x (part S y)]
  have hm : part Sᶜ (y + part S h + part Sᶜ x) = 0 ↔ part Sᶜ y = part Sᶜ x := by
    rw [map_add,map_add,part_other,add_zero,part_keep,sum_zero_iff]
  rw [hc,hd]
  simp only [fourier,of_apply,H,agree_iff,hm,map_zero,← part_pair,pair_zero,sgn_zero,mul_one]
  by_cases e : part Sᶜ y = part Sᶜ x
  · have hz : pair (part Sᶜ h) y = pair (part Sᶜ h) x := by rw [part_self,e,← part_self]
    have ht : pair h x = pair (part S h) x + pair (part Sᶜ h) x := by
      rw [← add_pair,part_split]
    simp only [e,hz,ht,sgn_add,ite_true]
    have h₂ (b : Bit) : sgn b * sgn b = 1 := by rw [← sgn_add,CharTwo.add_self_eq_zero,sgn_zero]
    rw [show ∀ a b c d e : ℂ, b * (a * (c*b) * (d*c*e)) =
        (b*b)*(c*c)*(a*(e*d)) from by intros; ring, h₂,h₂,one_mul,one_mul]
  simp [e]

def mask (s : Mask I) := Finset.univ.filter fun i => s i

def fill (s : Mask I) (a : Report s) : Word I :=
  fun i => if h : s i then a ⟨i,h⟩ else 0

omit [Fintype I] [DecidableEq I] in
@[simp] theorem project_fill (s : Mask I) (a : Report s) : project s (fill s a) = a := by
  ext ⟨i,h⟩
  simp [project,fill,h]

theorem fill_project (s : Mask I) (x : Word I) : fill s (project s x) = part (mask s) x := by
  ext i
  by_cases h : s i <;> simp [project,fill,mask,h]

theorem fill_test (s : Mask I) (x : Word I) (a : Report s) :
    part (mask s) x = fill s a ↔ project s x = a := by
  rw [← fill_project]
  exact (Function.LeftInverse.injective (project_fill s)).eq_iff

theorem plus_part (s : Mask I) (x : Word I) : x + part (mask s) x = clear s x := by
  ext i
  by_cases h : s i <;> simp [mask,clear,h,CharTwo.add_self_eq_zero]

/-- No outcomes with a spurious nonzero complementary bit are dropped. -/
theorem retained (s : Mask I) (w : Word I) :
    (attach (Word I) w)ᴴ * (shear (part (mask s)) * attach (Word I) (0 : Word I)) =
    if fill s (project s w) = w then readK s (project s w) else 0 := by
  rw [computational_probe]
  by_cases h : fill s (project s w) = w
  · simp only [h,ite_true]
    ext y x
    simp only [Check.observe,record,readK,of_apply,← fill_test s x (project s w),h]
  simp only [h,ite_false]
  ext y x
  have off : part (mask s) x ≠ w := by
    intro e
    apply h
    rw [fill_project,← e,part_keep]
  simp [Check.observe,record,off]

def separate (s : Mask I) :=
  reverseShear (part (mask s)) * (shear (part (mask s)) * attach (Word I) (0 : Word I))

theorem private_swap (s : Mask I) :
    separate s = wire (fun x => (clear s x,fill s (project s x))) := by
  rw [separate,reverseShear,shear,attach,wire_mul,wire_mul]
  congr 1
  funext x
  simp [reversePair,addPair,part_keep,plus_part,fill_project]

theorem bath (s : Mask I) (a : Report s) :
    (attach (Word I) (fill s a))ᴴ * separate s = resetK s a := by
  ext y x
  rw [attach_contract,private_swap]
  have h : fill s a = fill s (project s x) ↔ project s x = a := by
    rw [(Function.LeftInverse.injective (project_fill s)).eq_iff,eq_comm]
  by_cases e : project s x = a <;> simp [resetK,record,wire,h,e]

def calls (l : Layer I) (h k : Word I) (a : Report l.reset) (z : Report l.observe) :=
  Check.observe (part (mask l.observe)) (fill l.observe z) *
    (receive (light target l.gates) k * (diagonal (chord l.gates) *
      (receive (light target l.gates ∪ light solo l.gates) h *
        ((attach (Word I) (fill l.reset a))ᴴ * separate l.reset))))

/-- The hidden index a contracts the bath. No operation after the reset
consults it. Both Fourier reports may range over every bit of the array. -/
theorem layer (l : Layer I) (h k : Word I) (a : Report l.reset) (z : Report l.observe) :
    calls l h k a z = (amp (Fintype.card (Word I)) * amp (Fintype.card (Word I))) •
      l.ideal.K z a := by
  have hread : Check.observe (part (mask l.observe)) (fill l.observe z) = readK l.observe z := by
    ext y x
    simp only [Check.observe,record,readK,of_apply,fill_test]
  change _ = _ • (readK l.observe z * (gatesOp l.gates * resetK l.reset a))
  rw [calls,hread,bath,teleport,teleport,grouped _ l.disjoint]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.mul_assoc]

/- Disjoint transpositions suffice for both routing requests. The
entire intermediate array is retained until the permutations are undone. -/

inductive Tone
  | skip | s | t | cz | ccz
  deriving DecidableEq

def sound : Tone → Bit → Bit → Bit → ℂ
  | .skip, _,_,_ => 1
  | .s, x,_,_ => if x = 0 then 1 else omegaPhase 2
  | .t, x,_,_ => if x = 0 then 1 else omegaPhase 3
  | .cz, x,y,_ => sgn (x*y)
  | .ccz, x,y,z => sgn (x*(y*z))

def dock : Gate I → I
  | .had i | .rot _ i | .cx _ i _ | .ccx _ _ i .. => i

def tone : Gate I → Tone
  | .had _ => .skip
  | .rot k _ => if k = 2 then .s else .t
  | .cx .. => .cz
  | .ccx .. => .ccz

def source : Gate I → Equiv.Perm I
  | .cx i t _ | .ccx i _ t .. => Equiv.swap i t
  | _ => Equiv.refl I

def second : Gate I → Equiv.Perm I
  | .ccx _ j t .. => Equiv.swap j t
  | _ => Equiv.refl I

omit [Fintype I] in
theorem docked (u : Gate I) : dock u ∈ u.onSites := by cases u <;> simp [dock,Gate.onSites]

omit [Fintype I] in
theorem stationary {u : Gate I} {i : I} (h : i ∉ u.onSites) :
    source u i = i ∧ second u i = i := by
  cases u <;> simp_all [Gate.onSites,source,second,Equiv.swap_apply_def]

omit [Fintype I] in
theorem tone_phase (u : Gate I) (hu : u.allowed .cliffordT false) (x : Word I) :
    sound (tone u) (x (dock u)) (x (source u (dock u))) (x (second u (dock u))) = phase u x := by
  cases u with
  | rot k i =>
    simp [Gate.allowed] at hu
    rcases hu with rfl | rfl <;> simp [tone,dock,sound,phase]
  | _ => simp [tone,source,second,dock,sound,phase]

structure Mix (I : Type) where
  first : Equiv.Perm I
  next : Equiv.Perm I
  wave : I → Tone

namespace Mix

def put (m : Mix I) (u : Gate I) : Mix I :=
  ⟨(source u).trans m.first,(second u).trans m.next,
   fun i => if i = dock u then tone u else m.wave i⟩

def applyAt (m : Mix I) (x : Word I) (i : I) :=
  sound (m.wave i) (x i) (x (m.first i)) (x (m.next i))

def free (m : Mix I) (i : I) := m.first i = i ∧ m.next i = i ∧ m.wave i = .skip

omit [Fintype I] in
theorem untouched {m : Mix I} {u : Gate I} {i : I} (h : i ∉ u.onSites) :
    (m.put u).first i = m.first i ∧ (m.put u).next i = m.next i ∧ (m.put u).wave i = m.wave i := by
  have n : i ≠ dock u := by rintro rfl; exact h (docked u)
  simp [put,n,(stationary h).1,(stationary h).2]

omit [Fintype I] in
theorem add_one {m : Mix I} {u : Gate I} (hu : u.allowed .cliffordT false)
    (hf : ∀ i ∈ u.onSites, m.free i) (x : Word I) (i : I) :
    (m.put u).applyAt x i = (if i = dock u then phase u x else 1) * m.applyAt x i := by
  by_cases he : i = dock u
  · subst i
    have h₁ : source u (dock u) ∈ u.onSites := by cases u <;> simp [source,dock,Gate.onSites]
    have h₂ : second u (dock u) ∈ u.onSites := by cases u <;> simp [second,dock,Gate.onSites]
    simp only [applyAt,put,Equiv.trans_apply,ite_true,(hf _ h₁).1,(hf _ h₂).2.1,
      (hf _ (docked u)).2.2,sound,mul_one]
    exact tone_phase u hu x
  by_cases hs : i ∈ u.onSites
  · simp [applyAt,put,he,(hf _ hs).2.2,sound]
  obtain ⟨a,b,c⟩ := untouched (m:=m) hs
  simp only [applyAt,a,b,c,he,ite_false,one_mul]

def compile (us : List (Gate I)) : Mix I :=
  us.foldr (fun u m => m.put u) ⟨Equiv.refl I,Equiv.refl I,fun _ => .skip⟩

omit [Fintype I] in
theorem unused (us : List (Gate I)) (i : I) (h : ∀ u ∈ us, i ∉ u.onSites) :
    (compile us).free i := by
  induction us with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons u us ih =>
    obtain ⟨a,b,c⟩ := untouched (m:=compile us) (h u List.mem_cons_self)
    change ((compile us).put u).free i
    unfold free
    rw [a,b,c]
    exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem pack (us : List (Gate I)) (dis : us.Pairwise fun u v => Disjoint u.onSites v.onSites)
    (h : ∀ u ∈ us, u.allowed .cliffordT false) (x : Word I) :
    (∏ i, (compile us).applyAt x i) = chord us x := by
  induction us with
  | nil => simp [compile,applyAt,sound,chord]
  | cons u us ih =>
    obtain ⟨hd,hp⟩ := List.pairwise_cons.mp dis
    have hf : ∀ i ∈ u.onSites, (compile us).free i :=
      fun i hi => unused us i fun v hv => Finset.disjoint_left.mp (hd v hv) hi
    change (∏ i, ((compile us).put u).applyAt x i) = _
    simp only [add_one (h u List.mem_cons_self) hf,Finset.prod_mul_distrib,
      ih hp (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    simp [chord]

def picks (m : Mix I) (v : Tone) : Finset I := Finset.univ.filter fun i => m.wave i = v

def power (S : Finset I) (x : Word I) : ℕ := ∑ i ∈ S, (x i).val

def pulse (m : Mix I) (x y z : Word I) : ℂ :=
  omegaPhase 2 ^ power (m.picks .s) x * omegaPhase 3 ^ power (m.picks .t) x *
    sgn (∑ i ∈ m.picks .cz, x i * y i) * sgn (∑ i ∈ m.picks .ccz, x i * (y i * z i))

omit [Fintype I] in
theorem sgn_sum (S : Finset I) (f : I → Bit) :
    sgn (∑ i ∈ S, f i) = ∏ i ∈ S, sgn (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,sgn_add,ih]

@[simp] theorem val_one : (1 : Bit).val = 1 := by decide

theorem phased (m : Mix I) (x : Word I) :
    m.pulse x (x ∘ m.first) (x ∘ m.next) = ∏ i, m.applyAt x i := by
  simp only [pulse,power,sgn_sum,← Finset.prod_pow_eq_pow_sum,picks,
    Finset.prod_filter,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have bit : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  unfold applyAt
  cases h : m.wave i <;> rcases bit (x i) with e | e <;> simp [sound,e]

def copy (m : Mix I) : Op (Word I × Word I × Word I) (Word I) :=
  wire fun x => (x,x ∘ m.first,x ∘ m.next)

theorem unroute (us : List (Gate I)) (dis : us.Pairwise fun u v => Disjoint u.onSites v.onSites)
    (h : ∀ u ∈ us, u.allowed .cliffordT false) :
    let m := compile us
    m.copyᴴ * (diagonal (fun p : Word I × Word I × Word I => m.pulse p.1 p.2.1 p.2.2) * m.copy) =
      diagonal (chord us) := by
  let m := compile us
  change m.copyᴴ * (diagonal _ * m.copy) = _
  have he : diagonal (fun p : Word I × Word I × Word I => m.pulse p.1 p.2.1 p.2.2) * m.copy =
      m.copy * diagonal (chord us) := by
    ext ⟨w,y,z⟩ x
    rw [diagonal_mul,mul_diagonal]
    change _ * (if (w,y,z) = (x,x ∘ m.first,x ∘ m.next) then 1 else 0) =
      (if (w,y,z) = (x,x ∘ m.first,x ∘ m.next) then 1 else 0) * _
    split
    · rename_i he
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
      rw [mul_one,one_mul,m.phased,pack us dis h]
    simp
  have iso : m.copyᴴ * m.copy = 1 := wire_isometry (fun _ _ e => congrArg Prod.fst e)
  rw [he,← Matrix.mul_assoc,iso,one_mul]

end Mix

/- Clifford+T powers with a single addressed phase at each level. -/

theorem lower (k : ℕ) : omegaPhase (k+1) ^ 2 = omegaPhase k := by
  rw [omegaPhase,omegaPhase,← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [pow_succ]
  ring

theorem minus_one : omegaPhase 1 = -1 := by
  rw [omegaPhase,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem sign_bit (b : Bit) : omegaPhase 1 ^ b.val = sgn b := by
  have h : b = 0 ∨ b = 1 := (by decide : ∀ a : Bit, a = 0 ∨ a = 1) b
  rcases h with rfl | rfl <;> simp [minus_one,sgn]

theorem xor_val (a b : Bit) : a.val + b.val = (a+b).val + 2 * (a*b).val := by
  revert a b
  decide

theorem ccz_exponent (a b c : Bit) :
    a.val + b.val + c.val + (a+b+c).val =
      4 * (a*b*c).val + (a+b).val + (a+c).val + (b+c).val := by
  revert a b c
  decide

theorem clifford_ccz (a b c : Bit) : let w := omegaPhase 3
    w ^ a.val * w ^ b.val * w ^ c.val * w ^ (a+b+c).val *
      (w ^ (a+b).val * w ^ (a+c).val * w ^ (b+c).val)⁻¹ = sgn (a*b*c) := by
  have h : omegaPhase 3 ^ 4 = omegaPhase 1 := by
    rw [show 4 = 2*2 from rfl,pow_mul,lower 2,lower 1]
  dsimp
  rw [← pow_add,← pow_add,← pow_add,← pow_add,← pow_add,ccz_exponent,
    add_assoc (_ + _) _ _,add_assoc,pow_add,pow_mul,h,sign_bit,mul_assoc,← add_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (show omegaPhase 3 ≠ 0 from Complex.exp_ne_zero _)),mul_one]


/-- The inverse gate in the physical formula may be replaced by seven T gates. -/
theorem inverse_t : (omegaPhase 3)⁻¹ = omegaPhase 3 ^ 7 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ',show 7+1 = 2*2*2 from rfl,pow_mul,pow_mul,lower 2,lower 1,minus_one]
  norm_num

def past (r : I → ℕ) (S : Finset I) (x : Word I) (i : I) :=
  ∑ j ∈ S, if r j < r i then x j else 0

omit [Fintype I] in
theorem charge (r : I → ℕ) (hr : Function.Injective r) (S : Finset I) (x : Word I) :
    Mix.power S x = (∑ i ∈ S, x i).val +
      2 * ∑ i ∈ S, (past r S x i * x i).val := by
  unfold Mix.power
  induction S using Finset.induction_on_max_value r with
  | empty => simp
  | insert i S hi ho ih =>
    have hlt (j : I) (hj : j ∈ S) : r j < r i :=
      lt_of_le_of_ne (ho j hj) (fun e => hi (hr e ▸ hj))
    have hp : past r (insert i S) x i = ∑ j ∈ S, x j := by
      simp only [past,Finset.sum_insert hi,lt_self_iff_false,ite_false,zero_add]
      exact Finset.sum_congr rfl fun j hj => ite_eq_left (hlt j hj)
    have hq : (∑ j ∈ S, (past r (insert i S) x j * x j).val) =
        ∑ j ∈ S, (past r S x j * x j).val := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [past,hi,not_lt.mpr (ho j hj)]
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi,ih,hp,hq,add_comm (x i)]
    have h := xor_val (∑ j ∈ S, x j) (x i)
    omega

def parity (x : Word I) := ∑ i, x i

def carries (r : I → ℕ) (x : Word I) : Word I := fun i => past r Finset.univ x i * x i

theorem charge_on (S : Finset I) (x : Word I) :
    Mix.power S x = Mix.power Finset.univ (part S x) := by
  rw [Mix.power,Mix.power]
  simp [part_apply,apply_ite ZMod.val]

theorem acquire (k : ℕ) (r : I → ℕ) (hr : Function.Injective r) (x : Word I) :
    omegaPhase (k+1) ^ Mix.power Finset.univ x =
      omegaPhase (k+1) ^ (parity x).val * omegaPhase k ^ Mix.power Finset.univ (carries r x) := by
  rw [charge r hr,pow_add,pow_mul,lower]
  rfl

theorem character (x : Word I) :
    omegaPhase 1 ^ Mix.power Finset.univ x = sgn (parity x) := by
  simp only [parity,Mix.power,← Finset.prod_pow_eq_pow_sum,Mix.sgn_sum,sign_bit]

def singleS (b : Bit) := omegaPhase 3 ^ b.val * omegaPhase 3 ^ b.val

def maskS (r : I → ℕ) (x : Word I) :=
  singleS (parity x) * sgn (parity (carries r x))

def maskT (r : I → ℕ) (x : Word I) :=
  omegaPhase 3 ^ (parity x).val * maskS r (carries r x)

theorem masks (r : I → ℕ) (hr : Function.Injective r) (S : Finset I) (x : Word I) :
    maskS r (part S x) = omegaPhase 2 ^ Mix.power S x ∧
    maskT r (part S x) = omegaPhase 3 ^ Mix.power S x := by
  have hs (y : Word I) : maskS r y = omegaPhase 2 ^ Mix.power Finset.univ y := by
    rw [maskS,singleS,← sq,← pow_mul,mul_comm _ 2,pow_mul,lower 2,acquire 1 r hr,character]
  rw [charge_on,maskT,hs,hs,acquire 2 r hr]
  exact ⟨rfl,rfl⟩


/-- Only three addressed T factors for a T mask, two for an S mask.
The remaining factors are characters and binary controlled signs. -/
def score (r : I → ℕ) (m : Mix I) (p : Word I × Word I × Word I) :=
  maskS r (part (m.picks .s) p.1) * maskT r (part (m.picks .t) p.1) *
    sgn (∑ i ∈ m.picks .cz, p.1 i * p.2.1 i) *
    sgn (∑ i ∈ m.picks .ccz, p.1 i * (p.2.1 i * p.2.2 i))

def middle (r : I → ℕ) (us : List (Gate I)) :=
  let m := Mix.compile us
  m.copyᴴ * (diagonal (score r m) * m.copy)

theorem middle_eq (r : I → ℕ) (hr : Function.Injective r) (l : Layer I)
    (hl : l.logical .cliffordT) : middle r l.gates = diagonal (chord l.gates) := by
  have hs (m : Mix I) : score r m = fun p => m.pulse p.1 p.2.1 p.2.2 := by
    funext p
    rw [score,(masks r hr _ _).1,(masks r hr _ _).2]
    rfl
  simp only [middle,hs]
  exact Mix.unroute _ l.disjoint hl

def run (r : I → ℕ) (l : Layer I) (h k : Word I) (a : Report l.reset) (z : Report l.observe) :=
  (attach (Word I) (fill l.observe z))ᴴ * (shear (part (mask l.observe)) *
    attach (Word I) (0 : Word I)) *
    (receive (light target l.gates) k * (middle r l.gates *
      (receive (light target l.gates ∪ light solo l.gates) h *
        ((attach (Word I) (fill l.reset a))ᴴ * separate l.reset))))

theorem cliffordT (r : I → ℕ) (hr : Function.Injective r) (l : Layer I)
    (hl : l.logical .cliffordT) (h k : Word I) (a : Report l.reset) (z : Report l.observe) :
    run r l h k a z = (amp (Fintype.card (Word I)) * amp (Fintype.card (Word I))) •
      l.ideal.K z a := by
  rw [run,computational_probe,middle_eq r hr l hl]
  exact layer _ _ _ _ _

end Grouped

/-! ## Simultaneous routing on every line of a grid

Edges retain their item labels through Hall's theorem. In particular,
parallel edges are counted with their actual multiplicity.
-/

namespace Routing
variable {E R K : Type} [Fintype R] [DecidableEq R] [DecidableEq E]

def fibre (s : Finset E) (f : E → R) (u : R) := s.filter fun e => f e = u

def regular (s : Finset E) (f : E → R) (k : ℕ) := ∀ u, (fibre s f u).card = k

omit [Fintype R] [DecidableEq E] in
theorem incident {s : Finset E} {f : E → R} {e : E} {u : R} :
    e ∈ fibre s f u ↔ e ∈ s ∧ f e = u := Finset.mem_filter

omit [Fintype R] in
theorem count {s : Finset E} {f : E → R} {k : ℕ} (h : regular s f k) (U : Finset R) :
    (U.biUnion (fibre s f)).card = U.card * k := by
  have d : (U : Set R).PairwiseDisjoint (fibre s f) := by
    intro i _ j _ n
    exact Finset.disjoint_left.mpr fun e hi hj =>
      n ((incident.mp hi).2.symm.trans (incident.mp hj).2)
  rw [Finset.card_biUnion d]
  simp [h _]

omit [Fintype R] in
theorem thin {f : E → R} (lift : R → E)
    (p : Equiv.Perm R) (h : ∀ i, f (lift i) = p i) (U : Finset R) (hu : ∀ i, i ∈ U) :
    regular (U.image lift) f 1 := by
  intro i
  have he : fibre (U.image lift) f i = {lift (p.symm i)} := by
    ext e
    rw [incident,Finset.mem_image,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j,_,rfl⟩,hj⟩
      rw [h] at hj
      rw [← hj,p.symm_apply_apply]
    rintro rfl
    exact ⟨⟨_,hu _,rfl⟩,(h _).trans (p.apply_symm_apply _)⟩
  rw [he,Finset.card_singleton]

theorem matching {s : Finset E} {f g : E → R} {k : ℕ}
    (hf : regular s f (k+1)) (hg : regular s g (k+1)) :
    ∃ t ⊆ s, regular t f 1 ∧ regular t g 1 := by
  let nbr := fun i => (fibre s f i).image g
  have hall : ∀ U : Finset R, U.card ≤ (U.biUnion nbr).card := by
    intro U
    have sub : U.biUnion (fibre s f) ⊆ (U.biUnion nbr).biUnion (fibre s g) := by
      intro e he
      obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_biUnion.mpr ⟨g e,
        Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ h⟩,
        incident.mpr ⟨(incident.mp h).1,rfl⟩⟩
    have h := Finset.card_le_card sub
    rw [count hf,count hg] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.succ_pos _)
  obtain ⟨p,hp,hs⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  choose lift hh using fun i => Finset.mem_image.mp (hs i)
  let π := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hp,rfl⟩)
  refine ⟨Finset.univ.image lift,?_,
    thin lift (Equiv.refl R) (fun i => (incident.mp (hh i).1).2) _ Finset.mem_univ,
    thin lift π (fun i => (hh i).2) _ Finset.mem_univ⟩
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact (incident.mp (hh i).1).1


omit [Fintype R] in
theorem remove {s t : Finset E} {f : E → R} {k : ℕ} (ht : t ⊆ s)
    (h : regular s f (k+1)) (l : regular t f 1) : regular (s \ t) f k := by
  intro i
  have sub : fibre t f i ⊆ fibre s f i := fun e he =>
    incident.mpr ⟨ht (incident.mp he).1,(incident.mp he).2⟩
  have he : fibre (s \ t) f i = fibre s f i \ fibre t f i := by
    ext x
    simp only [incident,Finset.mem_sdiff]
    tauto
  rw [he,Finset.card_sdiff_of_subset sub,h i,l i,Nat.add_sub_cancel]

omit [Fintype R] [DecidableEq E] in
theorem unique {s : Finset E} {f : E → R} (h : regular s f 1)
    {e e' : E} (he : e ∈ s) (he' : e' ∈ s) (hf : f e = f e') : e = e' := by
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (h (f e'))
  have h₁ : e ∈ fibre s f (f e') := incident.mpr ⟨he,hf⟩
  have h₂ : e' ∈ fibre s f (f e') := incident.mpr ⟨he',rfl⟩
  rw [hu,Finset.mem_singleton] at h₁ h₂
  exact h₁.trans h₂.symm

theorem color {f g : E → R} (k : ℕ) (s : Finset E)
    (hf : regular s f k) (hg : regular s g k) :
    ∃ c : E → ℕ, (∀ x ∈ s, c x < k) ∧
      ∀ x ∈ s, ∀ y ∈ s, c x = c y → (f x = f y ∨ g x = g y) → x = y := by
  induction k generalizing s with
  | zero =>
    have empty (x : E) (hx : x ∈ s) : False := by
      have h := Finset.card_eq_zero.mp (hf (f x))
      exact Finset.notMem_empty _ (h ▸ (incident.mpr ⟨hx,rfl⟩ : x ∈ fibre s f (f x)))
    exact ⟨fun _ => 0,fun x hx => (empty x hx).elim,fun x hx => (empty x hx).elim⟩
  | succ k ih =>
    obtain ⟨t,sub,a,b⟩ := matching hf hg
    obtain ⟨c,hc,inj⟩ := ih _ (remove sub hf a) (remove sub hg b)
    refine ⟨fun x => if x ∈ t then k else c x,?_,?_⟩
    · intro x hx
      dsimp only
      split
      · exact Nat.lt_succ_self _
      next h => exact Nat.lt_succ_of_lt (hc _ (Finset.mem_sdiff.mpr ⟨hx,h⟩))
    intro x hx y hy h he
    dsimp only at h
    split at h <;> split at h
    · rename_i ax ay
      exact he.elim (unique a ax ay) (unique b ax ay)
    · rename_i ax ay
      exact False.elim ((hc _ (Finset.mem_sdiff.mpr ⟨hy,ay⟩)).ne h.symm)
    · rename_i ax ay
      exact False.elim ((hc _ (Finset.mem_sdiff.mpr ⟨hx,ax⟩)).ne h)
    · rename_i ax ay
      exact inj x (Finset.mem_sdiff.mpr ⟨hx,ax⟩) y (Finset.mem_sdiff.mpr ⟨hy,ay⟩) h he

variable [Fintype E] [Fintype K]

omit [Fintype R] [DecidableEq E] in
theorem rows (d : E ≃ K × R) : regular Finset.univ (fun x => (d x).2) (Fintype.card K) := by
  intro i
  rw [← Finset.card_univ]
  apply Finset.card_bij (fun x _ => (d x).1)
  · exact fun _ _ => Finset.mem_univ _
  · intro x hx y hy he
    exact d.injective (Prod.ext he ((incident.mp hx).2.trans (incident.mp hy).2.symm))
  · intro u _
    refine ⟨d.symm (u,i),incident.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩ <;> simp

/-- Color the input items. The two permutations a and b name those
same items by the color in their source and destination lines. -/
theorem split (d : E ≃ K × R) (p : Equiv.Perm E) :
    ∃ a b : Equiv.Perm E, ∀ x,
      (d (a x)).2 = (d x).2 ∧ (d (b x)).2 = (d (p x)).2 ∧ (d (a x)).1 = (d (b x)).1 := by
  obtain ⟨c,hc,inj⟩ := color _ _ (rows d) (rows (p.trans d))
  let hue := fun x => (Fintype.equivFin K).symm ⟨c x,hc x (Finset.mem_univ _)⟩
  have good {x y : E} (h : hue x = hue y)
      (hr : (d x).2 = (d y).2 ∨ (d (p x)).2 = (d (p y)).2) : x = y :=
    inj x (Finset.mem_univ _) y (Finset.mem_univ _)
      (congrArg Fin.val ((Fintype.equivFin K).symm.injective h)) hr
  let f := fun x => d.symm (hue x,(d x).2)
  let g := fun x => d.symm (hue x,(d (p x)).2)
  have hf : Function.Injective f := by
    intro x y h
    obtain ⟨a,b⟩ := Prod.mk.inj (d.symm.injective h)
    exact good a (.inl b)
  have hg : Function.Injective g := by
    intro x y h
    obtain ⟨a,b⟩ := Prod.mk.inj (d.symm.injective h)
    exact good a (.inr b)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,rfl⟩),
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg,rfl⟩),fun x => ?_⟩
  change (d (f x)).2 = _ ∧ (d (g x)).2 = _ ∧ (d (f x)).1 = (d (g x)).1
  simp [f,g]

section Product
variable {D : Type} [Fintype D] [DecidableEq D] {X : D → Type}
  [∀ d, Fintype (X d)] [∀ d, DecidableEq (X d)]

abbrev Grid (X : D → Type) := (i : D) → X i

def along (i : D) (p : Equiv.Perm (Grid X)) :=
  ∀ x j, j ≠ i → p x j = x j

def fixes (S : Finset D) (p : Equiv.Perm (Grid X)) :=
  ∀ x j, j ∉ S → p x j = x j

omit [Fintype D] [DecidableEq D] [∀ d, Fintype (X d)] [∀ d, DecidableEq (X d)] in
theorem along_inv {i : D} {p : Equiv.Perm (Grid X)} (h : along i p) : along i p⁻¹ := by
  intro x j hj
  exact (h (p.symm x) j hj).symm.trans (congrArg (fun y : Grid X => y j) (p.apply_symm_apply _))

theorem rounds (S : Finset D) (p : Equiv.Perm (Grid X)) (h : fixes S p) :
    ∃ w : List (Equiv.Perm (Grid X)), w.prod = p ∧ w.length ≤ 2*S.card-1 ∧
      ∀ a ∈ w, ∃ i ∈ S, along i a := by
  induction S using Finset.induction_on generalizing p with
  | empty =>
    have hp : p = 1 := by ext x j; exact h x j (Finset.notMem_empty _)
    exact ⟨[],hp.symm,by simp,by simp⟩
  | @insert i S hi ih =>
    by_cases e : S = ∅
    · subst S
      refine ⟨[p],by simp,by simp,?_⟩
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨i,by simp,fun x j hj => h x j (by simp [hj])⟩
    obtain ⟨a,b,hc⟩ := split (Equiv.piSplitAt i X) p
    have first : along i a := fun x j hj =>
      congrFun (hc x).1 ⟨j,hj⟩
    have last (x : Grid X) (j : D) (hj : j ≠ i) : b x j = p x j :=
      congrFun (hc x).2.1 ⟨j,hj⟩
    have cancel (q : Equiv.Perm (Grid X)) (x : Grid X) : q⁻¹ (q x) = x := q.symm_apply_apply x
    have back : along i (p * b⁻¹) := by
      intro y j hj
      obtain ⟨x,rfl⟩ := b.surjective y
      simp only [Equiv.Perm.mul_apply,cancel]
      exact (last x j hj).symm
    have middle : fixes S (b * a⁻¹) := by
      intro y j hj
      obtain ⟨x,rfl⟩ := a.surjective y
      simp only [Equiv.Perm.mul_apply,cancel]
      by_cases n : j = i
      · subst j
        exact (hc x).2.2.symm
      rw [first x j n,last x j n,h x j (by simp [n,hj])]
    obtain ⟨w,hw,sz,lines⟩ := ih _ middle
    refine ⟨(p*b⁻¹) :: (w ++ [a]),?_,?_,?_⟩
    · simp [hw,mul_assoc]
    · rw [Finset.card_insert_of_notMem hi,List.length_cons,List.length_append,List.length_singleton]
      have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)
      omega
    intro v hv
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact ⟨i,Finset.mem_insert_self _ _,back⟩
    · obtain ⟨j,hj,hv⟩ := lines _ hv
      exact ⟨j,Finset.mem_insert_of_mem hj,hv⟩
    exact ⟨i,Finset.mem_insert_self _ _,first⟩

theorem route (p : Equiv.Perm (Grid X)) :
    ∃ w : List (Equiv.Perm (Grid X)), w.prod = p ∧ w.length ≤ 2*Fintype.card D-1 ∧
      ∀ a ∈ w, ∃ i, along i a := by
  obtain ⟨w,h,l,u⟩ := rounds Finset.univ p (fun _ j hj => (hj (Finset.mem_univ j)).elim)
  exact ⟨w,h,l,fun a ha => (u a ha).imp fun _ h => h.2⟩


/-- Each row of a line matrix is addressed by its output grid position.
The column only varies in coordinate i. -/
def line (i : D) (c : Grid X → X i → Bit) : Check (Grid X) (Grid X) where
  toFun x u := ∑ t, c u t * x (Function.update u i t)
  map_add' x y := by ext u; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by ext u; simp [Finset.mul_sum,mul_left_comm]

inductive Formula (X : D → Type) where
  | keep
  | zero
  | axis (i : D) (c : Grid X → X i → Bit)
  | plus (a b : Formula X)
  | serial (a b : Formula X)

namespace Formula

def eval : Formula X → Check (Grid X) (Grid X)
  | .keep => LinearMap.id
  | .zero => 0
  | .axis i c => line i c
  | .plus a b => a.eval + b.eval
  | .serial a b => a.eval.comp b.eval

/-- Leaves and binary nodes. In particular this counts neither the
length of a line nor the number of parallel lines as quantum steps. -/
def size : Formula X → ℕ
  | .keep | .zero | .axis .. => 1
  | .plus a b | .serial a b => a.size + b.size + 1

omit [Fintype D] in
theorem move (i : D) (p : Equiv.Perm (Grid X)) (hp : along i p) :
    ∃ a : Formula X, a.size = 1 ∧ ∀ x, a.eval x = x ∘ p := by
  refine ⟨.axis i (fun u t => if p u i = t then 1 else 0),rfl,?_⟩
  intro x
  funext u
  have h : Function.update u i (p u i) = p u := by
    funext j
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,hp u j e]
  simp [eval,line,ite_mul,h]

omit [Fintype D] in
theorem path (w : List (Equiv.Perm (Grid X))) (hw : ∀ p ∈ w, ∃ i, along i p) :
    ∃ a : Formula X, a.size = 2*w.length+1 ∧ ∀ x, a.eval x = x ∘ w.prod := by
  induction w with
  | nil => exact ⟨.keep,rfl,fun _ => rfl⟩
  | cons p w ih =>
    obtain ⟨i,hi⟩ := hw p List.mem_cons_self
    obtain ⟨a,ha,ea⟩ := move i p hi
    obtain ⟨b,hb,eb⟩ := ih fun q hq => hw q (List.mem_cons_of_mem _ hq)
    refine ⟨.serial b a,by rw [size,ha,hb,List.length_cons]; omega,?_⟩
    intro x
    rw [eval,LinearMap.comp_apply,ea,eb]
    rfl

theorem permute (p : Equiv.Perm (Grid X)) :
    ∃ a : Formula X, a.size ≤ 4*Fintype.card D+1 ∧ ∀ x, a.eval x = x ∘ p := by
  obtain ⟨w,rfl,l,hw⟩ := route p
  obtain ⟨a,ha,ea⟩ := path w hw
  exact ⟨a,by omega,ea⟩


/-- The full sum over a subgrid, replicated on that same subgrid. -/
def within (S : Finset D) (v u : Grid X) := ∀ j ∉ S, v j = u j

instance (S : Finset D) (v u : Grid X) : Decidable (within S v u) := by
  unfold within
  infer_instance

omit [Fintype D] [∀ d, Fintype (X d)] [∀ d, DecidableEq (X d)] in
theorem vary {S : Finset D} {i : D} (hi : i ∉ S) (v u : Grid X) (t : X i) :
    within S v (Function.update u i t) ↔ within (insert i S) v u ∧ v i = t := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,by simpa using h i hi⟩
    simp only [Finset.mem_insert,not_or] at hj
    rw [h _ hj.2,Function.update_of_ne hj.1]
  rintro ⟨h,he⟩ j hj
  by_cases e : j = i
  · subst j; simp [he]
  rw [Function.update_of_ne e,h _ (by simp [e,hj])]

theorem broadcast (S : Finset D) :
    ∃ a : Formula X, a.size = 2*S.card+1 ∧
      ∀ x u, a.eval x u = ∑ v, if within S v u then x v else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨.keep,by simp [size],?_⟩
    intro x u
    simp [eval,within,← funext_iff]
  | @insert i S hi ih =>
    obtain ⟨a,l,h⟩ := ih
    refine ⟨.serial (.axis i (fun _ _ => 1)) a,?_,?_⟩
    · rw [size,size,l,Finset.card_insert_of_notMem hi]
      omega
    intro x u
    simp only [eval,LinearMap.comp_apply,line,LinearMap.coe_mk,AddHom.coe_mk,one_mul,h]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    by_cases e : within (insert i S) v u <;> simp [vary hi,e]

theorem total :
    ∃ a : Formula X, a.size = 2*Fintype.card D+1 ∧
      ∀ x u, a.eval x u = Grouped.parity x := by
  obtain ⟨a,l,h⟩ := broadcast (X:=X) Finset.univ
  exact ⟨a,l,fun x u => by simp [h,within,Grouped.parity]⟩

end Formula
end Product

section Ordered
variable {D : Type} [Fintype D] [LinearOrder D] {X : D → Type}
  [∀ d, Fintype (X d)] [∀ d, LinearOrder (X d)]

def ordinal (u : Grid X) : ℕ := (Finset.univ.filter fun v : Grid X => toLex v < toLex u).card

theorem before (v u : Grid X) : ordinal v < ordinal u ↔ toLex v < toLex u := by
  have inc (a b : Grid X) (h : toLex a < toLex b) : ordinal a < ordinal b := by
    apply Finset.card_lt_card
    refine ⟨fun x hx => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hx).2 h⟩,?_⟩
    intro sub
    exact (lt_irrefl (toLex a)) (Finset.mem_filter.mp (sub
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a,h⟩))).2
  refine ⟨fun h => ?_,inc v u⟩
  by_contra n
  rcases (not_lt.mp n).eq_or_lt with e | e
  · exact h.ne (congrArg ordinal (toLex.injective e.symm))
  exact (inc u v e).not_ge h.le

theorem numbered : Function.Injective (ordinal (X:=X)) := by
  intro x y h
  apply toLex.injective
  exact le_antisymm (not_lt.mp fun he => ((before y x).mpr he).ne h.symm)
    (not_lt.mp fun he => ((before x y).mpr he).ne h)

namespace Formula

def first (i : D) (v u : Grid X) := (∀ j, j < i → v j = u j) ∧ v i < u i

instance (i : D) (v u : Grid X) : Decidable (first i v u) := by
  unfold first
  infer_instance

theorem priority (i : D) :
    ∃ a : Formula X, a.size ≤ 2*Fintype.card D+3 ∧
      ∀ x u, a.eval x u = ∑ v, if first i v u then x v else 0 := by
  let S := Finset.univ.filter fun j => i < j
  have hi : i ∉ S := by simp [S]
  obtain ⟨a,l,h⟩ := broadcast (X:=X) S
  refine ⟨.serial (.axis i (fun u t => if t < u i then 1 else 0)) a,?_,?_⟩
  · rw [size,size,l]
    have hcard := Finset.card_le_univ S
    omega
  intro x u
  simp only [eval,LinearMap.comp_apply,line,LinearMap.coe_mk,AddHom.coe_mk,h,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have ha : within (insert i S) v u ↔ ∀ j, j < i → v j = u j := by
    have hS (j : D) : j ∉ insert i S ↔ j < i := by
      simp only [Finset.mem_insert,S,Finset.mem_filter,Finset.mem_univ,true_and,not_or,not_lt]
      exact and_comm.trans lt_iff_le_and_ne.symm
    simp only [within,hS]
  rw [Finset.sum_eq_single (v i)]
  · simp only [vary hi,ha,and_true,first]
    split <;> split <;> simp_all
  · intro j _ hj
    simp [vary hi,Ne.symm hj]
  simp

theorem exclusive :
    ∃ a : Formula X, a.size ≤ Fintype.card D * (2*Fintype.card D+4) + 1 ∧
      ∀ x u, a.eval x u = Grouped.past ordinal Finset.univ x u := by
  have result (S : Finset D) :
      ∃ a : Formula X, a.size ≤ S.card * (2*Fintype.card D+4) + 1 ∧
        ∀ x u, a.eval x u = ∑ i ∈ S, ∑ v, if first i v u then x v else 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨.zero,by simp [size],fun _ _ => by simp [eval]⟩
    | @insert i S hi ih =>
      obtain ⟨a,la,ha⟩ := ih
      obtain ⟨b,lb,hb⟩ := priority (X:=X) i
      refine ⟨.plus b a,?_,fun x u => ?_⟩
      · rw [size,Finset.card_insert_of_notMem hi,add_mul,one_mul]
        omega
      rw [Finset.sum_insert hi,eval,LinearMap.add_apply,Pi.add_apply,hb,ha]
  obtain ⟨a,l,h⟩ := result Finset.univ
  refine ⟨a,l,fun x u => ?_⟩
  rw [h,Finset.sum_comm,Grouped.past]
  apply Finset.sum_congr rfl
  intro v _
  simp only [before]
  by_cases hv : toLex v < toLex u
  · simp only [hv,ite_true]
    obtain ⟨i,he⟩ : ∃ i, first i v u := hv
    rw [Finset.sum_eq_single i]
    · simp [he]
    · intro j _ n
      have off : ¬first j v u := by
        intro hj
        rcases n.lt_or_gt with lt | gt
        · exact hj.2.ne (he.1 j lt)
        exact he.2.ne (hj.1 i gt)
      simp [off]
    simp
  have off (i : D) : ¬first i v u := fun he => hv ⟨i,he⟩
  simp [off,hv]

end Formula
end Ordered
end Routing

namespace Grouped

theorem combineS (a b : Bit) :
    singleS a * singleS b = singleS (a+b) * sgn (a*b) := by
  have h (c : Bit) : singleS c = omegaPhase 2 ^ c.val := by
    rw [singleS,← sq,← pow_mul,mul_comm _ 2,pow_mul,lower 2]
  rw [h,h,h,← pow_add,xor_val,pow_add,pow_mul,lower 1,sign_bit]

variable [Fintype I]

/-- Two address visits suffice for all S and T sites combined. The
cross term uses CZ on the two totals. The last carries are signs. -/
theorem two_visits (r : I → ℕ) (x y : Word I) :
    maskS r x * maskT r y =
    omegaPhase 3 ^ (parity y).val * singleS (parity x + parity (carries r y)) *
      sgn (parity x * parity (carries r y)) *
      sgn (parity (carries r x)) * sgn (parity (carries r (carries r y))) := by
  rw [maskT,maskS,maskS,← mul_assoc, mul_assoc (omegaPhase 3 ^ _) (singleS _),← combineS]
  ring

end Grouped

namespace Regression
open Grouped

/- The reference implementation is independent of the direct two-visit
compiler. Its amplitudes are indexed by both final reference bits. -/

def chi (k : ℕ) (u : Bit) : ℂ := rootHalf * (omegaPhase k ^ u.val)⁻¹

theorem kick (k : ℕ) (c u : Bit) :
    omegaPhase k ^ (c*(u+c)).val * chi (k+1) (u+c) =
    omegaPhase (k+1) ^ c.val * chi (k+1) u := by
  have ha : c.val + (u+c).val = u.val + 2 * (c*(u+c)).val := by
    have he : c+(u+c) = u := by rw [add_comm c,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    simpa only [he] using xor_val c (u+c)
  have ne : omegaPhase (k+1) ≠ 0 := Complex.exp_ne_zero _
  have h : omegaPhase (k+1)^c.val * omegaPhase (k+1)^(u+c).val =
      omegaPhase (k+1)^u.val * omegaPhase k^(c*(u+c)).val := by
    rw [← pow_add,ha,pow_add,pow_mul,lower]
  unfold chi
  field_simp
  linear_combination -rootHalf * h

def refs (u v : Bit) := chi 2 u * chi 3 v

def kick2 (c : Bit) (f : Bit → Bit → ℂ) (u v : Bit) :=
  sgn (c * (u+c)) * f (u+c) v

def kick3 (c : Bit) (f : Bit → Bit → ℂ) (u v : Bit) :=
  kick2 (c*(v+c)) f u (v+c)

theorem kick2_on (c : Bit) (a : ℂ) :
    kick2 c (fun u v => a * refs u v) = fun u v => (omegaPhase 2 ^ c.val * a) * refs u v := by
  funext u v
  rw [kick2,refs,refs,← sign_bit]
  have h := kick 1 c u
  change omegaPhase 1 ^ (c*(u+c)).val * chi 2 (u+c) = omegaPhase 2 ^ c.val * chi 2 u at h
  linear_combination (a * chi 3 v) * h

theorem kick3_on (c : Bit) (a : ℂ) :
    kick3 c (fun u v => a * refs u v) = fun u v => (omegaPhase 3 ^ c.val * a) * refs u v := by
  funext u v
  rw [kick3,kick2_on]
  simp only [refs]
  have h := kick 2 c v
  change omegaPhase 2 ^ (c*(v+c)).val * chi 3 (v+c) = omegaPhase 3 ^ c.val * chi 3 v at h
  linear_combination (a * chi 2 u) * h

def resource (a b c : Bit) :=
  kick2 ((a+b)*c) (kick2 (a*b) (kick3 (a+b+c) (fun u v => 1 * refs u v)))

theorem resource_exact (a b c u v : Bit) :
    resource a b c u v = omegaPhase 3 ^ (a.val + b.val + c.val) * refs u v := by
  have eq : a.val + b.val + c.val = (a+b+c).val + 2*(a*b).val + 2*((a+b)*c).val := by
    have := xor_val a b
    have := xor_val (a+b) c
    omega
  rw [resource,kick3_on,kick2_on,kick2_on,eq,pow_add,pow_add,pow_mul,pow_mul,lower 2]
  ring

theorem binary (d : Bit) : d = 0 ∨ d = 1 := (by decide : ∀ d : Bit, d = 0 ∨ d = 1) d

theorem read_right [Fintype I] [DecidableEq I] (K : Op A (Word I)) (s : Mask I)
    (z : Report s) (a : A) (x : Word I) :
    (K * readK s z) a x = if project s x = z then K a x else 0 := by
  by_cases h : project s x = z
  · simp [readK,record,Matrix.mul_apply,h,wire,mul_ite]
  simp [readK,record,Matrix.mul_apply,h]

theorem reset_right [Fintype I] [DecidableEq I] (K : Op A (Word I)) (s : Mask I)
    (z : Report s) (a : A) (x : Word I) :
    (K * resetK s z) a x = if project s x = z then K a (clear s x) else 0 := by
  by_cases h : project s x = z
  · simp [resetK,record,Matrix.mul_apply,h,wire,mul_ite]
  simp [resetK,record,Matrix.mul_apply,h]

theorem col_had [Fintype I] [DecidableEq I] (K : Op A (Word I)) (i : I) (a : A) (x : Word I) :
    (K * hadK i) a x =
      ∑ b : Bit, rootHalf * sgn (b*x i) * K a (Function.update x i b) := by
  have eq : (Finset.univ : Finset Bit) = {0,1} := by decide
  have flip : x + Pi.single i 1 = Function.update x i (x i + 1) := by
    ext j
    by_cases e : j = i <;> simp [e]
  rw [had_right,flip,eq,Finset.sum_insert (by simp),Finset.sum_singleton]
  rcases binary (x i) with h | h
  · have he : Function.update x i 0 = x := by rw [← h,Function.update_eq_self]
    simp [h,he]
    ring
  have he : Function.update x i 1 = x := by rw [← h,Function.update_eq_self]
  simp [h,he,show (1:Bit)+1 = 0 by decide]
  ring

/- Sites are zero-indexed here. Site 9 is the old idle control. -/
abbrev Ten := Fin 10
abbrev W := Word Ten

def r₀ : Mask Ten := fun _ => false
def r₂ : Mask Ten := fun i => decide (i = 1)
def read₆ : Mask Ten := fun i => decide (i = 5)
def read₂₅ : Mask Ten := fun i => decide (i = 1 ∨ i = 4)

def fstOps : List (Gate Ten) :=
  [.had 0,.cx 1 2 (by decide),.ccx 3 4 5 (by decide) (by decide) (by decide),
   .rot 3 6,.rot 3 7,.rot 3 8]

def sndOps (z : Bit) : List (Gate Ten) :=
  [.had 1,if z = 1 then .ccx 9 2 4 (by decide) (by decide) (by decide) else .cx 9 3 (by decide)]

def fstLayer : Layer Ten where
  reset := r₀
  observe := read₆
  gates := fstOps
  disjoint := by decide

def sndLayer (z : Bit) : Layer Ten where
  reset := r₂
  observe := read₂₅
  gates := sndOps z
  disjoint := by rcases binary z with rfl | rfl <;> decide

theorem allowed : fstLayer.logical .cliffordT ∧ ∀ z, (sndLayer z).logical .cliffordT := by
  constructor
  · simp [Layer.logical,fstLayer,fstOps,Gate.allowed]
  intro z
  rcases binary z with rfl | rfl <;> simp [Layer.logical,sndLayer,sndOps,Gate.allowed]

def none : Report r₀ := 0
def pub (z : Bit) : Report read₆ := fun _ => z
def environment (b : Bit) : Report r₂ := fun _ => b
def response (u v : Bit) : Report read₂₅ := fun i => if i.val = 1 then u else v

theorem observation₁ (x : W) (z : Bit) :
    project read₆ x = pub z ↔ x 5 = z := by
  constructor
  · intro h; exact congrFun h ⟨5,rfl⟩
  intro h
  ext ⟨i,hi⟩
  have he : i = 5 := of_decide_eq_true hi
  subst i
  exact h

theorem separated (x : W) (b : Bit) :
    project r₂ x = environment b ↔ x 1 = b := by
  constructor
  · intro h; exact congrFun h ⟨1,rfl⟩
  intro h
  ext ⟨i,hi⟩
  have he : i = 1 := of_decide_eq_true hi
  subst i
  exact h

theorem observation₂ (x : W) (u v : Bit) :
    project read₂₅ x = response u v ↔ x 1 = u ∧ x 4 = v := by
  constructor
  · intro h; exact ⟨congrFun h ⟨1,rfl⟩,congrFun h ⟨4,rfl⟩⟩
  rintro ⟨h,e⟩
  ext ⟨i,hi⟩
  rcases (of_decide_eq_true hi : i = 1 ∨ i = 4) with rfl | rfl
  · exact h
  exact e

def first (x : W) (h : Bit) : W :=
  controller 5 (fun u => u 3 * u 4)
    (controller 2 (fun u => u 1) (Function.update x 0 h))

def second (z : Bit) (y : W) (u : Bit) : W :=
  if z = 1 then controller 4 (fun w => w 9 * w 2) (Function.update y 1 u)
  else controller 3 (fun w => w 9) (Function.update y 1 u)

theorem values (x : W) (h z u : Bit) :
    let y := first x h
    let w := second z y u
    y 0 = h ∧ y 1 = x 1 ∧ y 2 = x 2 + x 1 ∧ y 5 = x 5 + x 3 * x 4 ∧ y 9 = x 9 ∧
    w 1 = u ∧ w 3 = (if z = 1 then x 3 else x 3 + x 9) ∧
    w 4 = (if z = 1 then x 4 + x 9 * (x 2 + x 1) else x 4) := by
  rcases binary z with rfl | rfl <;> simp [first,second,controller]

def expense (x : W) := (x 6).val + (x 7).val + (x 8).val

theorem issued (b : Bit) : (if b = 0 then (1:ℂ) else omegaPhase 3) = omegaPhase 3 ^ b.val := by
  rcases binary b with rfl | rfl <;> simp

theorem unobserved₁ (K : Op A W) (a : A) (x : W) :
    (K * gatesOp fstOps) a x =
      ∑ h : Bit, rootHalf * sgn (h*x 0) *
        (omegaPhase 3 ^ expense x * K a (first x h)) := by
  simp only [fstOps,gatesOp,Gate.op,← Matrix.mul_assoc,Matrix.mul_one,col_had,
    wire_mul_entry,rotK,mul_diagonal,issued,expense,pow_add]
  apply Finset.sum_congr rfl
  intro h _
  change _ * (K a (first x h) * omegaPhase 3 ^ (first x h 8).val *
    omegaPhase 3 ^ (first x h 7).val * omegaPhase 3 ^ (first x h 6).val) = _
  have h6 : first x h 6 = x 6 := by simp [first,controller]
  have h7 : first x h 7 = x 7 := by simp [first,controller]
  have h8 : first x h 8 = x 8 := by simp [first,controller]
  rw [h6,h7,h8]
  ring

theorem observed₁ (K : Op A W) (a : A) (x : W) (z : Bit) :
    (K * fstLayer.ideal.K (pub z) none) a x =
      ∑ h : Bit, rootHalf * sgn (h*x 0) * (omegaPhase 3 ^ expense x *
        (if x 5 + x 3 * x 4 = z then K a (first x h) else 0)) := by
  have nil : project r₀ x = none := by
    funext i
    exact Bool.false_ne_true i.property |>.elim
  have eq : clear r₀ x = x := by ext; simp [clear,r₀]
  change (K * (readK read₆ (pub z) * (gatesOp fstOps * resetK r₀ none))) a x = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,reset_right]
  simp only [nil,ite_true,eq,unobserved₁,read_right,observation₁]
  exact Finset.sum_congr rfl fun h _ => by rw [(show first x h 5 = _ from (values x h z z).2.2.2.1)]

theorem unobserved₂ (K : Op A W) (z : Bit) (a : A) (y : W) :
    (K * gatesOp (sndOps z)) a (clear r₂ y) =
      ∑ b : Bit, rootHalf * K a (second z y b) := by
  have eq (b : Bit) : Function.update (clear r₂ y) 1 b = Function.update y 1 b := by
    ext i
    by_cases e : i = 1 <;> simp [e,clear,r₂]
  have hz : clear r₂ y 1 = 0 := by simp [clear,r₂]
  rcases binary z with rfl | rfl <;>
    simp [sndOps,gatesOp,Gate.op,← Matrix.mul_assoc,col_had,wire_mul_entry,eq,hz,second]

theorem observed₂ (K : Op A W) (a : A) (y : W) (z u v b : Bit) :
    (K * (sndLayer z).ideal.K (response u v) (environment b)) a y =
      if y 1 = b ∧ second z y u 4 = v then rootHalf * K a (second z y u) else 0 := by
  change (K * (readK read₂₅ (response u v) * (gatesOp (sndOps z) * resetK r₂ (environment b)))) a y = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,reset_right]
  have h (j : Bit) : second z y j 1 = j := by
    rcases binary z with rfl | rfl <;> simp [second,controller]
  simp only [separated,unobserved₂,read_right,observation₂,h]
  by_cases he : y 1 = b
  · simp only [he,true_and,ite_true]
    rw [Finset.sum_eq_single u]
    · simp [mul_ite]
    · intro i _ hi
      simp [hi]
    simp
  simp [he]

def answer (z u v b : Bit) : Mat W := Matrix.of fun w x =>
  ∑ h : Bit, rootHalf * sgn (h*x 0) * (omegaPhase 3 ^ expense x *
    (if x 5 + x 3 * x 4 = z then
      if x 1 = b ∧ second z (first x h) u 4 = v then
        rootHalf * (1 : Mat W) w (second z (first x h) u) else 0
      else 0))

/-- G4 for all columns, before tracing the old second bit. -/
theorem double (z u v b : Bit) :
    (sndLayer z).ideal.K (response u v) (environment b) *
      fstLayer.ideal.K (pub z) none = answer z u v b := by
  ext w x
  rw [observed₁,answer,of_apply]
  apply Finset.sum_congr rfl
  intro h _
  have ho := observed₂ (1 : Mat W) w (first x h) z u v b
  rw [Matrix.one_mul,show first x h 1 = x 1 from (values x h z u).2.1] at ho
  rw [ho]

def charged (z u v b r t : Bit) : Mat W := Matrix.of fun w x =>
  ∑ h : Bit, rootHalf * sgn (h*x 0) * (resource (x 6) (x 7) (x 8) r t *
    (if x 5 + x 3 * x 4 = z then
      if x 1 = b ∧ second z (first x h) u 4 = v then
        rootHalf * (1 : Mat W) w (second z (first x h) u) else 0
      else 0))

theorem restored (z u v b r t : Bit) : charged z u v b r t = refs r t • answer z u v b := by
  ext w x
  simp only [charged,answer,of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [resource_exact,expense]
  ring

def factor10 := amp (Fintype.card W) * amp (Fintype.card W)

/-- The first public bit selects an unrelated second routing. The
four private reports are entirely unrestricted and include site 9. -/
theorem new_partition (z u v b r t : Bit) (g h i j : W) :
    refs r t • (run Fin.val (sndLayer z) i j (environment b) (response u v) *
      run Fin.val fstLayer g h none (pub z)) =
      (factor10 * factor10) • charged z u v b r t := by
  have hr : Function.Injective (Fin.val (n:=10)) := Fin.val_injective
  have hb := cliffordT _ hr _ (allowed.2 z) i j (environment b) (response u v)
  have hf := cliffordT _ hr _ allowed.1 g h none (pub z)
  rw [hb,hf,Matrix.smul_mul,Matrix.mul_smul,smul_smul,double,restored]
  rw [smul_smul,smul_smul,mul_assoc,mul_comm (refs r t)]
  rfl

def envEquiv : Bit ≃ Report r₂ where
  toFun := environment
  invFun w := w ⟨1,rfl⟩
  left_inv _ := rfl
  right_inv w := by
    funext ⟨i,hi⟩
    have h : i = 1 := of_decide_eq_true hi
    subst i
    rfl

/-- Trace the bath only after multiplying the two amplitudes. -/
theorem two_branches (z u v : Bit) :
    ((sndLayer z).ideal.branch (response u v)).comp (fstLayer.ideal.branch (pub z)) =
    kraus (answer z u v) := by
  have hn (w : Report r₀) : w = none := by
    funext i; exact (Bool.false_ne_true i.property).elim
  have h₁ : fstLayer.ideal.branch (pub z) = act (fstLayer.ideal.K (pub z) none) := by
    change (∑ w : Report r₀, act (fstLayer.ideal.K (pub z) w)) = _
    rw [Finset.sum_eq_single none]
    · intro w _ h; exact (h (hn w)).elim
    simp
  rw [h₁]
  apply LinearMap.ext
  intro m
  change kraus (fun a : Report r₂ => (sndLayer z).ideal.K (response u v) a)
    (act (fstLayer.ideal.K (pub z) none) m) = _
  rw [kraus_apply,kraus_apply]
  symm
  apply Fintype.sum_equiv envEquiv
  intro b
  rw [act_mul,← double]
  rfl

theorem arbitrary_input (z u v : Bit) (ρ : Mat (W × R)) (w w' : W) (r s : R) :
    withRef R (((sndLayer z).ideal.branch (response u v)).comp (fstLayer.ideal.branch (pub z)))
      ρ (w,r) (w',s) =
      ∑ b, ∑ x, ∑ y, answer z u v b w y * ρ (y,r) (x,s) * star (answer z u v b w' x) := by
  rw [two_branches,withRef_apply,kraus_apply,Matrix.sum_apply]
  simp only [act_apply,Matrix.mul_apply,conjTranspose_apply,submatrix_apply,Finset.sum_mul]

end Regression

namespace Grouped
variable [Fintype I] [DecidableEq I]

theorem sum_uniform [Fintype E] [Nonempty E] [Fintype A] (U : Op B A) :
    (∑ _ : E, act (amp (Fintype.card E) • U)) = act U := by
  apply LinearMap.ext
  intro m
  rw [LinearMap.sum_apply]
  simp only [act_apply,conjTranspose_smul,amp_star,
    Matrix.smul_mul,Matrix.mul_smul,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  rw [mul_comm (Fintype.card E : ℂ),amp_norm Fintype.card_pos,one_smul]

def instrument (r : I → ℕ) (l : Layer I) (z : Report l.observe) : Process (Word I) (Word I) :=
  ∑ a : Report l.reset, ∑ h : Word I, ∑ k : Word I, act (run r l h k a z)

theorem instrument_eq (r : I → ℕ) (hr : Function.Injective r) (l : Layer I)
    (hl : l.logical .cliffordT) (z : Report l.observe) : instrument r l z = l.ideal.branch z := by
  unfold instrument
  simp only [cliffordT r hr l hl,← smul_smul]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_uniform,sum_uniform]

end Grouped

namespace Regression

/-- Allow even the preceding and all fresh faults to be concentrated
on the same block. The bound and the fixed-record bra are for the
very same Kraus term. Neither report determines the entering error. -/
theorem concentrated [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    {c : CSS I L} (M : Checks c J K)
    {ax : Word J → Word I} {az : Word K → Word I} {bad radius U X Y D Cs r : ℕ}
    (hx : Check.Reliable M.bit ax bad radius U X Y)
    (hz : Check.Reliable M.phase az bad radius U X Y)
    (spread : Check.Spread M.phase D) (dist : c.Corrects r)
    {trial : Word J → Word I} (sm : Check.Small M.bit trial radius Cs)
    (sp : Check.Spread M.bit D)
    {a b prev fresh : ℕ} (f : RecoveryFault I J K) (p : Error I)
    (hp : wt p ≤ a*(b*prev+fresh)) (hf : f.charge ≤ a*fresh)
    (hb : (1+U*(1+D))*a ≤ b)
    (hm : (1+D)*(a*fresh) ≤ bad)
    (hs : a*(b*prev+fresh) + U*((1+D)*(a*fresh)) ≤ radius)
    (hc : (1+2*X)*(a*(b*prev+fresh)) + (Y+U)*((1+D)*(a*fresh)) ≤ 2*r)
    (h₁ : b*fresh ≤ radius) (h₂ : (1+Cs*D)*(b*fresh) ≤ 2*r)
    (s : Word J × Word K) :
    ∃ (q : Error I) (α : ℂ), wt q ≤ b*fresh ∧
      f.actual M ax az s * (pauli p * c.encode) = α • (pauli q * c.encode) ∧
      ∀ raw, ∃ β : ℂ, ∀ l,
        (f.actual M ax az s * (pauli p * c.encode)) raw l =
          if l = M.readLabel trial raw then β else 0 := by
  have h := Nat.mul_le_mul_left (1+D) hf
  obtain ⟨q,hq,α,e⟩ := f.fresh_exit M hx hz spread dist p s (h.trans hm)
    ((Nat.add_le_add hp (Nat.mul_le_mul_left _ h)).trans hs)
    ((Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ h)).trans hc)
  have bound : wt q ≤ b*fresh := by
    refine hq.trans ((Nat.mul_le_mul_left _ hf).trans ?_)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hb
  refine ⟨q,α,bound,e,fun raw => ?_⟩
  refine ⟨if raw + q.1 ∈ c.words then α * (sgn (pair q.2 (raw+q.1)) * c.norm) else 0,?_⟩
  intro l
  have x := (wt_parts q).1.trans bound
  rw [e,Matrix.smul_apply,smul_eq_mul,M.read_bra sm sp dist q (x.trans h₁)
    ((Nat.mul_le_mul_left _ x).trans h₂)]
  by_cases ho : l = M.readLabel trial raw <;> simp [ho,mul_ite]

end Regression

/-! ## Fixed unused positions, with exact read and reset indices -/

namespace Padding
variable {P : Type} [Fintype I] [DecidableEq I] [DecidableEq P] (e : I ↪ P)

open Function

def put (x : Word I) : Word P :=
  fun j => if h : ∃ i, e i = j then x h.choose else 0

omit [DecidableEq I] in
@[simp] theorem at_image (x : Word I) (i : I) : put e x (e i) = x i := by
  have h : ∃ u, e u = e i := ⟨i,rfl⟩
  simp only [put,dite_eq_left h,e.injective h.choose_spec]

omit [DecidableEq I] in
theorem off_image (x : Word I) {j : P} (h : ¬∃ i, e i = j) : put e x j = 0 := by
  simp [put,h]

omit [DecidableEq I] in
theorem faithful : Injective (put e) := by
  intro x y h
  ext i
  simpa using congrFun h (e i)

theorem updated (x : Word I) (i : I) (b : Bit) :
    put e (update x i b) = update (put e x) (e i) b := by
  funext j
  by_cases h : ∃ u, e u = j
  · obtain ⟨u,rfl⟩ := h
    by_cases hu : u = i
    · simp [hu]
    simp [hu]
  have n : j ≠ e i := fun he => h ⟨_,he.symm⟩
  rw [off_image e _ h,update_of_ne n,off_image e _ h]

theorem shift (x : Word I) (i : I) (b : Bit) :
    put e (x + Pi.single i b) = put e x + Pi.single (e i) b := by
  funext j
  by_cases h : ∃ u, e u = j
  · obtain ⟨u,rfl⟩ := h
    simp [Pi.single_apply,e.injective.eq_iff]
  have n : j ≠ e i := fun he => h ⟨_,he.symm⟩
  rw [off_image e _ h,Pi.add_apply,off_image e _ h,Pi.single_eq_of_ne n,add_zero]

def move : Gate I → Gate P
  | .had i => .had (e i)
  | .rot k i => .rot k (e i)
  | .cx i j h => .cx (e i) (e j) (e.injective.ne h)
  | .ccx i j t h a b =>
    .ccx (e i) (e j) (e t) (e.injective.ne h) (e.injective.ne a) (e.injective.ne b)

def marked (s : Mask I) : Mask P := fun j =>
  decide (∃ i, s i = true ∧ e i = j)

omit [DecidableEq I] in
theorem known (s : Mask I) (i : I) : marked e s (e i) = s i := by
  simp [marked,e.injective.eq_iff]

def whereAt (s : Mask I) : {i // s i = true} ≃ {j // marked e s j = true} := by
  refine Equiv.ofBijective (fun i => ⟨e i,by rw [known,i.property]⟩) ⟨?_,?_⟩
  · exact fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  intro j
  obtain ⟨i,hi,h⟩ := of_decide_eq_true j.property
  exact ⟨⟨i,hi⟩,Subtype.ext h⟩

def send (s : Mask I) : Report s ≃ Report (marked e s) :=
  (whereAt e s).arrowCongr (Equiv.refl Bit)

omit [DecidableEq I] in
theorem report (s : Mask I) (x : Word I) (z : Report s) :
    project (marked e s) (put e x) = send e s z ↔ project s x = z := by
  have h : project (marked e s) (put e x) = send e s (project s x) := by
    funext j
    obtain ⟨i,rfl⟩ := (whereAt e s).surjective j
    change put e x (e i) = project s x ((whereAt e s).symm ((whereAt e s) i))
    rw [at_image,Equiv.symm_apply_apply]
    rfl
  rw [h,(send e s).injective.eq_iff]

omit [DecidableEq I] in
theorem erase (s : Mask I) (x : Word I) : clear (marked e s) (put e x) = put e (clear s x) := by
  funext j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    simp [clear,known]
  simp [clear,off_image e _ h]

omit [Fintype I] in
theorem sites (u : Gate I) : (move e u).onSites = u.onSites.map e := by
  cases u <;> simp [move,Gate.onSites]

def request (l : Layer I) : Layer P where
  reset := marked e l.reset
  observe := marked e l.observe
  gates := l.gates.map (move e)
  disjoint := by
    rw [List.pairwise_map]
    apply l.disjoint.imp
    intro a b h
    rw [sites,sites]
    apply Finset.disjoint_left.mpr
    intro j hj h' 
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨u,hu,hu'⟩ := Finset.mem_map.mp h'
    exact Finset.disjoint_left.mp h hi (e.injective hu' ▸ hu)

theorem legal {row : Row} {l : Layer I} (h : l.logical row) :
    (request e l).logical row := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have he := h _ hv
  cases v <;> exact he

variable [Fintype P]

theorem gate (K : Op A (Word P)) (g : Gate I) (a : A) (x : Word I) :
    (K * (move e g).op) a (put e x) = ((K * wire (put e)) * g.op) a x := by
  cases g with
  | had i =>
    rw [move,Gate.op,Gate.op,Grouped.had_right,Grouped.had_right,wire_mul_entry,
      wire_mul_entry,at_image,shift]
  | rot k i =>
    rw [move,Gate.op,Gate.op,rotK,rotK,mul_diagonal,mul_diagonal,wire_mul_entry,at_image]
  | cx i j h | ccx i t j h _ _ =>
    simp only [move,Gate.op,wire_mul_entry,controller,at_image,shift]

theorem gates (K : Op A (Word P)) (us : List (Gate I)) :
    K * gatesOp (us.map (move e)) * wire (put e) =
      K * wire (put e) * gatesOp us := by
  induction us with
  | nil => simp [gatesOp]
  | cons u us ih =>
    rw [List.map_cons,gatesOp,gatesOp,← Matrix.mul_assoc,← Matrix.mul_assoc (K * wire _),← ih]
    ext a x
    rw [wire_mul_entry,gate]

theorem transparent (l : Layer I) (z : Report l.observe) (a : Report l.reset) :
    (request e l).ideal.K (send e l.observe z) (send e l.reset a) * wire (put e) =
      wire (put e) * l.ideal.K z a := by
  let R := readK (marked e l.observe) (send e l.observe z)
  have obs : R * wire (put e) = wire (put e) * readK l.observe z := by
    ext y x
    unfold R
    rw [wire_mul_entry,Regression.read_right]
    simp only [readK,record,of_apply,report]
    rfl
  change (R * (gatesOp (l.gates.map (move e)) * resetK (marked e l.reset) (send e l.reset a))) *
    wire (put e) = wire (put e) * (readK l.observe z * (gatesOp l.gates * resetK l.reset a))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc (wire _),← obs,← Matrix.mul_assoc (R * wire _),← gates]
  ext y x
  rw [wire_mul_entry,Regression.reset_right,Regression.reset_right,wire_mul_entry]
  simp only [report,erase]
end Padding

namespace Padding
variable [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] (e : I ↪ P)

/-- Only the requested output positions are decoded. Unused positions
are protected throughout the call and are zero again on every branch. -/
theorem simulation (r : P → ℕ) (hr : Function.Injective r)
    (l : Layer I) (hl : l.logical .cliffordT) (z : Report l.observe) :
    (Grouped.instrument r (request e l) (send e l.observe z)).comp (act (wire (put e))) =
    (act (wire (put e))).comp (l.ideal.branch z) := by
  rw [Grouped.instrument_eq _ hr _ (legal e hl) (send e l.observe z)]
  apply LinearMap.ext
  intro ρ
  simp only [LinearMap.comp_apply,Instrument.branch,kraus_apply,map_sum,act_mul]
  symm
  apply Fintype.sum_equiv (send e l.reset)
  intro a
  rw [transparent e l z a]

end Padding

/-! ## A compiler rule for physical calls on one installation

A call has a physical program and a depth measured in units of the
current cover. Its proof acts on arbitrary continuations on that same
bank. In particular the complete fine history is passed on, including
when the caller keeps only a coarser answer. This permits repeated use
of a physical construction without attaching a channel assumption to
an instruction or assuming that incoming faults have been averaged.
-/

namespace Program
variable [DecidableEq I] [Fintype I] [Fintype E] [DecidableEq E] {p : ℕ}

theorem runWith_bind (π : Program I Z) (k : Z → Program I D)
    (noise : Noise I E p) (h : Past I) (F : D → Past I → Process (Word I × E) Q) :
    (π.bind k).runWith noise h F =
      π.runWith noise h (fun z h' => (k z).runWith noise h' F) := by
  induction π generalizing h with
  | done => rfl
  | ask l next ih => simp only [bind,runWith,ih]

end Program

namespace Compiler
variable {l n : ℕ}

structure Frame (n : ℕ) (A : Type) where
  atMem : ∀ (E : Type) [Fintype E] [DecidableEq E], Boundary (Bits n × E) A

/-- Fixed ports and graph. The strategy and decoder fields of the
layout are never used. The compiler installs both at the end. -/
structure Bank (l n : ℕ) where
  layout : Installation l n
  price : ℕ
  b : ℕ
  slots : ℕ
  cap : ℕ
  denom : ℕ

namespace Bank
variable (g : Bank l n)

def port : Frame n (Bits l) := ⟨fun E _ _ => g.layout.boundary E⟩

def result [Fintype A] (s : Frame n A) {E : Type} [Fintype E] [DecidableEq E] (prev : ℕ)
    (F : Process (Bits n × E) (Bits n × E)) (G : Process A (Bits l)) :=
  Intervals (g.layout.boundary E) g.b g.cap (s.atMem E) prev F G

variable [Fintype A] [Fintype B] [Fintype C] [Fintype Z]

def Valid (s : Frame n A) (t : Frame n B) (π : Program (Fin n) Z)
    (V : Z → Process A B) :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (p : ℕ), p*g.denom ≤ n →
  ∀ (noise : Program.Noise (Fin n) E p) (h : Past (Fin n)) (prev : ℕ), prev ≤ g.slots*p →
  ∀ (F : Z → Past (Fin n) → Process (Bits n × E) (Bits n × E))
    (G : Z → Process B (Bits l)),
    (∀ z h' f, f ≤ g.slots*p → g.result t f (F z h') (G z)) →
    g.result s prev (π.runWith noise h F) (∑ z, (G z).comp (V z))

def Can (s : Frame n A) (t : Frame n B) (q : ℕ) (V : Z → Process A B) : Prop :=
  ∃ π : Program (Fin n) Z, π.Every (Layer.physical .cliffordT g.layout.graph) ∧
    π.depth ≤ q*g.price ∧ g.Valid s t π V

def Do (s : Frame n A) (t : Frame n B) (q : ℕ) (U : Process A B) : Prop :=
  g.Can s t q (fun _ : Unit => U)

def Map (s : Frame n A) (t : Frame n B) (q : ℕ) (U : Op B A) : Prop :=
  g.Do s t q (act U)

variable {g} {s : Frame n A} {t : Frame n B} {u : Frame n C}
  {q d : ℕ} {V : Z → Process A B}

namespace Can

theorem weaken (h : g.Can s t q V) (le : q ≤ d) : g.Can s t d V := by
  obtain ⟨π,hw,ht,hv⟩ := h
  exact ⟨π,hw,ht.trans (Nat.mul_le_mul_right _ le),hv⟩

theorem bind [Fintype D] (h : g.Can s t q V) {U : Z → D → Process B C}
    (k : ∀ z, g.Can t u d (U z)) :
    g.Can s u (q+d) (fun y => ∑ z, (U z y).comp (V z)) := by
  obtain ⟨π,hw,ht,hv⟩ := h
  choose K hK cost correct using k
  refine ⟨π.bind K,Program.every_bind hw hK,?_,?_⟩
  · rw [add_mul]
    exact (Program.depth_bind π cost).trans (Nat.add_le_add_right ht _)
  intro E _ _ _ p hp noise past prev hprev F G tail
  rw [Program.runWith_bind]
  have he : (∑ y, (G y).comp (∑ z, (U z y).comp (V z))) =
      ∑ z, (∑ y, (G y).comp (U z y)).comp (V z) := by
    apply LinearMap.ext
    intro ρ
    simp only [LinearMap.sum_apply,LinearMap.comp_apply,map_sum]
    rw [Finset.sum_comm]
  rw [he]
  exact hv E p hp noise past prev hprev _ _ (fun z h' f hf =>
    correct z E p hp noise h' f hf F G tail)

theorem relabel [Fintype D] (h : g.Can s t q V) (e : D ≃ Z) :
    g.Can s t q (V ∘ e) := by
  obtain ⟨π,hw,ht,hv⟩ := h
  refine ⟨π.bind (fun z => .done (e.symm z)),Program.every_bind hw (fun _ => trivial),?_,?_⟩
  · exact (π.depth_bind (a:=0) (fun _ => le_rfl)).trans ht
  intro E _ _ _ p hp noise past prev hprev F G tail
  rw [Program.runWith_bind]
  have hs : (∑ z, (G (e.symm z)).comp (V z)) =
      ∑ y, (G y).comp ((V ∘ e) y) :=
    Fintype.sum_equiv e.symm _ _ (fun z => by simp)
  rw [← hs]
  exact hv E p hp noise past prev hprev (fun z => F (e.symm z)) _
    (fun z => tail (e.symm z))

theorem on_input [Fintype D] {r : Frame n D} {W : Process D A}
    (h : g.Can s t q V) (k : g.Do r s d W) :
    g.Can r t (d+q) (fun z => (V z).comp W) := by
  simpa only [Fintype.sum_unique] using
    Can.bind k (U:=fun _ => V) (fun _ => h)

theorem on_output {W : Process B C} (h : g.Can s t q V) (k : g.Do t u d W) :
    g.Can s u (q+d) (fun z => W.comp (V z)) := by
  obtain ⟨π,hw,ht,hv⟩ := h
  obtain ⟨K,hK,hc,hk⟩ := k
  let L := fun z : Z => K.bind (fun _ => .done z)
  have cl (z : Z) : (L z).depth ≤ d*g.price :=
    (K.depth_bind (a:=0) (fun _ => le_rfl)).trans hc
  refine ⟨π.bind L,Program.every_bind hw (fun _ => Program.every_bind hK (fun _ => trivial)),?_,?_⟩
  · rw [add_mul]
    exact (Program.depth_bind π cl).trans (Nat.add_le_add_right ht _)
  intro E _ _ _ p hp noise past prev hprev F G tail
  rw [Program.runWith_bind]
  apply hv E p hp noise past prev hprev _ (fun z => (G z).comp W)
  intro z h' f hf
  have hh := hk E p hp noise h' f hf (fun _ => F z) (fun _ => G z) (fun _ => tail z)
  rw [Fintype.sum_unique] at hh
  unfold L
  rw [Program.runWith_bind]
  exact hh

end Can

namespace Map
variable {M : Op B A} {N : Op C B}

theorem seq (h : g.Map s t q M) (k : g.Map t u d N) :
    g.Map s u (q+d) (N*M) := by
  have ha : (act N).comp (act M) = act (N*M) := LinearMap.ext (act_mul N M)
  simpa only [Map,Do,ha] using Can.on_output (V:=fun _ : Unit => act M) h k

theorem weaken (h : g.Map s t q M) (le : q ≤ d) : g.Map s t d M := Can.weaken h le

end Map

def chooseStep {code : Layer (Fin l) → Type}
    (build : ∀ a, a.logical .cliffordT → code a) (fallback : ∀ a, code a)
    (a : Layer (Fin l)) : code a := by
  classical
  exact if h : a.logical .cliffordT then build a h else fallback a

def drive (π : ∀ a : Layer (Fin l), Program (Fin n) (Report a.observe)) :
    Strategy (Fin l) (Fin n) where
  State := Unit
  start := ()
  step _ a := (π a).bind (fun z => .done (z,()))

def attachStrategy (g : Bank l n)
    (π : ∀ a : Layer (Fin l), Program (Fin n) (Report a.observe)) : Installation l n :=
  {g.layout with strategy := drive π, decoder := g.layout.standardDecoder g.cap}

structure Safe (g : Bank l n) (q C overhead : ℕ) : Prop where
  hb : 1 ≤ g.b
  hs : 1 ≤ g.slots
  graph : g.layout.graph.bounded C
  distance : g.layout.code.Corrects g.cap
  margin : ∀ p : ℕ, p*g.denom ≤ n → g.b*(g.slots*p) + g.slots*p ≤ g.cap
  count : q*g.price ≤ C*overhead
  rate : g.denom ≤ C

theorem install {count C overhead : ℕ} (h : g.Safe count C overhead)
    (calls : ∀ a : Layer (Fin l), a.logical .cliffordT →
      g.Can g.port g.port count a.ideal.branch) :
    ∃ m : Installation l n, m.graph = g.layout.graph ∧ m.k = g.layout.k ∧
      m.Simulates .cliffordT C overhead := by
  classical
  choose build hw hc hs using calls
  let π := chooseStep (code := fun a => Program (Fin n) (Report a.observe))
    build (fun _ => .done 0)
  have pick (a : Layer (Fin l)) (ha : a.logical .cliffordT) : π a = build a ha := by
    simp [π,chooseStep,ha]
  have paid (p : ℕ) (hp : p*C ≤ n) := (Nat.mul_le_mul_left p h.rate).trans hp
  refine ⟨g.attachStrategy π,rfl,rfl,Installation.simulates_of_local _ h.hb h.hs h.graph
    ?_ rfl h.distance (fun p hp => h.margin p (paid p hp)) (fun a => a.ideal.branch)
    (fun _ _ _ => rfl) ?_⟩
  · intro state a ha
    change ((π a).bind (fun z => Program.done (z,()))).Every _ ∧
      ((π a).bind (fun z => Program.done (z,()))).depth ≤ _
    rw [pick a ha]
    exact ⟨Program.every_bind (hw a ha) (fun _ => trivial),
      ((build a ha).depth_bind (a:=0) (fun _ => le_rfl)).trans ((hc a ha).trans h.count)⟩
  intro E _ _ _ p hp
  refine ⟨fun _ => g.layout.boundary E,rfl,?_,?_⟩
  · intro _ f hf
    apply Boundary.enlarge
    exact (Nat.mul_le_mul_left _ hf).trans
      ((Nat.le_add_right _ _).trans (h.margin p (paid _ hp)))
  intro state a ha z noise past prev hprev F G tail
  let R := Report a.observe
  let k := fun x : R => if x = z then G else 0
  let f := fun (x : R) (p' : Past (Fin n)) => if x = z then F () p' else 0
  have legal : ∀ x h' w, w ≤ g.slots*p → g.result g.port w (f x h') (k x) := by
    intro x h' w hle
    by_cases e : x = z
    · simp only [f,k,e,ite_true]
      exact tail () h' w hle
    simp only [f,k,e,ite_false]
    exact Intervals.reject _ _
  have step := hs a ha E p (paid p hp) noise past prev hprev f k legal
  have hsum : (∑ x, (k x).comp (a.ideal.branch x)) = G.comp (a.ideal.branch z) := by
    rw [Finset.sum_eq_single z]
    · simp [k]
    · intro y _ hy
      simp [k,hy]
    simp
  rw [hsum,← pick a ha] at step
  let resume : R × Unit → Past (Fin n) → Process (Bits n × E) (Bits n × E) :=
    (g.attachStrategy π).strategy.select z F
  change g.result g.port prev
    (((π a).bind (fun y => .done (y,()))).runWith noise past resume) _
  rw [Program.runWith_bind]
  have he : (fun y h' => (Program.done (y,())).runWith noise h' resume) = f := by
    funext y h'
    by_cases e : y = z
    · simp [Program.runWith,resume,Strategy.select,f,e]
    simp [Program.runWith,resume,Strategy.select,f,e]
  rw [he]
  exact step

/-- A reversible input inclusion and an output restriction on one
fixed board. Only the action of release on the protected subspace will
be used. No dependence on the request or on a fault history. -/
structure Ports (g : Bank l n) (t : Frame n A) (J : Op A (Bits l)) (fee : ℕ) where
  release : Process A (Bits l)
  restore : release.comp (act J) = LinearMap.id
  load : g.Map g.port t fee J
  unload : g.Do t g.port fee release

theorem Ports.pass {J : Op A (Bits l)} {fee : ℕ} (p : g.Ports s J fee)
    {U : Z → Process A A} {W : Z → Process (Bits l) (Bits l)}
    (c : g.Can s s q U) (h : ∀ z, (U z).comp (act J) = (act J).comp (W z)) :
    g.Can g.port g.port (fee+q+fee) W := by
  have k := (c.on_input p.load).on_output p.unload
  have eq : (fun z => p.release.comp ((U z).comp (act J))) = W := by
    funext z
    rw [h,← LinearMap.comp_assoc,p.restore,LinearMap.id_comp]
  rwa [eq] at k

theorem from_grid [DecidableEq I] [Fintype I] {r : I → ℕ} (hr : Function.Injective r)
    (e : Fin l ↪ I) {t : Frame n (Word I)} {fee count C overhead : ℕ}
    (p : g.Ports t (wire (Padding.put e)) fee)
    (h : g.Safe (fee+count+fee) C overhead)
    (build : ∀ a : Layer I, a.logical .cliffordT → g.Can t t count (Grouped.instrument r a)) :
    ∃ m : Installation l n, m.graph = g.layout.graph ∧ m.k = g.layout.k ∧
      m.Simulates .cliffordT C overhead := by
  apply install h
  intro a ha
  exact p.pass ((build (Padding.request e a) (Padding.legal e ha)).relabel
    (Padding.send e a.observe)) (Padding.simulation e r hr a ha)

namespace Do
variable {M : Process A B} {N : Process B C}

theorem seq (h : g.Do s t q M) (k : g.Do t u d N) :
    g.Do s u (q+d) (N.comp M) := Can.on_output h k

theorem weaken (h : g.Do s t q M) (le : q ≤ d) : g.Do s t d M := Can.weaken h le

end Do

theorem Can.ret {W : Z → Op B A} {U : Z → Op C B}
    (h : g.Can s t q (fun z => act (W z))) (k : ∀ z, g.Map t u d (U z)) :
    g.Do s u (q+d) (kraus fun z => U z * W z) := by
  have hk := h.bind (U:=fun z (_ : Unit) => act (U z)) k
  have eq : (∑ z, (act (U z)).comp (act (W z))) = kraus (fun z => U z * W z) := by
    exact Finset.sum_congr rfl (fun z _ => LinearMap.ext (act_mul _ _))
  rwa [eq] at hk

theorem Can.pre {W : Z → Op C B} {M : Op B A}
    (h : g.Can t u d (fun z => act (W z))) (k : g.Map s t q M) :
    g.Can s u (q+d) (fun z => act (W z * M)) := by
  have eq : (fun z => (act (W z)).comp (act M)) = fun z => act (W z * M) :=
    funext fun z => LinearMap.ext (act_mul _ _)
  rw [← eq]
  exact h.on_input k

theorem Map.unit (g : Bank l n) (s : Frame n A) [DecidableEq A] :
    g.Map s s 0 (1 : Mat A) := by
  refine ⟨.done (),trivial,by simp [Program.depth],?_⟩
  intro E _ _ _ p hp noise past prev hprev F G tail
  have e : act (1 : Mat A) = LinearMap.id := LinearMap.ext fun ρ => by simp [act_apply]
  simp only [Program.runWith,Fintype.sum_unique,e,LinearMap.comp_id]
  exact tail _ _ _ hprev

theorem Can.pass [Fintype D] [DecidableEq D] (h : g.Can s t q V) (read : Z → D) :
    g.Can s t q (fun y => ∑ z, if read z = y then V z else 0) := by
  obtain ⟨π,hw,ht,hv⟩ := h
  refine ⟨π.bind (fun z => .done (read z)),Program.every_bind hw (fun _ => trivial),?_,?_⟩
  · exact (π.depth_bind (a:=0) (fun _ => le_rfl)).trans ht
  intro E _ _ _ p hp noise past prev hprev F G tail
  rw [Program.runWith_bind]
  have hs : (∑ z, (G (read z)).comp (V z)) =
      ∑ y, (G y).comp (∑ z, if read z = y then V z else 0) := by
    symm
    apply LinearMap.ext
    intro ρ
    simp only [LinearMap.sum_apply,LinearMap.comp_apply,map_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_eq_single (read z)]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    simp
  rw [← hs]
  exact hv E p hp noise past prev hprev (fun z => F (read z)) _
    (fun z => tail (read z))

end Bank
end Compiler

namespace Grouped
variable [Fintype I] [DecidableEq I]

/-- Alternative to the two corrected receivers. Exchange a selected
subset with zero, transform the whole second block and exchange back.
The complementary plus state is then independent of the data. -/
def mixBits (S : Finset I) (x y : Word I) : Word I := fun i => if i ∈ S then y i else x i

def exchange (S : Finset I) : Equiv.Perm (Word I × Word I) where
  toFun p := (mixBits S p.1 p.2,mixBits S p.2 p.1)
  invFun p := (mixBits S p.1 p.2,mixBits S p.2 p.1)
  left_inv p := by
    ext i <;> by_cases h : i ∈ S <;> simp [mixBits,h]
  right_inv p := by
    ext i <;> by_cases h : i ∈ S <;> simp [mixBits,h]

omit [Fintype I] in
theorem swap_value (S : Finset I) (x y : Word I) :
    (x + part S (y + part S x),y + part S x + part S (x + part S (y + part S x))) =
      (mixBits S x y,mixBits S y x) := by
  have add (a b : Bit) : a + (b+a) = b := by
    rw [add_comm b,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have add' (a b : Bit) : a + b + a = b := by rw [add_assoc,add]
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [mixBits,h,add,add']

theorem swap_program (S : Finset I) :
    shear (part S) * (reverseShear (part S) * shear (part S)) = wire (exchange S) := by
  rw [shear,reverseShear,wire_mul,wire_mul]
  exact congrArg wire (funext fun p => swap_value S p.1 p.2)

theorem mix_zero (S : Finset I) (x : Word I) :
    mixBits S x 0 = part Sᶜ x ∧ mixBits S 0 x = part S x := by
  constructor <;> ext i <;> by_cases h : i ∈ S <;> simp [h,mixBits]

theorem mix_test (S : Finset I) (y b x : Word I) :
    mixBits S y b = part Sᶜ x ↔ Agree S y x ∧ Agree Sᶜ b 0 := by
  constructor
  · intro e
    constructor
    · intro i hi
      simpa [mixBits,hi] using congrFun e i
    intro i hi
    have h : i ∈ S := by simpa using hi
    simpa [mixBits,h] using congrFun e i
  rintro ⟨h,hb⟩
  ext i
  by_cases hi : i ∈ S
  · simp [mixBits,hi,hb _ (by simpa)]
  simp [mixBits,hi,h _ hi]

def exchanged (S : Finset I) := wire (exchange S) *
  (((1 : Mat (Word I)) ⊗ₖ fourier I) * (wire (exchange S) * attach (Word I) (0 : Word I)))

theorem exchanged_entry (S : Finset I) (y b x : Word I) :
    exchanged S (y,b) x = H S y x * H Sᶜ b 0 := by
  have phase : pair (mixBits S b y) (part S x) = ∑ i ∈ S, y i * x i := by
    rw [← part_self,part_pair]
    apply Finset.sum_congr rfl
    intro i hi
    simp [mixBits,hi]
  rw [exchanged,wire_left,← Matrix.mul_assoc,attach,wire_mul_entry,wire_mul_entry]
  change (((1 : Mat (Word I)) ⊗ₖ fourier I)
    (mixBits S y b,mixBits S b y) (mixBits S x 0,mixBits S 0 x)) = _
  rw [(mix_zero S x).1,(mix_zero S x).2,kronecker_apply,Matrix.one_apply]
  simp only [fourier,of_apply,phase,amp_all,mix_test,H,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,sgn_zero,mul_one]
  by_cases a : Agree S y x <;> by_cases c : Agree Sᶜ b 0 <;> simp [a,c]
  rw [mul_right_comm,← pow_add,Finset.card_add_card_compl]

theorem independent_work (S : Finset I) :
    exchanged S = ((1 : Mat (Word I)) ⊗ₖ H Sᶜ) * (attach (Word I) (0 : Word I) * H S) := by
  ext ⟨y,b⟩ x
  rw [exchanged_entry,← Matrix.mul_assoc,Matrix.mul_apply]
  simp [attach,wire_mul_entry,Matrix.one_apply,ite_mul,mul_comm]

end Grouped

theorem discard_prepared [Fintype A] [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D]
    (U : Op B A) (V : Mat D) (h : Vᴴ * V = 1) (d : D) :
    (discard D).comp (act (((1 : Mat B) ⊗ₖ V) * (attach B d * U))) = act U := by
  apply LinearMap.ext
  intro ρ
  rw [LinearMap.comp_apply,← act_mul,← act_mul]
  have h₁ := tensor_discard (1 : Mat B) (single_isometry h).1 (act (attach B d) (act U ρ))
  simp only [kraus_apply,Fintype.sum_unique,act_apply,conjTranspose_one,one_mul,mul_one] at h₁
  rw [act_apply,act_apply,act_apply,h₁]
  ext i j
  rw [discard_apply,Finset.sum_eq_single d]
  · simp [attach,wire,Matrix.mul_apply,apply_ite (starRingEnd ℂ),ite_mul,mul_ite]
  · intro e _ he
    simp [attach,wire,Matrix.mul_apply,he]
  simp

theorem discard_is_sum [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D] :
    discard (A:=B) D = kraus (fun d => (attach B d)ᴴ) := by
  apply LinearMap.ext
  intro ρ
  ext i j
  rw [discard_apply,kraus_apply,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun d _ => by
    rw [act_apply,conjTranspose_conjTranspose,attach,wire_mul_entry]
    exact (attach_contract _ _ _ _).symm

theorem discard_separated [Fintype A] [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D]
    [Fintype Z] [DecidableEq Z] (f : A → B) (z : A → Z) (h : Z → D)
    (hi : Function.Injective h) :
    (discard D).comp (act (wire (fun a => (f a,h (z a))))) = kraus (record f z) := by
  apply LinearMap.ext
  intro ρ
  ext i j
  rw [LinearMap.comp_apply,discard_apply,kraus_apply,Matrix.sum_apply]
  simp only [act_apply,Matrix.mul_apply,conjTranspose_apply,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=Z))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=Z))]
  apply Finset.sum_congr rfl
  intro b _
  by_cases e : i = f b <;> by_cases e' : j = f a <;>
    simp [wire,record,e,e',apply_ite (starRingEnd ℂ),ite_mul,mul_ite,hi.eq_iff]
  simp only [eq_comm]

namespace Compiler
open Grouped
namespace Bank
variable {l n : ℕ} {g : Bank l n}
  [Fintype I] [DecidableEq I] {t : Frame n (Word I)}

/-- Two live arrays. No selected transform, read, layer,
permutation, or arbitrary circuit in this interface. -/
structure Pair (g : Bank l n) (t : Frame n (Word I)) (cost : ℕ) where
  space : Frame n (Word I × Word I)
  blank : g.Map t space cost (attach (Word I) (0 : Word I))
  drop : g.Do space t cost (discard (Word I))
  read : g.Can space t cost (fun b : Word I => act ((attach (Word I) b)ᴴ))
  flip : g.Map space space cost ((1 : Mat (Word I)) ⊗ₖ fourier I)
  add : ∀ S, g.Map space space cost (shear (part S))
  reverse : ∀ S, g.Map space space cost (reverseShear (part S))

namespace Pair
variable {cost : ℕ} (p : g.Pair t cost)

include p in
theorem swap (S : Finset I) :
    g.Map p.space p.space (3*cost) (wire (exchange S)) := by
  rw [← swap_program]
  exact ((p.add S).seq (p.reverse S) |>.seq (p.add S)).weaken (by omega)

include p in
theorem selectH (S : Finset I) : g.Map t t (9*cost) (H S) := by
  have h : g.Map t p.space (8*cost) (exchanged S) :=
    (((p.blank.seq (p.swap S)).seq p.flip).seq (p.swap S)).weaken (by omega)
  rw [independent_work] at h
  have a := Do.seq h p.drop
  rw [discard_prepared _ _ (by rw [H_adjoint,H_sq])] at a
  exact a.weaken (by omega)

include p in
theorem privateReset (s : Mask I) : g.Do t t (4*cost) (kraus (resetK s)) := by
  have k : g.Map t p.space (3*cost) (separate s) :=
    ((p.blank.seq (p.add (mask s))).seq (p.reverse (mask s))).weaken (by omega)
  rw [private_swap] at k
  have a := Do.seq k p.drop
  rw [discard_separated _ _ (fill s) (Function.LeftInverse.injective (project_fill s))] at a
  exact a.weaken (by omega)

include p in
theorem retainedRead (s : Mask I) : g.Can t t (3*cost) (fun z => act (readK s z)) := by
  have a := (Can.pre p.read (p.blank.seq (p.add (mask s)))).pass (project s)
  have h (z : Report s) :
      (∑ w, if project s w = z then
        act ((attach (Word I) w)ᴴ * (shear (part (mask s)) * attach (Word I) (0 : Word I)))
        else 0) = act (readK s z) := by
    rw [Finset.sum_eq_single (fill s z)]
    · simp [retained]
    · intro w _ hw
      by_cases e : project s w = z
      · have n : fill s z ≠ w := Ne.symm hw
        simp only [e,ite_true,retained,n,ite_false]
        exact LinearMap.ext fun ρ => by simp [act_apply]
      simp [e]
    simp
  simp only [h] at a
  exact a.weaken (by omega)

include p in
theorem layer {q : ℕ} (a : Layer I)
    (diag : g.Map t t q (diagonal (chord a.gates))) :
    g.Can t t (25*cost+q) a.ideal.branch := by
  have mid : g.Map t t (9*cost + q + 9*cost) (gatesOp a.gates) := by
    rw [grouped _ a.disjoint]
    exact ((p.selectH _).seq diag).seq (p.selectH _)
  have rd := (p.retainedRead a.observe).pre mid
  have k := rd.on_input (p.privateReset a.reset)
  have e : (fun z => (act (readK a.observe z * gatesOp a.gates)).comp (kraus (resetK a.reset))) =
      a.ideal.branch := by
    funext z
    apply LinearMap.ext
    intro ρ
    rw [LinearMap.comp_apply,kraus_apply,map_sum]
    change _ = kraus (fun b => readK a.observe z * (gatesOp a.gates * resetK a.reset b)) ρ
    rw [kraus_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [act_mul,Matrix.mul_assoc]
  rw [e] at k
  exact k.weaken (by omega)

end Pair

end Bank
end Compiler

/-! ## A bounded number of coherent arrays

Each computed word is added into a live target. The proof retains the
source, restores the named spare registers and charges the inverse calls.
The dimensions R and I are different: R counts whole registers, and
is bounded before choosing any of the growing side lengths.
-/

namespace Compiler
open Grouped Routing
namespace Bank
variable {l n : ℕ} {g : Bank l n}
  [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

abbrev Tape (R I : Type) := R → Word I

namespace Tape

def addAt (j : R) (x : Word I) (w : Tape R I) := w + Pi.single j x

omit [Fintype I] [DecidableEq I] [Fintype R] in
theorem hit (j : R) (x : Word I) (w : Tape R I) : addAt j x w j = w j + x := by
  simp [addAt]

omit [Fintype I] [DecidableEq I] [Fintype R] in
theorem miss {i j : R} (h : i ≠ j) (x : Word I) (w : Tape R I) : addAt j x w i = w i := by
  simp [addAt,h]

omit [Fintype I] [DecidableEq I] [Fintype R] in
theorem twice (j : R) (x : Word I) (w : Tape R I) : addAt j x (addAt j x w) = w := by
  funext i
  by_cases h : i = j
  · subst i; rw [hit,hit,add_twice]
  rw [miss h,miss h]

omit [Fintype I] [DecidableEq I] [Fintype R] in
theorem commute (i j : R) (x y : Word I) (w : Tape R I) :
    addAt i x (addAt j y w) = addAt j y (addAt i x w) := add_right_comm _ _ _

def Clean (F : Finset R) (w : Tape R I) := ∀ i ∈ F, w i = 0

omit [Fintype I] [DecidableEq I] [Fintype R] in
theorem Clean.after {F : Finset R} {w : Tape R I} (h : Clean F w) {j : R}
    (off : j ∉ F) (x : Word I) : Clean F (addAt j x w) :=
  fun i hi => (miss (fun e : i = j => off (e ▸ hi)) x w).trans (h _ hi)

omit [Fintype I] [DecidableEq I] [Fintype R] in
theorem Clean.shrink {F : Finset R} {w : Tape R I} (h : Clean F w) (j : R) :
    Clean (F.erase j) w := fun _ hi => h _ (Finset.mem_of_mem_erase hi)

def run (g : Bank l n) (t : Frame n (Tape R I)) (q : ℕ) (f : Tape R I → Tape R I) :=
  g.Map t t q (wire f)

variable {t : Frame n (Tape R I)} {q d : ℕ}
  {P Q : Tape R I → Tape R I}

theorem run.then_run (hp : run g t q P) (hq : run g t d Q) : run g t (q+d) (Q ∘ P) := by
  unfold run
  rw [← wire_mul]
  exact Map.seq hp hq

theorem run.relax (hp : run g t q P) (h : q ≤ d) : run g t d P :=
  Map.weaken hp h

abbrev update (i j : R) (f : Word I → Word I) (w : Tape R I) := addAt j (f (w i)) w

/-- Oracle on the clean subspace with an arbitrary old target. A
caller can choose any disjoint set of at least 2q other registers. -/
def Able (g : Bank l n) (t : Frame n (Tape R I)) (q : ℕ) (f : Word I → Word I) :=
  ∀ (i j : R), i ≠ j → ∀ F : Finset R, i ∉ F → j ∉ F → 2*q ≤ F.card →
    ∃ P, run g t (5^q) P ∧ ∀ w, Clean F w → P w = update i j f w

variable {f u : Word I → Word I}

theorem Able.one (h : ∀ i j : R, i ≠ j → run g t 1 (update i j f)) :
    Able g t 0 f := fun i j hij _ _ _ _ => ⟨_,h i j hij,fun _ _ => rfl⟩

theorem Able.zero (g : Bank l n) (t : Frame n (Tape R I)) :
    Able g t 0 (fun _ => 0) := by
  apply Able.one
  intro i j _
  have eq : wire (update i j (fun _ => (0 : Word I))) = 1 := by
    ext y x
    simp [wire,update,addAt,Matrix.one_apply]
  unfold run
  rw [eq]
  exact (Map.unit g t).weaken (by decide)

theorem Able.weaken (a : Able g t q f) (h : q ≤ d) : Able g t d f := by
  intro i j hij F hi hj hc
  obtain ⟨P,hp,e⟩ := a i j hij F hi hj (by omega)
  exact ⟨P,hp.relax (Nat.pow_le_pow_right (by decide) h),e⟩

theorem Able.plus (a : Able g t q f) (b : Able g t d u) :
    Able g t (q+d+1) (fun x => f x + u x) := by
  intro i j hij F hi hj hc
  obtain ⟨P,hp,p⟩ := a i j hij F hi hj (by omega)
  obtain ⟨Q,hq,k⟩ := b i j hij F hi hj (by omega)
  have left : 5^q ≤ 5^(q+d) := Nat.pow_le_pow_right (by decide) (by omega)
  have right : 5^d ≤ 5^(q+d) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨_,(hp.then_run hq).relax (by rw [pow_succ]; omega),?_⟩
  intro w hw
  rw [Function.comp_apply,p _ hw,k _ (hw.after hj _)]
  simp only [update,miss hij]
  simp [addAt,Pi.single_add,add_assoc]

theorem Able.serial (a : Able g t q f) (b : Able g t d u) :
    Able g t (q+d+1) (u ∘ f) := by
  intro i j hij F hi hj hc
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  have ri : r ≠ i := by rintro rfl; contradiction
  have rj : r ≠ j := by rintro rfl; contradiction
  have len := Finset.card_erase_of_mem hr
  have off : r ∉ F.erase r := Finset.notMem_erase _ _
  obtain ⟨P,hp,p⟩ := a i r ri.symm (F.erase r) (by simp [hi]) off (by omega)
  obtain ⟨Q,hq,k⟩ := b r j rj (F.erase r) off (by simp [hj]) (by omega)
  have left : 5^q ≤ 5^(q+d) := Nat.pow_le_pow_right (by decide) (by omega)
  have right : 5^d ≤ 5^(q+d) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨_,((hp.then_run hq).then_run hp).relax (by rw [pow_succ]; omega),?_⟩
  intro w hw
  have z := hw.shrink r
  have z' := z.after off (f (w i))
  rw [Function.comp_apply,Function.comp_apply,p _ z,k _ z',p _ (z'.after
    (show j ∉ F.erase r by simp [hj]) _)]
  simp only [update,hit,hw _ hr,zero_add,miss hij,miss ri.symm,Function.comp_apply]
  rw [commute r j,twice]


abbrev andAt (a b j : R) (w : Tape R I) := addAt j (w a * w b) w

def Toffoli (g : Bank l n) (t : Frame n (Tape R I)) :=
  ∀ r s j : R, r ≠ s → r ≠ j → s ≠ j → run g t 1 (andAt r s j)

theorem Able.times (a : Able g t q f) (b : Able g t d u) (c : Toffoli g t) :
    Able g t (q+d+1) (fun x => f x * u x) := by
  intro i j hij F hi hj hc
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  have lr := Finset.card_erase_of_mem hr
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < (F.erase r).card by omega)
  have ls := Finset.card_erase_of_mem hs
  obtain ⟨sr,ms⟩ := Finset.mem_erase.mp hs
  have ri : r ≠ i := by rintro rfl; contradiction
  have rj : r ≠ j := by rintro rfl; contradiction
  have si : s ≠ i := by rintro rfl; contradiction
  have sj : s ≠ j := by rintro rfl; contradiction
  let G := (F.erase r).erase s
  have nr : r ∉ G := by simp [G]
  have ns : s ∉ G := by simp [G]
  have ni : i ∉ G := by simp [G,hi]
  have nj : j ∉ G := by simp [G,hj]
  have len : 2*(q+d) ≤ G.card := by unfold G; omega
  obtain ⟨P,hp,p⟩ := a i r ri.symm G ni nr (by omega)
  obtain ⟨Q,hq,k⟩ := b i s si.symm G ni ns (by omega)
  have left : 5^q ≤ 5^(q+d) := Nat.pow_le_pow_right (by decide) (by omega)
  have right : 5^d ≤ 5^(q+d) := Nat.pow_le_pow_right (by decide) (by omega)
  have pos := Nat.one_le_pow (q+d) 5 (by decide)
  have h := (((hp.then_run hq).then_run (c r s j sr.symm rj sj)).then_run hq).then_run hp
  refine ⟨_,h.relax (by rw [pow_succ]; omega),?_⟩
  intro w hw
  have z : Clean G w := (hw.shrink r).shrink s
  have z₁ := z.after nr (f (w i))
  have z₂ := z₁.after ns (u (w i))
  have z₃ := z₂.after nj (f (w i) * u (w i))
  have z₄ := z₁.after nj (f (w i) * u (w i))
  simp only [Function.comp_apply]
  rw [p _ z,k _ z₁]
  simp only [update,andAt,hit,miss ri.symm,miss sr.symm,miss sr,hw _ hr,hw _ ms,zero_add]
  rw [k _ z₃]
  simp only [update,miss hij,miss si.symm,miss ri.symm]
  rw [commute s j,twice,p _ z₄]
  simp only [update,miss hij,miss ri.symm]
  rw [commute r j,twice]

theorem linear (copy : ∀ i j, i ≠ j → run g t 1 (update i j id))
    {D : Type} [Fintype D] [DecidableEq D] {X : D → Type}
    [∀ d, Fintype (X d)] [∀ d, DecidableEq (X d)]
    (e : Grid X ≃ I)
    (axis : ∀ i j, i ≠ j → ∀ (d : D) (c : Grid X → X d → Bit),
      run g t 1 (update i j (fun x => line d c (x ∘ e) ∘ e.symm)))
    (a : Formula X) : Able g t a.size (fun x => a.eval (x ∘ e) ∘ e.symm) := by
  induction a with
  | keep =>
    have h : (fun x : Word I => (Formula.keep (X:=X)).eval (x ∘ e) ∘ e.symm) = id := by
      funext x i; simp [Formula.eval]
    rw [h]
    exact (Able.one copy).weaken (by simp [Formula.size])
  | zero => exact (Able.zero _ _).weaken (Nat.zero_le _)
  | axis d c => exact (Able.one fun i j ne => axis i j ne d c).weaken (Nat.zero_le _)
  | plus a b ha hb =>
    exact ha.plus hb
  | serial a b ha hb =>
    have h := hb.serial ha
    rw [add_comm b.size] at h
    simpa [Formula.size,Formula.eval,Function.comp_def] using h


def initial (i : R) (x : Word I) : Tape R I := Pi.single i x

omit [Fintype I] [DecidableEq I] [Fintype R] in
theorem unload {i j : R} (ne : i ≠ j) (x : Word I) (M : Tape R I → Tape R I)
    (h₁ : M (initial i x) = update i j f (initial i x))
    (h₂ : M (update i j f (initial i x)) = update i j f (update i j f (initial i x))) :
    M (initial i x) j = f x ∧ M (M (initial i x)) = initial i x := by
  rw [h₁,h₂]
  simp only [update,hit,miss ne,twice]
  simp [initial,ne.symm]

/-- Conjugation on the actual starting subspace. No inverse is inferred
from agreement on an image or from a partial trace. -/
theorem restore {i j : R} {M : Tape R I → Tape R I} (d : Word I → ℂ)
    (he : ∀ x, M (initial i x) j = f x ∧ M (M (initial i x)) = initial i x) :
    wire M * (diagonal (fun w : Tape R I => d (w j)) * (wire M * wire (initial (I:=I) i))) =
    wire (initial (I:=I) i) * diagonal (fun x => d (f x)) := by
  ext w x
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,wire_mul_entry,wire_mul_entry,mul_diagonal,
    mul_diagonal,(he x).1]
  simp only [wire,of_apply,(he x).2]

end Tape

/-- A finite rack, initialized with the input on a single register.
The scratch cardinal is in whole grids and is independent of |I|. -/
structure Rack (g : Bank l n) (s : Frame n (Word I)) (R : Type)
    [Fintype R] [DecidableEq R] (capacity : ℕ) where
  tape : Frame n (Tape R I)
  src : R
  dst : R
  apart : src ≠ dst
  spare : Finset R
  away : src ∉ spare ∧ dst ∉ spare
  room : 2*capacity ≤ spare.card
  start : g.Map s tape 1 (wire (Tape.initial src))
  release : Process (Tape R I) (Word I)
  stop : g.Do tape s 1 release
  restore : release.comp (act (wire (Tape.initial src))) = LinearMap.id
  copy : ∀ i j, i ≠ j → Tape.run g tape 1 (Tape.update i j id)
  mask : ∀ i j, i ≠ j → ∀ S, Tape.run g tape 1 (Tape.update i j (part S))
  product : Tape.Toffoli g tape
  position : I
  sign : g.Map tape tape 1 (diagonal (fun w : Tape R I => sgn (parity (w dst))))
  phase : g.Map tape tape 1 (diagonal
    (fun w : Tape R I => omegaPhase 3 ^ (w dst position).val))

namespace Rack
variable {t : Frame n (Word I)} {capacity : ℕ} (r : g.Rack t R capacity)
  {q : ℕ} {f : Word I → Word I}

def price (q : ℕ) := 1 + 5^q + 2 + 5^q + 1

theorem apply_phase (a : Tape.Able g r.tape q f) (h : q ≤ capacity)
    (d : Word I → ℂ)
    (gate : g.Map r.tape r.tape 2 (diagonal (fun w : Tape R I => d (w r.dst)))) :
    g.Map t t (price capacity) (diagonal (fun x => d (f x))) := by
  obtain ⟨M,hm,e⟩ := a.weaken h r.src r.dst r.apart r.spare r.away.1 r.away.2 r.room
  have he (x : Word I) :
      M (Tape.initial r.src x) r.dst = f x ∧
      M (M (Tape.initial r.src x)) = Tape.initial r.src x := by
    have clean : Tape.Clean r.spare (Tape.initial r.src x) :=
      fun j hj => Pi.single_eq_of_ne (fun h : j = r.src => r.away.1 (h ▸ hj)) _
    exact Tape.unload r.apart x M (e _ clean) (e _ (clean.after r.away.2 _))
  have k := Do.seq (Map.seq (Map.seq (Map.seq r.start hm) gate) hm) r.stop
  rw [Tape.restore d he] at k
  have eq : r.release.comp (act (wire (Tape.initial (I:=I) r.src) * diagonal (fun x => d (f x)))) =
      act (diagonal (fun x => d (f x))) := by
    have fact : act (wire (Tape.initial (I:=I) r.src) * diagonal (fun x => d (f x))) =
        (act (wire (Tape.initial (I:=I) r.src))).comp (act (diagonal (fun x => d (f x)))) :=
      LinearMap.ext fun ρ => (act_mul _ _ ρ).symm
    rw [fact,← LinearMap.comp_assoc,r.restore,LinearMap.id_comp]
  rw [eq] at k
  exact k

theorem character (a : Tape.Able g r.tape q f) (h : q ≤ capacity) :
    g.Map t t (price capacity) (diagonal (fun x => sgn (parity (f x)))) :=
  r.apply_phase a h (fun y => sgn (parity y)) (r.sign.weaken (by decide))

theorem select (S : Finset I) : Tape.Able g r.tape 0 (part S) :=
  Tape.Able.one fun i j hij => r.mask i j hij S

end Rack

namespace Map
variable {t : Frame n (Word I)} {f u : Word I → ℂ} {q d : ℕ}

theorem together (a : g.Map t t q (diagonal f)) (b : g.Map t t d (diagonal u)) :
    g.Map t t (q+d) (diagonal fun x => f x * u x) := by
  rw [← diagonal_mul_diagonal,add_comm]
  exact b.seq a

end Map

namespace Rack
variable {t : Frame n (Word I)} {capacity : ℕ} (r : g.Rack t R capacity)
  {q d : ℕ} {f u : Word I → Word I}

theorem fixedT (a : Tape.Able g r.tape q f) (h : q ≤ capacity) :
    g.Map t t (price capacity) (diagonal (fun x => omegaPhase 3 ^ (f x r.position).val)) :=
  r.apply_phase a h (fun y => omegaPhase 3 ^ (y r.position).val)
    (r.phase.weaken (by decide))

theorem fixedS (a : Tape.Able g r.tape q f) (h : q ≤ capacity) :
    g.Map t t (price capacity) (diagonal (fun x => singleS (f x r.position))) := by
  have k := (r.phase.seq r.phase)
  rw [diagonal_mul_diagonal] at k
  exact r.apply_phase a h (fun y => singleS (y r.position)) k

theorem double_sign {S : Finset I} (a : Tape.Able g r.tape q f)
    (h : q + 1 ≤ capacity) :
    g.Map t t (price capacity) (diagonal fun x => sgn (∑ i ∈ S, x i * f x i)) := by
  have b := (r.select S).times a r.product
  have k := r.character b (by omega)
  simpa [parity,ite_mul] using k

theorem triple_sign {S : Finset I} (a : Tape.Able g r.tape q f) (b : Tape.Able g r.tape d u)
    (h : q + d + 2 ≤ capacity) :
    g.Map t t (price capacity) (diagonal fun x => sgn (∑ i ∈ S, x i * (f x i * u x i))) :=
  r.double_sign (a.times b r.product) h
end Rack

section Lanes
variable {D : Type} [Fintype D] [LinearOrder D] {X : D → Type}
  [∀ d, Fintype (X d)] [∀ d, LinearOrder (X d)]

def budget (b : ℕ) := b*(2*b+4) + 1 + (4*b+1) + (2*b+1)

def reserve (b : ℕ) := 8*budget b + 20

/-- Each input lane supports its own binary matrix simultaneously
with every other line of this direction. -/
structure Lanes (g : Bank l n) (t : Frame n (Word (Grid X))) (R : Type)
    [Fintype R] [DecidableEq R] extends Rack g t R (reserve (Fintype.card D)) where
  axis : ∀ i j, i ≠ j → ∀ (d : D) (c : Grid X → X d → Bit),
      Tape.run g tape 1 (Tape.update i j (line d c))

namespace Lanes
variable {t : Frame n (Word (Grid X))} (r : g.Lanes t R)
  {q : ℕ} {f : Word (Grid X) → Word (Grid X)}

local notation "B" => budget (Fintype.card D)
local notation "N" => reserve (Fintype.card D)

theorem available (a : Formula X) (h : a.size ≤ B) : Tape.Able g r.tape B a.eval := by
  have k := Tape.linear r.copy (Equiv.refl (Grid X)) r.axis a
  exact k.weaken h

theorem perm (p : Equiv.Perm (Grid X)) :
    Tape.Able g r.tape B (fun x => x ∘ p) := by
  obtain ⟨a,l,h⟩ := Formula.permute p
  have ha := r.available a (l.trans (by unfold budget; omega))
  rwa [show (fun x => x ∘ p) = a.eval from (funext h).symm]

theorem total : Tape.Able g r.tape B (fun x => fun _ => parity x) := by
  obtain ⟨a,l,h⟩ := Formula.total (X:=X)
  have ha := r.available a (by rw [l]; unfold budget; omega)
  rwa [show (fun x => fun _ => parity x) = a.eval from (funext fun x => funext (h x)).symm]

theorem prior : Tape.Able g r.tape B (fun x => past ordinal Finset.univ x) := by
  obtain ⟨a,l,h⟩ := Formula.exclusive (X:=X)
  have ha := r.available a (l.trans (by unfold budget; omega))
  rwa [show (fun x => past ordinal Finset.univ x) = a.eval from (funext fun x => funext (h x)).symm]

theorem carryWord (a : Tape.Able g r.tape q f) :
    Tape.Able g r.tape (q+B+1+q+1) (fun x => carries ordinal (f x)) :=
  (a.serial r.prior).times a r.product

include r in
theorem phases (S T : Finset (Grid X)) :
    g.Map t t (5*Rack.price N)
      (diagonal (fun x => maskS ordinal (part S x) * maskT ordinal (part T x))) := by
  have a := r.toRack.select S
  have b := r.toRack.select T
  have c := r.carryWord b
  have d := r.carryWord a
  have e := r.carryWord c
  have h₁ := r.toRack.fixedT (b.serial r.total) (by unfold reserve; omega)
  have h₂ := r.toRack.fixedS ((a.serial r.total).plus (c.serial r.total)) (by unfold reserve; omega)
  have h₃ := r.toRack.character ((a.serial r.total).times c r.product) (by unfold reserve; omega)
  have h₄ := r.toRack.character d (by unfold reserve; omega)
  have h₅ := r.toRack.character e (by unfold reserve; omega)
  have z (x y : Word (Grid X)) : parity ((fun _ => parity x) * y) = parity x * parity y := by
    simp [parity,Finset.mul_sum]
  simp only [Function.comp_apply,z] at h₁ h₂ h₃
  simp only [two_visits]
  exact ((((h₁.together h₂).together h₃).together h₄).together h₅).weaken (by omega)

include r in
theorem diagonal_program (us : List (Gate (Grid X)))
    (dis : us.Pairwise fun u v => Disjoint u.onSites v.onSites)
    (h : ∀ u ∈ us, u.allowed .cliffordT false) :
    g.Map t t (7*Rack.price N) (diagonal (chord us)) := by
  let m := Mix.compile us
  have a := r.perm m.first
  have b := r.perm m.next
  have kz := r.toRack.double_sign (S:=m.picks .cz) a (by unfold reserve; omega)
  have kt := r.toRack.triple_sign (S:=m.picks .ccz) a b (by unfold reserve; omega)
  have kp := r.phases (m.picks .s) (m.picks .t)
  have hs : chord us = fun x => score ordinal m (x,x ∘ m.first,x ∘ m.next) := by
    funext x
    rw [← Mix.pack us dis h x,← Mix.phased,score,Mix.pulse,
      (masks ordinal numbered _ _).1,(masks ordinal numbered _ _).2]
  rw [hs]
  exact ((kp.together kz).together kt).weaken (by omega)

include r in
theorem compile (p : g.Pair t 1) (a : Layer (Grid X)) (h : a.logical .cliffordT) :
    g.Can t t (25+7*Rack.price N) a.ideal.branch :=
  p.layer a (r.diagonal_program _ a.disjoint h)

include r in
/-- Reduction for all adaptive trees on a padded grid. The physical
inputs are whole-register loads and discards, global transforms,
masked additions, full reads, pointwise products, line additions,
a character and a fixed-address T, with bound and graph common to all. -/
theorem fixed_grid (p : g.Pair t 1) {fee C overhead : ℕ}
    (e : Fin l ↪ Grid X) (ports : g.Ports t (wire (Padding.put e)) fee)
    (safe : g.Safe (fee+(25+7*Rack.price N)+fee) C overhead) :
    ∃ m : Installation l n, m.graph = g.layout.graph ∧ m.k = g.layout.k ∧
      m.Simulates .cliffordT C overhead := by
  apply install safe
  intro a ha
  have h := Padding.legal e ha
  have run := r.compile p (Padding.request e a) h
  apply ports.pass (run.relabel (Padding.send e a.observe))
  intro z
  have hz := Padding.simulation e ordinal numbered a ha z
  rw [Grouped.instrument_eq _ numbered _ h (Padding.send e a.observe z)] at hz
  exact hz

end Lanes
end Lanes
end Bank
end Compiler

/-! ## One integer choice for all width and depth tradeoffs

The spare and the data orders refer to actual places. An order
multiplier fixed before L,r absorbs the loss in the D2 lists. With
the reusable phase address the working grid needs no extra positions.
-/
namespace Scale

theorem root {m a : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) :
    1 ≤ rootScale m a ∧ a ≤ rootScale m a ^ m ∧ rootScale m a ^ m ≤ 2^m * a := by
  have lo : 1 ≤ rootScale m a ∧ a ≤ rootScale m a ^ m := by
    rw [rootScale,dite_eq_left hm]
    exact Nat.find_spec (root_exists hm a)
  refine ⟨lo.1,lo.2,?_⟩
  by_cases h : rootScale m a = 1
  · simp only [h,one_pow]
    exact Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) ha
  have he : (rootScale m a - 1)^m < a := by
    by_contra! hh
    have hr : rootScale m a ≤ rootScale m a - 1 := by
      have hw : 1 ≤ rootScale m a - 1 := by omega
      conv_lhs => rw [rootScale,dite_eq_left hm]
      exact Nat.find_min' _ ⟨hw,hh⟩
    omega
  calc
    _ ≤ (2*(rootScale m a-1))^m := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ he.le

theorem cover {a b : ℕ} (hb : 1 ≤ b) : a ≤ divUp a b * b :=
  (divUp_le hb).mp le_rfl

theorem positive {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ divUp a b := by
  by_contra! h
  have e : divUp a b = 0 := by omega
  have hi := cover (a:=a) hb
  rw [e,zero_mul] at hi
  omega

theorem one {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : divUp a b = 1 :=
  le_antisymm ((divUp_le (ha.trans hab)).mpr (by simpa)) (positive ha (ha.trans hab))

theorem round {a b : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) : divUp a b * b ≤ 2 * a := by
  have h := Nat.div_mul_le_self (a+b-1) b
  unfold divUp
  omega

def block (m s : ℕ) := rootScale (m+2) s ^ (m+1)

def batches (m t s w : ℕ) := divUp t (block m s) ^ m * divUp s w

theorem thin {t r : ℕ} (m : ℕ) (hr : 1 ≤ r) (h : r ≤ t) :
    batches m t t r ≤ (2^(m+2)*2) * divUp (t^2) r := by
  obtain ⟨hb,hlo,hhi⟩ := root (m:=m+2) (by omega) (hr.trans h)
  let b := rootScale (m+2) t
  have hb' : 1 ≤ b := hb
  have hg : divUp t (block m t) ≤ b := by
    change divUp t (b^(m+1)) ≤ b
    rw [divUp_le (Nat.one_le_pow _ b hb'),mul_comm]
    exact hlo.trans_eq (pow_succ b (m+1))
  have hq : divUp t (block m t)^m ≤ 2^(m+2)*t :=
    (Nat.pow_le_pow_left hg m).trans ((Nat.pow_le_pow_right hb' (by omega : m ≤ m+2)).trans hhi)
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [batches,mul_assoc,mul_assoc]
  calc
    _ ≤ (2^(m+2)*t)*(2*t) := Nat.mul_le_mul hq (round hr h)
    _ = (2^(m+2)*2)*t^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (cover hr)

theorem wide {m t r s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (large : t^m*r ≤ s^(m+1)) :
    batches m t s s ≤ (2^(m+2)*2) * divUp (t^2) r := by
  let a := block m s
  have ha : 1 ≤ a := Nat.one_le_pow _ _ (root (m:=m+2) (by omega) hs).1
  have htwo : 2^m ≤ 2^(m+2)*2 :=
    (Nat.pow_le_pow_right (by decide) (by omega : m ≤ m+2)).trans
      (Nat.le_mul_of_pos_right _ (by decide))
  change divUp t a ^ m * divUp s s ≤ _
  rw [one hs le_rfl,mul_one]
  by_cases h : t ≤ a
  · rw [one ht h,one_pow]
    exact Nat.mul_pos ((Nat.one_le_pow _ 2 (by decide)).trans htwo)
      (positive (Nat.one_le_pow _ _ ht) hr)
  have upper : t^m*r ≤ a^(m+2) := by
    have hc := (root (m:=m+2) (by omega) hs).2.1
    refine large.trans ((Nat.pow_le_pow_left hc (m+1)).trans_eq ?_)
    unfold a block
    rw [← pow_mul,← pow_mul,Nat.mul_comm (m+2)]
  have hg : (divUp t a)^m * a^m ≤ 2^m*t^m := by
    rw [← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left (round ha (by omega)) _
  have hh : divUp t a ^ m * r ≤ 2^m * t^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.one_le_pow m a ha)
    calc
      _ = ((divUp t a)^m * a^m) * r := by ring
      _ ≤ (2^m*t^m)*r := Nat.mul_le_mul_right _ hg
      _ ≤ 2^m * a^(m+2) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ upper
      _ ≤ _ := by
        rw [pow_add a,mul_comm (a^m),← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [mul_assoc]
  exact hh.trans (Nat.mul_le_mul htwo (cover hr))

/-- The precise inputs to the bank. Bounds are relative to one
chosen grid and its own sweep widths, including the shortest piece. -/
structure Plan (m L r : ℕ) where
  side : ℕ
  data : ℕ
  spare : ℕ
  exact_side : side = rootScale m L
  positive : 1 ≤ side
  room : side ≤ data
  work : 1 ≤ spare
  count : L ≤ side^m
  lower : L*r ≤ data^m*spare
  upper : data^m*spare ≤ (2^(m+1)*2^m)*L*r
  cost : batches m side data spare ≤ (2^(m+2)*2)*divUp (side^2) r

theorem plan {m L r : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ L) (hr : 1 ≤ r) :
    Nonempty (Plan m L r) := by
  let t := rootScale m L
  obtain ⟨ht,cl,ch⟩ := root hm hl
  have ub : t^m*r ≤ (2^(m+1)*2^m)*L*r := by
    rw [mul_assoc _ _ L]
    exact Nat.mul_le_mul_right _ (ch.trans (Nat.le_mul_of_pos_left _ (by positivity))) 
  by_cases h : r ≤ t
  · exact ⟨⟨t,t,r,rfl,ht,le_rfl,hr,cl,Nat.mul_le_mul_right _ cl,ub,thin m hr h⟩⟩
  let s := rootScale (m+1) (t^m*r)
  obtain ⟨hs,lo,hi⟩ := root (m:=m+1) (by omega) (Nat.mul_pos (Nat.one_le_pow m t ht) hr)
  have ts : t ≤ s := by
    by_contra! hn
    have small := Nat.pow_lt_pow_left hn (by omega : m+1 ≠ 0)
    rw [pow_succ t] at small
    exact small.not_ge ((Nat.mul_le_mul_left _ (by omega : t ≤ r)).trans lo)
  refine ⟨⟨t,s,s,rfl,ht,ts,hs,cl,?_,?_,wide ht hs hr lo⟩⟩
  · rw [← pow_succ]
    exact (Nat.mul_le_mul_right r cl).trans lo
  rw [← pow_succ]
  rw [mul_assoc _ _ L, mul_assoc (2^(m+1))]
  exact hi.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ch))

end Scale

namespace Compiler
open Bank Routing
variable {l m r n : ℕ}

abbrev FieldOfSites (m s : ℕ) := Fin m → Fin s
abbrev Roles (m : ℕ) := Fin (2 * reserve m + 2)

def unitCalls (m : ℕ) := 1 + (25 + 7*Rack.price (reserve m)) + 1

/-- An intermediate resource interface. The fee is in units of the
same complete array calls as the load and disposal of a register.
Neither an instruction program nor any adaptive guarantee is a field. -/
structure ArrayData (m l r K : ℕ) (p : Scale.Plan m l r) where
  n : ℕ
  bank : Bank l n
  loss : ℕ
  entry : Fin l ↪ FieldOfSites m p.side
  main : Frame n (Word (FieldOfSites m p.side))
  io : bank.Ports main (wire (Padding.put entry)) 1
  pair : bank.Pair main 1
  lanes : bank.Lanes (D:=Fin m) (X:=fun _ => Fin p.side) main (Roles m)
  positive : 1 ≤ n
  lower : p.data^m*p.spare ≤ K*n
  upper : n ≤ K*(p.data^m*p.spare)
  degree : bank.layout.graph.bounded K
  price : bank.price ≤ K*Scale.batches m p.side p.data p.spare
  distance : bank.layout.code.Corrects bank.cap
  cap : n < (bank.cap+1)*loss
  retained : 1 ≤ bank.b
  slots : 1 ≤ bank.slots
  denom : (bank.b+1)*bank.slots*loss ≤ bank.denom
  bound : bank.denom ≤ K

def allowance (m K : ℕ) :=
  K + K*(2^(m+1)*2^m) + unitCalls m*(K*(2^(m+2)*2))

theorem margin {b h loss den cap p : ℕ}
    (hm : n < (cap+1)*loss) (hd : (b+1)*h*loss ≤ den) (hp : p*den ≤ n) :
    b*(h*p) + h*p ≤ cap := by
  by_contra! hn
  have he : (cap+1)*loss ≤ p*den := calc
    _ ≤ (b*(h*p)+h*p)*loss := Nat.mul_le_mul_right _ hn
    _ = p*((b+1)*h*loss) := by ring
    _ ≤ _ := Nat.mul_le_mul_left p hd
  exact hm.not_ge (he.trans hp)

variable {K : ℕ} {p : Scale.Plan m l r}
theorem ArrayData.ready (a : ArrayData m l r K p) :
    a.bank.Safe (unitCalls m) (allowance m K) (divUp (p.side^2) r) := by
  have hi : K ≤ allowance m K := by unfold allowance; omega
  refine ⟨a.retained,a.slots,fun i => (a.degree i).trans hi,a.distance,
    fun _ h => margin a.cap a.denom h,?_,a.bound.trans hi⟩
  calc
    _ ≤ unitCalls m * (K * ((2^(m+2)*2)*divUp (p.side^2) r)) :=
      Nat.mul_le_mul_left _ (a.price.trans (Nat.mul_le_mul_left _ p.cost))
    _ = unitCalls m * (K * (2^(m+2)*2)) * divUp (p.side^2) r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem ArrayData.fits (a : ArrayData m l r K p) :
    Fits .cliffordT (allowance m K) l r (divUp (rootScale m l ^ 2) r) := by
  have hs := a.ready
  unfold unitCalls at hs
  have eq : Fintype.card (Fin m) = m := Fintype.card_fin _
  have hs' : a.bank.Safe (1+(25+7*Rack.price (reserve (Fintype.card (Fin m))))+1)
      (allowance m K) (divUp (p.side^2) r) := by rw [eq]; exact hs
  obtain ⟨sys,_,_,good⟩ := a.lanes.fixed_grid a.pair a.entry a.io hs'
  rw [← p.exact_side]
  refine ⟨_,a.positive,p.lower.trans (a.lower.trans ?_),a.upper.trans ?_,sys,good⟩
  · exact Nat.mul_le_mul_right _ (by unfold allowance; omega)
  calc
    _ ≤ K*((2^(m+1)*2^m)*l*r) := Nat.mul_le_mul_left _ p.upper
    _ = K*(2^(m+1)*2^m)*l*r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold allowance; omega))

/-- Reduction only. Supplying these uniform arrays is still required.
The price, slot bound and denominator are tied to the very graph on
which their programs run. -/
theorem from_arrays
    (supply : ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, 1 ≤ K ∧
      ∀ l r : ℕ, 1 ≤ l → 1 ≤ r → ∀ p : Scale.Plan m l r, Nonempty (ArrayData m l r K p)) :
    CliffordTTarget := by
  intro m hm
  obtain ⟨C,hC,c⟩ := supply m hm
  refine ⟨allowance m C,by unfold allowance; omega,?_⟩
  intro l r hl hr
  obtain ⟨p⟩ := Scale.plan hm hl hr
  obtain ⟨a⟩ := c l r hl hr p
  exact a.fits

end Compiler

/-! ## Lowering all additions to coherent signs and whole free reads

A view is only a finite reindexing of the same live domain. The
second component is the register being transformed and the first is
every other live register. This handles a nonlinear control as well.
-/
namespace Register
variable [DecidableEq A] [Fintype A] [Fintype I] [DecidableEq I]
  [DecidableEq D] [Fintype D] (e : A ≃ D × Word I)

def change (u : A) (x : Word I) : A := e.symm ((e u).1,x)

omit [DecidableEq A] [Fintype A] [Fintype I] [DecidableEq I] [DecidableEq D] [Fintype D] in
@[simp] theorem view (u : A) (x : Word I) : e (change e u x) = ((e u).1,x) :=
  e.apply_symm_apply _

def H := wire e.symm * (((1 : Mat D) ⊗ₖ fourier I) * wire e)

omit [Fintype A] in
theorem H_entry (y x : A) :
    H e y x = (1 : Mat D) (e y).1 (e x).1 * fourier I (e y).2 (e x).2 := by
  rw [H,wire_left,wire_mul_entry,Equiv.symm_symm,kronecker_apply]

theorem H_squared : H e * H e = 1 := by
  let T := (1 : Mat D) ⊗ₖ fourier I
  have h : T * T = 1 := by
    unfold T
    rw [← mul_kronecker_mul,one_mul,fourier_sq,one_kronecker_one]
  have he : wire e * wire e.symm = 1 := wire_inv e
  have hf : wire e.symm * wire e = 1 := wire_inv e.symm
  change (wire e.symm * (T * wire e)) * (wire e.symm * (T * wire e)) = 1
  rw [Matrix.mul_assoc,Matrix.mul_assoc T,← Matrix.mul_assoc (wire e),he,Matrix.one_mul,
    ← Matrix.mul_assoc T,h,Matrix.one_mul,hf]

def X (h : Word I) : Equiv.Perm A where
  toFun u := change e u ((e u).2+h)
  invFun u := change e u ((e u).2+h)
  left_inv u := by apply e.injective; simp [add_twice]
  right_inv u := by apply e.injective; simp [add_twice]

def place : (A × Word I) ≃ (Word I × A) where
  toFun p := ((e p.1).2,change e p.1 p.2)
  invFun p := (change e p.2 p.1,(e p.2).2)
  left_inv p := by
    apply Prod.ext
    · apply e.injective; simp
    simp
  right_inv p := by
    apply Prod.ext
    · simp
    apply e.injective; simp

def plus (A I : Type) [Fintype A] [Fintype I] [DecidableEq I] [DecidableEq A] :=
  ((1 : Mat A) ⊗ₖ fourier I) * attach A (0 : Word I)

def couple := diagonal fun p : A × Word I => sgn (pair (e p.1).2 p.2)

def free (h : Word I) :=
  read A h * ((fourier I ⊗ₖ (1 : Mat A)) * wire (place e))

theorem teleport (h : Word I) :
    wire (X e h) * (free e h * (couple e * plus A I)) =
    amp (Fintype.card (Word I)) • H e := by
  ext y x
  rw [wire_left,free,Matrix.mul_assoc,Matrix.mul_assoc,Grouped.fourier_read]
  let z := (X e h).symm y
  have hz : e z = ((e y).1,(e y).2+h) := view _ _ _
  have hc (u : Word I) : (place e).symm (u,z) = (change e z u,(e z).2) := rfl
  have test (u : Word I) :
      change e z u = x ↔ (e y).1 = (e x).1 ∧ u = (e x).2 := by
    rw [← e.injective.eq_iff,view,hz,Prod.ext_iff]
  change (∑ u, fourier I h u * (wire (place e) * (couple e * plus A I)) (u,z) x) = _
  rw [Finset.sum_eq_single (e x).2]
  · rw [wire_left,hc,couple,diagonal_mul,plus,attach,wire_mul_entry,
      kronecker_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,H_entry]
    simp only [view,hz,test,and_true,fourier,of_apply,pair_zero,sgn_zero,mul_one,
      pair_add,pair_comm (e x).2 (e y).2,pair_comm (e x).2 h,sgn_add,Matrix.one_apply]
    by_cases hxy : (e y).1 = (e x).1
    · simp only [hxy,ite_true,one_mul]
      have a (b : Bit) : sgn b * sgn b = 1 := by rw [← sgn_add,CharTwo.add_self_eq_zero,sgn_zero]
      linear_combination (amp (Fintype.card (Word I)) ^ 2 *
        sgn (pair (e y).2 (e x).2)) * a (pair h (e x).2)
    simp [hxy]
  · intro u _ hu
    rw [wire_left,hc,couple,diagonal_mul,plus,attach,wire_mul_entry,kronecker_apply,Matrix.one_apply]
    simp [test,hu]
  simp

def sign (f : A → Word I) := diagonal fun x => sgn (pair (f x) (e x).2)

def add (f : A → Word I) (u : A) := change e u ((e u).2 + f u)

theorem via_sign (f : A → Word I) (stable : ∀ u z, f (change e u z) = f u) :
    H e * (sign e f * H e) = wire (add e f) := by
  have h : H e * wire (add e f) = sign e f * H e := by
    ext y x
    rw [wire_mul_entry,H_entry,sign,diagonal_mul,H_entry,add,view]
    by_cases he : (e y).1 = (e x).1
    · have hf : f x = f y := by
        have eq : change e y (e x).2 = x := by apply e.injective; simp [he]
        exact eq ▸ stable y (e x).2
      simp [hf,fourier,pair_add,pair_comm (e y).2 (f y),sgn_add,mul_comm,mul_left_comm,mul_assoc]
    simp [he]
  rw [← h,← Matrix.mul_assoc,H_squared,one_mul]
end Register

namespace Compiler.Bank
variable {l n : ℕ} {g : Bank l n} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] {s : Frame n A}

structure Receiver (g : Bank l n) (s : Frame n A) (e : A ≃ D × Word I) where
  joint : Frame n (A × Word I)
  prepare : g.Map s joint 1 (Register.plus A I)
  interact : g.Map joint joint 1 (Register.couple e)
  erase : g.Can joint s 1 (fun h => act (Register.free e h))
  translate : ∀ h, g.Map s s 1 (wire (Register.X e h))

namespace Receiver
variable {e : A ≃ D × Word I} (r : g.Receiver s e)

include r in
theorem whole : g.Map s s 4 (Register.H e) := by
  have k := (Can.pre r.erase (r.prepare.seq r.interact)).ret r.translate
  simp only [Register.teleport,kraus,Grouped.sum_uniform] at k
  exact k

include r in
theorem controlled (f : A → Word I) (h : ∀ u z, f (Register.change e u z) = f u)
    (c : g.Map s s 1 (Register.sign e f)) :
    g.Map s s 9 (wire (Register.add e f)) := by
  rw [← Register.via_sign _ _ h]
  exact (r.whole.seq c).seq r.whole

end Receiver

/-- A time unit for a controlled addition consists of two complete
teleportations enclosing the entire programmed sign. -/
def pack (g : Bank l n) : Bank l n := {g with price := 9*g.price}

omit [DecidableEq A] in
theorem Can.pack {B Z : Type} [Fintype B] [Fintype Z]
    {t : Frame n B} {q : ℕ} {U : Z → Process A B}
    (a : g.Can s t q U) (h : q ≤ 9) : g.pack.Can s t 1 U := by
  obtain ⟨π,hw,hc,hv⟩ := a
  exact ⟨π,hw,by rw [one_mul]; exact hc.trans (Nat.mul_le_mul_right _ h),hv⟩

omit [DecidableEq A] in
theorem Map.pack {B : Type} [Fintype B] {t : Frame n B} {q : ℕ} {U : Op B A}
    (a : g.Map s t q U) (h : q ≤ 9) : g.pack.Map s t 1 U := Can.pack a h

end Compiler.Bank

namespace Compiler.Bank
open Grouped Routing
variable {l n : ℕ} {g : Bank l n} [Fintype I] [DecidableEq I] {t : Frame n (Word I)}

/-- The only couplings required for the mask operations are selected
binary signs. Separate old values physically on drop. -/
structure Coupled (g : Bank l n) (t : Frame n (Word I)) where
  dual : Frame n (Word I × Word I)
  blank : g.Map t dual 1 (attach (Word I) (0 : Word I))
  drop : g.Do dual t 1 (discard (Word I))
  read : g.Can dual t 1 (fun w : Word I => act ((attach (Word I) w)ᴴ))
  first : g.Receiver dual (Equiv.prodComm (Word I) (Word I))
  second : g.Receiver dual (Equiv.refl (Word I × Word I))
  signs : ∀ S, g.Map dual dual 1 (bilinear (part S))

def Coupled.pair (c : g.Coupled t) : g.pack.Pair t 1 where
  space := c.dual
  blank := c.blank.pack (by decide)
  drop := Can.pack c.drop (by decide)
  read := c.read.pack (by decide)
  flip := by
    have he : Register.H (Equiv.refl (Word I × Word I)) = ((1 : Mat (Word I)) ⊗ₖ fourier I) := by
      ext y x
      rw [Register.H_entry,kronecker_apply]
      rfl
    rw [← he]
    exact c.second.whole.pack (by decide)
  add S := by
    have h := c.second.controlled (fun p => part S p.1) (fun _ _ => rfl) (c.signs S)
    exact h.pack le_rfl
  reverse S := by
    let e := Equiv.prodComm (Word I) (Word I)
    have he : Register.sign e (fun p => part S p.2) = bilinear (part S) := by
      unfold Register.sign bilinear
      congr 1
      funext p
      rw [part_self,pair_comm]
      rfl
    have h := c.first.controlled (fun p => part S p.2) (fun _ _ => rfl)
      (by rw [he]; exact c.signs S)
    exact h.pack le_rfl

namespace Tape
variable [Fintype R] [DecidableEq R] {u : Frame n (Tape R I)}

def lens (j : R) : Tape R I ≃ ({i // i ≠ j} → Word I) × Word I :=
  (Equiv.piSplitAt j (fun _ => Word I)).trans (Equiv.prodComm _ _)

omit [Fintype I] [DecidableEq I] [Fintype R] in
theorem unchanged {i j : R} (h : i ≠ j) (w : Tape R I) (z : Word I) :
    Register.change (lens j) w z i = w i := by
  exact congrFun (congrArg Prod.fst (Register.view (lens j) w z)) ⟨i,h⟩

omit [Fintype I] [DecidableEq I] [Fintype R] in
theorem insertion (j : R) (f : Tape R I → Word I) :
    Register.add (lens j) f = fun w => addAt j (f w) w := by
  funext w i
  by_cases e : i = j
  · subst i
    rw [hit]
    exact congrArg Prod.snd (Register.view (lens j) w ((lens j w).2 + f w))
  rw [miss e]
  exact unchanged e w _

theorem use (j : R) (r : g.Receiver u (lens j)) (f : Tape R I → Word I)
    (h : ∀ w z, f (Register.change (lens j) w z) = f w)
    (k : g.Map u u 1 (diagonal fun w => sgn (pair (f w) (w j)))) :
    run g.pack u 1 (fun w => addAt j (f w) w) := by
  have eq := (r.controlled f h k).pack le_rfl
  rw [insertion] at eq
  exact eq

end Tape

section Diagonals
variable {D : Type} [Fintype D] [LinearOrder D] {X : D → Type}
  [∀ d, Fintype (X d)] [∀ d, LinearOrder (X d)]
  [Fintype R] [DecidableEq R]

/-- The three address signs and one phase on a rack of whole grids.
All signs retain the actual input registers. -/
structure Diagonals (g : Bank l n) (s : Frame n (Word (Grid X))) (R : Type)
    [Fintype R] [DecidableEq R] where
  live : Frame n (Tape R (Grid X))
  src : R
  dst : R
  apart : src ≠ dst
  space : 2 * reserve (Fintype.card D) + 2 ≤ Fintype.card R
  start : g.Map s live 1 (wire (Tape.initial src))
  release : Process (Tape R (Grid X)) (Word (Grid X))
  stop : g.Do live s 1 release
  restore : release.comp (act (wire (Tape.initial src))) = LinearMap.id
  recv : ∀ j, g.Receiver live (Tape.lens j)
  binary : ∀ i j, i ≠ j → ∀ S, g.Map live live 1
    (diagonal fun w : Tape R (Grid X) => sgn (pair (part S (w i)) (w j)))
  cubic : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → g.Map live live 1
    (diagonal fun w : Tape R (Grid X) => sgn (pair (w i * w j) (w k)))
  program : ∀ i j, i ≠ j → ∀ (d : D) (c : Grid X → X d → Bit), g.Map live live 1
    (diagonal fun w : Tape R (Grid X) => sgn (pair (line d c (w i)) (w j)))
  position : Grid X
  sign : g.Map live live 1 (diagonal (fun w : Tape R (Grid X) => sgn (parity (w dst))))
  phase : g.Map live live 1 (diagonal
    (fun w : Tape R (Grid X) => omegaPhase 3 ^ (w dst position).val))

variable {s : Frame n (Word (Grid X))}
def Diagonals.lanes (u : g.Diagonals s R) : g.pack.Lanes s R where
  tape := u.live
  src := u.src
  dst := u.dst
  apart := u.apart
  spare := (Finset.univ.erase u.src).erase u.dst
  away := by simp
  room := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨u.apart.symm,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    have := u.space
    omega
  start := u.start.pack (by decide)
  release := u.release
  stop := Can.pack u.stop (by decide)
  restore := u.restore
  copy i j h := by
    have he : part (Finset.univ : Finset (Grid X)) = LinearMap.id := by ext; simp
    have c := u.binary i j h Finset.univ
    rw [he] at c
    exact Tape.use j (u.recv j) (fun w => w i) (Tape.unchanged h) c
  mask i j h S := Tape.use j (u.recv j) (fun w => part S (w i))
    (fun w z => by rw [Tape.unchanged h]) (u.binary i j h S)
  product i j k a b c := Tape.use k (u.recv k) (fun w => w i * w j)
    (fun w z => by rw [Tape.unchanged b,Tape.unchanged c]) (u.cubic i j k a b c)
  position := u.position
  sign := u.sign.pack (by decide)
  phase := u.phase.pack (by decide)
  axis i j h d c := Tape.use j (u.recv j) (fun w => line d c (w i))
    (fun w z => by rw [Tape.unchanged h]) (u.program i j h d c)

end Diagonals
end Compiler.Bank

namespace Compiler

/- Simultaneous data on a fixed cover, before deriving line additions.
The purpose of the explicit entry is to keep the subquotient and the
endpoints tied to the same capacity and the same grid coordinates. -/
structure SignData (m l r K : ℕ) (p : Scale.Plan m l r) where
  n : ℕ
  bank : Bank l n
  loss : ℕ
  entry : Fin l ↪ FieldOfSites m p.side
  main : Frame n (Word (FieldOfSites m p.side))
  io : bank.Ports main (wire (Padding.put entry)) 1
  pair : bank.Coupled main
  signs : bank.Diagonals (D:=Fin m) (X:=fun _ => Fin p.side) main (Roles m)
  positive : 1 ≤ n
  lower : p.data^m*p.spare ≤ K*n
  upper : n ≤ K*(p.data^m*p.spare)
  degree : bank.layout.graph.bounded K
  price : bank.price ≤ K*Scale.batches m p.side p.data p.spare
  distance : bank.layout.code.Corrects bank.cap
  cap : n < (bank.cap+1)*loss
  retained : 1 ≤ bank.b
  slots : 1 ≤ bank.slots
  denom : (bank.b+1)*bank.slots*loss ≤ bank.denom
  bound : bank.denom ≤ K

variable {m l r K : ℕ} {p : Scale.Plan m l r}

def SignData.arrays (a : SignData m l r K p) : ArrayData m l r (9*K) p where
  n := a.n
  bank := a.bank.pack
  loss := a.loss
  entry := a.entry
  main := a.main
  io := ⟨a.io.release,a.io.restore,a.io.load.pack (by decide),Bank.Can.pack a.io.unload (by decide)⟩
  pair := a.pair.pair
  lanes := a.signs.lanes
  positive := a.positive
  lower := a.lower.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
  upper := a.upper.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
  degree := fun i => (a.degree i).trans (Nat.le_mul_of_pos_left _ (by decide))
  price := by rw [mul_assoc]; exact Nat.mul_le_mul_left 9 a.price
  distance := a.distance
  cap := a.cap
  retained := a.retained
  slots := a.slots
  denom := a.denom
  bound := a.bound.trans (Nat.le_mul_of_pos_left _ (by decide))

def SignSupply :=
  ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, 1 ≤ K ∧
    ∀ l r : ℕ, 1 ≤ l → 1 ≤ r → ∀ p : Scale.Plan m l r, Nonempty (SignData m l r K p)

/-- A reduction to the physical sign and full-register calls.
The input is not yet the geometric construction of these calls. -/
theorem from_signs (h : SignSupply) : CliffordTTarget := by
  apply from_arrays
  intro m hm
  obtain ⟨k,hk,f⟩ := h m hm
  refine ⟨9*k,by omega,fun l r hl hr p => ?_⟩
  exact Nonempty.map SignData.arrays (f l r hl hr p)

theorem tradeoffs (h : SignSupply) : Parallel .cliffordT :=
  parallel_of_installed (from_signs h)
end Compiler

/-! ## The actual path interface to the compiler

The classical history of a completed program can be recovered on
each of its Kraus summands. The following proof, in particular, does
not require the continuation to ignore the raw reports.
-/

theorem follow_bind [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [Fintype D] [Fintype Z] (I : Instrument A B D)
    (J : D → Instrument B C Z)
    (F : ∀ d z, (J d).priv z → Process C Q) :
    follow I (fun d _ => follow (J d) (F d)) =
    follow (I.bind J) (fun z a => F a.1 z a.2.2) := by
  apply LinearMap.ext
  intro ρ
  change _ = (∑ z, ∑ a : Σ d, I.priv d × (J d).priv z,
    (F a.1 z a.2.2).comp (act ((J a.1).K z a.2.2 * I.K a.1 a.2.1))) ρ
  simp only [follow,Fintype.sum_sigma,Fintype.sum_prod_type,
    LinearMap.sum_apply,LinearMap.comp_apply,act_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]

namespace Program
variable [DecidableEq I] [Fintype I] [Fintype E] [DecidableEq E] [Fintype Z] {p : ℕ}

theorem remember (π : Program I Z) (noise : Noise I E p) (h : Past I) :
    ∃ τ : ∀ z, (π.execute noise h).priv z → Past I,
      ∀ F : Z → Past I → Process (Word I × E) Q,
      π.runWith noise h F = follow (π.execute noise h) (fun z i => F z (τ z i)) := by
  induction π generalizing h with
  | done z =>
    refine ⟨fun _ _ => h,fun F => ?_⟩
    rw [runWith,execute,follow,Finset.sum_eq_single z]
    · change _ = ∑ _ : Unit, (F z h).comp (act (if z = z then (1 : Mat (Word I × E)) else 0))
      apply LinearMap.ext
      intro ρ
      simp [act_apply]
    · intro y _ hy
      change (∑ _ : Unit, (F y h).comp (act (if y = z then (1 : Mat (Word I × E)) else 0))) = 0
      apply LinearMap.ext
      intro ρ
      simp [hy,act_apply]
    simp
  | ask l next ih =>
    choose past rest using fun a => ih a (⟨l,a⟩ :: h)
    rw [execute]
    refine ⟨fun z a => past a.1 z a.2.2,fun F => ?_⟩
    simp only [runWith,rest]
    exact follow_bind _ _ (fun a z i => F z (past a z i))

end Program

namespace Compiler.Bank

structure Margin {l n : ℕ} (g : Bank l n) : Prop where
  admission : ∀ p, p*g.denom ≤ n → g.b*(g.slots*p) + g.slots*p ≤ g.cap

variable {l n : ℕ} {g : Bank l n} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype Z] {s : Frame n A} {t : Frame n B}

theorem one_interval {π : Program (Fin n) Z} {V : Z → Op B A} {q : ℕ}
    (hw : π.Every (Layer.physical .cliffordT g.layout.graph))
    (ht : π.depth ≤ g.slots) (hp : g.slots ≤ q*g.price)
    (m : g.Margin) (complete : Complete V) (independent : Independent V)
    (dist : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E],
      (t.atMem E).code.Corrects g.cap)
    (path : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E]
      (p : ℕ), p*g.denom ≤ n →
      ∀ (noise : Program.Noise (Fin n) E p) (h : Past (Fin n)) (w : ℕ), w + g.slots*p ≤ g.cap →
      ∀ z a, (t.atMem E).Raw (g.b*(g.slots*p)) ((s.atMem E).chart w)
        (V z) ((π.execute noise h).K z a)) :
    g.Can s t q (fun z => act (V z)) := by
  refine ⟨π,hw,ht.trans hp,?_⟩
  intro E _ _ _ p h noise past prev hprev F G tail
  obtain ⟨τ,eq⟩ := π.remember (Q:=Bits n × E) noise past
  rw [eq F]
  have gate := m.admission _ h
  exact Intervals.split (src:=s.atMem E) (dst:=t.atMem E) (prev:=prev) (fresh:=g.slots*p)
    ((Nat.add_le_add (Nat.mul_le_mul_left _ hprev) le_rfl).trans gate)
    ((Nat.le_add_right _ _).trans gate)
    (dist E) _ V complete independent (path E p h noise past)
    (fun z a => tail z (τ z a) _ le_rfl)
end Compiler.Bank

/-! ## A3–A4. One orthogonal descent and the actual binary code

The vector spaces here are restricted to the prime field. All directions
of the finite first-field alphabet can be used as tests. The number of
tests is bounded independently of the lengths of the working sides.
The value of a test is a full triple class, before any cap is applied.
-/

namespace Letter

variable {V H T : Type} [AddCommGroup V] [Module Bit V] [AddCommGroup H] [Module Bit H]
  [AddCommGroup T] [Module Bit T]

theorem twice (x : V) : x + x = 0 := by
  simpa only [add_smul, one_smul] using
    (show ((1 : Bit) + 1) • x = 0 by rw [CharTwo.add_self_eq_zero,zero_smul])

theorem cancel (x y : V) : x + y + y = x := by rw [add_assoc,twice,add_zero]

theorem eq_of_sum {x y : V} (e : x + y = 0) : x = y := by
  rw [← cancel x y,e,zero_add]

structure Form (V H : Type) [AddCommGroup V] [Module Bit V] [AddCommGroup H] [Module Bit H] where
  cup : V →ₗ[Bit] V →ₗ[Bit] V →ₗ[Bit] H
  swap : ∀ x y, cup x y = cup y x

namespace Form

variable (B : Form V H)

def polar (s : Set V) : Submodule Bit V where
  carrier := {x | ∀ y ∈ s, B.cup x y = 0}
  add_mem' := fun {x y} hx hy z hz => by rw [map_add,LinearMap.add_apply,hx z hz,hy z hz,add_zero]
  zero_mem' := fun y _ => by rw [map_zero,LinearMap.zero_apply]
  smul_mem' := fun a x hx y hy => by rw [map_smul,LinearMap.smul_apply,hx y hy,smul_zero]

def rad (U : Submodule Bit V) : Submodule Bit V := U ⊓ B.polar U

/-- The result of descent stores exactly the discarded directions used
to define its subspace. No equality of kernels after scalar extension. -/
structure Choice (B : Form V H) (f : V →ₗ[Bit] T) (w : V) where
  discarded : Set V
  v : V
  survives : f v ≠ 0
  inside : v ∈ B.polar discarded
  original : ∀ x ∈ B.polar discarded, B.cup (w+v) x = 0
  outside : v ∉ B.rad (B.polar discarded)
  terminal : ∀ x ∈ B.polar discarded, B.cup x x + B.cup x v = 0 →
    x ∈ B.rad (B.polar discarded) ∨ x+v ∈ B.rad (B.polar discarded)

/-- Splitting only needs that the diagonal map is additive and vanishes
at a letter killing its entire square. The later address proof will
use the stronger orthogonality in the full triple class. -/
theorem descent [Fintype V] (f : V →ₗ[Bit] T) (w : V) (hw : f w ≠ 0)
    (zero : ∀ x, B.cup x x = 0 → f x = 0) : Nonempty (B.Choice f w) := by
  let ok : Set V × V → Prop := fun (s,v) => v ∈ B.polar s ∧ f v ≠ 0 ∧
    ∀ x ∈ B.polar s, B.cup (w+v) x = 0
  have start : ok (∅,w) := ⟨fun y hy => False.elim hy,hw,fun x _ => by
    rw [twice,map_zero,LinearMap.zero_apply]⟩
  let size : Set V × V → ℕ := fun p => Fintype.card ↥(B.polar p.1)
  let good := Finset.univ.filter ok
  obtain ⟨⟨s,v⟩,h,minimal⟩ := good.exists_min_image size
    ⟨(∅,w),Finset.mem_filter.mpr ⟨Finset.mem_univ _,start⟩⟩
  replace h := (Finset.mem_filter.mp h).2
  change v ∈ B.polar s ∧ f v ≠ 0 ∧ ∀ x ∈ B.polar s, B.cup (w+v) x = 0 at h
  obtain ⟨hv,nv,orig⟩ := h
  refine ⟨⟨s,v,nv,hv,orig,fun e => nv (zero _ (e.2 v hv)),?_⟩⟩
  intro x hx he
  by_contra! outer
  have step : ∀ a d, a ∈ B.polar s → d ∈ B.polar s →
      a + d = v → B.cup a d = 0 → d ∉ B.rad (B.polar s) → f a ≠ 0 → False := by
    intro a d ha hd e had hd' fa
    have sub : B.polar (insert d s) ≤ B.polar s := fun _ hb y hy => hb y (.inr hy)
    have less : B.polar (insert d s) < B.polar s := by
      refine lt_of_le_not_ge sub fun hle => hd' ⟨hd,fun y hy => ?_⟩
      rw [B.swap]
      exact hle hy d (.inl rfl)
    have ho : ok (insert d s,a) := by
      refine ⟨fun y hy => ?_,fa,fun y hy => ?_⟩
      · rcases hy with rfl | hy
        · exact had
        · exact ha y hy
      · have ey := orig y (sub hy)
        have dy : B.cup d y = 0 := (B.swap d y).trans (hy d (.inl rfl))
        rw [← e,← add_assoc,map_add,LinearMap.add_apply,dy,add_zero] at ey
        exact ey
    have lt : size (insert d s,a) < size (s,v) := Set.card_lt_card less
    exact (not_lt_of_ge (minimal (insert d s,a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩))) lt
  have h' : B.cup x (x+v) = 0 := by rw [map_add,he]
  by_cases fx : f x = 0
  · exact step (x+v) x ((B.polar s).add_mem hx hv) hx
      (by rw [add_comm,← add_assoc,twice,zero_add]) ((B.swap _ _).trans h') outer.1
      (by rw [map_add,fx,zero_add]; exact nv)
  · exact step x (x+v) hx ((B.polar s).add_mem hx hv)
      (by rw [← add_assoc,twice,zero_add]) h' outer.2 fx


namespace Choice
variable {B : Form V H} {f : V →ₗ[Bit] T} {w : V} (d : B.Choice f w)

abbrev U := B.polar d.discarded
abbrev radical := B.rad d.U

theorem invisible (r : V) (hr : r ∈ d.radical) (x : V) (hx : x ∈ d.U) (z : V) :
    B.cup r x z = 0 := by rw [hr.2 x hx,LinearMap.zero_apply]

theorem bit_function : ∃ b : Module.Dual Bit V, b d.v = 1 ∧ ∀ r ∈ d.radical, b r = 0 := by
  have o := d.outside
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at o
  push Not at o
  obtain ⟨b,hb,h⟩ := o
  exact ⟨b,(show ∀ a : Bit, a ≠ 0 → a = 1 by decide) _ h,
    (Submodule.mem_dualAnnihilator _).mp hb⟩

def coord := Classical.choose d.bit_function

theorem visible : d.coord d.v = 1 := (Classical.choose_spec d.bit_function).1
theorem hidden : ∀ r ∈ d.radical, d.coord r = 0 := (Classical.choose_spec d.bit_function).2

/-- Equivalent entry test including the reverse inclusion and every
hidden direction. The single diagonal equation is used as a whole. -/
theorem test (x : V) :
    (x ∈ d.U ∧ B.cup x x + B.cup x d.v = 0) ↔
      x + d.coord x • d.v ∈ d.radical := by
  constructor
  · rintro ⟨hx,e⟩
    rcases d.terminal x hx e with h | h
    · rwa [d.hidden _ h,zero_smul,add_zero]
    · have hc := d.hidden _ h
      rw [map_add,d.visible] at hc
      rwa [eq_of_sum hc,one_smul]
  · intro h
    have h0 : d.coord x = 0 ∨ d.coord x = 1 :=
      (show ∀ c : Bit, c = 0 ∨ c = 1 by decide) _
    rcases h0 with h0 | h0
    · rw [h0,zero_smul,add_zero] at h
      exact ⟨h.1,by rw [h.2 _ h.1,h.2 _ d.inside,add_zero]⟩
    rw [h0,one_smul] at h
    have hx := d.U.add_mem h.1 d.inside
    rw [cancel] at hx
    exact ⟨hx,by rw [← map_add,B.swap,h.2 _ hx]⟩

end Choice
end Form

/-- The sole raw input and an entry map with arbitrary extension off its
domain. In particular `entry` need not be a register in the installation. -/
structure Raw (J I V : Type) [AddCommGroup V] [Module Bit V] where
  domain : Submodule Bit (Word J)
  entry : Word J →ₗ[Bit] (I → V)
  full : ∀ y, ∃ x ∈ domain, entry x = y

namespace Raw
variable {B : Form V H} {f : V →ₗ[Bit] T} {w : V} (d : B.Choice f w)
  (p : Raw J I V)

def bit : Check J I where
  toFun x i := d.coord (p.entry x i)
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp

def within (U : Submodule Bit V) : Submodule Bit (Word J) where
  carrier := {x | x ∈ p.domain ∧ ∀ i, p.entry x i ∈ U}
  zero_mem' := ⟨p.domain.zero_mem, fun _ => by simp⟩
  add_mem' := fun {x y} hx hy => ⟨p.domain.add_mem hx.1 hy.1, fun i => by
    rw [map_add,Pi.add_apply]; exact U.add_mem (hx.2 _) (hy.2 _)⟩
  smul_mem' := fun a x hx => ⟨p.domain.smul_mem _ hx.1,fun i => by
    rw [map_smul,Pi.smul_apply]; exact U.smul_mem _ (hx.2 _)⟩

def D₀ := p.within d.radical
def residual : Word J →ₗ[Bit] (I → V) where
  toFun x i := p.entry x i + p.bit d x i • d.v
  map_add' x y := by ext; simp only [map_add,Pi.add_apply,add_smul]; abel
  map_smul' a x := by ext; simp [smul_add, mul_smul]

def D₁ : Submodule Bit (Word J) where
  carrier := {x | x ∈ p.domain ∧ ∀ i, p.residual d x i ∈ d.radical}
  zero_mem' := ⟨p.domain.zero_mem, fun _ => by simp⟩
  add_mem' := fun {x y} hx hy => ⟨p.domain.add_mem hx.1 hy.1, fun i => by
    rw [map_add,Pi.add_apply]; exact d.radical.add_mem (hx.2 _) (hy.2 _)⟩
  smul_mem' := fun a x hx => ⟨p.domain.smul_mem _ hx.1,fun i => by
    rw [map_smul,Pi.smul_apply]; exact d.radical.smul_mem _ (hx.2 _)⟩


theorem tests (x : Word J) : x ∈ p.D₁ d ↔ x ∈ p.within d.U ∧
    ∀ i, B.cup (p.entry x i) (p.entry x i) + B.cup (p.entry x i) d.v = 0 := by
  change (_ ∧ ∀ i, p.entry x i + d.coord (p.entry x i) • d.v ∈ d.radical) ↔ (_ ∧ _) ∧ _
  simp only [← d.test, forall_and, and_assoc]

theorem zero_class (x : Word J) :
    x ∈ p.D₀ d ↔ x ∈ p.D₁ d ∧ p.bit d x = 0 := by
  constructor
  · intro h
    have z : p.bit d x = 0 := funext fun i => d.hidden _ (h.2 i)
    exact ⟨⟨h.1,fun i => by
      change p.entry x i + p.bit d x i • d.v ∈ d.radical
      rw [z,Pi.zero_apply,zero_smul,add_zero]; exact h.2 _⟩,z⟩
  · rintro ⟨h,z⟩
    refine ⟨h.1,fun i => ?_⟩
    have r : p.entry x i + p.bit d x i • d.v ∈ d.radical := h.2 i
    rwa [z,Pi.zero_apply,zero_smul,add_zero] at r

theorem all_bits (b : Word I) : ∃ x ∈ p.D₁ d, p.bit d x = b := by
  obtain ⟨x,hx,e⟩ := p.full (fun i => b i • d.v)
  have f' : p.bit d x = b := by ext; simp [bit,e,d.visible]
  refine ⟨x,⟨hx,fun i => ?_⟩,f'⟩
  change p.entry x i + p.bit d x i • d.v ∈ d.radical
  rw [e,f',twice]
  exact d.radical.zero_mem

def code : CSS J (Word I) where
  words := p.D₁ d
  shifts := p.D₀ d
  sub := fun _ h => ((p.zero_class d _).mp h).1
  rep b := (p.all_bits d b).choose
  word b := (p.all_bits d b).choose_spec.1
  distinct a b h := by
    have e := ((p.zero_class d _).mp h).2
    rw [map_add,(p.all_bits d a).choose_spec.2,(p.all_bits d b).choose_spec.2] at e
    exact eq_of_sum e
  onto x h := by
    refine ⟨p.bit d x,(p.zero_class d _).mpr ⟨(p.D₁ d).add_mem h (p.all_bits d _).choose_spec.1,?_⟩⟩
    rw [map_add,(p.all_bits d _).choose_spec.2,twiceWord]

theorem fibre (x : Word J) (b : Word I) :
    x + (p.code d).rep b ∈ (p.code d).shifts ↔
    x ∈ p.domain ∧ ∀ i, p.entry x i + b i • d.v ∈ d.radical := by
  have y := (p.all_bits d b).choose_spec
  change x + (p.all_bits d b).choose ∈ p.D₀ d ↔ _
  rw [p.zero_class,(p.D₁ d).add_mem_iff_left y.1,map_add,y.2]
  constructor
  · rintro ⟨h,e⟩
    rw [← eq_of_sum e]
    exact h
  · rintro ⟨h,r⟩
    have e : p.bit d x + b = 0 := by
      ext i
      have t := d.hidden _ (r i)
      rw [map_add,map_smul,d.visible,smul_eq_mul,mul_one] at t
      exact t
    rw [← eq_of_sum e] at r
    exact ⟨⟨h,r⟩,e⟩

end Raw

/-! ## A1. The two rows of the same section table

S represents sections in a common ring of local restrictions. The three
slots use the same total pairing of weight d. The constants below are
`pad = 𝒜^H` and `common = Λ`. The spare is excluded from the sum.
-/

namespace Form

variable (B : Form V H)

/-- G1 on the entire full-label domain, even away from the promised
letters. Symmetry on classes suffices. -/
def square : V →ₗ[Bit] V →ₗ[Bit] H where
  toFun x := B.cup x x
  map_add' x y := by
    rw [map_add B.cup,LinearMap.add_apply,map_add,map_add,B.swap y x,
      add_assoc,← add_assoc (B.cup x y),twice,zero_add]
  map_smul' a x := by
    rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) a with rfl | rfl <;> simp

end Form

inductive Role (I : Type)
  | left (i : I)
  | twiceLeft (i : I)
  | middle
  | right (i : I)
  | twiceRight (i : I)

structure ListPair (G I S : Type) [Fintype G] [CommRing S] where
  act : G → S →+* S
  left : I → S
  right : I → S
  common : S
  pad : S
  pad_fixed : ∀ g, act g pad = pad
  common_fixed : ∀ g, act g common = common
  exactPair : ∀ i j, (∑ g, act g (left i * right j)) = if i = j then common else 0

namespace ListPair
variable {G S : Type} [Fintype G] [CommRing S] [CharP S 2]

omit [CharP S 2] in
def sectionAt (a : ListPair G I S) : Role I → S
  | .left i => a.pad^2 * a.left i ^ 2
  | .twiceLeft i => a.pad^3 * a.left i
  | .middle => a.pad^2 * a.common
  | .right i => a.pad^2 * a.right i ^ 2
  | .twiceRight i => a.common * a.right i ^ 2

variable (a : ListPair G I S)
omit [CharP S 2] in
def productAt (r s t : Role I) :=
  ∑ g, a.act g (a.sectionAt r * a.sectionAt s * a.sectionAt t)

theorem both (i j : I) :
    a.productAt (.left i) .middle (.right j) =
      (if i = j then a.sectionAt .middle ^ 3 else 0) ∧
    a.productAt (.twiceLeft i) (.twiceLeft i) (.twiceRight j) =
      (if i = j then a.sectionAt .middle ^ 3 else 0) := by
  have h : (∑ g, a.act g (a.pad ^ 6 * a.common * (a.left i * a.right j)^2)) =
      (if i = j then a.sectionAt .middle ^ 3 else 0) := by
    simp only [map_mul,map_pow,a.pad_fixed,a.common_fixed,← Finset.mul_sum]
    have sqr : (∑ g, (a.act g (a.left i * a.right j))^2) =
        (if i = j then a.common else 0)^2 := by
      rw [← a.exactPair,CharTwo.sum_sq]
    simp only [map_mul] at sqr
    rw [sqr]
    split <;> first | ring1 | (rw [sectionAt]; ring)
  constructor <;> rw [productAt,← h] <;> congr 1 <;> funext g <;>
    congr 1 <;> simp only [sectionAt] <;> ring

end ListPair

/-- `localForm` is on the full protected labels and includes the data
deck sum on the output coefficients. `moved` uses pulled entry classes.
Only the five legal weights are used for specialization. -/
structure Table {G S : Type} [Fintype G] [CommRing S] (a : ListPair G I S)
    (B : Form V H) (K : Type) where
  localForm : Form (Word K) H
  column : Role I → V →ₗ[Bit] Word K
  moved : S → V → V → V → H
  zero : ∀ x y z, moved 0 x y z = 0
  base : ∀ x y z, moved (a.sectionAt .middle ^ 3) x y z = B.cup x y z
  transfer : ∀ r s t x y z, localForm.cup (column r x) (column s y) (column t z) =
    moved (a.productAt r s t) x y z

namespace Table

variable {G S : Type} [Fintype G] [CommRing S] [CharP S 2]
  {a : ListPair G I S} {B : Form V H} (t : Table a B K)
  [Fintype I]

theorem linear (x z : I → V) (y : V) :
    t.localForm.cup (∑ i, t.column (.left i) (x i)) (t.column .middle y)
      (∑ j, t.column (.right j) (z j)) = ∑ i, B.cup (x i) y (z i) := by
  simp only [map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · rw [t.transfer,(a.both i i).1,ite_eq_left rfl,t.base]
  · intro j _ e
    rw [t.transfer,(a.both j i).1,ite_eq_right e,t.zero]
  · exact fun he => (he hi).elim

theorem diagonal (x z : I → V) :
    t.localForm.square (∑ i, t.column (.twiceLeft i) (x i))
      (∑ j, t.column (.twiceRight j) (z j)) = ∑ i, B.cup (x i) (x i) (z i) := by
  simp only [map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · change t.localForm.cup _ _ _ = _
    rw [t.transfer,(a.both i i).2,ite_eq_left rfl,t.base]
  · intro j _ e
    change t.localForm.cup _ _ _ = _
    rw [t.transfer,(a.both j i).2,ite_eq_right e,t.zero]
  · exact fun he => (he hi).elim

end Table

/-- Actual linear maps of all four sweeps, including their extensions.
Only their action on the raw domain is prescribed. -/
structure Access {G S : Type} [Fintype G] [CommRing S] [Fintype I]
    {a : ListPair G I S} {B : Form V H} (t : Table a B K) (p : Raw J I V) where
  send : (I → Role I) → Check J K
  spec : ∀ r : I → Role I, (r = Role.left ∨ r = Role.right ∨
    r = Role.twiceLeft ∨ r = Role.twiceRight) → ∀ x ∈ p.domain,
      send r x = ∑ i, t.column (r i) (p.entry x i)

def shear [DecidableEq K] (F : Word K →ₗ[Bit] Word K →ₗ[Bit] H)
    (φ : Module.Dual Bit H) : Check K K where
  toFun x i := φ (F x (Pi.single i 1))
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp

theorem shear_pair [Fintype K] [DecidableEq K] (F : Word K →ₗ[Bit] Word K →ₗ[Bit] H)
    (φ : Module.Dual Bit H) (x z : Word K) :
    pair (shear F φ x) z = φ (F x z) := pair_dual (φ.comp (F x)) z

namespace Form
variable (B : Form V H)

/-- A bounded family of binary coordinates without any bound on the
ambient sixth cohomology. It suffices to separate single triple classes. -/
theorem separate (c : V × V × V) :
    ∃ φ : Module.Dual Bit H, φ (B.cup c.1 c.2.1 c.2.2) = 0 → B.cup c.1 c.2.1 c.2.2 = 0 := by
  by_contra! h
  have ha := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
    (K:=Bit) (⊥ : Submodule Bit H) (B.cup c.1 c.2.1 c.2.2)).mp (fun φ _ => (h φ).1)
  exact (h 0).2 ha

def probe (c : V × V × V) := (B.separate c).choose

end Form

namespace Access

variable {G S : Type} [Fintype G] [CommRing S] [CharP S 2]
  {a : ListPair G I S} {B : Form V H} {t : Table a B K}
  [Fintype I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {p : Raw J I V} (u : Access t p)

omit [CharP S 2] in
def testMap (y : V) (c : Bit) (φ : Module.Dual Bit H) : Check J J :=
  (Check.trans (u.send Role.right)).comp
    ((shear (t.localForm.cup (t.column .middle y)) φ).comp (u.send Role.left)) +
  c • (Check.trans (u.send Role.twiceRight)).comp
    ((shear t.localForm.square φ).comp (u.send Role.twiceLeft))

theorem test_pair (y : V) (c : Bit) (φ : Module.Dual Bit H)
    (x : Word J) (hx : x ∈ p.domain) (z : Word J) (hz : z ∈ p.domain) :
    pair (u.testMap y c φ x) z =
    φ (∑ i, B.cup (p.entry x i) (y + c • p.entry x i) (p.entry z i)) := by
  simp only [testMap,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    add_pair,pair_smul,Check.paired,shear_pair]
  rw [t.localForm.swap,u.spec Role.left (.inl rfl) _ hx,
    u.spec Role.right (.inr (.inl rfl)) _ hz,
    u.spec Role.twiceLeft (.inr (.inr (.inl rfl))) _ hx,
    u.spec Role.twiceRight (.inr (.inr (.inr rfl))) _ hz,
    t.linear,t.diagonal]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Finset.sum_add_distrib,
    ← Finset.smul_sum,smul_eq_mul]

omit [CharP S 2] in
def passes (x : Word J) (y : V) (c : Bit) :=
  ∀ k, u.testMap y c (B.probe k) x ∈ perp p.domain

/-- G2. The two extensions are added before the one annihilator
membership test. The same raw probe supplies the whole equation. -/
theorem kernel {x : Word J} (hx : x ∈ p.domain) (y : V) (c : Bit) :
    u.passes x y c ↔ ∀ i, B.cup (p.entry x i) (y + c • p.entry x i) = 0 := by
  constructor
  · intro e i
    apply LinearMap.ext
    intro v
    let k := (p.entry x i,y + c • p.entry x i,v)
    obtain ⟨z,hz,h⟩ := p.full (Pi.single i v)
    have hv := e k z hz
    rw [u.test_pair y c _ x hx z hz,h] at hv
    apply (B.separate k).choose_spec
    simpa only [Pi.single_apply,apply_ite,map_zero,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true,Form.probe,k] using hv
  · intro e k z hz
    rw [u.test_pair y c _ x hx z hz]
    simp only [e,LinearMap.zero_apply,Finset.sum_const_zero,map_zero]


variable {f : V →ₗ[Bit] T} {w : V} (d : B.Choice f w)

theorem into_U {x : Word J} (hx : x ∈ p.domain) :
    (∀ y ∈ d.discarded, u.passes x y 0) ↔ ∀ i, p.entry x i ∈ d.U := by
  simp only [u.kernel hx, zero_smul, add_zero]
  exact ⟨fun h i y hy => h y hy i, fun h y hy i => h i y hy⟩

theorem zero_test (x : Word J) :
    x ∈ (p.code d).shifts ↔ x ∈ p.domain ∧
      (∀ y ∈ d.discarded, u.passes x y 0) ∧ ∀ y ∈ d.U, u.passes x y 0 := by
  constructor
  · intro h
    change x ∈ p.D₀ d at h
    refine ⟨h.1,(u.into_U d h.1).mpr fun i => (h.2 i).1,fun y hy => ?_⟩
    rw [u.kernel h.1]
    simpa only [zero_smul,add_zero] using (fun i => (h.2 i).2 y hy)
  · rintro ⟨hx,h1,h2⟩
    change x ∈ p.D₀ d
    refine ⟨hx,fun i => ⟨(u.into_U d hx).mp h1 i,fun y hy => ?_⟩⟩
    simpa only [zero_smul,add_zero] using (u.kernel hx y 0).mp (h2 y hy) i

theorem plus_test (x : Word J) :
    x ∈ (p.code d).words ↔ x ∈ p.domain ∧
      (∀ y ∈ d.discarded, u.passes x y 0) ∧ u.passes x d.v 1 := by
  change x ∈ p.D₁ d ↔ _
  rw [p.tests]
  change (_ ∧ _) ∧ _ ↔ _
  rw [and_assoc]
  refine and_congr_right fun hx => ?_
  rw [u.into_U d hx,u.kernel hx]
  simp only [one_smul,map_add,add_comm]

omit [CharP S 2] in
/-- Physical test description when the input domain is itself a
projection. Each coordinate keeps its own fresh witnesses. -/
theorem projection [Fintype A] [DecidableEq A] [Fintype L]
    (M : Check J L) (N : Check A L) (dom : p.domain = Equation.image M N)
    (x : Word J) (y : V) (c : Bit) :
    u.passes x y c ↔ ∀ k, ∃ z, Check.trans N z = 0 ∧
      Check.trans M z = u.testMap y c (B.probe k) x := by
  rw [passes,dom,Equation.annihilator_image]
  rfl

end Access

/-! ## M5 at length four

Only even cohomological degrees occur in the multiplication below.
The cocycle operation at the next precision enters through its exact
truncation. No assertion of an integral lift of the chosen letter. -/

namespace Phase
variable {O P Q R : Type} [CommRing O] [CommRing P] [CommRing Q] [CommRing R]

/-- An element vanishing in the preceding precision has square and
double zero. The double is indispensable in the defect computation. -/
def Short (π : P →+* O) := ∀ u, π u = 0 → u^2 = 0 ∧ u + u = 0

theorem step {π : P →+* O} (h : Short π) {a b c : P}
    (h1 : π (a*b) = 0) (h2 : π (c-a-b) = 0) :
    a^2 * b^2 = 0 ∧ c^2 - a^2 - b^2 = 0 := by
  obtain ⟨m,n⟩ := h _ h1
  obtain ⟨s,t⟩ := h _ h2
  refine ⟨by rw [← mul_pow,m],?_⟩
  linear_combination s + (a+b) * t + n


/-- Even classes in the four coefficient systems, with their
truncations and the three operations used for the eighth power. -/
structure Tower (K O P Q R : Type) [CommRing O] [CommRing P] [CommRing Q] [CommRing R] where
  down : P →+* O
  mid : Q →+* P
  high : R →+* Q
  short₂ : Short down
  short₃ : Short mid
  classOf : Word K →+ O
  lift₂ : Word K → P
  lift₃ : Word K → Q
  lift₄ : Word K → R
  red₂ : ∀ x, down (lift₂ x) = classOf x ^ 2
  red₃ : ∀ x, mid (lift₃ x) = lift₂ x ^ 2
  red₄ : ∀ x, high (lift₄ x) = lift₃ x ^ 2

variable [CharP O 2] (t : Tower K O P Q R)

theorem Tower.truncate (x y : Word K) (h : t.classOf x ^ 2 * t.classOf y ^ 2 = 0) :
    t.high (t.lift₄ (x+y) - t.lift₄ x - t.lift₄ y) = 0 := by
  have z := step (a:=t.lift₂ x) (b:=t.lift₂ y) (c:=t.lift₂ (x+y)) t.short₂
    (by rw [map_mul,t.red₂,t.red₂,h])
    (by rw [map_sub,map_sub,t.red₂,t.red₂,t.red₂,map_add,CharTwo.add_sq]; abel)
  have u := step (a:=t.lift₃ x) (b:=t.lift₃ y) (c:=t.lift₃ (x+y)) t.short₃
    (by rw [map_mul,t.red₃,t.red₃,z.1])
    (by rw [map_sub,map_sub,t.red₃,t.red₃,t.red₃,z.2])
  rw [map_sub,map_sub,t.red₄,t.red₄,t.red₄,u.2]

abbrev Digit := ZMod 8

def highBit (a : Digit) : Bit := if 4 ≤ a.val then 1 else 0

def lowBit (b : Bit) : Digit := b.val

theorem even_add : ∀ a b : Digit, a+a = 0 → b+b = 0 →
    highBit (a+b) = highBit a + highBit b := by decide
theorem split_bit : ∀ (b : Bit) (a : Digit), a+a = 0 →
    highBit (lowBit b+a) = highBit a ∧
    (lowBit b+a).val = b.val + 4*(highBit a).val := by decide

/-- Extract a character on the actual image, then extend it to the
whole label space. There is no assumption on the kernel of p. -/
theorem correction {W : Submodule Bit V} {v : V} (p : V →ₗ[Bit] Word K)
    (q : Word K → Digit)
    (s : ∀ b : Bit, ∀ r ∈ W, q (p (b • v + r)) = lowBit b + q (p r))
    (add : ∀ r ∈ W, ∀ t ∈ W, q (p (r+t)) = q (p r) + q (p t))
    (zero : q 0 = 0) :
    ∃ χ : Module.Dual Bit (Word K), ∀ b : Bit, ∀ r ∈ W,
      (q (p (b • v + r))).val = b.val + 4 * (χ (p (b • v + r))).val := by
  have dbl (r : V) (h : r ∈ W) : q (p r) + q (p r) = 0 := by
    rw [← add _ h _ h,twice,map_zero,zero]
  let U : Submodule Bit (Word K) := {
    carrier := {x | ∃ b : Bit, ∃ r ∈ W, p (b • v + r) = x}
    zero_mem' := ⟨0,0,W.zero_mem,by simp⟩
    add_mem' := by
      rintro x y ⟨a,r,hr,rfl⟩ ⟨b,t,ht,rfl⟩
      exact ⟨a+b,r+t,W.add_mem hr ht,by rw [add_smul,add_add_add_comm,map_add]⟩
    smul_mem' := by
      rintro a x ⟨b,r,hr,rfl⟩
      exact ⟨a*b,a • r,W.smul_mem a hr,by rw [mul_smul,← smul_add,map_smul]⟩ }
  let g : Module.Dual Bit U := {
    toFun := fun x => highBit (q x)
    map_add' := by
      rintro ⟨x,⟨a,r,hr,rfl⟩⟩ ⟨y,⟨b,t,ht,rfl⟩⟩
      simp only [Submodule.coe_add,← map_add]
      rw [add_add_add_comm,← add_smul,s _ _ (W.add_mem hr ht),s _ _ hr,s _ _ ht,
        (split_bit _ _ (dbl _ (W.add_mem hr ht))).1,
        (split_bit _ _ (dbl _ hr)).1,(split_bit _ _ (dbl _ ht)).1,add _ hr _ ht,
        even_add _ _ (dbl _ hr) (dbl _ ht)]
    map_smul' := by
      intro a x
      rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) a with rfl | rfl
      · simp only [zero_smul, ZeroMemClass.coe_zero,zero,RingHom.id_apply]
        decide
      · simp }
  obtain ⟨χ,hχ⟩ := g.exists_extend
  refine ⟨χ, fun b r hr => ?_⟩
  have h : χ (p (b • v+r)) = highBit (q (p (b • v+r))) :=
    LinearMap.congr_fun hχ (⟨_,b,r,hr,rfl⟩ : U)
  rw [h,s b _ hr,(split_bit b _ (dbl _ hr)).1,(split_bit b _ (dbl _ hr)).2]

variable {B : Form V H} {f : V →ₗ[Bit] T} {w : V}

/-- A cap coordinate is chosen at the *surviving* letter. The character
is on the whole output block, so it works for every lift of the input. -/
theorem Tower.normalize (d : B.Choice f w) (p : V →ₗ[Bit] Word K)
    (factor : ∀ x y z, B.cup x y z = 0 →
      t.classOf (p x) * t.classOf (p y) * t.classOf (p z) = 0)
    (m : R →+ Digit) (vanish : ∀ u, t.high u = 0 → m u = 0)
    (odd : (m (t.lift₄ (p d.v))).val % 2 = 1) :
    ∃ χ : Module.Dual Bit (Word K), ∀ b : Bit, ∀ r ∈ d.radical,
      let x := p (b • d.v + r)
      sgn (χ x) * omegaPhase 3 ^ (m (t.lift₄ (p d.v)) * m (t.lift₄ x)).val =
        omegaPhase 3 ^ b.val := by
  let a := m (t.lift₄ (p d.v))
  let q : Word K → Digit := fun x => a * m (t.lift₄ x)
  have one : q (p d.v) = 1 := (show ∀ u : Digit, u.val % 2 = 1 → u*u = 1 by decide) _ odd
  have add (x : V) (hx : x ∈ d.U) (r : V) (hr : r ∈ d.radical) :
      q (p (x+r)) = q (p x) + q (p r) := by
    have e := factor r x x (d.invisible r hr x hx x)
    have h : t.classOf (p x)^2 * t.classOf (p r)^2 = 0 := by
      rw [show t.classOf (p x)^2 * t.classOf (p r)^2 =
        (t.classOf (p r) * t.classOf (p x) * t.classOf (p x)) * t.classOf (p r) by ring,e,zero_mul]
    have u := vanish _ (t.truncate _ _ h)
    rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add,add_comm (m _)] at u
    simp only [q,map_add p,u,mul_add]
  have z := add 0 d.U.zero_mem 0 d.radical.zero_mem
  rw [zero_add,map_zero] at z
  have zero : q 0 = 0 := by
    apply add_left_cancel (a:=q 0)
    rw [add_zero,← z]
  have s : ∀ b : Bit, ∀ r ∈ d.radical, q (p (b • d.v+r)) = lowBit b + q (p r) := by
    intro b r hr
    rw [add _ (d.U.smul_mem b d.inside) _ hr]
    rcases (by decide : ∀ c : Bit, c = 0 ∨ c = 1) b with rfl | rfl
    · simp [lowBit,zero]
    · simp [lowBit,one]
  obtain ⟨χ,u⟩ := correction p q s (fun r hr => add r hr.1) zero
  refine ⟨χ,fun b r hr => ?_⟩
  change sgn _ * omegaPhase 3 ^ (q (p (b • d.v+r))).val = _
  have h : omegaPhase 3 ^ 4 = omegaPhase 1 := by
    rw [show 4 = 2*2 from rfl,pow_mul,Grouped.lower 2,Grouped.lower 1]
  rw [u b r hr,pow_add,pow_mul,h,Grouped.sign_bit,mul_left_comm,← sgn_add,
    CharTwo.add_self_eq_zero,sgn_zero,mul_one]

end Phase

/-- When the temporary full label is erased, the actual pullback
character precedes any basis change. A function of the quotient bit
alone would not give this equality. -/
theorem erase [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    (L : Check J K) (z : Word K) (g : Word K → ℂ) :
    (Matrix.diagonal fun y => sgn (pair (Check.trans L z) y)) * (read (Word J) z *
      ((fourier K ⊗ₖ (1 : Mat (Word J))) * (Matrix.diagonal (fun y : Word K × Word J => g y.1) *
        wire (fun x => (L x,x))))) =
      amp (Fintype.card (Word K)) • Matrix.diagonal (fun x => g (L x)) := by
  have e : (Matrix.diagonal (fun y : Word K × Word J => g y.1)) *
      wire (fun x => (L x,x)) = wire (fun x => (L x,x)) *
        Matrix.diagonal (fun x => g (L x)) := by
    ext ⟨a,b⟩ x
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases h : a = L x ∧ b = x
    · simp [wire,h.1,h.2]
    · simp [wire,h]
  have k := erase_label L id z (fun x => pair (Check.trans L z) x) (Check.paired L z)
  simp only [← Matrix.mul_assoc,id_eq] at k
  rw [e,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,k,
    Matrix.smul_mul,show wire (id : Word J → Word J) = 1 by ext; simp [wire,Matrix.one_apply],
    Matrix.one_mul]

theorem Raw.phase {B : Form V H} {f : V →ₗ[Bit] T} {w : V} (d : B.Choice f w)
    (p : Raw J I V) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (i : I) (L : Check J K) (π : V →ₗ[Bit] Word K)
    (access : ∀ x ∈ p.domain, L x = π (p.entry x i))
    (g : Word K → ℂ) (hg : ∀ b : Bit, ∀ r ∈ d.radical,
      g (π (b • d.v+r)) = omegaPhase 3 ^ b.val) :
    Matrix.diagonal (fun x => g (L x)) * (p.code d).encode =
      (p.code d).encode * (Matrix.diagonal fun b => omegaPhase 3 ^ (b i).val) := by
  ext x b
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases e : x + (p.code d).rep b ∈ (p.code d).shifts
  · obtain ⟨h,r⟩ := (p.fibre d x b).mp e
    have k := hg (b i) _ (r i)
    rw [add_left_comm,twice,add_zero] at k
    rw [access x h,k,mul_comm]
  · simp [CSS.encode,e]

end Letter

/-! ## Composing the actual lifts before descending to logical words

A retained shear or a completed phase may use many refresh intervals.
Its path equations compose before normalization. Measurements used in
building a shear can have a different scalar on each actual path.
A final destructive read is normalized with its full independent effects
or with the independent decoded projectors after the paths are grouped.
-/

namespace Program
variable [DecidableEq I] [Fintype I] [Fintype E] [DecidableEq E] [Fintype Z] [Fintype D] {p : ℕ}

/-- The past in the second computation is the same past that produced
the first Kraus operator. No private index is fed to the controller. -/
theorem bind_path (π : Program I Z) (k : Z → Program I D)
    (noise : Noise I E p) (h : Past I) (d : D) (a : ((π.bind k).execute noise h).priv d) :
    ∃ (z : Z) (t : Past I) (b : (π.execute noise h).priv z)
      (c : ((k z).execute noise t).priv d),
      ((π.bind k).execute noise h).K d a =
        ((k z).execute noise t).K d c * (π.execute noise h).K z b := by
  induction π generalizing h with
  | done z =>
    refine ⟨z,h,(),a,?_⟩
    change _ = _ * (if z = z then (1 : Mat (Word I × E)) else 0)
    rw [ite_eq_left rfl,Matrix.mul_one]
    rfl
  | ask l next ih =>
    revert a
    rw [bind,execute]
    rintro ⟨r,b,c⟩
    obtain ⟨z,t,u,v,e⟩ := ih r (⟨l,r⟩ :: h) c
    refine ⟨z,t,⟨r,b,u⟩,v,?_⟩
    change (((next r).bind k).execute noise (⟨l,r⟩ :: h)).K d c * (l.actual (noise h l)).K r b =
      _ * (((next r).execute noise (⟨l,r⟩ :: h)).K z u * (l.actual (noise h l)).K r b)
    rw [e,Matrix.mul_assoc]

end Program

namespace Termwise
variable [Fintype B] [Fintype E] [Fintype P] {J : Op P (A × D)} {J' : Op Q (B × E)}
  {V : Op B A} {K : Op Q P}

theorem of_factor (M : Op E D) (e : K * J = J' * (V ⊗ₖ M)) : Termwise J J' V K := by
  intro d
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨fun i => M i d,?_⟩
  ext q x
  rw [e]
  change _ = (J' * (V ⊗ₖ M)) q (x,d)
  simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.smul_apply,smul_eq_mul,
    fibre,Matrix.submatrix_apply,id_eq,kronecker_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem then_path {X : Type} [Fintype C] [Fintype Q] [Fintype X]
    {J'' : Op R (C × X)} {W : Op C B} {L : Op R Q}
    (h : Termwise J J' V K) (k : Termwise J' J'' W L) :
    Termwise J J'' (W * V) (L * K) := by
  obtain ⟨M,e⟩ := factor h
  obtain ⟨N,u⟩ := factor k
  exact of_factor (N*M) (by rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,u,
    Matrix.mul_assoc,mul_kronecker_mul])

theorem absorb {W : Op B A} (h : Termwise J J' V K) {a : ℂ} (he : V = a • W) :
    Termwise J J' W K := by
  obtain ⟨M,e⟩ := factor h
  exact of_factor (a • M) (by rw [e,he,smul_kronecker,kronecker_smul])

end Termwise

namespace Boundary

variable [Fintype P] [DecidableEq P] [Fintype Q] [Fintype A] (s : Boundary P A)

/-- Reverse the expansion using the very same bounded leaders. -/
theorem from_termwise {r : ℕ} {J : Op Q (B × D)} {V : Op A B} {K : Op P Q}
    (h : Termwise J (s.chart r) V K) : s.Raw r J V K := by
  intro d
  let T := fun i : Ball s.Site r × s.Work =>
    ket (pauli i.1.val * s.code.encode * s.U * V) i.2
  have e := (h.after (wire s.split)) d
  have hr : Set.range (fun i => fibre (wire s.split * s.chart r) i * V) ⊆ Set.range T := by
    rintro _ ⟨i,rfl⟩
    refine ⟨(⟨s.code.leader i.1.val,i.1.property⟩,i.2),?_⟩
    dsimp only [T]
    rw [fibre_mul,s.column,← Matrix.mul_assoc,wire_inv,Matrix.one_mul,ket_mul]
    rfl
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (Submodule.span_mono hr e)
  exact ⟨c,hc.symm⟩

end Boundary

namespace Boundary

variable {X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [da : DecidableEq X] [db : DecidableEq Y]

abbrev sub (s : Boundary P A) (M : Op A X) (m : Mᴴ * M = 1) : Boundary P X where
  Site := s.Site
  Label := s.Label
  Work := s.Work
  code := s.code
  split := s.split
  U := s.U * M
  iso := by
    intro δ
    have h : δ = da := Subsingleton.elim _ _
    subst δ
    exact iso_mul s.iso m

omit [Fintype X] in
theorem sub_chart [DecidableEq P] (s : Boundary P A) (M : Op A X)
    (m : Mᴴ * M = 1) (r : ℕ) :
    (s.sub M m).chart r = promise (s.chart r) M := by
  ext p ⟨x,d⟩
  change fibre ((s.sub M m).chart r) d p x = fibre (promise (s.chart r) M) d p x
  rw [column,promise_fibre,column]
  change (wire s.split.symm * ket (fibre (s.code.embedding r) d.1 * (s.U * M)) d.2) p x = _
  rw [← Matrix.mul_assoc,ket_mul,Matrix.mul_assoc]

omit [Fintype X] in
theorem sub_path [Fintype P] [DecidableEq P] [DecidableEq Q]
    {s : Boundary P A} {t : Boundary Q B} {M : Op A X} {N : Op B Y}
    (m : Mᴴ * M = 1) (n : Nᴴ * N = 1) {r u : ℕ} {V : Op B A} {W : Op Y X}
    {K : Op Q P} (path : Termwise (s.chart r) (t.chart u) V K)
    (he : V * M = N * W) :
    Termwise ((s.sub M m).chart r) ((t.sub N n).chart u) W K := by
  rw [sub_chart,sub_chart]
  obtain ⟨L,e⟩ := factor path
  refine Termwise.of_factor L ?_
  rw [promise,promise,← Matrix.mul_assoc,e,Matrix.mul_assoc,Matrix.mul_assoc,
    ← mul_kronecker_mul,← mul_kronecker_mul,he,Matrix.one_mul,Matrix.mul_one]

end Boundary

namespace Compiler

variable {l n : ℕ} [Fintype A] [Fintype B] [Fintype Z]

abbrev Frame.sub [DecidableEq A] [DecidableEq B] (s : Frame n A) (M : Op A B)
    (m : Mᴴ * M = 1) : Frame n B := ⟨fun E _ _ => (s.atMem E).sub M m⟩

namespace Bank

/-- Paths are statements about every individual operator of the real
program. The outgoing bound is paid by the last refresh interval. -/
def Paths (g : Bank l n) (s : Frame n A) (t : Frame n B) (q : ℕ)
    (V : Z → Op B A) : Prop :=
  ∃ π : Program (Fin n) Z, π.Every (Layer.physical .cliffordT g.layout.graph) ∧
    π.depth ≤ q*g.price ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (p : ℕ), p*g.denom ≤ n →
    ∀ (noise : Program.Noise (Fin n) E p) (h : Past (Fin n)) (w : ℕ),
      w + g.slots*p ≤ g.cap → ∀ z a,
      Termwise ((s.atMem E).chart w) ((t.atMem E).chart (g.b*(g.slots*p)))
        (V z) ((π.execute noise h).K z a)

def Lift (g : Bank l n) (s : Frame n A) (t : Frame n B) (q : ℕ) (V : Op B A) : Prop :=
  g.Paths s t q (fun _ : Unit => V)

variable {g : Bank l n} {s : Frame n A} {t : Frame n B}
  {q d : ℕ} {V : Z → Op B A}

theorem Paths.can [DecidableEq A] [DecidableEq B]
    (h : g.Paths s t q V) (m : g.Margin)
    (dist : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E],
      (t.atMem E).code.Corrects g.cap)
    (complete : Complete V) (ind : Independent V) :
    g.Can s t q (fun z => act (V z)) := by
  obtain ⟨π,hw,ht,hv⟩ := h
  refine ⟨π,hw,ht,?_⟩
  intro E _ _ _ p h noise past prev hprev F G tail
  obtain ⟨τ,eq⟩ := π.remember (Q:=Bits n × E) noise past
  rw [eq F]
  have gate := m.admission _ h
  exact Intervals.split (src:=s.atMem E) (dst:=t.atMem E) (prev:=prev) (fresh:=g.slots*p)
    ((Nat.add_le_add (Nat.mul_le_mul_left _ hprev) le_rfl).trans gate)
    ((Nat.le_add_right _ _).trans gate)
    (dist E) _ V complete ind
    (fun w e z a => Boundary.from_termwise _ (hv E p h noise past w e z a))
    (fun z a => tail z (τ z a) _ le_rfl)

omit [Fintype A] in
theorem Paths.bind [Fintype C] [Fintype D] {u : Frame n C} {W : Z → D → Op C B}
    {U : D → Op C A} (h : g.Paths s t q V) (k : ∀ z, g.Paths t u d (W z))
    (m : g.Margin) (eq : ∀ z y, ∃ a : ℂ, W z y * V z = a • U y) :
    g.Paths s u (q+d) U := by
  obtain ⟨π,hw,ht,hv⟩ := h
  choose K work cost paths using k
  refine ⟨π.bind K,Program.every_bind hw work,?_,?_⟩
  · rw [add_mul]
    exact (Program.depth_bind π cost).trans (Nat.add_le_add_right ht _)
  intro E _ _ _ p hp noise past w e y a
  obtain ⟨z,next,b,c,r⟩ := π.bind_path K noise past y a
  rw [r]
  obtain ⟨α,eα⟩ := eq z y
  exact ((hv E p hp noise past w e z b).then_path
    (paths z E p hp noise next _ (m.admission p hp) y c)).absorb eα

theorem Paths.sub [DecidableEq A] [DecidableEq B] [Fintype C] [Fintype D]
    [DecidableEq C] [DecidableEq D] {M : Op A C} {N : Op B D} {W : Z → Op D C}
    (h : g.Paths s t q V) (m : Mᴴ * M = 1) (n : Nᴴ * N = 1)
    (eq : ∀ z, ∃ a : ℂ, V z * M = a • (N * W z)) :
    g.Paths (s.sub M m) (t.sub N n) q W := by
  obtain ⟨π,hw,ht,hv⟩ := h
  refine ⟨π,hw,ht,?_⟩
  intro E _ _ _ p hp noise past w e z a
  obtain ⟨α,hα⟩ := eq z
  rw [← Matrix.mul_smul] at hα
  exact (Boundary.sub_path m n (hv E p hp noise past w e z a) hα).absorb rfl

namespace Lift
variable {M : Op B A}

theorem map [DecidableEq A] [DecidableEq B] (h : g.Lift s t q M) (m : g.Margin)
    (dist : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E],
      (t.atMem E).code.Corrects g.cap) (iso : Mᴴ * M = 1) : g.Map s t q M :=
  Paths.can h m dist (single_isometry iso).1 (single_isometry iso).2

omit [Fintype A] in
theorem weaken (h : g.Lift s t q M) (le : q ≤ d) : g.Lift s t d M := by
  obtain ⟨π,hw,ht,hv⟩ := h
  exact ⟨π,hw,ht.trans (Nat.mul_le_mul_right _ le),hv⟩

omit [Fintype A] in
theorem seq [Fintype C] {u : Frame n C} {N : Op C B}
    (h : g.Lift s t q M) (k : g.Lift t u d N) (m : g.Margin) :
    g.Lift s u (q+d) (N*M) :=
  Paths.bind h (W:=fun _ (_ : Unit) => N) (fun _ => k) m (fun _ _ => ⟨1,(one_smul _ _).symm⟩)

theorem sub [DecidableEq A] [DecidableEq B] [Fintype C] [Fintype D]
    [DecidableEq C] [DecidableEq D] {U : Op A C} {N : Op B D} {W : Op D C}
    (h : g.Lift s t q M) (m : Uᴴ * U = 1) (n : Nᴴ * N = 1) (eq : M * U = N * W) :
    g.Lift (s.sub U m) (t.sub N n) q W :=
  Paths.sub h m n (fun _ => ⟨1,by rw [one_smul]; exact eq⟩)

end Lift
end Bank
end Compiler

namespace Compiler.Bank
variable {l n : ℕ} {g : Bank l n} {q d : ℕ} [Fintype A] [Fintype B] [DecidableEq A]
  [DecidableEq B] {s : Frame n A} {t : Frame n B}

/-- A reversible load into an arbitrary larger protected space. The
unloader need only invert on the loaded states, up to a path scalar. -/
structure Load (g : Bank l n) (s : Frame n A) (t : Frame n B) (q : ℕ) (f : A → B) where
  take : g.Lift s t q (wire f)
  Report : Type
  [finite : Fintype Report]
  uncompute : Report → Op A B
  drop : g.Paths t s q uncompute
  restored : ∀ z, ∃ α : ℂ, uncompute z * wire f = α • (1 : Mat A)

attribute [instance] Load.finite

theorem Load.around {f : A → B} (u : g.Load s t q f) (m : g.Margin) {φ : B → ℂ}
    (a : g.Lift t t d (diagonal φ)) :
    g.Lift s s (q+d+q) (diagonal (φ ∘ f)) := by
  have e : diagonal φ * wire f = wire f * diagonal (φ ∘ f) := by
    ext b x
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : b = f x <;> simp [wire,h]
  have take := u.take.seq a m
  rw [e] at take
  obtain ⟨π,hw,ht,hv⟩ := u.drop
  let post := π.bind (fun _ => Program.done ())
  obtain ⟨ρ,rw',rt,rv⟩ := take
  refine ⟨ρ.bind (fun _ => post),Program.every_bind rw' (fun _ =>
    Program.every_bind hw (fun _ => trivial)),?_,?_⟩
  · rw [add_mul]
    have dp : post.depth ≤ q*g.price :=
      (π.depth_bind (a:=0) (fun _ => le_rfl)).trans ht
    exact (Program.depth_bind ρ (fun _ => dp)).trans (Nat.add_le_add_right rt _)
  intro E _ _ _ p h noise past w le z i
  obtain ⟨_,h₁,a₁,a₂,r₁⟩ := ρ.bind_path (fun _ => post) noise past z i
  obtain ⟨r,h₂,b,c,r₂⟩ := π.bind_path (fun _ => .done ()) noise h₁ z a₂
  obtain ⟨α,eq⟩ := u.restored r
  rw [r₁,r₂]
  have one : ((Program.done () : Program (Fin n) Unit).execute noise h₂).K z c = 1 := by
    cases z
    simp [Program.execute,Instrument.pure]
  rw [one,Matrix.one_mul]
  exact ((rv E p h noise past w le () a₁).then_path
    (hv E p h noise h₁ _ (m.admission p h) r b)).absorb
      (a:=α) (by rw [← Matrix.mul_assoc,eq,Matrix.smul_mul,Matrix.one_mul])

end Compiler.Bank

namespace Compiler.Bank
variable {l n : ℕ} {g : Bank l n} {q d : ℕ} [Fintype A] [DecidableEq A]
  {s : Frame n A}

def Signs (g : Bank l n) (s : Frame n A) (q : ℕ) (f : A → Bit) :=
  g.Lift s s q (diagonal fun x => sgn (f x))

namespace Signs
variable {v u : A → Bit}

theorem seq (h : g.Signs s q v) (k : g.Signs s d u) (m : g.Margin) :
    g.Signs s (q+d) (fun x => v x + u x) := by
  have a := Lift.seq k h m
  rw [diagonal_mul_diagonal,add_comm d] at a
  simpa only [Signs,sgn_add] using a

theorem sum (m : g.Margin) (S : Finset I) (hs : S.Nonempty) (f : I → A → Bit)
    (h : ∀ i ∈ S, g.Signs s q (f i)) :
    g.Signs s (S.card*q) (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert i S hi ih =>
    have a := h i (Finset.mem_insert_self _ _)
    by_cases hp : S.Nonempty
    · have b := ih hp fun j hj => h _ (Finset.mem_insert_of_mem hj)
      simp only [Finset.card_insert_of_notMem hi,add_mul,one_mul,Finset.sum_insert hi]
      rw [add_comm (S.card * q)]
      exact a.seq b m
    · rw [Finset.not_nonempty_iff_eq_empty.mp hp]
      simpa using a

end Signs

def stretch (g : Bank l n) (r : ℕ) : Bank l n := {g with price := r*g.price}

theorem Signs.close {v : A → Bit} (a : g.Signs s q v) (m : g.Margin)
    (dist : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E],
      (s.atMem E).code.Corrects g.cap) (cost : q ≤ d) :
    (g.stretch d).Map s s 1 (diagonal fun x => sgn (v x)) := by
  have iso : (diagonal fun x => sgn (v x))ᴴ * (diagonal fun x => sgn (v x)) = 1 := by
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext x
    change star (sgn (v x)) * sgn (v x) = 1
    rw [sgn_star,← sgn_add,CharTwo.add_self_eq_zero,sgn_zero]
  obtain ⟨π,h,c,ok⟩ := Lift.map a m dist iso
  exact ⟨π,h,by rw [one_mul]; exact c.trans (Nat.mul_le_mul_right _ cost),ok⟩

end Compiler.Bank

namespace Compiler.Bank

variable {l n : ℕ} {g : Bank l n} {q d : ℕ} [Fintype A] [Fintype B] [DecidableEq A]
  [DecidableEq B] {s : Frame n A} {t : Frame n B}

theorem Signs.sub {M : Op A B} {v : A → Bit} {u : B → Bit}
    (a : g.Signs s q v) (m : Mᴴ * M = 1) (h : ∀ x b, M x b ≠ 0 → v x = u b) :
    g.Signs (s.sub M m) q u := by
  refine Lift.sub a m m ?_
  ext x b
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hx : M x b = 0
  · simp [hx]
  rw [h x b hx,mul_comm]

theorem Load.sign {f : A → B} (u : g.Load s t q f) (m : g.Margin) {v : B → Bit}
    (a : g.Signs t d v) : g.Signs s (q+d+q) (fun x => v (f x)) := by
  unfold Signs at a ⊢
  exact u.around (φ:=fun x => sgn (v x)) m a

/-- A whole family of signs shares a retained spectator lift. The cost
of this lift is paid once, even if every piece has a different injection. -/
theorem Load.pieces [Fintype I] [Nonempty I] {f : A → B}
    (u : g.Load s t q f) (m : g.Margin) (v : I → B → Bit)
    (a : ∀ i, g.Signs t d (v i)) :
    g.Signs s (q+Fintype.card I*d+q) (fun x => ∑ i, v i (f x)) :=
  u.sign (v:=fun b => ∑ i, v i b) m (Signs.sum m Finset.univ Finset.univ_nonempty v (fun i _ => a i))

end Compiler.Bank

namespace Address

open Compiler Grouped Routing

/-- Arithmetic on indices applies to the *working* side. A slab may be
incomplete and physical blocks may have more than this many columns. -/
structure Partition (t b g : ℕ) where
  part : Fin t → Fin g
  slot : Fin t → Fin b
  faithful : ∀ i j, part i = part j → slot i = slot j → i = j

def chunks {t s b : ℕ} (h : t ≤ s) (hb : 1 ≤ b) : Partition t b (divUp s b) where
  part i := ⟨i.val / b, (Nat.div_lt_iff_lt_mul hb).mpr
    ((lt_of_lt_of_le i.isLt h).trans_le ((divUp_le hb).mp le_rfl))⟩
  slot i := ⟨i.val % b,Nat.mod_lt i.val hb⟩
  faithful i j ha hb := by
    have h1 : i.val / b = j.val / b := congrArg Fin.val ha
    have h2 : i.val % b = j.val % b := congrArg Fin.val hb
    apply Fin.ext
    rw [← Nat.mod_add_div i.val b,h1,h2,Nat.mod_add_div]

variable {F S : Type} [CommRing F] [CommRing S] {b g t m w r : ℕ}

/-- Local role of a degree factor, common to all the calls. The output
coefficient can be changed with the cap. -/
structure Selector (tr : S →+ F) (b : ℕ) where
  letter : Fin b → S
  key : Fin b → S
  three : ∀ h i j k, tr (key h * letter i * letter j * letter k) =
    if i = h ∧ j = h ∧ k = h then 1 else 0

structure DualList (tr : S →+ F) (b : ℕ) where
  letter : Fin b → S
  key : Fin b → S
  one : ∀ h i, tr (key h * letter i) = if i = h then 1 else 0

namespace Selector
variable {tr : S →+ F} (a : Selector tr b)

def twoKey (h : Fin b) := a.key h * ∑ k, a.letter k

theorem two (h i j : Fin b) :
    tr (a.twoKey h * a.letter i * a.letter j) = if i = h ∧ j = h then 1 else 0 := by
  rw [twoKey,show a.key h * (∑ k, a.letter k) * a.letter i * a.letter j =
    a.key h * a.letter i * a.letter j * ∑ k, a.letter k by ring,Finset.mul_sum,map_sum]
  simp only [a.three]
  rw [Finset.sum_eq_single h]
  · simp
  · intro k _ e
    simp [e]
  · simp

def group (p : Partition t b g) (c : Fin g) (i : Fin t) : S :=
  if p.part i = c then a.letter (p.slot i) else 0

theorem grouped2 (p : Partition t b g) (h i j : Fin t) :
    tr (a.twoKey (p.slot h) * a.group p (p.part h) i * a.group p (p.part h) j) =
      if i = h ∧ j = h then 1 else 0 := by
  by_cases hi : p.part i = p.part h
  · by_cases hj : p.part j = p.part h
    · have iff (u : Fin t) (hu : p.part u = p.part h) : p.slot u = p.slot h ↔ u = h :=
        ⟨p.faithful _ _ hu,fun e => congrArg p.slot e⟩
      simp only [group,ite_eq_left hi,ite_eq_left hj,a.two,iff _ hi,iff _ hj]
    have nj : j ≠ h := fun e => hj (congrArg p.part e)
    simp [group,hj,nj]
  have ni : i ≠ h := fun e => hi (congrArg p.part e)
  simp [group,hi,ni]

end Selector

namespace Selector
variable {tr : S →+ F} (a : Selector tr b)

theorem grouped3 (p : Partition t b g) (h i j k : Fin t) :
    tr (a.key (p.slot h) * a.group p (p.part h) i * a.group p (p.part h) j *
      a.group p (p.part h) k) =
      if i = h ∧ j = h ∧ k = h then 1 else 0 := by
  have e (u : Fin t) (hu : p.part u = p.part h) : p.slot u = p.slot h ↔ u = h :=
    ⟨p.faithful _ _ hu,fun f => congrArg p.slot f⟩
  by_cases hi : p.part i = p.part h
  · by_cases hj : p.part j = p.part h
    · by_cases hk : p.part k = p.part h
      · simp only [group,ite_eq_left hi,ite_eq_left hj,ite_eq_left hk,
          a.three,e _ hi,e _ hj,e _ hk]
      simp [group,hk,show k ≠ h from fun f => hk (congrArg p.part f)]
    simp [group,hj,show j ≠ h from fun f => hj (congrArg p.part f)]
  simp [group,hi,show i ≠ h from fun f => hi (congrArg p.part f)]

end Selector

namespace DualList
variable {tr : S →+ F} (a : DualList tr b)

def piece (p : Partition t b g) (c : Fin g) (i : Fin t) : S :=
  if p.part i = c then a.letter (p.slot i) else 0

theorem selected (p : Partition t b g) (h i : Fin t) :
    tr (a.key (p.slot h) * a.piece p (p.part h) i) = if i = h then 1 else 0 := by
  by_cases hi : p.part i = p.part h
  · simp only [piece,ite_eq_left hi,a.one,
      show p.slot i = p.slot h ↔ i = h from ⟨p.faithful _ _ hi,fun x => congrArg p.slot x⟩]
  simp [piece,hi,show i ≠ h from fun x => hi (congrArg p.part x)]

end DualList

/-- Each component is the algebra of one descended evaluation. -/
structure Cells (F : Type) [CommRing F] (m : ℕ) where
  Data : Fin m → Type
  Spare : Type
  [ring : ∀ d, CommRing (Data d)]
  [spareRing : CommRing Spare]
  tr : ∀ d, Data d →+ F
  tr₀ : Spare →+ F
  scalar : Spare
  normal : tr₀ scalar = 1
  bit : F →+ Bit
  unit : bit 1 = 1

attribute [instance] Cells.ring Cells.spareRing

namespace Cells
variable (T : Cells F m)

abbrev Cap := T.Spare × (∀ d, T.Data d)
abbrev Arm (t : ℕ) := ∀ d, Fin t → T.Data d
abbrev LinearArm (t : ℕ) := Fin t → T.Spare


def weight3 (u : T.Cap) (a b c : T.Arm t) (i j k : FieldOfSites m t) : Bit :=
  T.bit (T.tr₀ u.1 * ∏ d, T.tr d (u.2 d * a d (i d) * b d (j d) * c d (k d)))

def weight2 (u : T.Cap) (a b : T.Arm t) (i j : FieldOfSites m t) : Bit :=
  T.bit (T.tr₀ u.1 * ∏ d, T.tr d (u.2 d * a d (i d) * b d (j d)))

def shifted (u : T.Cap) (d : Fin m) (a : T.Arm t) (z : T.LinearArm t) (b : T.Arm t)
    (i j : FieldOfSites m t) : Bit :=
  T.bit (T.tr₀ (u.1 * z (i d)) *
    ∏ c, T.tr c (u.2 c * (if c = d then 1 else a c (i c)) * b c (j c)))

/-- Basic selectors are needed only at the indicated sizes. -/
structure Lists (T : Cells F m) (t b w : ℕ) where
  triple : ∀ d, Selector (T.tr d) b
  ordinary : ∀ d, DualList (T.tr d) t
  spare : DualList T.tr₀ w


namespace Lists
variable {T} (e : T.Lists t b w) (p : Partition t b g) (s : Partition t w r)

def group (p : Partition t b g) (a : FieldOfSites m g) : T.Arm t :=
  fun c => (e.triple c).group p (a c)

def tag (p : Partition t b g) (h : FieldOfSites m t) : FieldOfSites m g := fun c => p.part (h c)

def key₃ (h : FieldOfSites m t) : T.Cap :=
  ⟨T.scalar,fun c => (e.triple c).key (p.slot (h c))⟩

def key₂ (h : FieldOfSites m t) : T.Cap :=
  ⟨T.scalar,fun c => (e.triple c).twoKey (p.slot (h c))⟩

def target (a : FieldOfSites m g) (d : Fin m) : T.Arm t :=
  fun c => if c = d then (e.ordinary c).letter else e.group p a c

def lineKey (d : Fin m) (h : FieldOfSites m t) (v : Fin t) : T.Cap :=
  ⟨e.spare.key (s.slot v),fun c =>
    if c = d then (e.ordinary c).key (h c) else (e.triple c).twoKey (p.slot (h c))⟩

theorem cubic (h i j k : FieldOfSites m t) :
    let a := e.group p (tag p h)
    T.weight3 (e.key₃ p h) a a a i j k = if i = h ∧ j = h ∧ k = h then 1 else 0 := by
  dsimp only [weight3,key₃,group,tag]
  simp only [T.normal,one_mul,Selector.grouped3]
  by_cases ok : i = h ∧ j = h ∧ k = h
  · obtain ⟨rfl,rfl,rfl⟩ := ok
    simp [T.unit]
  rw [ite_eq_right ok]
  have ex : ∃ c, ¬(i c = h c ∧ j c = h c ∧ k c = h c) := by
    by_contra! he
    exact ok ⟨funext fun c => (he c).1,funext fun c => (he c).2.1,funext fun c => (he c).2.2⟩
  obtain ⟨c,hc⟩ := ex
  rw [Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc),map_zero]

theorem binary (h i j : FieldOfSites m t) :
    let a := e.group p (tag p h)
    T.weight2 (e.key₂ p h) a a i j = if i = h ∧ j = h then 1 else 0 := by
  dsimp only [weight2,key₂,group,tag]
  simp only [T.normal,one_mul,Selector.grouped2]
  by_cases ok : i = h ∧ j = h
  · obtain ⟨rfl,rfl⟩ := ok
    simp [T.unit]
  rw [ite_eq_right ok]
  have ex : ∃ c, ¬(i c = h c ∧ j c = h c) := by
    by_contra! he
    exact ok ⟨funext fun c => (he c).1,funext fun c => (he c).2⟩
  obtain ⟨c,hc⟩ := ex
  rw [Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc),map_zero]

/-- Displace only the source. The receiver uses an ordinary full basis
on the chosen side. All remaining factors are independent spectators. -/
theorem address (d : Fin m) (h : FieldOfSites m t) (v : Fin t) (i j : FieldOfSites m t) :
    T.shifted (e.lineKey p s d h v) d (e.group p (tag p h)) (e.spare.piece s (s.part v))
      (e.target p (tag p h) d) i j =
        if i = Function.update h d v ∧ j = h then 1 else 0 := by
  have entry (c : Fin m) :
      T.tr c ((e.lineKey p s d h v).2 c *
        (if c = d then 1 else e.group p (tag p h) c (i c)) * e.target p (tag p h) d c (j c)) =
        if (c ≠ d → i c = h c) ∧ j c = h c then 1 else 0 := by
    by_cases hc : c = d
    · simp [target,lineKey,hc,DualList.one]
    simp only [target,lineKey,ite_eq_right hc,hc,ne_eq,not_false_eq_true,true_implies,ite_false,
      group,tag,Selector.grouped2]
  rw [shifted]
  simp only [entry]
  change T.bit (T.tr₀ (e.spare.key (s.slot v) * e.spare.piece s (s.part v) (i d)) * _) = _
  rw [DualList.selected]
  by_cases hd : i d = v
  · rw [ite_eq_left hd,one_mul]
    by_cases ok : i = Function.update h d v ∧ j = h
    · rw [ite_eq_left ok,Finset.prod_eq_one, T.unit]
      intro c _
      refine ite_eq_left ⟨fun hc => ?_,congrFun ok.2 _⟩
      rw [ok.1,Function.update_of_ne hc]
    rw [ite_eq_right ok]
    have ex : ∃ c, ¬ ((c ≠ d → i c = h c) ∧ j c = h c) := by
      by_contra! he
      apply ok
      refine ⟨funext fun c => ?_,funext fun c => (he c).2⟩
      by_cases hc : c = d
      · subst c
        rw [Function.update_self,hd]
      rw [Function.update_of_ne hc]
      exact (he c).1 hc
    obtain ⟨c,hc⟩ := ex
    rw [Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc),map_zero]
  have bad : i ≠ Function.update h d v := fun h' =>
    hd ((congrFun h' d).trans (Function.update_self _ _ _))
  simp [hd,bad]

end Lists
end Cells

def binary {ι : Type} [Fintype ι] (L : ι → ι → Bit) (x y : Word ι) : Bit :=
  ∑ i, ∑ j, L i j * x i * y j

def cubic {ι : Type} [Fintype ι] (L : ι → ι → ι → Bit) (x y z : Word ι) : Bit :=
  ∑ i, ∑ j, ∑ k, L i j k * x i * y j * z k

theorem one₂ {ι : Type} [Fintype ι] [DecidableEq ι] (x y : Word ι) (u v : ι) :
    binary (fun i j => if i = u ∧ j = v then 1 else 0) x y = x u * y v := by
  simp [binary,ite_mul,ite_and]

theorem one₃ {ι : Type} [Fintype ι] [DecidableEq ι] (x y z : Word ι) (u : ι) :
    cubic (fun i j k => if i = u ∧ j = u ∧ k = u then 1 else 0) x y z = x u * y u * z u := by
  simp [cubic,ite_mul,ite_and]

theorem partition_sum {ι κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset ι) (c : ι → κ) (f : ι → Bit) :
    (∑ a, ∑ i ∈ S.filter fun i => c i = a, f i) = ∑ i ∈ S, f i := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-! ## D1. The marked entry and the unobserved part of each raw word

The slot reductions below use the *full* triple class on the first
field. Each coefficient of an extension has the same zero test. The
identity at v uses the trace of formal words only at that last step.
-/
open Letter

variable {V H T : Type} [AddCommGroup V] [Module Bit V]
  [AddCommGroup H] [Module Bit H] [AddCommGroup T] [Module Bit T]
  {B : Form V H} {f : V →ₗ[Bit] T} {w₀ : V} (d : B.Choice f w₀)

/-- Residual cap on a moved triple and the remaining third variable.
There is at least one fixed v in the movement, also with three inputs. -/
structure Residue (d : B.Choice f w₀) where
  out : H →ₗ[Bit] V →ₗ[Bit] Bit
  exchange : ∀ x y z, out (B.cup x d.v y) z = out (B.cup z d.v y) x
  middle : ∀ x y z, out (B.cup x d.v y) z = out (B.cup y d.v x) z

namespace Residue
variable {d} (u : Residue d)

def coeff := u.out (B.cup d.v d.v d.v) d.v

theorem first (x y z : V) (a : Bit) (h : x + a • d.v ∈ d.radical) :
    u.out (B.cup x d.v y) z = a * u.out (B.cup d.v d.v y) z := by
  have e := congrArg (fun w => u.out w z) (d.invisible _ h _ d.inside y)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_zero,
    LinearMap.zero_apply,smul_eq_mul] at e
  exact Letter.eq_of_sum e

theorem full (x y z : V) (a b c : Bit) (hx : x + a • d.v ∈ d.radical)
    (hy : y + b • d.v ∈ d.radical) (hz : z + c • d.v ∈ d.radical) :
    u.out (B.cup x d.v y) z = u.coeff * a * b * c := by
  rw [u.first x y z a hx,u.middle d.v y z,u.first y d.v z b hy,
    u.exchange d.v d.v z,u.first z d.v d.v c hz,coeff]
  ring

theorem two (x y : V) (a b : Bit) (hx : x + a • d.v ∈ d.radical)
    (hy : y + b • d.v ∈ d.radical) :
    u.out (B.cup x d.v y) d.v = u.coeff * a * b := by
  simpa using u.full x y d.v a b 1 hx hy (by rw [one_smul,Letter.twice]; exact d.radical.zero_mem)

end Residue

/-- One stored binary subquotient, for each participating word in a
larger bank. The labels can include arbitrary spectator registers. -/
structure Store (p : Raw J I V) (d : B.Choice f w₀) (n : ℕ) (X A R : Type)
    [Fintype X] [DecidableEq A] (view : R → A → Word I) where
  full : Frame n X
  enc : Op X A
  iso : encᴴ * enc = 1
  raw : R → X → Word J
  support : ∀ x b, enc x b ≠ 0 → ∀ j, raw j x + (p.code d).rep (view j b) ∈ (p.code d).shifts

namespace Store
variable {d} {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] [DecidableEq A]
  {p : Raw J I V} {view : R → A → Word I} (s : Store p d n X A R view)

abbrev live := s.full.sub s.enc s.iso

omit [DecidableEq X] in
theorem letter {x : X} {b : A} (h : s.enc x b ≠ 0) (j : R) (i : I) :
    p.entry (s.raw j x) i + view j b i • d.v ∈ d.radical :=
  ((p.fibre d _ _).mp (s.support x b h j)).2 i

omit [DecidableEq X] in
theorem domain {x : X} {b : A} (h : s.enc x b ≠ 0) (j : R) :
    s.raw j x ∈ p.domain := ((p.fibre d _ _).mp (s.support x b h j)).1

end Store

variable {l n q : ℕ} {X : Type} [Fintype X] [DecidableEq X] {bank : Bank l n}

/-- An actual load, application of one bounded-incidence sum of
coefficients and erasure. The loaded labels need not equal the
second evaluation. -/
structure Placement (bank : Bank l n) (s : Frame n X) (q : ℕ) (C : Type) where
  Y : Type
  [fin : Fintype Y]
  [dec : DecidableEq Y]
  temp : Frame n Y
  load : X → Y
  path : bank.Load s temp q load
  localBit : C → Y → Bit
  available : ∀ (U : Type) (S : Finset U) (a : U → C),
    bank.Signs temp q (fun y => ∑ i ∈ S, localBit (a i) y)

attribute [instance] Placement.fin Placement.dec

namespace Placement
variable {s : Frame n X} (u : Placement bank s q C)
def value (c : C) (x : X) := u.localBit c (u.load x)

theorem batch (m : bank.Margin) {U : Type} (S : Finset U) (a : U → C) :
    bank.Signs s (q+q+q) (fun x => ∑ i ∈ S, u.value (a i) x) :=
  u.path.sign (v:=fun y => ∑ i ∈ S, u.localBit (a i) y) m (u.available _ S a)
end Placement

/-- Retain partial and target sums throughout the displaced pieces.
Each last list consumes just one unit for each of its three operations.
The table is evaluated on the retained labels of the very same load. -/
structure Displacement (bank : Bank l n) (s : Frame n X) (r : ℕ) (C : Type) where
  Y : Type
  [fin : Fintype Y]
  [dec : DecidableEq Y]
  held : Frame n Y
  keep : X → Y
  path : bank.Load s held r keep
  chunk : Fin r → Placement bank held 1 C

attribute [instance] Displacement.fin Displacement.dec

namespace Displacement
variable {s : Frame n X} (u : Displacement bank s r C)
def value (i : Fin r) (c : C) (x : X) := (u.chunk i).value c (u.keep x)

theorem batch (m : bank.Margin) (hr : 1 ≤ r) {U : Type}
    (S : Fin r → Finset U) (a : U → C) :
    bank.Signs s (5*r) (fun x => ∑ j, ∑ i ∈ S j, u.value j (a i) x) := by
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have k := u.path.pieces m (fun j y => ∑ i ∈ S j, (u.chunk j).value (a i) y)
    (fun j => (u.chunk j).batch m (S j) a)
  rw [Fintype.card_fin,show r+r*(1+1+1)+r = 5*r by omega] at k
  exact k

end Displacement

/-- Moved moments at every coefficient. The last condition is scalar
trace evaluation at the surviving letter. The first is on the whole
first-field entry domain, prior to restricting to a bit or choosing a
mask. -/
structure Moved₂ (d : B.Choice f w₀) (p : Raw J I V) [Fintype I] (a b : X → Word J)
    (value : C → X → Bit) (ev : C → I → I → Bit) where
  cap : C → I → I → Residue d
  move : ∀ c x, a x ∈ p.domain → b x ∈ p.domain → value c x =
    ∑ i, ∑ j, (cap c i j).out (B.cup (p.entry (a x) i) d.v (p.entry (b x) j)) d.v
  eval : ∀ c i j, (cap c i j).coeff = ev c i j

structure Moved₃ (d : B.Choice f w₀) (p : Raw J I V) [Fintype I] (a b z : X → Word J)
    (value : C → X → Bit) (ev : C → I → I → I → Bit) where
  cap : C → I → I → I → Residue d
  move : ∀ c x, a x ∈ p.domain → b x ∈ p.domain → z x ∈ p.domain → value c x =
    ∑ i, ∑ j, ∑ k, (cap c i j k).out (B.cup (p.entry (a x) i) d.v (p.entry (b x) j))
      (p.entry (z x) k)
  eval : ∀ c i j k, (cap c i j k).coeff = ev c i j k

namespace Store
variable {d} [Fintype I] [DecidableEq A] {p : Raw J I V}
  {view : R → A → Word I} (s : Store p d n X A R view)

omit [DecidableEq X] in
theorem trace₂ {v : C → X → Bit} {e : C → I → I → Bit} {a b : R}
    (u : Moved₂ d p (s.raw a) (s.raw b) v e) (c : C) {x : X} {y : A} (h : s.enc x y ≠ 0) :
    v c x = binary (e c) (view a y) (view b y) := by
  rw [u.move c _ (s.domain h a) (s.domain h b),binary]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Residue.two _ _ _ _ _ (s.letter h a i) (s.letter h b j),u.eval]

omit [DecidableEq X] in
theorem trace₃ {v : C → X → Bit} {e : C → I → I → I → Bit} {a b z : R}
    (u : Moved₃ d p (s.raw a) (s.raw b) (s.raw z) v e) (c : C) {x : X} {y : A} (h : s.enc x y ≠ 0) :
    v c x = cubic (e c) (view a y) (view b y) (view z y) := by
  rw [u.move c _ (s.domain h a) (s.domain h b) (s.domain h z),cubic]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [Residue.full _ _ _ _ _ _ _ (s.letter h a i) (s.letter h b j) (s.letter h z k),u.eval]

end Store

variable {d} [DecidableEq A] [Fintype A] {Z₀ : Cells F m}
  {p : Raw J (FieldOfSites m t) V}
  {view : R → A → Word (FieldOfSites m t)}
  {s : Store p d n X A R view}

/-- The data required to drive two ordinary or three ordinary
multipliers. The lifts are chosen once for a whole group. -/
def Binary (bank : Bank l n) (s : Store p d n X A R view)
    (T : Cells F m) (r : ℕ) (i j : R) :=
  ∀ a : T.Arm t, ∃ u : Placement bank s.full r T.Cap,
    Nonempty (Moved₂ d p (s.raw i) (s.raw j) u.value (fun c => T.weight2 c a a))

def Cubic (bank : Bank l n) (s : Store p d n X A R view)
    (T : Cells F m) (r : ℕ) (i j k : R) :=
  ∀ a : T.Arm t, ∃ u : Placement bank s.full r T.Cap,
    Nonempty (Moved₃ d p (s.raw i) (s.raw j) (s.raw k) u.value (fun c => T.weight3 c a a a))

def Lines (bank : Bank l n) (s : Store p d n X A R view)
    (T : Cells F m) (r : ℕ) (i j : R) :=
  ∀ (c : Fin m) (a b : T.Arm t) (z : Fin r → T.LinearArm t),
    ∃ u : Displacement bank s.full r T.Cap, ∀ k,
      Nonempty (Moved₂ d p (s.raw i) (s.raw j) (u.value k) (fun p => T.shifted p c a (z k) b))

open Cells.Lists

def charge (m g r : ℕ) := g^m * (5*r)

theorem assemble {U : Type} (M : bank.Margin) (hg : 1 ≤ g) (P : Finset U)
    (tag : U → FieldOfSites m g) (val : U → A → Bit)
    (step : ∀ a : FieldOfSites m g, bank.Signs s.live (5*r)
      (fun y => ∑ h ∈ P.filter (fun h => tag h = a), val h y)) :
    bank.Signs s.live (charge m g r) (fun y => ∑ h ∈ P, val h y) := by
  let : Nonempty (Fin g) := ⟨⟨0,hg⟩⟩
  have k := Bank.Signs.sum M Finset.univ Finset.univ_nonempty
    (fun a y => ∑ h ∈ P.filter (fun h => tag h = a), val h y) (fun a _ => step a)
  have eq : (fun y => ∑ a, ∑ h ∈ P.filter (fun h => tag h = a), val h y) =
      (fun y => ∑ h ∈ P, val h y) := funext fun y => partition_sum P tag (fun h => val h y)
  rw [eq] at k
  have size : Fintype.card (FieldOfSites m g) = g^m := by simp [FieldOfSites]
  rw [Finset.card_univ,size] at k
  exact k

variable {i j k : R}

theorem Binary.mask (a : Binary bank s Z₀ r i j) (M : bank.Margin)
    (L : Z₀.Lists t b w) (P : Partition t b g) (hg : 1 ≤ g) (S : Finset (FieldOfSites m t)) :
    bank.Signs s.live (charge m g r) (fun y => pair (part S (view i y)) (view j y)) := by
  simp only [part_pair]
  refine assemble M hg S (tag P) (fun h y => view i y h * view j y h) ?_
  intro c
  obtain ⟨u,⟨h⟩⟩ := a (L.group P c)
  have r₁ := u.batch M (S.filter (fun h => tag P h = c)) (L.key₂ P)
  refine Bank.Signs.sub (Bank.Lift.weaken r₁ (show r+r+r ≤ 5*r by omega)) s.iso ?_
  intro x y hx
  refine Finset.sum_congr rfl fun z hz => ?_
  have e := (Finset.mem_filter.mp hz).2
  rw [s.trace₂ h _ hx]
  have id : Z₀.weight2 (L.key₂ P z) (L.group P c) (L.group P c) =
      fun k l => if k = z ∧ l = z then 1 else 0 := by
    rw [← e]
    exact funext fun _ => funext fun _ => L.binary P z _ _
  rw [id,one₂]

theorem Cubic.mask (a : Cubic bank s Z₀ r i j k) (M : bank.Margin)
    (L : Z₀.Lists t b w) (P : Partition t b g) (hg : 1 ≤ g) (S : Finset (FieldOfSites m t)) :
    bank.Signs s.live (charge m g r)
      (fun y => pair (part S (view i y * view j y)) (view k y)) := by
  simp only [part_pair,Pi.mul_apply]
  refine assemble M hg S (tag P) (fun h y => view i y h * view j y h * view k y h) ?_
  intro c
  obtain ⟨u,⟨h⟩⟩ := a (L.group P c)
  have r₁ := u.batch M (S.filter (fun h => tag P h = c)) (L.key₃ P)
  refine Bank.Signs.sub (Bank.Lift.weaken r₁ (show r+r+r ≤ 5*r by omega)) s.iso ?_
  intro x y hx
  refine Finset.sum_congr rfl fun z hz => ?_
  have e := (Finset.mem_filter.mp hz).2
  rw [s.trace₃ h _ hx]
  have id : Z₀.weight3 (L.key₃ P z) (L.group P c) (L.group P c) (L.group P c) =
      fun a b d => if a = z ∧ b = z ∧ d = z then 1 else 0 := by
    rw [← e]
    exact funext fun _ => funext fun _ => funext fun _ => L.cubic P z _ _ _
  rw [id,one₃]

def edges (c : FieldOfSites m t → Fin t → Bit) :=
  Finset.univ.filter (fun x : FieldOfSites m t × Fin t => c x.1 x.2 = 1)

theorem line_form (d : Fin m) (c : FieldOfSites m t → Fin t → Bit)
    (x y : Word (FieldOfSites m t)) :
    pair (line (X:=fun _ => Fin t) d c x) y =
      ∑ z ∈ edges c, x (Function.update z.1 d z.2) * y z.1 := by
  simp only [line,pair,LinearMap.coe_mk,AddHom.coe_mk,edges,Finset.sum_filter,
    Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) (c i j) with e|e <;> simp [e]

theorem Lines.program (a : Lines bank s Z₀ r i j) (M : bank.Margin)
    (L : Z₀.Lists t b w) (P : Partition t b g) (Q : Partition t w r)
    (hg : 1 ≤ g) (hr : 1 ≤ r) (axis : Fin m) (mat : FieldOfSites m t → Fin t → Bit) :
    bank.Signs s.live (charge m g r) (fun y =>
      pair (line (X:=fun _ => Fin t) axis mat (view i y)) (view j y)) := by
  simp only [line_form]
  let col := fun z : FieldOfSites m t × Fin t => tag P z.1
  let part := fun z : FieldOfSites m t × Fin t => Q.part z.2
  let term := fun z : FieldOfSites m t × Fin t => fun y =>
    view i y (Function.update z.1 axis z.2) * view j y z.1
  refine assemble M hg (edges mat) col term ?_
  intro c
  obtain ⟨u,h⟩ := a axis (L.group P c) (L.target P c axis) (L.spare.piece Q)
  let S := (edges mat).filter fun z => col z = c
  have r₁ := u.batch M hr (fun j => S.filter (fun z => part z = j))
    (fun z => L.lineKey P Q axis z.1 z.2)
  refine Bank.Signs.sub r₁ s.iso ?_
  intro x y hx
  change (∑ j, ∑ z ∈ S.filter (fun z => part z = j),
    u.value j (L.lineKey P Q axis z.1 z.2) x) = ∑ z ∈ S, term z y
  rw [← partition_sum S part (fun z => term z y)]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨hs,hpart⟩ := Finset.mem_filter.mp hz
  have hc : tag P z.1 = c := (Finset.mem_filter.mp hs).2
  obtain ⟨hj⟩ := h j'
  rw [s.trace₂ hj _ hx]
  have id : Z₀.shifted (L.lineKey P Q axis z.1 z.2) axis (L.group P c)
      (L.spare.piece Q j') (L.target P c axis) =
      fun i j => if i = Function.update z.1 axis z.2 ∧ j = z.1 then 1 else 0 := by
    rw [← hc,← hpart]
    exact funext fun _ => funext fun _ => L.address P Q axis z.1 z.2 _ _
  rw [id,one₂]

/-- Fixed at installation. J is the actual full raw label, and
`t`, `b`, `w` are independent of its dimension. -/
structure Allocation (T : Cells F m) (t b w g r : ℕ) where
  lists : T.Lists t b w
  data : Partition t b g
  spare : Partition t w r
  groups : 1 ≤ g
  pieces : 1 ≤ r

def cuts (m t s : ℕ) := divUp t (Scale.block m s)

def allocate {L R : ℕ} (u : Scale.Plan m L R)
    (e : Z₀.Lists u.side (Scale.block m u.data) u.spare) :
    Allocation Z₀ u.side (Scale.block m u.data) u.spare (cuts m u.side u.data)
      (divUp u.data u.spare) := by
  have side := u.positive
  have data := u.positive.trans u.room
  have power : 1 ≤ Scale.block m u.data :=
    Nat.one_le_pow _ _ (Scale.root (m:=m+2) (by omega) data).1
  exact ⟨e,chunks le_rfl power,chunks u.room u.work,
    Scale.positive side power,Scale.positive data u.work⟩

theorem charge_batches (m t s w : ℕ) :
    charge m (cuts m t s) (divUp s w) = 5 * Scale.batches m t s w := by
  unfold charge cuts Scale.batches
  ring

theorem charge_longer (m : ℕ) (hg : 1 ≤ g) : r+r+r ≤ charge m g r := by
  apply le_trans (b:=5*r) (by omega)
  exact Nat.le_mul_of_pos_left _ (pow_pos hg _)

/-- Distance for the actual product of the live blocks. -/
def Protected (bank : Bank l n) (s : Frame n A) :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E],
    (s.atMem E).code.Corrects bank.cap

namespace Allocation
variable (e : Allocation Z₀ t b w g r)
include e

theorem double (M : bank.Margin) (dist : Protected bank s.live)
    (u : Binary bank s Z₀ r i j) (S : Finset (FieldOfSites m t)) :
    (bank.stretch (charge m g r)).Map s.live s.live 1
      (diagonal fun y => sgn (pair (part S (view i y)) (view j y))) :=
  (u.mask M e.lists e.data e.groups S).close M dist le_rfl

theorem triple (M : bank.Margin) (dist : Protected bank s.live)
    (u : Cubic bank s Z₀ r i j k) :
    (bank.stretch (charge m g r)).Map s.live s.live 1
      (diagonal fun y => sgn (pair (view i y * view j y) (view k y))) := by
  have h := (u.mask M e.lists e.data e.groups Finset.univ).close M dist le_rfl
  have eq : part (Finset.univ : Finset (FieldOfSites m t)) = LinearMap.id := by ext; simp
  rw [eq] at h
  exact h

theorem axis (M : bank.Margin) (dist : Protected bank s.live)
    (u : Lines bank s Z₀ r i j) (axis : Fin m) (mat : FieldOfSites m t → Fin t → Bit) :
    (bank.stretch (charge m g r)).Map s.live s.live 1
      (diagonal fun y => sgn (pair (line (X:=fun _ => Fin t) axis mat (view i y)) (view j y))) :=
  (u.program M e.lists e.data e.spare e.groups e.pieces axis mat).close M dist le_rfl

end Allocation

namespace Store

/-- Character on an actual full raw word, pulled back by the binary
entry map. This term does not require a second independent array. -/
theorem character (M : bank.Margin) (dist : Protected bank s.live)
    (hg : 1 ≤ g) (i : R)
    (sign : ∀ φ : Module.Dual Bit (Word J), bank.Signs s.full r (fun x => φ (s.raw i x))) :
    (bank.stretch (charge m g r)).Map s.live s.live 1
      (diagonal fun y => sgn (parity (view i y))) := by
  let φ : Module.Dual Bit (Word J) := {
    toFun := fun x => parity (p.bit d x)
    map_add' := by intro x y; simp [parity,Finset.sum_add_distrib]
    map_smul' := by intro u x; simp [parity,Finset.mul_sum] }
  refine Bank.Signs.close (v:=fun y => parity (view i y)) (q:=r) ?_ M dist
    ((Nat.le_add_left _ _).trans (charge_longer (r:=r) m hg))
  refine Bank.Signs.sub (sign φ) s.iso ?_
  intro x y h
  have e := (p.zero_class d _).mp (s.support x y h i)
  have k := e.2
  change p.bit d (_ + (p.all_bits d _).choose) = 0 at k
  rw [map_add,(p.all_bits d _).choose_spec.2] at k
  change parity (p.bit d _) = _
  rw [Letter.eq_of_sum k]

/-- One full-label extraction. Q is an actual phase function of the
extracted label, over the first field. -/
structure Pulse (bank : Bank l n) (s : Store p d n X A R view) (r : ℕ)
    (i : R) (u : FieldOfSites m t) (K : Type) (π : V →ₗ[Bit] Word K) (Q : Word K → ℂ) where
  Y : Type
  [fin : Fintype Y]
  [dec : DecidableEq Y]
  temp : Frame n Y
  prepare : X → Y
  slot : Y → Word K
  extract : bank.Load s.full temp r prepare
  access : ∀ x, s.raw i x ∈ p.domain → slot (prepare x) = π (p.entry (s.raw i x) u)
  fixed : bank.Lift temp temp r (diagonal fun y => Q (slot y))

attribute [instance] Pulse.fin Pulse.dec

theorem actual (M : bank.Margin) (dist : Protected bank s.live) (hg : 1 ≤ g)
    {u : FieldOfSites m t} (π : V →ₗ[Bit] Word K) (Q : Word K → ℂ)
    (pulse : Pulse bank s r i u K π Q)
    (phase : ∀ c : Bit, ∀ z ∈ d.radical, Q (π (c • d.v+z)) = omegaPhase 3 ^ c.val) :
    (bank.stretch (charge m g r)).Map s.live s.live 1
      (diagonal fun y => omegaPhase 3 ^ (view i y u).val) := by
  let U := diagonal fun y => omegaPhase 3 ^ (view i y u).val
  have eq : diagonal ((fun y => Q (pulse.slot y)) ∘ pulse.prepare) * s.enc = s.enc * U := by
    ext x y
    rw [Matrix.diagonal_mul]
    dsimp only [U, Function.comp_apply]
    rw [Matrix.mul_diagonal]
    by_cases h : s.enc x y = 0
    · simp [h]
    have hp := phase (view i y u) _ (s.letter h i u)
    rw [add_left_comm,Letter.twice,add_zero] at hp
    rw [pulse.access x (s.domain h i),hp,mul_comm]
  have iso : Uᴴ * U = 1 := by
    unfold U
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext y
    have z : ∀ b : Bit, star (omegaPhase 3 ^ b.val) * omegaPhase 3 ^ b.val = 1 := by
      intro c
      rw [star_pow,← mul_pow,omegaPhase_unit,one_pow]
    exact z _
  have lift := (pulse.extract.around (φ:=fun y => Q (pulse.slot y)) M pulse.fixed).sub s.iso s.iso eq
  obtain ⟨p,hw,c,w⟩ := lift.map M dist iso
  exact ⟨p,hw,by rw [one_mul]; exact c.trans (Nat.mul_le_mul_right _ (charge_longer m hg)),w⟩

end Store

end Address

/-! ## Restricting a full installation

The installation can work at the entire rectangular grid size. Empty
positions live in the same protected block. This reduction pads the
requests, takes the actual CSS subcode for the input and changes only
the fixed data-port decoder at output. No virtual port gate is needed.
-/

namespace Channel
variable [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq A]

def thenDo (c : Channel A B) (d : Channel B C) : Channel A C where
  index := c.index × d.index
  K i := d.K i.2 * c.K i.1
  tp := by
    rw [Complete,Fintype.sum_prod_type]
    refine Eq.trans ?_ c.tp
    apply Finset.sum_congr rfl
    intro i _
    have h := congrArg (fun W : Mat B => (c.K i)ᴴ * W * c.K i) d.tp
    simpa only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_one,conjTranspose_mul,
      Matrix.mul_assoc] using h

theorem run_then [Fintype A] (c : Channel A B) (d : Channel B C) (ρ : Mat A) :
    (c.thenDo d).run ρ = d.run (c.run ρ) := by
  rw [run,kraus_apply]
  change (∑ i : c.index × d.index, act (d.K i.2 * c.K i.1) ρ) = _
  simp only [Fintype.sum_prod_type,run,kraus_apply,map_sum,act_mul]

end Channel

namespace Padding
variable [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] (e : I ↪ P)

omit [DecidableEq I] [Fintype P] in
theorem plus (x y : Word I) : put e (x+y) = put e x + put e y := by
  funext j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    simp
  simp [off_image _ _ h]

omit [DecidableEq I] [Fintype P] in
theorem zero : put e 0 = 0 := by
  rw [show (0 : Word I) = 0+0 by simp,plus,twiceWord]

def extra (x : Word P) := x + put e (x ∘ e)

omit [DecidableEq I] [Fintype P] in
theorem take_back (x : Word I) : put e x ∘ e = x := funext (at_image e x)

abbrev release : Channel (Word P) (Word I) where
  index := Word P
  K := record (fun y => y ∘ e) (extra e)
  tp := record_complete (by
    intro x y h
    have a : x ∘ e = y ∘ e := congrArg Prod.fst h
    have b : x + put e (x ∘ e) = y + put e (y ∘ e) := congrArg Prod.snd h
    rw [a] at b
    exact add_right_cancel b)

theorem released (ρ : Mat (Word I)) :
    (release e).run (act (wire (put e)) ρ) = ρ := by
  have branch (z : Word P) :
      (release e).K z * wire (put e) = if z = 0 then (1 : Mat (Word I)) else 0 := by
    ext x y
    rw [wire_mul_entry]
    change record (fun y => y ∘ e) (extra e) z x (put e y) = _
    by_cases hz : z = 0 <;> simp [record,extra,take_back,twiceWord,wire,hz,eq_comm,
      Matrix.one_apply]
  rw [Channel.run,kraus_apply]
  change (∑ z : Word P, act ((release e).K z) (act (wire (put e)) ρ)) = _
  rw [Finset.sum_eq_single 0]
  · rw [act_mul,branch,ite_eq_left rfl,act_apply,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  · intro y _ hy
    rw [act_mul,branch,ite_eq_right hy,act_apply,Matrix.zero_mul,Matrix.zero_mul]
  · simp

omit [DecidableEq I] [Fintype P] in
def subcode (c : CSS J (Word P))
    (lin : ∀ x y, c.rep (x+y) + (c.rep x + c.rep y) ∈ c.shifts) : CSS J (Word I) where
  words := {
    carrier := {u | ∃ x, u + c.rep (put e x) ∈ c.shifts}
    zero_mem' := by
      refine ⟨0,?_⟩
      simpa only [zero e,zero_add,twiceWord,add_zero] using lin 0 0
    add_mem' := by
      rintro u v ⟨x,hx⟩ ⟨y,hy⟩
      refine ⟨x+y,?_⟩
      have h := c.shifts.add_mem hx hy
      rw [add_add_add_comm] at h
      rw [plus]
      have k := c.shifts.add_mem (lin (put e x) (put e y)) h
      rwa [add_add_add_comm,twiceWord,add_zero,add_comm] at k
    smul_mem' := by
      rintro a u ⟨x,hx⟩
      rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) a with rfl|rfl
      · refine ⟨0,?_⟩
        rw [zero_smul,zero,zero_add]
        simpa only [zero_add,twiceWord,add_zero] using lin 0 0
      exact ⟨x,by rwa [one_smul]⟩ }
  shifts := c.shifts
  sub := by
    intro u hu
    refine ⟨0,c.shifts.add_mem hu ?_⟩
    simpa only [zero e,zero_add,twiceWord,add_zero] using lin 0 0
  rep x := c.rep (put e x)
  word x := ⟨x,by rw [twiceWord]; exact c.shifts.zero_mem⟩
  distinct x y h := faithful e (c.distinct _ _ h)
  onto _ h := h

omit [DecidableEq I] in
theorem encoded (c : CSS J (Word P)) (lin) :
    (subcode e c lin).encode = c.encode * wire (put e) := by
  ext x y
  rw [wire_mul_entry]
  rfl

end Padding

namespace Program
variable [DecidableEq I]

theorem bind_assoc (π : Program I A) (f : A → Program I B) (g : B → Program I C) :
    (π.bind f).bind g = π.bind (fun x => (f x).bind g) := by
  induction π with
  | done => rfl
  | ask l next ih => simp only [bind,ih]

end Program

namespace Padding
variable [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] (e : I ↪ P)

def tree : Program I Unit → Program P Unit
  | .done _ => .done ()
  | .ask l next => .ask (request e l) (fun z => tree (next ((send e l.observe).symm z)))

def path : Past I → Past P
  | [] => []
  | ⟨l,z⟩::t => ⟨request e l,send e l.observe z⟩ :: path t

omit [Fintype P] in
theorem every {row : Row} {π : Program I Unit} (h : π.Every (Layer.logical row)) :
    (tree e π).Every (Layer.logical row) := by
  induction π with
  | done => trivial
  | ask l next ih =>
    exact ⟨legal _ h.1,fun z => ih _ (h.2 _)⟩

theorem depth (π : Program I Unit) : (tree e π).depth ≤ π.depth := by
  induction π with
  | done => exact le_rfl
  | ask l next ih =>
    rw [tree,Program.depth,Program.depth]
    apply Nat.add_le_add_right
    apply Finset.sup_le
    intro i _
    apply le_trans (ih _)
    exact Finset.le_sup (f:=fun j => (next j).depth) (Finset.mem_univ _)

omit [Fintype P] in
theorem reaches {π : Program I Unit} {z : Past I} (h : π.Reaches z) :
    (tree e π).Reaches (path e z) := by
  induction h with
  | stop => exact .stop _
  | step l next z t _ ih =>
    rw [tree,path]
    apply Program.Reaches.step
    rwa [Equiv.symm_apply_apply]

variable [DecidableEq J]

abbrev restrictStrategy (s : Strategy P J) : Strategy I J where
  State := s.State
  start := s.start
  step x l := (s.step x (request e l)).bind fun z => .done ((send e l.observe).symm z.1,z.2)

omit [Fintype P] in
theorem compiled (s : Strategy P J) (x : s.State) (π : Program I Unit) :
    (restrictStrategy e s).compile x π = s.compile x (tree e π) := by
  induction π generalizing x with
  | done => rfl
  | ask l next ih =>
    simp only [tree,Strategy.compile,restrictStrategy,Program.bind_assoc,Program.bind] 
    exact congrArg (Program.bind _) (funext fun u => ih _ _)

omit [Fintype P] in
theorem stopped (s : Strategy P J) (x : s.State) (z : Past I) :
    (restrictStrategy e s).cutAt x z = s.cutAt x (path e z) := by
  induction z generalizing x with
  | nil => rfl
  | cons y z ih =>
    rcases y with ⟨l,y⟩
    simp only [path,Strategy.cutAt,restrictStrategy,Program.bind_assoc,Program.bind]
    apply congrArg (Program.bind _)
    funext a
    exact if_congr (Equiv.symm_apply_eq (send e l.observe)) (ih a.2) rfl

theorem requested_path (z : Past I) (ρ : Mat (Word I)) :
    requested (path e z) (act (wire (put e)) ρ) =
      act (wire (put e)) (requested z ρ) := by
  induction z generalizing ρ with
  | nil => rfl
  | cons x z ih =>
    rcases x with ⟨l,x⟩
    have eq : (request e l).ideal.branch (send e l.observe x) (act (wire (put e)) ρ) =
        act (wire (put e)) (l.ideal.branch x ρ) := by
      simp only [Instrument.branch,kraus_apply,map_sum]
      symm
      apply Fintype.sum_equiv (send e l.reset)
      intro a
      rw [act_mul,act_mul,transparent]
    simp only [path,requested,LinearMap.comp_apply,eq,ih]

end Padding

/-- Faithfulness on maps, including rectangular index permutations. -/
theorem strip_ref {Φ Ψ : Process A B} (h : withRef Unit Φ = withRef Unit Ψ) : Φ = Ψ := by
  ext ρ i j
  exact congrArg (fun W : Process (A × Unit) (B × Unit) =>
    W (Matrix.of fun x y => ρ x.1 y.1) (i,()) (j,())) h

namespace Installation
open Padding
variable {L l n : ℕ} (e : Fin l ↪ Fin L) (m : Installation L n)

def restrict : Installation l n where
  graph := m.graph
  k := m.k
  work := m.work
  ports := m.ports
  code := subcode e m.code m.linear
  linear x y := by
    change m.code.rep (put e (x+y)) + (m.code.rep (put e x) + m.code.rep (put e y)) ∈ m.code.shifts
    rw [plus]
    exact m.linear _ _
  decoder := m.decoder.thenDo (release e)
  strategy := restrictStrategy e m.strategy

theorem restrict_input :
    (restrict e m).input = m.input * wire (put e) := by
  change wire m.splitPorts.symm * ket (subcode e m.code m.linear).encode (0 : Bits m.work) = _
  rw [encoded,ket_mul,← Matrix.mul_assoc]
  rfl

theorem restrict_output (ρ : Mat (Bits n)) :
    (restrict e m).output ρ = (release e).run (m.output ρ) := by
  exact Channel.run_then m.decoder (release e) _

variable {E : Type} [Fintype E] [DecidableEq E] {p : ℕ}

theorem restrict_physical (z : Past (Fin l)) (F : Fault (Fin n) E p)
    (noise : Program.Noise (Fin n) E p) (ρ : Mat (Bits l × E)) :
    (restrict e m).physicalMap z F noise ρ =
      m.physicalMap (path e z) F noise (act (wire (put e) ⊗ₖ (1 : Mat E)) ρ) := by
  simp only [physicalMap,LinearMap.comp_apply,restrict_input,act_mul,
    ← mul_kronecker_mul,Matrix.one_mul]
  have eq : (restrict e m).strategy.cutAt (restrict e m).strategy.start z =
      m.strategy.cutAt m.strategy.start (path e z) := stopped e m.strategy _ z
  rw [eq]

theorem restrict_correct (z : Past (Fin l)) (F : Fault (Fin n) E p)
    (noise : Program.Noise (Fin n) E p) (h : m.CorrectAt (path e z) F noise Unit) (R : Type) :
    (restrict e m).CorrectAt z F noise R := by
  unfold CorrectAt
  apply congrArg (withRef R)
  apply LinearMap.ext
  intro ρ
  have eq := LinearMap.congr_fun (strip_ref h) (act (wire (put e) ⊗ₖ (1 : Mat E)) ρ)
  have ht : discard E (act (wire (put e) ⊗ₖ (1 : Mat E)) ρ) =
      act (wire (put e)) (discard E ρ) := by
    simpa only [kraus_apply,Fintype.sum_unique] using tensor_discard (wire (put e))
      (M:=fun _ : Unit => (1 : Mat E)) (by simp [Complete]) ρ
  simp only [LinearMap.comp_apply,ht,requested_path] at eq
  simp only [LinearMap.comp_apply,restrict_physical,restrict_output,eq,released]

theorem restricted {row : Row} {C overhead : ℕ} (h : m.Simulates row C overhead) :
    (restrict e m).Simulates row C overhead := by
  refine ⟨h.1,?_⟩
  intro t ht
  obtain ⟨hw,hd,hc⟩ := h.2 _ (every e ht)
  change ((restrictStrategy e m.strategy).compile m.strategy.start t).Every _ ∧
    ((restrictStrategy e m.strategy).compile m.strategy.start t).depth ≤ _ ∧ _
  rw [compiled]
  refine ⟨hw,hd.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (depth e t) _))),?_⟩
  intro z hz p hp E R _ _ _ _ _ F noise
  exact restrict_correct e m z F noise (hc _ (reaches e hz) p hp E Unit F noise) R

end Installation

namespace Installation

variable {l n : ℕ} (m : Installation l n)
  [Fintype A] [dA : DecidableEq A] [Fintype B] [DecidableEq B]

/-- Different label spaces on exactly the same data ports. -/
abbrev atPorts (c : CSS (Fin m.k) B) (U : Op B A) (h : Uᴴ * U = 1) :
    Compiler.Frame n A where
  atMem E _ _ := {
    Site := Fin m.k
    Label := B
    Work := Bits m.work × E
    code := c
    split := (m.splitPorts.prodCongr (Equiv.refl E)).trans (Equiv.prodAssoc _ _ _)
    U := U
    iso := by
      intro d
      have t : d = dA := Subsingleton.elim _ _
      subst d
      exact h }

theorem port_equals :
    m.atPorts m.code (1 : Mat (Bits l)) (by simp) =
      (⟨fun E _ _ => m.boundary E⟩ : Compiler.Frame n (Bits l)) := rfl

omit [Fintype A] in
theorem relabel [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
    {c : CSS (Fin m.k) B} {c' : CSS (Fin m.k) D}
    {U : Op B A} {V : Op D C} (h : Uᴴ * U = 1) (k : Vᴴ * V = 1)
    (W : Op C A) (eq : c.encode * U = c'.encode * V * W)
    (E : Type) [Fintype E] [DecidableEq E] (r : ℕ) (dist : c'.Corrects r) :
    Termwise (((m.atPorts c U h).atMem E).chart r)
      (((m.atPorts c' V k).atMem E).chart r) W (1 : Mat (Bits n × E)) := by
  refine Boundary.raw_termwise _ dist ?_
  intro d
  let j : Ball (Fin m.k) r × (Bits m.work × E) :=
    (⟨c.leader d.1.val,d.1.property⟩,d.2)
  refine ⟨fun i => if j = i then 1 else 0,?_⟩
  let e := (m.splitPorts.prodCongr (Equiv.refl E)).trans (Equiv.prodAssoc _ _ _)
  rw [Finset.sum_eq_single j]
  · simp only [ite_true,one_smul,Matrix.mul_one,fibre_mul,Boundary.column]
    change wire e * (wire e.symm * ket (pauli j.1.val * c.encode * U) j.2) =
      ket (pauli j.1.val * c'.encode * V * W) j.2
    rw [← Matrix.mul_assoc,wire_inv,Matrix.one_mul,Matrix.mul_assoc,eq]
    simp only [Matrix.mul_assoc]
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

end Installation

namespace Compiler.Bank

variable {l n q : ℕ} [Fintype I] [DecidableEq I] {g : Bank l n} {s : Frame n (Word I)}

theorem full_ports (e : Fin l ≃ I) (M : g.Margin)
    (dist : g.layout.code.Corrects g.cap) (ds : Address.Protected g s)
    (refresh : g.Lift s s q (1 : Mat (Word I)))
    [Fintype B] [DecidableEq B] (c : CSS (Fin g.layout.k) B)
    (U : Op B (Word I)) (h : Uᴴ * U = 1)
    (hs : s = g.layout.atPorts c U h)
    (same : g.layout.code.encode = c.encode * U * wire (Padding.put e.toEmbedding)) :
    Nonempty (g.Ports s (wire (Padding.put e.toEmbedding)) q) := by
  subst s
  let T := g.layout.atPorts c U h
  let f := wire (Padding.put e.toEmbedding)
  have iso : fᴴ * f = 1 := wire_isometry (Padding.faithful _)
  have surj : Function.Surjective (Padding.put e.toEmbedding) := by
    intro z
    refine ⟨z ∘ e,funext fun i => ?_⟩
    obtain ⟨x,rfl⟩ := e.surjective i
    exact Padding.at_image e.toEmbedding _ x
  have back : f * fᴴ = 1 := by
    let u := Equiv.ofBijective _ ⟨Padding.faithful e.toEmbedding,surj⟩
    change wire u * (wire u)ᴴ = 1
    rw [wire_adjoint,wire_inv]
  have into : g.Lift g.port T q f := by
    obtain ⟨π,hw,ht,hv⟩ := refresh
    refine ⟨π,hw,ht,?_⟩
    intro E _ _ _ p hp noise past w le z a
    have hd : c.Corrects w := (CSS.Corrects.mono (c:=c) (ds E)) ((Nat.le_add_right _ _).trans le)
    have act := g.layout.relabel (c:=g.layout.code) (c':=c) (U:=1) (by simp)
      h f (by rw [Matrix.mul_one]; exact same) E w hd
    have u := act.then_path (hv E p hp noise past w le z a)
    simp only [Matrix.one_mul,Matrix.mul_one] at u
    exact u
  have out : g.Lift T g.port q fᴴ := by
    obtain ⟨π,hw,ht,hv⟩ := refresh
    refine ⟨π,hw,ht,?_⟩
    intro E _ _ _ p hp noise past w le z a
    have hd := dist.mono ((Nat.le_add_right _ _).trans (M.admission p hp))
    have act := g.layout.relabel (c:=c) (c':=g.layout.code) h (V:=1) (by simp) fᴴ
      (by rw [Matrix.mul_one,same,Matrix.mul_assoc _ f,back,Matrix.mul_one]) E _ hd
    have u := (hv E p hp noise past w le z a).then_path act
    simp only [Matrix.one_mul,Matrix.mul_one] at u
    exact u
  refine ⟨⟨act fᴴ,?_,into.map M ds iso,out.map M (fun _ _ _ _ => dist)
    (by rw [conjTranspose_conjTranspose,back])⟩⟩
  apply LinearMap.ext
  intro ρ
  rw [LinearMap.comp_apply,act_mul,iso]
  simp [act_apply]

end Compiler.Bank

namespace Scale

theorem exact_power {m t : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t) : rootScale m (t^m) = t := by
  have hi : rootScale m (t^m) ≤ t := by
    rw [rootScale,dite_eq_left hm]
    exact Nat.find_min' _ ⟨ht,le_rfl⟩
  exact le_antisymm hi ((Nat.pow_le_pow_iff_left (by omega : m ≠ 0)).mp
    (root hm (Nat.one_le_pow _ _ ht)).2.1)

end Scale

namespace Installation

theorem Simulates.more {l n C C' a : ℕ} {m : Installation l n} {row : Row}
    (h : m.Simulates row C a) (hc : C ≤ C') : m.Simulates row C' a := by
  refine ⟨fun i => (h.1 i).trans hc,?_⟩
  intro tree ht
  obtain ⟨hw,hd,he⟩ := h.2 tree ht
  exact ⟨hw,hd.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)),
    fun z hz p hp => he z hz p ((Nat.mul_le_mul_left _ hc).trans hp)⟩

end Installation

/-- Only perfect m-th powers are required in the construction. This is
a theorem about actual installations, after the choice of fault model. -/
theorem from_cubes {row : Row}
    (h : ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, 1 ≤ K ∧ ∀ t r : ℕ, 1 ≤ t → 1 ≤ r →
      Fits row K (t^m) r (divUp (t^2) r)) :
    Installed row := by
  intro m hm
  obtain ⟨K,hK,c⟩ := h m hm
  have hi : K ≤ K*2^m := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨K*2^m,hK.trans hi,?_⟩
  intro L r hL hr
  obtain ⟨ht,lo,up⟩ := Scale.root hm hL
  obtain ⟨n,hn,a,b,M,good⟩ := c _ r ht hr
  refine ⟨n,hn,(Nat.mul_le_mul_right _ lo).trans (a.trans (Nat.mul_le_mul_right _ hi)),
    b.trans ?_,_,(Installation.restricted (Fin.castLEEmb lo) M good).more hi⟩
  rw [mul_assoc K (2^m) L]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ up)

/-! ## Converting stored cosets to a single CSS port code -/
namespace CSS
variable (c : CSS I (Word J))

def Additive := ∀ x y, c.rep (x+y) + (c.rep x + c.rep y) ∈ c.shifts

namespace Additive
variable {c} (hc : c.Additive)

include hc

theorem zero : c.rep 0 ∈ c.shifts := by
  simpa only [zero_add,twiceWord,add_zero] using hc 0 0

theorem class_zero : c.classOf 0 = 0 := c.class_eq (by rw [zero_add]; exact hc.zero)

theorem class_add {x y : Word I} (hx : x ∈ c.words) (hy : y ∈ c.words) :
    c.classOf (x+y) = c.classOf x + c.classOf y := by
  apply c.class_eq
  have h := c.shifts.add_mem (c.rep_class hx) (c.rep_class hy)
  rw [add_add_add_comm] at h
  have k := c.shifts.add_mem (hc (c.classOf x) (c.classOf y)) h
  rwa [add_add_add_comm,twiceWord,add_zero,add_comm] at k

theorem class_shift {x : Word I} (hx : x ∈ c.shifts) : c.classOf x = 0 :=
  c.class_eq (c.shifts.add_mem hx hc.zero)

omit hc in
theorem class_rep (x : Word J) : c.classOf (c.rep x) = x :=
  c.class_eq (by rw [twiceWord]; exact c.shifts.zero_mem)

def pre (hc : c.Additive) (S : Submodule Bit (Word J)) : Submodule Bit (Word I) where
  carrier := {x | x ∈ c.words ∧ c.classOf x ∈ S}
  zero_mem' := ⟨c.words.zero_mem,by rw [hc.class_zero]; exact S.zero_mem⟩
  add_mem' := fun {x y} hx hy =>
    ⟨c.words.add_mem hx.1 hy.1,by rw [hc.class_add hx.1 hy.1]; exact S.add_mem hx.2 hy.2⟩
  smul_mem' := by
    intro a x hx
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) a with rfl|rfl
    · rw [zero_smul]
      exact ⟨c.words.zero_mem,by rw [hc.class_zero]; exact S.zero_mem⟩
    rwa [one_smul]

def join (hc : c.Additive) (u : CSS J L) : CSS I L where
  words := hc.pre u.words
  shifts := hc.pre u.shifts
  sub := fun _ h => ⟨h.1,u.sub h.2⟩
  rep x := c.rep (u.rep x)
  word x := ⟨c.word _,by rw [class_rep]; exact u.word x⟩
  distinct x y h := u.distinct _ _ (by
    have k := h.2
    rwa [hc.class_add (c.word _) (c.word _),class_rep,class_rep] at k)
  onto x h := by
    obtain ⟨y,hy⟩ := u.onto _ h.2
    refine ⟨y,c.words.add_mem h.1 (c.word _),?_⟩
    rwa [hc.class_add h.1 (c.word _),class_rep]

theorem linear (u : CSS J (Word K)) (hu : u.Additive) : (hc.join u).Additive := by
  intro x y
  refine ⟨c.words.add_mem (c.word _) (c.words.add_mem (c.word _) (c.word _)),?_⟩
  dsimp only [join]
  rw [hc.class_add (c.word _) (c.words.add_mem (c.word _) (c.word _)),
    hc.class_add (c.word _) (c.word _),class_rep,class_rep,class_rep]
  exact hu _ _

theorem correct [Fintype I] (u : CSS J L) {r : ℕ}
    (d : c.Corrects r) : (hc.join u).Corrects r := by
  have small : c.shifts ≤ (hc.join u).shifts :=
    fun x hx => ⟨c.sub hx,by rw [hc.class_shift hx]; exact u.shifts.zero_mem⟩
  exact ⟨fun x hx w => small (d.1 x hx.1 w),
    fun z hz w x hx => d.2 z (fun y hy => hz _ (small hy)) w x hx.1⟩

def decompose (hc : c.Additive) (S : Submodule Bit (Word J)) :
    ↥(hc.pre S) ≃ c.shifts × S where
  toFun x := (⟨x.val + c.rep (c.classOf x), c.rep_class x.property.1⟩,
    ⟨c.classOf x,x.property.2⟩)
  invFun z := ⟨z.1.val + c.rep z.2, c.words.add_mem (c.sub z.1.property) (c.word _),by
    rw [c.class_eq (l:=z.2.val) (by rw [add_twice]; exact z.1.property)]
    exact z.2.property⟩
  left_inv x := Subtype.ext (add_twice _ _)
  right_inv z := by
    have h : c.classOf (z.1.val + c.rep z.2) = z.2.val := c.class_eq (by
      rw [add_twice]; exact z.1.property)
    exact Prod.ext (Subtype.ext (by dsimp only; rw [h,add_twice])) (Subtype.ext h)

variable [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
theorem scale (u : CSS J L) : (hc.join u).norm = c.norm * u.norm := by
  have h : Nat.card (hc.join u).shifts = Nat.card c.shifts * Nat.card u.shifts :=
    (Nat.card_congr (hc.decompose u.shifts)).trans (Nat.card_prod _ _)
  simp only [norm,h,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),Complex.ofReal_mul,
    mul_inv]

omit [Fintype I] in
theorem encode (u : CSS J L) : (hc.join u).encode = c.encode * u.encode := by
  ext x y
  rw [Matrix.mul_apply,Finset.sum_eq_single (c.classOf x)]
  · by_cases hx : x ∈ c.words
    · have he : x + (hc.join u).rep y ∈ (hc.join u).shifts ↔
          c.classOf x + u.rep y ∈ u.shifts := by
        change (_ ∧ c.classOf (x + c.rep _) ∈ u.shifts) ↔ _
        rw [hc.class_add hx (c.word _),class_rep]
        exact and_iff_right (c.words.add_mem hx (c.word _))
      simp only [CSS.encode,of_apply,he,ite_eq_left (c.rep_class hx),hc.scale,
        mul_ite,mul_zero]
    have a : (hc.join u).encode x y = 0 := by
      by_contra h
      exact hx ((hc.join u).supported _ _ h).1
    have b : c.encode x (c.classOf x) = 0 := by
      by_contra h
      exact hx (c.supported _ _ h)
    rw [a,b,zero_mul]
  · intro z _ hz
    have h : x + c.rep z ∉ c.shifts := fun e => hz (c.class_eq e).symm
    simp [CSS.encode,h]
  · simp

end Additive
end CSS

theorem Letter.Raw.additive {V H T : Type} [AddCommGroup V] [Module Bit V]
    [AddCommGroup H] [Module Bit H] [AddCommGroup T] [Module Bit T] {B : Letter.Form V H}
    {f : V →ₗ[Bit] T} {w : V} (d : B.Choice f w) (p : Letter.Raw J I V) :
    (p.code d).Additive := by
  intro x y
  apply (p.zero_class d _).mpr
  refine ⟨(p.D₁ d).add_mem (p.all_bits d _).choose_spec.1 ((p.D₁ d).add_mem
    (p.all_bits d _).choose_spec.1 (p.all_bits d _).choose_spec.1),?_⟩
  dsimp only [Letter.Raw.code]
  rw [map_add,map_add,(p.all_bits d (x+y)).choose_spec.2,(p.all_bits d x).choose_spec.2,
    (p.all_bits d y).choose_spec.2,twiceWord]

namespace CSS
variable {n : ℕ} [DecidableEq I] (c : CSS J (Word I))

def relabel (e : Fin n ≃ I) : CSS J (Bits n) where
  words := c.words
  shifts := c.shifts
  sub := c.sub
  rep x := c.rep (Padding.put e.toEmbedding x)
  word _ := c.word _
  distinct _ _ h := Padding.faithful _ (c.distinct _ _ h)
  onto x h := by
    obtain ⟨y,hy⟩ := c.onto x h
    have u : Padding.put e.toEmbedding (y ∘ e) = y := by
      funext i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact Padding.at_image e.toEmbedding (y ∘ e) j
    exact ⟨y ∘ e,by rwa [u]⟩

theorem relabel_linear (hc : c.Additive) (e : Fin n ≃ I) :
    (c.relabel e).Additive := by
  intro x y
  dsimp only [relabel]
  rw [Padding.plus]
  exact hc _ _

theorem relabel_encode [Fintype I] (e : Fin n ≃ I) :
    (c.relabel e).encode = c.encode * wire (Padding.put e.toEmbedding) := by
  ext x y
  rw [wire_mul_entry]
  rfl

end CSS

/-! ## Whole-word read and preparation on the selected subquotient

An actual observation has a full ambient label, even for zero-amplitude
outcomes. Group all labels with the same logical character, keeping the
ambient label inside the real history.
-/

namespace CSS
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c : CSS J (Word I)}

def basis (I : Type) [Fintype I] [DecidableEq I] (x : Bool) : Mat (Word I) :=
  if x then fourier I else 1

theorem basis_iso (x : Bool) : (basis I x)ᴴ * basis I x = 1 := by
  cases x <;> simp [basis,fourier_adjoint,fourier_sq]

def outcome (c : CSS J (Word I)) (X : Bool) (a : Word J) : Word I :=
  if X then fun i => pair a (c.rep (Pi.single i 1)) else c.classOf a

theorem Additive.bra (h : c.Additive) (X : Bool) (a : Word J) :
    ∃ γ : ℂ, ∀ y, (basis J X * c.encode) a y = γ * basis I X (c.outcome X a) y := by
  cases X
  · by_cases ha : a ∈ c.words
    · refine ⟨c.norm,fun y => ?_⟩
      have e : a + c.rep y ∈ c.shifts ↔ c.classOf a = y :=
        ⟨c.class_eq,fun u => u ▸ c.rep_class ha⟩
      simp [basis,outcome,CSS.encode,e,Matrix.one_apply]
    refine ⟨0,fun y => ?_⟩
    have k : c.encode a y = 0 := by
      by_contra f
      exact ha (c.supported _ _ f)
    simp [basis,k]
  by_cases ha : kills c.shifts a
  · let φ : Module.Dual Bit (Word I) := {
      toFun := fun y => pair a (c.rep y)
      map_add' := by
        intro x y
        have e := ha _ (h x y)
        rw [pair_add,pair_add,bit_add_zero] at e
        exact e
      map_smul' := by
        intro b x
        rcases (by decide : ∀ z : Bit, z = 0 ∨ z = 1) b with rfl|rfl
        · rw [zero_smul,ha _ h.zero,RingHom.id_apply,zero_smul]
        simp }
    refine ⟨(amp (Fintype.card (Word J)) * c.norm * (Fintype.card c.shifts : ℂ)) /
      amp (Fintype.card (Word I)),fun y => ?_⟩
    have e : pair (c.outcome true a) y = pair a (c.rep y) := pair_dual φ y
    simp only [basis,ite_true,c.fourier_row,ite_eq_left ha]
    change _ = _ * (amp (Fintype.card (Word I)) * sgn (pair (c.outcome true a) y))
    rw [e,← mul_assoc,div_mul_cancel₀ _ (amp_ne Fintype.card_pos)]
  exact ⟨0,fun _ => by simp [basis,c.fourier_row,ha]⟩

def ketOn (U : Submodule Bit (Word I)) (x : Word I) : ℂ := if x ∈ U then 1 else 0

/-- The uniform raw graph ket, up to a common nonzero scalar, is the
encoded all-zero or all-plus ket. -/
theorem Additive.prepare (h : c.Additive) (X : Bool) :
    ∃ γ : ℂ, γ ≠ 0 ∧ ∀ a, (c.encode * basis I X) a 0 =
      γ * ketOn (if X then c.words else c.shifts) a := by
  cases X
  · refine ⟨c.norm,c.norm_ne,fun a => ?_⟩
    simp [basis,ketOn,CSS.encode,c.shifts.add_mem_iff_left h.zero]
  refine ⟨c.norm * amp (Fintype.card (Word I)),
    mul_ne_zero c.norm_ne (amp_ne Fintype.card_pos),fun a => ?_⟩
  simp only [basis,ite_true,Matrix.mul_apply]
  rw [Finset.sum_eq_single (c.classOf a)]
  · by_cases ha : a ∈ c.words
    · simp [fourier,CSS.encode,ketOn,ha,c.rep_class ha]
    have k : c.encode a (c.classOf a) = 0 := by
      by_contra w
      exact ha (c.supported _ _ w)
    simp [k,ketOn,ha]
  · intro x _ hx
    simp [CSS.encode,show a + c.rep x ∉ c.shifts from fun e => hx (c.class_eq e).symm]
  · simp

theorem Additive.translate (h : c.Additive) (a : Word I) :
    wire (fun x => x + c.rep a) * c.encode = c.encode * wire (fun x => x+a) := by
  let e := Equiv.addRight (c.rep a)
  ext x y
  rw [wire_mul_entry]
  change (wire e * c.encode) x y = _
  rw [wire_left]
  have t : e.symm x = x + c.rep a := e.injective (by
    rw [e.apply_symm_apply]; exact (add_twice _ _).symm)
  have u : (x + c.rep a) + c.rep y ∈ c.shifts ↔ x + c.rep (y+a) ∈ c.shifts := by
    apply c.same_shift
    rw [add_assoc x (c.rep a) (c.rep y),add_add_add_comm x,twiceWord,zero_add,add_comm,add_comm (c.rep a)]
    exact h _ _
  simp only [t,CSS.encode,of_apply,u]

end CSS

namespace Compiler.Bank
variable {l n q : ℕ} [Fintype A] [Fintype B] [Fintype Z]
  {g : Bank l n} {s : Frame n A} {t : Frame n B} {V : Z → Op B A}

omit [Fintype A] in
theorem Paths.decode [Fintype D] {U : D → Op B A}
    (h : g.Paths s t q V) (label : Z → D)
    (eq : ∀ z, ∃ c : ℂ, V z = c • U (label z)) :
    g.Paths s t q U := by
  obtain ⟨π,hw,ht,hv⟩ := h
  refine ⟨π.bind (fun z => .done (label z)),Program.every_bind hw (fun _ => trivial),
    (π.depth_bind (a:=0) (fun _ => le_rfl)).trans ht,?_⟩
  intro E _ _ _ p hp noise past w le y a
  obtain ⟨z,h',b,c,e⟩ := π.bind_path (fun z => .done (label z)) noise past y a
  rw [e]
  simp only [Program.execute,Instrument.pure]
  split
  · rename_i e
    rw [Matrix.one_mul,e]
    obtain ⟨r,hr⟩ := eq z
    exact (hv E p hp noise past w le z b).absorb hr
  · rw [Matrix.zero_mul]
    exact Termwise.of_factor 0 (by rw [Matrix.zero_mul,kronecker_zero,Matrix.mul_zero])

end Compiler.Bank

namespace CSS
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def measure (X : Bool) (e : A ≃ Word I × B) (z : Word I) : Op B A :=
  read B z * ((basis I X ⊗ₖ (1 : Mat B)) * wire e)

theorem free (X : Bool) (e : A ≃ Word I × B) :
    Complete (measure X e) ∧ Independent (measure X e) := by
  let m := (basis I X ⊗ₖ (1 : Mat B)) * wire e
  have unit : mᴴ * m = 1 := by
    apply iso_mul _ (wire_isometry e.injective)
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,basis_iso,
      Matrix.one_mul,one_kronecker_one]
  have back : m * mᴴ = 1 := by
    have a : basis I X * (basis I X)ᴴ = 1 := by
      cases X <;> simp [basis,fourier_adjoint,fourier_sq]
    unfold m
    rw [conjTranspose_mul,wire_adjoint,Matrix.mul_assoc,← Matrix.mul_assoc (wire e),wire_inv,
      Matrix.one_mul,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      a,Matrix.one_mul,one_kronecker_one]
  obtain ⟨tp,ind⟩ := read_full (Z:=Word I) (B:=B)
  constructor
  · have h := congrArg (fun v => mᴴ * v * m) tp
    change (∑ y : Word I, (read B y * m)ᴴ * (read B y * m)) = 1
    rw [← unit]
    simpa only [Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_one,Matrix.mul_assoc,
      conjTranspose_mul] using h
  · intro a h z hz
    have k := congrArg (fun v => m * v * mᴴ) h
    have block (v : Op B (Word I × B)) :
        m * ((v*m)ᴴ * (v*m)) * mᴴ = vᴴ * v := by
      simp only [conjTranspose_mul,Matrix.mul_assoc]
      rw [back,Matrix.mul_one,← Matrix.mul_assoc,back,Matrix.one_mul]
    change m * (∑ y, a y • ((read B y * m)ᴴ * (read B y * m))) * mᴴ = _ at k
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,block,
      Matrix.mul_zero,Matrix.zero_mul] at k
    apply ind a k z
    exact fun he => hz (by rw [measure, he,Matrix.zero_mul])



omit [Fintype A] [DecidableEq A] [DecidableEq C] in
/-- The same output embedding of the untouched labels is used for
every raw answer. This also covers a permuted receiver. -/
theorem measured {c : CSS J (Word I)} (h : c.Additive) (X : Bool)
    (a : A ≃ Word I × B) (x : C ≃ Word J × D) (M : Op C A) (N : Op D B)
    (coord : wire x * M = (c.encode ⊗ₖ N) * wire a) (r : Word J) :
    ∃ γ : ℂ, measure X x r * M = γ • (N * measure X a (c.outcome X r)) := by
  obtain ⟨γ,e⟩ := h.bra X r
  refine ⟨γ,?_⟩
  have z : ∀ (U : Op (Word J) (Word I)), read D r * (U ⊗ₖ N) =
      Matrix.of (fun d b => U r b.1 * N d b.2) := by
    intro U
    ext d ⟨i,b⟩
    simp [read,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]
  have left : read D r * ((basis J X * c.encode) ⊗ₖ N) =
      γ • (N * (read B (c.outcome X r) * (basis I X ⊗ₖ (1 : Mat B)))) := by
    rw [z]
    ext d ⟨i,b⟩
    simp [Matrix.mul_apply,read,Fintype.sum_prod_type,ite_mul,Matrix.one_apply,mul_ite,e]
    ring
  rw [measure,measure,Matrix.mul_assoc,Matrix.mul_assoc,coord,← Matrix.mul_assoc _ _ (wire a),
    ← mul_kronecker_mul,Matrix.one_mul,← Matrix.mul_assoc,left,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

end CSS

namespace Compiler.Bank
variable {l n q : ℕ} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {g : Bank l n} {s : Frame n C} {t : Frame n D}

theorem readout {c : CSS J (Word I)} (h : c.Additive) (X : Bool)
    (a : A ≃ Word I × B) (x : C ≃ Word J × D) (M : Op C A) (N : Op D B)
    (mi : Mᴴ * M = 1) (ni : Nᴴ * N = 1) (coord : wire x * M = (c.encode ⊗ₖ N) * wire a)
    (path : g.Paths s t q (CSS.measure X x)) (m : g.Margin) (dist : Address.Protected g t) :
    g.Can (s.sub M mi) (t.sub N ni) q (fun r => act (CSS.measure X a r)) := by
  have eq := CSS.measured h X a x M N coord
  have k := path.sub (W:=fun z => CSS.measure X a (c.outcome X z)) mi ni eq
  have op := k.decode (U:=CSS.measure X a) (c.outcome X) (fun _ => ⟨1,(one_smul _ _).symm⟩)
  exact op.can m dist (CSS.free X a).1 (CSS.free X a).2

end Compiler.Bank


namespace CSS

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {c : CSS J (Word I)}

def seed (X : Bool) (a : A ≃ Word I × B) : Op A B :=
  wire a.symm * ((basis I X ⊗ₖ (1 : Mat B)) * wire (fun b : B => ((0 : Word I),b)))

def uniform (U : Submodule Bit (Word J)) (x : C ≃ Word J × D) : Op C D :=
  wire x.symm * Matrix.of (fun y b => ketOn U y.1 * (1 : Mat D) y.2 b)

theorem seed_iso (X : Bool) (a : A ≃ Word I × B) :
    (seed X a)ᴴ * seed X a = 1 := by
  apply iso_mul (wire_isometry a.symm.injective)
  apply iso_mul _ (wire_isometry (by intro b d e; exact congrArg Prod.snd e))
  rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,basis_iso,
    Matrix.one_mul,one_kronecker_one]

omit [Fintype A] in
theorem seed_entry (X : Bool) (a : A ≃ Word I × B) (i : A) (b : B)
    : seed X a i b = basis I X (a i).1 0 * (1 : Mat B) (a i).2 b := by
  rw [seed,wire_left,wire_mul_entry]
  rfl

theorem paired (h : c.Additive) (X : Bool) (a : A ≃ Word I × B) (x : C ≃ Word J × D)
    (M : Op C A) (N : Op D B) (coord : wire x * M = (c.encode ⊗ₖ N) * wire a) :
    ∃ α : ℂ, uniform (if X then c.words else c.shifts) x * N = α • (M * seed X a) := by
  obtain ⟨γ,hγ,eq⟩ := h.prepare X
  refine ⟨γ⁻¹,?_⟩
  have ex : M = wire x.symm * ((c.encode ⊗ₖ N) * wire a) := by
    rw [← coord,← Matrix.mul_assoc,show wire x.symm * wire x = 1 from wire_inv x.symm,Matrix.one_mul]
  rw [uniform,seed,ex,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc (c.encode ⊗ₖ N),
    ← Matrix.mul_assoc (wire a),wire_inv,Matrix.one_mul,← Matrix.mul_assoc (c.encode ⊗ₖ N),
    ← mul_kronecker_mul,Matrix.mul_one,← Matrix.mul_smul]
  congr 1
  ext ⟨z,d⟩ b
  rw [Matrix.smul_apply,wire_mul_entry,kronecker_apply,eq]
  simp [Matrix.mul_apply,Matrix.one_apply,mul_ite,← mul_assoc,hγ]

omit [Fintype A] in
theorem seed_zero (a : A ≃ Word I × B) :
    seed false a = wire (fun b => a.symm (0,b)) := by
  simp [seed,basis,wire_mul,Function.comp_def]

theorem seed_plus :
    seed true (Equiv.prodComm B (Word I)) = Register.plus B I := by
  ext ⟨b,i⟩ d
  rw [seed_entry,Register.plus,attach,wire_mul_entry,kronecker_apply]
  exact mul_comm _ _

theorem measure_right (z : Word I) :
    measure false (Equiv.prodComm B (Word I)) z = (attach B z)ᴴ := by
  ext b ⟨d,i⟩
  simp only [measure,basis,Bool.false_eq_true,↓reduceIte,one_kronecker_one,Matrix.one_mul]
  rw [wire_mul_entry]
  by_cases h : z = i <;> simp [read,wire,attach,h,Matrix.one_apply,eq_comm]

theorem measure_seed (a : A ≃ Word I × B) :
    (kraus (measure false a)).comp (act (seed false a)) = LinearMap.id := by
  have e (z : Word I) : measure false a z * seed false a =
      if z = 0 then (1 : Mat B) else 0 := by
    rw [seed_zero,measure]
    simp only [basis,Bool.false_eq_true,↓reduceIte,one_kronecker_one,Matrix.one_mul]
    ext b d
    rw [wire_mul_entry,wire_mul_entry,a.apply_symm_apply]
    by_cases h : z = 0 <;> simp [read,h,eq_comm]
  apply LinearMap.ext
  intro ρ
  simp only [LinearMap.comp_apply,kraus_apply,act_mul,e]
  rw [Finset.sum_eq_single (0 : Word I)]
  · simp [act_apply]
  · intro y _ ne
    simp [ne,act_apply]
  · simp

end CSS

namespace Compiler.Bank
variable {l n q : ℕ} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {g : Bank l n} {s : Frame n C} {t : Frame n D}

theorem prepare {c : CSS J (Word I)} (h : c.Additive) (X : Bool)
    (a : A ≃ Word I × B) (x : C ≃ Word J × D) (M : Op C A) (N : Op D B)
    (mi : Mᴴ * M = 1) (ni : Nᴴ * N = 1) (coord : wire x * M = (c.encode ⊗ₖ N) * wire a)
    (path : g.Lift t s q (CSS.uniform (if X then c.words else c.shifts) x))
    (m : g.Margin) (dist : Address.Protected g s) :
    g.Map (t.sub N ni) (s.sub M mi) q (CSS.seed X a) := by
  have u : g.Lift (t.sub N ni) (s.sub M mi) q (CSS.seed X a) :=
    Paths.sub path ni mi (fun _ => CSS.paired h X a x M N coord)
  exact u.map m dist (CSS.seed_iso X a)

omit [DecidableEq A] [DecidableEq B] in
theorem Can.hide [Fintype Z] {s : Frame n A} {t : Frame n B} {V : Z → Op B A}
    (a : g.Can s t q (fun z => act (V z))) : g.Do s t q (kraus V) := by
  have u := a.pass (fun _ => ())
  simp only [ite_true] at u
  exact u
end Compiler.Bank

namespace CSS
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {c : CSS J (Word I)}

def offset (x : C ≃ Word J × D) (h : Word J) : Mat C :=
  wire x.symm * ((wire (fun y => y+h) ⊗ₖ (1 : Mat D)) * wire x)

omit [Fintype A] in
theorem offset_eq (a : A ≃ B × Word I) (v : Word I) :
    offset (a.trans (Equiv.prodComm _ _)) v = wire (Register.X a v) := by
  rw [offset,wire_tensor,wire_mul,wire_mul]
  rfl

theorem offsets (h : c.Additive) (a : A ≃ Word I × B) (x : C ≃ Word J × D)
    (M : Op C A) (N : Op D B) (coord : wire x * M = (c.encode ⊗ₖ N) * wire a)
    (v : Word I) : offset x (c.rep v) * M = M * offset a v := by
  have ex : wire x.symm * ((c.encode ⊗ₖ N) * wire a) = M := by
    rw [← coord,← Matrix.mul_assoc,show wire x.symm * wire x = 1 from wire_inv x.symm,
      Matrix.one_mul]
  rw [offset,offset,Matrix.mul_assoc,Matrix.mul_assoc,coord,
    ← Matrix.mul_assoc _ _ (wire a),← mul_kronecker_mul,h.translate,Matrix.one_mul]
  conv => rhs; lhs; rw [← ex]
  rw [Matrix.mul_assoc,Matrix.mul_assoc (c.encode ⊗ₖ N),← Matrix.mul_assoc (wire a),
    wire_inv,Matrix.one_mul,← Matrix.mul_assoc (c.encode ⊗ₖ N),← mul_kronecker_mul,
    Matrix.mul_one]

end CSS

/-! ## Assembling the physical interfaces on the same raw coordinate system -/

namespace Compiler
open Address Letter Grouped

/-- The full protected labels can cover a larger set than the live
registers. The submatrix, including all its amplitudes, is fixed. -/
structure Mount (n : ℕ) (A : Type) [DecidableEq A] where
  X : Type
  [fin : Fintype X]
  [dec : DecidableEq X]
  full : Frame n X
  enc : Op X A
  iso : encᴴ * enc = 1

attribute [instance] Mount.fin Mount.dec

namespace Mount
variable {l n : ℕ} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c : CSS J (Word I)} {s : Mount n A} {t : Mount n B}
  {g : Bank l n} {a : A ≃ Word I × B}

abbrev live (s : Mount n A) := s.full.sub s.enc s.iso

def Feed (g : Bank l n) (s : Mount n A) (t : Mount n B) (c : CSS J (Word I))
    (a : A ≃ Word I × B) (X : Bool) :=
  ∃ x : s.X ≃ Word J × t.X,
    wire x * s.enc = (c.encode ⊗ₖ t.enc) * wire a ∧
    g.Lift t.full s.full 1 (CSS.uniform (if X then c.words else c.shifts) x)

def Observe (g : Bank l n) (s : Mount n A) (t : Mount n B) (c : CSS J (Word I))
    (a : A ≃ Word I × B) (X : Bool) :=
  ∃ x : s.X ≃ Word J × t.X,
    wire x * s.enc = (c.encode ⊗ₖ t.enc) * wire a ∧
    g.Paths s.full t.full 1 (CSS.measure X x)

def Shift (g : Bank l n) (s : Mount n A) (c : CSS J (Word I))
    (a : A ≃ B × Word I) :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (x : s.X ≃ Word J × D) (N : Op D B),
    wire x * s.enc = (c.encode ⊗ₖ N) * wire (a.trans (Equiv.prodComm _ _)) ∧
    ∀ w, g.Lift s.full s.full 1 (CSS.offset x w)

theorem Feed.map {X} (p : Feed g s t c a X) (h : c.Additive)
    (M : g.Margin) (ds : Protected g s.full) : g.Map t.live s.live 1 (CSS.seed X a) := by
  obtain ⟨x,coord,path⟩ := p
  exact Bank.prepare h X a x s.enc t.enc s.iso t.iso coord path M ds

theorem Observe.can {X} (p : Observe g s t c a X) (h : c.Additive)
    (M : g.Margin) (ds : Protected g t.full) :
    g.Can s.live t.live 1 (fun z => act (CSS.measure X a z)) := by
  obtain ⟨x,coord,path⟩ := p
  exact Bank.readout h X a x s.enc t.enc s.iso t.iso coord path M ds

theorem Shift.map {e : A ≃ B × Word I} (p : Shift g s c e) (h : c.Additive)
    (M : g.Margin) (ds : Protected g s.full) (v : Word I) :
    g.Map s.live s.live 1 (wire (Register.X e v)) := by
  obtain ⟨D,_,_,x,N,coord,path⟩ := p
  have q := CSS.offsets h _ x _ N coord v
  rw [CSS.offset_eq] at q
  exact ((path _).sub s.iso s.iso q).map M ds (wire_isometry (Register.X e v).injective)

end Mount

/-- The finite algebra and the two lists are chosen once for all
positions, all uses of either sign and both measurement bases. -/
structure Sheet (m l r : ℕ) (p : Scale.Plan m l r) where
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  V : Type
  H : Type
  T : Type
  [vadd : AddCommGroup V]
  [vmod : Module Bit V]
  [hadd : AddCommGroup H]
  [hmod : Module Bit H]
  [tadd : AddCommGroup T]
  [tmod : Module Bit T]
  form : Form V H
  witness : V
  value : V →ₗ[Bit] T
  d : form.Choice value witness
  raw : Raw J (FieldOfSites m p.side) V
  F : Type
  [coeff : CommRing F]
  cells : Cells F m
  lists : cells.Lists p.side (Scale.block m p.data) p.spare

attribute [instance] Sheet.fin Sheet.dec Sheet.vadd Sheet.vmod Sheet.hadd Sheet.hmod
  Sheet.tadd Sheet.tmod Sheet.coeff

namespace Sheet

variable {m l r n : ℕ} {p : Scale.Plan m l r} (u : Sheet m l r p)
  [DecidableEq A] [Fintype A] [DecidableEq D] [Fintype D]

abbrev code := u.raw.code u.d

abbrev parts (p : Scale.Plan m l r) := divUp p.data p.spare
abbrev groups (p : Scale.Plan m l r) := cuts m p.side p.data
abbrev clock (p : Scale.Plan m l r) (g : Bank l n) := g.stretch (charge m (groups p) (parts p))

abbrev plan := allocate p u.lists



/-- Mark actual labels in a given stored array. -/
structure Mark (s : Mount n A) (R : Type) (v : R → A → Word (FieldOfSites m p.side)) where
  raw : R → s.X → Word u.J
  support : ∀ x b, s.enc x b ≠ 0 → ∀ j,
    raw j x + u.code.rep (v j b) ∈ u.code.shifts

variable {u} {s : Mount n A} {v : R → A → Word (FieldOfSites m p.side)}

abbrev Mark.store (a : u.Mark s R v) : Store u.raw u.d n s.X A R v :=
  ⟨s.full,s.enc,s.iso,a.raw,a.support⟩

def two {Y : Type} (α β : A → Y) (i : Bool) : A → Y := if i then β else α

/-- A receiver requires a whole uniform word, one placement for each
group, a full Fourier read and a raw translation on the old register. -/
structure Relay (u : Sheet m l r p) (g : Bank l n) (s : Mount n A)
    (e : A ≃ D × Word (FieldOfSites m p.side)) where
  joint : Mount n (A × Word (FieldOfSites m p.side))
  protectedJoint : Protected g joint.full
  marks : u.Mark joint Bool (two (fun y => (e y.1).2) Prod.snd)
  feed : Mount.Feed (clock p g) joint s u.code (Equiv.prodComm _ _) true
  joined : Binary g marks.store u.cells (parts p) false true
  erase : Mount.Observe (clock p g) joint s u.code (Register.place e) true
  shift : Mount.Shift (clock p g) s u.code e

variable {g : Bank l n}

theorem whole {i j : R} {a : u.Mark s R v} (M : g.Margin) (ds : Protected g s.full)
    (k : Binary g a.store u.cells (parts p) i j) :
    (clock p g).Map s.live s.live 1 (diagonal fun x => sgn (pair (v i x) (v j x))) := by
  have w := u.plan.double M ds k Finset.univ
  have eq : part (Finset.univ : Finset (FieldOfSites m p.side)) = LinearMap.id := by ext; simp
  rw [eq] at w
  exact w


def Relay.receiver {e : A ≃ D × Word (FieldOfSites m p.side)} (b : u.Relay g s e) (M : g.Margin)
    (ds : Protected g s.full) : (clock p g).Receiver s.live e where
  joint := b.joint.live
  prepare := by
    rw [← CSS.seed_plus]
    exact b.feed.map (u.raw.additive u.d) ⟨M.admission⟩ b.protectedJoint
  interact := by
    have k := whole (a:=b.marks) M b.protectedJoint b.joined
    exact k
  erase := b.erase.can (u.raw.additive u.d) ⟨M.admission⟩ ds
  translate := b.shift.map (u.raw.additive u.d) ⟨M.admission⟩ ds

/-- For the second register the same full Z read also effects the
private drop when its report is hidden. -/
structure Twin (u : Sheet m l r p) (g : Bank l n) (s : Mount n (Word (FieldOfSites m p.side))) where
  dual : Mount n (Word (FieldOfSites m p.side) × Word (FieldOfSites m p.side))
  safe : Protected g dual.full
  marks : u.Mark dual Bool (two Prod.fst Prod.snd)
  feed : Mount.Feed (clock p g) dual s u.code (Equiv.prodComm _ _) false
  read : Mount.Observe (clock p g) dual s u.code (Equiv.prodComm _ _) false
  first : u.Relay g dual (Equiv.prodComm _ _)
  second : u.Relay g dual (Equiv.refl _)
  joined : Binary g marks.store u.cells (parts p) false true

def Twin.coupled {s : Mount n (Word (FieldOfSites m p.side))} (b : u.Twin g s) (M : g.Margin)
    (ds : Protected g s.full) : (clock p g).Coupled s.live := by
  have read := b.read.can (u.raw.additive u.d) ⟨M.admission⟩ ds
  simp only [CSS.measure_right] at read
  refine ⟨b.dual.live,?_,?_,read,b.first.receiver M b.safe,b.second.receiver M b.safe,?_⟩
  · have z := b.feed.map (u.raw.additive u.d) ⟨M.admission⟩ b.safe
    rw [CSS.seed_zero] at z
    exact z
  · rw [discard_is_sum]
    exact read.hide
  · exact u.plan.double M b.safe b.joined

open Bank
abbrev Scratch (R I : Type) (src : R) := {i // i ≠ src} × I

def split [DecidableEq R] (src : R) (I : Type) :
    Tape R I ≃ Word (Scratch R I src) × Word I :=
  (Tape.lens src).trans ((Equiv.curry _ _ _).symm.prodCongr (Equiv.refl _))

theorem initial [DecidableEq R] [Fintype R] [Fintype I] [DecidableEq I] (src : R) :
    CSS.seed false (split src I) = wire (Tape.initial src) := by
  rw [CSS.seed_zero]
  congr 1



structure Eighth (u : Sheet m l r p) (g : Bank l n) {s : Mount n A}
    {v : R → A → Word (FieldOfSites m p.side)}
    (a : u.Mark s R v) (j : R) (pos : FieldOfSites m p.side) where
  K : Type
  [fin : Fintype K]
  O : Type
  P : Type
  Q : Type
  U : Type
  [o : CommRing O]
  [o2 : CharP O 2]
  [p₂ : CommRing P]
  [q : CommRing Q]
  [top : CommRing U]
  t : Phase.Tower K O P Q U
  π : u.V →ₗ[Bit] Word K
  factor : ∀ x y z, u.form.cup x y z = 0 →
    t.classOf (π x) * t.classOf (π y) * t.classOf (π z) = 0
  cap : U →+ Phase.Digit
  vanish : ∀ z, t.high z = 0 → cap z = 0
  odd : (cap (t.lift₄ (π u.d.v))).val % 2 = 1
  available : ∀ χ : Module.Dual Bit (Word K),
    Store.Pulse g a.store (parts p) j pos K π
      (fun x => sgn (χ x) * omegaPhase 3 ^
        (cap (t.lift₄ (π u.d.v)) * cap (t.lift₄ x)).val)

attribute [instance] Eighth.fin Eighth.o Eighth.o2 Eighth.p₂ Eighth.q Eighth.top

theorem Eighth.map {j : R} {a : u.Mark s R v} {pos}
    (b : u.Eighth g a j pos) (M : g.Margin) (ds : Protected g s.full) :
    (clock p g).Map s.live s.live 1 (diagonal fun x => omegaPhase 3 ^ (v j x pos).val) := by
  obtain ⟨χ,h⟩ := b.t.normalize u.d b.π b.factor b.cap b.vanish b.odd
  exact Store.actual (s:=a.store) M ds u.plan.groups b.π _ (b.available χ) h

structure Gantry (u : Sheet m l r p) (g : Bank l n)
    (s : Mount n (Word (FieldOfSites m p.side))) where
  tape : Mount n (Tape (Roles m) (FieldOfSites m p.side))
  safe : Protected g tape.full
  src : Roles m
  dst : Roles m
  apart : src ≠ dst
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  extra : CSS J (Word (Scratch (Roles m) (FieldOfSites m p.side) src))
  add : extra.Additive
  feed : Mount.Feed (clock p g) tape s extra (split src _) false
  unload : Mount.Observe (clock p g) tape s extra (split src _) false
  live : u.Mark tape (Roles m) (fun i w => w i)
  recv : ∀ j, u.Relay g tape (Tape.lens j)
  binary : ∀ i j, i ≠ j → Binary g live.store u.cells (parts p) i j
  cubic : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Cubic g live.store u.cells (parts p) i j k
  lines : ∀ i j, i ≠ j → Lines g live.store u.cells (parts p) i j
  sign : ∀ φ : Module.Dual Bit (Word u.J), g.Signs tape.full (parts p)
    (fun x => φ (live.raw dst x))
  pos : FieldOfSites m p.side
  phase : u.Eighth g live dst pos

attribute [instance] Gantry.fin Gantry.dec

def Gantry.calls {s : Mount n (Word (FieldOfSites m p.side))}
    (b : u.Gantry g s) (M : g.Margin) (ds : Protected g s.full) :
    (clock p g).Diagonals (D:=Fin m) (X:=fun _ => Fin p.side) s.live (Roles m) where
  live := b.tape.live
  src := b.src
  dst := b.dst
  apart := b.apart
  space := by simp [Roles]
  start := by
    rw [← initial]
    exact b.feed.map b.add ⟨M.admission⟩ b.safe
  release := kraus (CSS.measure false (split b.src _))
  stop := (b.unload.can b.add ⟨M.admission⟩ ds).hide
  restore := by rw [← initial]; exact CSS.measure_seed _
  recv j := (b.recv j).receiver M b.safe
  binary i j h := u.plan.double M b.safe (b.binary i j h)
  cubic i j k a d c := u.plan.triple M b.safe (b.cubic i j k a d c)
  program i j h := u.plan.axis M b.safe (b.lines i j h)
  position := b.pos
  sign := Store.character (s:=b.live.store) M b.safe u.plan.groups b.dst b.sign
  phase := b.phase.map M b.safe

end Sheet

open Sheet
variable {m l r n K : ℕ} {p : Scale.Plan m l r}

/-- Work positions and protected sites are exactly those of the
physical layout. We use one extra encoding on its output labels. -/
abbrev Sheet.source (u : Sheet m l r p) (g : Bank l n)
    (c : CSS (Fin g.layout.k) (Word u.J)) : Mount n (Word (FieldOfSites m p.side)) where
  X := Word u.J
  full := g.layout.atPorts c (1 : Mat (Word u.J)) (by simp)
  enc := u.code.encode
  iso := u.code.encode_isometry

/-- One common input witness. A second list, full-label circuits,
and quantitative cost and distance hypotheses still enter here. -/
structure Board (m l r K : ℕ) (p : Scale.Plan m l r) where
  n : ℕ
  u : Sheet m l r p
  g : Bank l n
  entry : Fin l ≃ FieldOfSites m p.side
  base : CSS (Fin g.layout.k) (Word u.J)
  law : base.Additive
  ports : g.layout.code = law.join (u.code.relabel entry)
  distance : base.Corrects g.cap
  refresh : (clock p g).Lift (u.source g base).full (u.source g base).full 1 (1 : Mat (Word u.J))
  twin : u.Twin g (u.source g base)
  tape : u.Gantry g (u.source g base)
  loss : ℕ
  positive : 1 ≤ n
  lower : p.data^m*p.spare ≤ K*n
  upper : n ≤ K*(p.data^m*p.spare)
  degree : g.layout.graph.bounded K
  cost : g.price ≤ K
  cap : n < (g.cap+1)*loss
  retained : 1 ≤ g.b
  slots : 1 ≤ g.slots
  denom : (g.b+1)*g.slots*loss ≤ g.denom
  bound : g.denom ≤ K

namespace Board

variable (b : Board m l r K p)

theorem dist : b.g.layout.code.Corrects b.g.cap := by
  rw [b.ports]
  exact b.law.correct _ b.distance

theorem safe : Protected b.g (b.u.source b.g b.base).full := fun _ _ _ _ => b.distance

theorem time : b.g.Margin := ⟨fun _ hp => margin b.cap b.denom hp⟩

theorem port :
    Nonempty ((clock p b.g).Ports (b.u.source b.g b.base).live
      (wire (Padding.put b.entry.toEmbedding)) 1) := by
  let M := (b.u.source b.g b.base)
  have k : (clock p b.g).Lift M.live M.live 1 (1 : Mat (Word (FieldOfSites m p.side))) :=
    b.refresh.sub M.iso M.iso (by rw [Matrix.one_mul,Matrix.mul_one])
  refine Bank.full_ports b.entry ⟨b.time.admission⟩ b.dist b.safe k b.base
    ((1 : Mat (Word b.u.J)) * b.u.code.encode) (by rw [Matrix.one_mul]; exact M.iso) rfl ?_
  change b.g.layout.code.encode = _
  rw [b.ports,b.law.encode,CSS.relabel_encode,Matrix.one_mul,Matrix.mul_assoc]
  ext x y
  simp only [Matrix.mul_apply,wire]
  congr 1
  ext
  simp

def signs : SignData m l r (5*K) p where
  n := b.n
  bank := clock p b.g
  loss := b.loss
  entry := b.entry.toEmbedding
  main := (b.u.source b.g b.base).live
  io := b.port.some
  pair := b.twin.coupled b.time b.safe
  signs := b.tape.calls b.time b.safe
  positive := b.positive
  lower := b.lower.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
  upper := b.upper.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
  degree := fun i => (b.degree i).trans (Nat.le_mul_of_pos_left _ (by decide))
  price := by
    change charge m (cuts m p.side p.data) (divUp p.data p.spare) * b.g.price ≤ _
    rw [charge_batches,mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b.cost)
  distance := b.dist
  cap := b.cap
  retained := b.retained
  slots := b.slots
  denom := b.denom
  bound := b.bound.trans (Nat.le_mul_of_pos_left _ (by decide))

end Board

def BoardSupply :=
  ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, 1 ≤ K ∧ ∀ t r : ℕ, 1 ≤ t → 1 ≤ r →
    ∃ p : Scale.Plan m (t^m) r, Nonempty (Board m (t^m) r K p)

/-- Reduction before constructing the physical circuits and the
simultaneous family. The K supplied here prices an individual sweep
or local table. The proof pays for each group and displaced piece. -/
theorem from_boards (h : BoardSupply) : CliffordTTarget := by
  apply from_cubes
  intro m hm
  obtain ⟨k,hk,w⟩ := h m hm
  refine ⟨allowance m (9*(5*k)),by unfold allowance; omega,?_⟩
  intro t r ht hr
  obtain ⟨p,⟨b⟩⟩ := w t r ht hr
  have hc := b.signs.arrays.fits
  rw [Scale.exact_power hm ht] at hc
  exact hc

theorem board_tradeoffs (h : BoardSupply) : Parallel .cliffordT :=
  parallel_of_installed (from_boards h)

end Compiler

/-! ## Fault propagation for the physical layer type

Local operators are linear combinations of Paulis supported on a
specified set. A disjoint layer touches only gates meeting the initial
set, even when a non-Clifford gate is present.
-/
namespace Physical

variable {I : Type} [Fintype I] [DecidableEq I]

def on (S : Finset I) : Submodule ℂ (Mat (Word I)) :=
  Submodule.span ℂ {A | ∃ e : Error I, sites e ⊆ S ∧ A = pauli e}

variable {S T : Finset I} {A B : Mat (Word I)}

omit [DecidableEq I] in
theorem basis {e : Error I} (h : sites e ⊆ S) : pauli e ∈ on S :=
  Submodule.subset_span ⟨e,h,rfl⟩

omit [DecidableEq I] in
theorem idle (S : Finset I) : (1 : Mat (Word I)) ∈ on S := by
  rw [← pauli_zero]
  exact basis (by simp [sites])

omit [DecidableEq I] in
theorem grow (h : S ⊆ T) : on S ≤ on T :=
  Submodule.span_mono fun _ ⟨e,he,j⟩ => ⟨e,he.trans h,j⟩

omit [DecidableEq I] in
theorem off (p : Error I) {i : I} (h : i ∉ sites p) : p.1 i = 0 ∧ p.2 i = 0 := by
  simpa [sites] using h

theorem join (p q : Error I) : sites (p+q) ⊆ sites p ∪ sites q := by
  intro i hi
  by_contra h
  have e := off p (fun g => h (Finset.mem_union_left _ g))
  have d := off q (fun g => h (Finset.mem_union_right _ g))
  simp [sites,e,d] at hi

theorem times (h : A ∈ on S) (k : B ∈ on T) : A * B ∈ on (S ∪ T) := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨p,hp,rfl⟩ := h
    induction k using Submodule.span_induction with
    | mem B k =>
      obtain ⟨q,hq,rfl⟩ := k
      rw [pauli_mul]
      exact Submodule.smul_mem _ _ (basis ((join p q).trans (Finset.union_subset_union hp hq)))
    | zero => simp
    | add _ _ _ _ a b => rw [Matrix.mul_add]; exact Submodule.add_mem _ a b
    | smul _ _ _ a => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ a
  | zero => simp
  | add _ _ _ _ a b => rw [Matrix.add_mul]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ a

omit [DecidableEq I] in
theorem adjoint (h : A ∈ on S) : Aᴴ ∈ on S := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,hp,rfl⟩ := h
    rw [pauli_adjoint]
    exact Submodule.smul_mem _ _ (basis hp)
  | zero => simp
  | add _ _ _ _ a b => rw [conjTranspose_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ a

theorem commute (h : A ∈ on S) (k : B ∈ on T) (d : Disjoint S T) : A * B = B * A := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨p,hp,rfl⟩ := h
    induction k using Submodule.span_induction with
    | mem B k =>
      obtain ⟨q,hq,rfl⟩ := k
      have e (i) : p.2 i * q.1 i = 0 ∧ q.2 i * p.1 i = 0 := by
        by_cases g : i ∈ sites p
        · have w := off q (fun f => Finset.disjoint_left.mp d (hp g) (hq f))
          simp [w]
        simp [off p g]
      rw [pauli_mul,pauli_mul,add_comm p q]
      simp [pair,fun i => (e i).1,fun i => (e i).2]
    | zero => simp
    | add _ _ _ _ a b => rw [Matrix.mul_add,Matrix.add_mul,a,b]
    | smul _ _ _ a => rw [Matrix.mul_smul,Matrix.smul_mul,a]
  | zero => simp
  | add _ _ _ _ a b => rw [Matrix.add_mul,Matrix.mul_add,a,b]
  | smul _ _ _ a => rw [Matrix.smul_mul,Matrix.mul_smul,a]

theorem xx (i : I) : pauli (Pi.single i 1,0) ∈ on {i} := by
  apply basis
  intro j h
  by_contra e
  have jn : j ≠ i := fun w => e (Finset.mem_singleton.mpr w)
  simp [sites,jn] at h

theorem zz (i : I) : pauli (0,Pi.single i 1) ∈ on {i} := by
  apply basis
  intro j h
  by_contra e
  have jn : j ≠ i := fun w => e (Finset.mem_singleton.mpr w)
  simp [sites,jn] at h

def lamp (i : I) : Mat (Word I) := diagonal fun x => if x i = 0 then 0 else 1

theorem switch (i : I) : lamp i ∈ on {i} := by
  have e : lamp i = (2:ℂ)⁻¹ • ((1 : Mat (Word I)) - pauli (0,Pi.single i 1)) := by
    ext x y
    by_cases g : x = y
    · subst y
      simp [lamp,pauli,pair_comm (Pi.single i 1),pair_single,sgn]
      split <;> norm_num
    simp [lamp,pauli,g,Ne.symm g]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (idle _) (zz i))

theorem kick (i t : I) :
    wire (controller t (fun x => x i)) =
      1 + (pauli (Pi.single t 1,0) - 1) * lamp i := by
  ext y x
  rw [Matrix.add_apply,lamp,mul_diagonal]
  have flip : x = y + Pi.single t 1 ↔ y = x + Pi.single t 1 := by
    constructor <;> intro h <;> simp [h,add_assoc,twiceWord]
  rcases (show ∀ c : Bit, c = 0 ∨ c = 1 by decide) (x i) with a | a <;>
    simp [wire,controller,pauli,Matrix.one_apply,a,flip]

theorem gate (g : Gate I) (allowed : g.allowed .cliffordT true) :
    g.op ∈ on g.onSites := by
  cases g with
  | had i => exact Submodule.smul_mem _ _ (Submodule.add_mem _ (xx i) (zz i))
  | cx i t ne =>
    rw [Gate.op,kick]
    exact Submodule.add_mem _ (idle _) (grow (by intro j; simp [Gate.onSites,or_comm])
      (times (Submodule.sub_mem _ (xx t) (idle _)) (switch i)))
  | rot k i =>
    have e : rotK k i = 1 + (omegaPhase k - 1) • lamp i := by
      ext x y
      by_cases j : x = y
      · subst y; simp [rotK,lamp]; split <;> simp
      simp [rotK,lamp,j]
    rw [Gate.op,e]
    exact Submodule.add_mem _ (idle _) (Submodule.smul_mem _ _ (switch i))
  | ccx => simp [Gate.allowed] at allowed

def footprint : List (Gate I) → Finset I
  | [] => ∅
  | g::l => g.onSites ∪ footprint l

def cone : List (Gate I) → Finset I → Finset I
  | [], S => S
  | g::l, S => cone l (if Disjoint S g.onSites then S else S ∪ g.onSites)

omit [Fintype I] in
theorem alone (g : Gate I) (l : List (Gate I))
    (d : ∀ v ∈ l, Disjoint g.onSites v.onSites) : Disjoint g.onSites (footprint l) := by
  induction l with
  | nil => simp [footprint]
  | cons u l ih =>
    rw [footprint,Finset.disjoint_union_right]
    exact ⟨d u (by simp),ih (fun v h => d v (by simp [h]))⟩

omit [Fintype I] in
theorem bill (l : List (Gate I)) (d : l.Pairwise (fun u v => Disjoint u.onSites v.onSites))
    (h : ∀ g ∈ l, g.allowed .cliffordT true) (S : Finset I) :
    (cone l S).card ≤ S.card + 2 * (S ∩ footprint l).card := by
  induction l generalizing S with
  | nil => simp [cone,footprint]
  | cons g l ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp d
    specialize ih tail (fun v hv => h v (by simp [hv]))
    have j : S ∩ footprint l ⊆ S ∩ footprint (g::l) :=
      Finset.inter_subset_inter (by rfl) Finset.subset_union_right
    rw [cone]
    split
    · exact (ih S).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card j)) _)
    next hit =>
      have z := alone g l sep
      have e : (S ∪ g.onSites) ∩ footprint l = S ∩ footprint l := by
        ext i
        simp only [Finset.mem_inter,Finset.mem_union]
        exact ⟨fun u => ⟨u.1.resolve_right (fun t => Finset.disjoint_left.mp z t u.2),u.2⟩,
          fun u => ⟨.inl u.1,u.2⟩⟩
      have ne : (S ∩ footprint l).card < (S ∩ footprint (g::l)).card := by
        apply Finset.card_lt_card
        refine ⟨j,fun rev => hit (Finset.disjoint_left.mpr fun i a b => ?_)⟩
        exact Finset.disjoint_left.mp z b (Finset.mem_inter.mp
          (rev (Finset.mem_inter.mpr ⟨a,Finset.mem_union_left _ b⟩))).2
      have size : g.onSites.card ≤ 2 := by
        have hg := h g (by simp)
        cases g with
        | cx i t n => simp [Gate.onSites,n]
        | ccx => simp [Gate.allowed] at hg
        | _ => simp [Gate.onSites]
      have r := ih (S ∪ g.onSites)
      rw [e] at r
      have := Finset.card_union_le S g.onSites
      omega

theorem move_one (g : Gate I) (h : g.allowed .cliffordT true)
    (k : A ∈ on S) :
    g.op * A * g.opᴴ ∈ on (if Disjoint S g.onSites then S else S ∪ g.onSites) := by
  split
  next d =>
    rw [commute (gate g h) k d.symm,Matrix.mul_assoc,mul_eq_one_comm.mp (Gate.isometry g),
      Matrix.mul_one]
    exact k
  exact grow (by intro i; simp only [Finset.mem_union]; tauto) (times (times (gate g h) k) (adjoint (gate g h)))

theorem travel (l : List (Gate I)) (h : ∀ g ∈ l, g.allowed .cliffordT true) (k : A ∈ on S) :
    gatesOp l * A * (gatesOp l)ᴴ ∈ on (cone l S) := by
  induction l generalizing S A with
  | nil => simpa [gatesOp,cone] using k
  | cons g l ih =>
    simpa only [gatesOp,conjTranspose_mul,Matrix.mul_assoc,cone] using
      ih (fun u hu => h u (by simp [hu])) (move_one g (h g (by simp)) k)

/-- A span of system operators with arbitrary (possibly rectangular)
coefficients on the memory. This is a subspace of Kraus operators. -/
def cloud {A B : Type} (D E : Type) (P : Op B A → Prop) : Submodule ℂ (Op (B × E) (A × D)) :=
  Submodule.span ℂ {K | ∃ V W, P V ∧ K = V ⊗ₖ W}

section Algebra
variable {A B C D E H : Type} {p : Op B A → Prop} {q : Op C B → Prop}

theorem cloud_in {U : Op B A} (h : p U) (W : Op E D) : U ⊗ₖ W ∈ cloud D E p :=
  Submodule.subset_span ⟨U,W,h,rfl⟩

theorem cloud_map {K : Op H (B × E)} {x : Op (B × E) (A × D)} [Fintype B] [Fintype E]
    (a : x ∈ cloud D E p) {S : Submodule ℂ (Op H (A × D))}
    (h : ∀ U, p U → ∀ W, K * (U ⊗ₖ W) ∈ S) : K * x ∈ S := by
  induction a using Submodule.span_induction with
  | mem _ a => obtain ⟨U,W,b,rfl⟩ := a; exact h U b W
  | zero => simp
  | add _ _ _ _ i j => rw [Matrix.mul_add]; exact S.add_mem i j
  | smul _ _ _ i => rw [Matrix.mul_smul]; exact S.smul_mem _ i

theorem cloud_pair [Fintype B] [Fintype E]
    {x : Op (B × E) (A × D)} {y : Op (C × H) (B × E)}
    (b : y ∈ cloud E H q) (a : x ∈ cloud D E p) {S : Submodule ℂ (Op (C × H) (A × D))}
    (h : ∀ U, p U → ∀ V, q V → ∀ W, (V * U) ⊗ₖ W ∈ S) : y * x ∈ S := by
  induction b using Submodule.span_induction with
  | mem _ b =>
    obtain ⟨V,Z,c,rfl⟩ := b
    apply cloud_map a
    intro U e W
    rw [← mul_kronecker_mul]
    exact h U e V c _
  | zero => simp
  | add _ _ _ _ i j => rw [Matrix.add_mul]; exact S.add_mem i j
  | smul _ _ _ i => rw [Matrix.smul_mul]; exact S.smul_mem _ i

def near (V : Op (Word I) A) (w : ℕ) (U : Op (Word I) A) :=
  ∃ e, wt e ≤ w ∧ U = pauli e * V

theorem after_error {e : Error I} {r : ℕ} (V : Op (Word I) A) (he : wt e ≤ r)
    (W : Op E D) : (pauli e * V) ⊗ₖ W ∈ cloud D E (near V r) :=
  cloud_in ⟨e,he,rfl⟩ W

theorem loosen {w r : ℕ} {V : Op (Word I) A} (h : w ≤ r) :
    cloud D E (near V w) ≤ cloud D E (near V r) :=
  Submodule.span_mono fun _ ⟨U,W,⟨e,he,k⟩,eq⟩ => ⟨U,W,⟨e,he.trans h,k⟩,eq⟩

theorem travel_charge (g : List (Gate I))
    (sep : g.Pairwise (fun u v => Disjoint u.onSites v.onSites))
    (h : ∀ u ∈ g, u.allowed .cliffordT true)
    {e f : Error I} {w r : ℕ} (he : wt e ≤ w) (hf : wt f ≤ r)
    (V : Op (Word I) A) (W : Op E D) :
    (pauli f * gatesOp g * (pauli e * V)) ⊗ₖ W ∈ cloud D E (near (gatesOp g * V) (r+3*w)) := by
  let S := cone g (sites e)
  have bound : S.card ≤ 3*w := by
    have b := bill g sep h (sites e)
    have j := Finset.card_le_card (Finset.inter_subset_left (s₁:=sites e) (s₂:=footprint g))
    unfold wt at he
    unfold S
    omega
  have j := travel g h (basis (S:=sites e) (e:=e) (by rfl))
  have a := times (basis (S:=sites f) (e:=f) (by rfl)) j
  have u : (pauli f * (gatesOp g * pauli e * (gatesOp g)ᴴ)) * (gatesOp g * V) =
      pauli f * gatesOp g * (pauli e * V) := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (gatesOp g)ᴴ (gatesOp g),gates_iso,Matrix.one_mul]
  rw [← u]
  clear u j
  generalize pauli f * (gatesOp g * pauli e * (gatesOp g)ᴴ) = R at a ⊢
  induction a using Submodule.span_induction with
  | mem _ a =>
    obtain ⟨p,hp,rfl⟩ := a
    exact after_error _ ((Finset.card_le_card hp).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hf bound))) _
  | zero => simp
  | add _ _ _ _ x y => rw [Matrix.add_mul,add_kronecker]; exact Submodule.add_mem _ x y
  | smul _ _ _ x => rw [Matrix.smul_mul,smul_kronecker]; exact Submodule.smul_mem _ _ x

end Algebra

def blank (I : Type) : Mask I := fun _ => false

omit [DecidableEq I] [Fintype I] in
theorem silent (x : Word I) (a : Report (blank I)) : project (blank I) x = a := by
  funext i
  have h := i.property
  simp [blank] at h

omit [DecidableEq I] in
theorem no_reset (a : Report (blank I)) : resetK (blank I) a = 1 := by
  have e (x : Word I) : clear (blank I) x = x := by ext; simp [clear,blank]
  ext x y
  simp only [resetK,record,of_apply,ite_eq_left (silent y a),wire,e,Matrix.one_apply]

omit [DecidableEq I] in
theorem no_read (a : Report (blank I)) : readK (blank I) a = 1 := by
  ext x y
  simp only [readK,record,of_apply,ite_eq_left (silent y a),wire,id_eq,Matrix.one_apply]

structure Slice (I : Type) [DecidableEq I] where
  ops : List (Gate I)
  disjoint : ops.Pairwise (fun u v => Disjoint u.onSites v.onSites)

abbrev Slice.layer (g : Slice I) : Layer I := ⟨blank I,g.ops,g.disjoint,blank I⟩

def legal (G : Hardware I) (l : List (Slice I)) := ∀ g ∈ l, g.layer.physical .cliffordT G

def run : List (Slice I) → Program I Unit
  | [] => .done ()
  | g::l => .ask g.layer fun _ => run l

def eval : List (Slice I) → Mat (Word I)
  | [] => 1
  | g::l => eval l * gatesOp g.ops

variable {D E Y : Type} [Fintype E] [DecidableEq E] {p : ℕ} {G : Hardware I}

omit [Fintype I] in
theorem allowed {l : List (Slice I)} (h : legal G l) :
    (run l).Every (Layer.physical .cliffordT G) := by
  induction l with
  | nil => trivial
  | cons g l ih =>
    exact ⟨h g (by simp), fun _ => ih fun t ht => h t (by simp [ht])⟩

theorem duration (l : List (Slice I)) : (run l).depth = l.length := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp [run,Program.depth,ih]
    exact le_antisymm (Finset.sup_le (fun _ _ => le_rfl)) (Finset.le_sup
      (f:=fun _ : Report g.layer.observe => l.length) (Finset.mem_univ 0))

theorem faulty (f : Fault I E p) (g : Slice I) (z : Report g.layer.observe)
    (a : (g.layer.actual f).priv z) :
    (g.layer.actual f).K z a ∈ cloud E E (near (gatesOp g.ops) p) := by
  rcases a with ⟨s,b⟩
  obtain ⟨W,k⟩ := f.small b
  rw [Layer.actual_eq]
  change (readK (blank I) z ⊗ₖ (1 : Mat E)) *
    (f.K b * ((gatesOp g.ops * resetK (blank I) s) ⊗ₖ (1 : Mat E))) ∈ _
  rw [no_read,no_reset,one_kronecker_one,Matrix.one_mul,Matrix.mul_one,k,Matrix.sum_mul]
  apply Submodule.sum_mem
  intro i _
  rw [← mul_kronecker_mul]
  exact after_error _ i.property _

def charge (d p w : ℕ) := 3^d * (w+d*p)

theorem extra (d p w : ℕ) : charge d p (p+3*w) ≤ charge (d+1) p w := by
  unfold charge
  rw [pow_succ,mul_assoc,Nat.succ_mul d p]
  exact Nat.mul_le_mul_left _ (by omega)

/-- No bound on memory dimension enters this induction. The only
support assumption is the expansion at the actual current vertex. -/
theorem forward (l : List (Slice I)) (ok : legal G l) (noise : Program.Noise I E p)
    (h : Past I) (a : ((run l).execute noise h).priv ())
    {V : Op (Word I) Y} {w : ℕ} {K : Op (Word I × E) (Y × D)}
    (j : K ∈ cloud D E (near V w)) :
    ((run l).execute noise h).K () a * K ∈
      cloud D E (near (eval l * V) (charge l.length p w)) := by
  induction l generalizing h V w K with
  | nil =>
    revert a
    simp [run,Program.execute,Instrument.pure,eval,charge,j]
  | cons g l ih =>
    revert a
    rw [run,Program.execute]
    rintro ⟨z,b,c⟩
    have mem : (g.layer.actual (noise h g.layer)).K z b * K ∈
        cloud D E (near (gatesOp g.ops * V) (p+3*w)) := by
      apply cloud_pair (faulty _ _ _ _) j
      rintro _ ⟨e,he,rfl⟩ _ ⟨f,hf,rfl⟩ W
      exact travel_charge g.ops g.disjoint (fun i hi => (ok g (by simp) i hi).1) he hf V W
    change (((run l).execute noise (⟨g.layer,z⟩ :: h)).K () c *
      (g.layer.actual (noise h g.layer)).K z b) * K ∈
        cloud D E (near (eval (g::l) * V) (charge (g::l).length p w))
    rw [Matrix.mul_assoc,eval,Matrix.mul_assoc,List.length_cons]
    exact loosen (extra _ _ _) (ih (fun u hu => ok u (by simp [hu])) _ c mem)

theorem whole (l : List (Slice I)) (ok : legal G l) (noise : Program.Noise I E p)
    (h : Past I) (a : ((run l).execute noise h).priv ()) :
    ((run l).execute noise h).K () a ∈ cloud E E (near (eval l) (charge l.length p 0)) := by
  have b : (1 : Mat (Word I × E)) ∈ cloud E E (near 1 0) := by
    simpa [wt,sites,one_kronecker_one] using
      after_error (1 : Mat (Word I)) (e:=0) (r:=0) (by simp [wt,sites]) (1 : Mat E)
  simpa using forward l ok noise h a b

theorem cost_mono {w a b : ℕ} (le : a ≤ b) : charge a p w ≤ charge b p w :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) le)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

/- The scheduler below uses distinct reset and read slots. They
each carry a fault and the final projection comes after the last one. -/

abbrev eraseSlot (s : Mask I) : Layer I := ⟨s,[],by simp,blank I⟩
abbrev readSlot (s : Mask I) : Layer I := ⟨blank I,[],by simp,s⟩

def beginRun (s : Mask I) (l : List (Slice I)) : Program I Unit :=
  .ask (eraseSlot s) fun _ => run l

def measure {Z : Type} (t : Mask I) (f : Report t → Z) : Program I Z :=
  .ask (readSlot t) fun z => .done (f z)

def sample {Z : Type} (s : Mask I) (l : List (Slice I)) (t : Mask I)
    (f : Report t → Z) : Program I Z :=
  (beginRun s l).bind fun _ => measure t f

variable {Z : Type} [Fintype Z] {l : List (Slice I)}

omit [Fintype I] [Fintype Z] in
theorem sample_legal (s t : Mask I) (f : Report t → Z) (h : legal G l) :
    (sample s l t f).Every (Layer.physical .cliffordT G) := by
  apply Program.every_bind
  · exact ⟨by simp [Layer.physical],fun _ => allowed h⟩
  exact fun _ => ⟨by simp [Layer.physical],fun _ => trivial⟩

omit [Fintype Z] in
theorem sample_time (s t : Mask I) (f : Report t → Z) :
    (sample s l t f).depth ≤ l.length + 2 := by
  have j : (measure t f).depth ≤ 1 := by simp [measure,Program.depth]
  apply le_trans (Program.depth_bind _ (fun _ => j))
  rw [beginRun,Program.depth]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Finset.sup_le fun _ _ => (duration l).le) _) _

theorem begins (s : Mask I) (ok : legal G l) (noise : Program.Noise I E p)
    (h : Past I) (a : ((beginRun s l).execute noise h).priv ()) :
    ∃ b, ((beginRun s l).execute noise h).K () a ∈
      cloud E E (near (eval l * resetK s b) (charge l.length p p)) := by
  revert a
  rw [beginRun,Program.execute]
  rintro ⟨r,⟨b,u⟩,c⟩
  refine ⟨b,forward l ok noise (⟨eraseSlot s,r⟩ :: h) c ?_⟩
  obtain ⟨W,e⟩ := (noise h (eraseSlot s)).small u
  rw [Layer.actual_eq]
  change (readK (blank I) r ⊗ₖ (1 : Mat E)) *
    ((noise h (eraseSlot s)).K u * ((gatesOp [] * resetK s b) ⊗ₖ (1 : Mat E))) ∈
      cloud E E (near (resetK s b) p)
  rw [no_read,one_kronecker_one,Matrix.one_mul,gatesOp,Matrix.one_mul,e,Matrix.sum_mul]
  exact Submodule.sum_mem _ fun i _ => by rw [← mul_kronecker_mul]; exact after_error _ i.property _

def projection (t : Mask I) (f : Report t → Z) (z : Z) (p : ℕ) (U : Mat (Word I)) :=
  ∃ a e, f a = z ∧ wt e ≤ p ∧ U = readK t a * pauli e

theorem measures (t : Mask I) (f : Report t → Z) (noise : Program.Noise I E p)
    (h : Past I) (z : Z) (a : ((measure t f).execute noise h).priv z) :
    ((measure t f).execute noise h).K z a ∈ cloud E E (projection t f z p) := by
  revert a
  rw [measure,Program.execute]
  rintro ⟨r,⟨s,b⟩,a⟩
  change ((Instrument.pure (Word I × E) (f r)).K z a) *
    ((readSlot t).actual (noise h (readSlot t))).K r (s,b) ∈ cloud E E _
  simp only [Instrument.pure]
  split
  · next hz =>
    obtain ⟨W,e⟩ := (noise h (readSlot t)).small b
    rw [Matrix.one_mul,Layer.actual_eq]
    change (readK t r ⊗ₖ (1 : Mat E)) * ((noise h (readSlot t)).K b *
      ((gatesOp [] * resetK (blank I) s) ⊗ₖ (1 : Mat E))) ∈ cloud E E _
    rw [gatesOp,no_reset,Matrix.one_mul,one_kronecker_one,Matrix.mul_one,e,Matrix.mul_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [← mul_kronecker_mul]
      exact cloud_in ⟨r,i.val,hz.symm,i.property,rfl⟩ _
  · simp

def measured (s t : Mask I) (V : Mat (Word I)) (f : Report t → Z) (z : Z) (p : ℕ)
    (U : Mat (Word I)) :=
  ∃ b a e, f a = z ∧ wt e ≤ p ∧ U = readK t a * (pauli e * (V * resetK s b))

theorem sampled (s t : Mask I) (f : Report t → Z) (ok : legal G l)
    (noise : Program.Noise I E p) (h : Past I) (z : Z)
    (a : ((sample s l t f).execute noise h).priv z) :
    ((sample s l t f).execute noise h).K z a ∈
      cloud E E (measured s t (eval l) f z (p + charge l.length p p)) := by
  obtain ⟨⟨⟩,q,b,c,r⟩ := Program.bind_path (beginRun s l) (fun _ => measure t f) noise h z a
  obtain ⟨v,j⟩ := begins s ok noise h b
  unfold sample
  rw [r]
  apply cloud_pair (measures t f noise q z c) j
  rintro _ ⟨e,he,rfl⟩ _ ⟨u,d,hz,hd,rfl⟩ W
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (pauli d),pauli_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_kronecker]
  exact Submodule.smul_mem _ _ (cloud_in ⟨v,u,d+e,hz,(wt_add _ _).trans (Nat.add_le_add hd he),rfl⟩ _)

/-! ## Physical ports and arbitrary unused work -/

structure Ports (L I J : Type) where
  site : L ≃ I ⊕ J

namespace Ports

variable {L J : Type} (b : Ports L I J)

def split : Word L ≃ Word I × Word J :=
  (b.site.arrowCongr (Equiv.refl Bit)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def data : I ↪ L := ⟨fun i => b.site.symm (.inl i),fun _ _ e => Sum.inl.inj (b.site.symm.injective e)⟩
def work : J ↪ L := ⟨fun j => b.site.symm (.inr j),fun _ _ e => Sum.inr.inj (b.site.symm.injective e)⟩

def mask : Mask L := fun i => Sum.isRight (b.site i)

omit [Fintype I] [DecidableEq I] in
theorem marked (j : J) : b.mask (b.work j) = true := by
  change (b.site (b.site.symm (.inr j))).isRight = true
  simp

def answer (z : Report b.mask) : Word J := fun j => z ⟨_,b.marked j⟩

omit [Fintype I] [DecidableEq I] in
theorem faithful : Function.Injective b.answer := by
  intro x y h
  funext z
  obtain ⟨i,hi⟩ := z
  obtain ⟨a,rfl⟩ := b.site.symm.surjective i
  cases a with
  | inl => simp [mask] at hi
  | inr j => exact congrFun h j

omit [Fintype I] [DecidableEq I] in
theorem measured_word (x : Word L) : b.answer (project b.mask x) = (b.split x).2 := rfl

omit [Fintype I] [DecidableEq I] in
theorem cleared (x : Word L) : b.split (clear b.mask x) = ((b.split x).1,0) := by
  apply Prod.ext
  · funext i
    change clear b.mask x (b.data i) = x (b.data i)
    have hi : b.mask (b.data i) = false := by
      change (b.site (b.site.symm (.inl i))).isRight = false
      simp
    simp [clear,hi]
  funext j
  change clear b.mask x (b.work j) = 0
  simp [clear,b.marked]

variable [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

def port (y : Word J) : Op (Word L) (Word I) := wire fun x => b.split.symm (x,y)

omit [DecidableEq J] [DecidableEq L] in
theorem at_port {A : Type} (y : Word J) (V : Op (Word I) A) (z : Word L) (x : A) :
    (b.port y * V) z x = if (b.split z).2 = y then V (b.split z).1 x else 0 := by
  by_cases h : (b.split z).2 = y
  · simp [port,wire,Matrix.mul_apply,Equiv.eq_symm_apply,Prod.ext_iff,h]
  simp [port,wire,Matrix.mul_apply,Equiv.eq_symm_apply,Prod.ext_iff,h]

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem entry (y : Word J) (z : Word L) (x : Word I) :
    b.port y z x = if b.split z = (x,y) then 1 else 0 := by
  simp [port,wire,Equiv.eq_symm_apply]

omit [DecidableEq I] [DecidableEq J] in
theorem reset (r : Report b.mask) (y : Word J) :
    resetK b.mask r * b.port y =
      if y = b.answer r then b.port 0 else 0 := by
  ext z x
  rw [port,wire_mul_entry]
  have h : project b.mask (b.split.symm (x,y)) = r ↔ y = b.answer r := by
    rw [← b.faithful.eq_iff,b.measured_word,Equiv.apply_symm_apply]
  simp only [resetK,record,of_apply,h]
  split
  · have e := b.cleared (b.split.symm (x,y))
    rw [Equiv.apply_symm_apply] at e
    rw [b.entry,← e]
    simp only [b.split.injective.eq_iff,wire,of_apply]
  · rfl

omit [DecidableEq J] [DecidableEq L] in
theorem readout (r : Report b.mask) :
    readK b.mask r = b.port (b.answer r) * (b.port (b.answer r))ᴴ := by
  ext y x
  have h : project b.mask x = r ↔ (b.split x).2 = b.answer r := by
    rw [← b.faithful.eq_iff,b.measured_word]
  simp only [readK,record,of_apply,h,wire,id_eq,Matrix.mul_apply,conjTranspose_apply,
    b.entry,Prod.ext_iff]
  by_cases e : (b.split x).2 = b.answer r
  · by_cases g : (b.split y).2 = b.answer r
    · by_cases hxy : y = x
      · subst y; simp [e]
      have j : (b.split y).1 ≠ (b.split x).1 :=
        fun w => hxy (b.split.injective (Prod.ext w (g.trans e.symm)))
      simp [e,g,hxy,j]
    have u : y ≠ x := fun j => g (j.symm ▸ e)
    simp [e,g,u]
  simp [e]

def left (q : Error L) : Error I := ((b.split q.1).1,(b.split q.2).1)
def right (q : Error L) : Error J := ((b.split q.1).2,(b.split q.2).2)

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem pair_split (x y : Word L) : pair x y =
    pair (b.split x).1 (b.split y).1 + pair (b.split x).2 (b.split y).2 := by
  rw [pair,← Equiv.sum_comp b.site.symm,Fintype.sum_sum_type]
  rfl

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem weights (q : Error L) : wt (b.left q) + wt (b.right q) ≤ 2*wt q := by
  rw [two_mul]
  exact Nat.add_le_add (wt_restrict b.data q) (wt_restrict b.work q)

def embed (U : Mat (Word I × Word J)) : Mat (Word L) :=
  wire b.split.symm * U * wire b.split

omit [DecidableEq L] in
theorem port_eq (y : Word J) :
    b.port y = wire b.split.symm * attach (Word I) y := by
  rw [attach,wire_mul]
  rfl

theorem separate (q : Error L) :
    pauli q * wire b.split.symm =
      wire b.split.symm * (pauli (b.left q) ⊗ₖ pauli (b.right q)) := by
  ext z ⟨x,y⟩
  rw [wire_mul_entry,wire_left,Equiv.symm_symm,kronecker_apply]
  have e (t : Word I × Word J) (v : Word L) :
      b.split.symm t = v ↔ t = b.split v := b.split.symm_apply_eq
  have j : b.split (z + q.1) =
      ((b.split z).1 + (b.split q.1).1,(b.split z).2 + (b.split q.1).2) := rfl
  simp only [pauli,of_apply,e,j,b.pair_split _ (b.split.symm _),Equiv.apply_symm_apply,
    Prod.mk.injEq,left,right,sgn_add]
  split_ifs <;> simp_all

omit [DecidableEq J] in
theorem translate (q : Error L) (y : Word J) :
    pauli q * b.port y = sgn (pair (b.right q).2 y) •
      (b.port (y + (b.right q).1) * pauli (b.left q)) := by
  ext z x
  rw [pauli_apply,b.entry,b.pair_split,Matrix.smul_apply,smul_eq_mul,b.at_port]
  have j : b.split (z + q.1) =
      ((b.split z).1 + (b.split q.1).1,(b.split z).2 + (b.split q.1).2) := rfl
  have e : (b.split z).2 + (b.split q.1).2 = y ↔ (b.split z).2 = y + (b.split q.1).2 := by
    constructor
    · intro h; rw [← h,add_twice]
    · intro h; rw [h,add_twice]
  simp only [j,Prod.mk.injEq]
  by_cases a : (b.split z).2 + (b.split q.1).2 = y
  · by_cases v : (b.split z).1 + (b.split q.1).1 = x
    · simp [sgn_add,left,right,pauli,e.mp a,v,mul_comm,add_twice]
    simp [left,right,pauli,e.mp a,v,Ne.symm v]
  simp [right,a,mt e.mpr a]

theorem effect (U : Mat (Word I × Word J)) (q : Error L) (z : Word J) :
    (b.port z)ᴴ * (pauli q * (b.embed U * b.port 0)) =
      probe U (b.left q) (b.right q) z := by
  rw [b.port_eq,b.port_eq,embed,Matrix.mul_assoc,← Matrix.mul_assoc (wire b.split),
    wire_inv,Matrix.one_mul,Matrix.mul_assoc,← Matrix.mul_assoc (pauli q),
    b.separate,conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (wire b.split.symm)ᴴ,wire_isometry b.split.symm.injective,Matrix.one_mul]
  rfl

def shadow {I' J' : Type} [Fintype I'] [DecidableEq I'] [Fintype J'] (c : Ports L I' J')
    (P : Op (Word I') (Word I) → Prop) (T : Mat (Word L)) :=
  ∀ y, ∃ (z : Word J') (V : Op (Word I') (Word I)) (a : ℂ), P V ∧
    T * b.port y = a • (c.port z * V)

def sector (U : Mat (Word I × Word J)) (s : Word J) (r : ℕ) (V : Mat (Word I)) :=
  ∃ p q, wt p + wt q ≤ r ∧ V = probe U p q s

theorem collapse (U : Mat (Word I × Word J)) (z : Word J) {r : ℕ}
    {T : Mat (Word L)} (h : measured b.mask b.mask (b.embed U) b.answer z r T) :
    b.shadow b (sector U z (2*r)) T := by
  obtain ⟨v,u,q,rfl,hq,rfl⟩ := h
  intro y
  refine ⟨b.answer u,probe U (b.left q) (b.right q) (b.answer u),
    if y = b.answer v then 1 else 0,⟨_,_,(b.weights q).trans (Nat.mul_le_mul_left _ hq),rfl⟩,?_⟩
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,b.reset]
  split
  · rw [one_smul,b.readout,Matrix.mul_assoc,b.effect]
  · simp

omit [Fintype E] [DecidableEq E] in
theorem change_cloud {A B : Type} {f g : Op B A → Prop}
    (h : ∀ U, f U → g U) : cloud D E f ≤ cloud D E g :=
  Submodule.span_mono fun _ ⟨V,W,hv,e⟩ => ⟨V,W,h V hv,e⟩

theorem run_probe (U : Mat (Word I × Word J)) {l : List (Slice L)} {G : Hardware L}
    (ok : legal G l) (target : eval l = b.embed U) (noise : Program.Noise L E p)
    (h : Past L) (z : Word J) (a : ((sample b.mask l b.mask b.answer).execute noise h).priv z) :
    ((sample b.mask l b.mask b.answer).execute noise h).K z a ∈
      cloud E E (b.shadow b (sector U z (2*(p + charge l.length p p)))) := by
  have j := sampled b.mask b.mask b.answer ok noise h z a
  rw [target] at j
  exact change_cloud (fun _ hv => b.collapse U z hv) j

omit [DecidableEq J] in
theorem through {W T : Mat (Word L)} {A B : Mat (Word I) → Prop}
    (h : b.shadow b A W) (k : b.shadow b B T) {C : Mat (Word I) → Prop}
    (f : ∀ U, A U → ∀ V, B V → C (V*U)) :
    b.shadow b C (T*W) := by
  intro y
  obtain ⟨z,U,t,hu,e⟩ := h y
  obtain ⟨u,V,s,hv,j⟩ := k z
  refine ⟨u,V*U,t*s,f U hu V hv,?_⟩
  rw [Matrix.mul_assoc,e,Matrix.mul_smul,← Matrix.mul_assoc,j,Matrix.smul_mul,smul_smul,Matrix.mul_assoc]

omit [DecidableEq J] in
theorem command (e : Error I) (W : Mat (Word L))
    (ok : ∀ y, W * b.port y = b.port y * pauli e)
    {r : ℕ} {T : Mat (Word L)} (h : near W r T) :
    b.shadow b (near (pauli e) r) T := by
  obtain ⟨q,hq,rfl⟩ := h
  intro y
  refine ⟨y+(b.right q).1,pauli (b.left q) * pauli e,sgn (pair (b.right q).2 y),⟨b.left q,(wt_restrict b.data q).trans hq,rfl⟩,?_⟩
  rw [Matrix.mul_assoc,ok,← Matrix.mul_assoc,b.translate,Matrix.smul_mul,Matrix.mul_assoc]

abbrev boundary {A : Type} [Fintype A] [DecidableEq A] (c : CSS I A)
    (E : Type) [Fintype E] [DecidableEq E] : Boundary (Word L × E) A where
  Site := I
  Label := A
  Work := Word J × E
  code := c
  split := (b.split.prodCongr (Equiv.refl E)).trans (Equiv.prodAssoc _ _ _)
  U := 1
  iso := by
    let d := (inferInstance : DecidableEq A)
    intro e
    have he : e = d := Subsingleton.elim _ _
    subst e
    simp [d]

variable {A B I' J' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']

omit [DecidableEq L] in
theorem column (c : CSS I A) {w : ℕ} (s : c.Active w) (y : Word J) (e : E) :
    fibre ((b.boundary c E).chart w) (s,y,e) =
      ket (b.port y * fibre (c.embedding w) s) e := by
  rw [Boundary.column]
  ext ⟨x,a⟩ z
  rw [wire_left,Equiv.symm_symm]
  change (if ((b.split x).2,a) = (y,e) then
    (fibre (c.embedding w) s * (1 : Mat A)) (b.split x).1 z else 0) = _
  rw [Matrix.mul_one]
  by_cases h : a = e <;> simp [ket,h,b.at_port]

/-- The ancillary input is a free coordinate of the boundary, so this
also handles a purification of arbitrarily entangled unused work. -/
theorem coherent (b' : Ports L I' J') (c : CSS I A) (d : CSS I' B)
    {w r : ℕ} (dist : d.Corrects r) (V : Op B A) {P : Op (Word I') (Word I) → Prop}
    {K : Mat (Word L × E)} (h : K ∈ cloud E E (b.shadow b' P))
    (ok : ∀ T, P T → ∀ p, wt p ≤ w →
      ∃ q : Error I', wt q ≤ r ∧ ∃ a : ℂ, T * (pauli p * c.encode) =
        a • (pauli q * d.encode * V)) :
    Termwise ((b.boundary c E).chart w) ((b'.boundary d E).chart r) V K := by
  rintro ⟨s,y,e⟩
  rw [fibre_mul,b.column c s y e,c.column]
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨U,W,t,rfl⟩ := h
    obtain ⟨z,T,k,ht,j⟩ := t y
    obtain ⟨q,hq,a,l⟩ := ok T ht _ s.property
    obtain ⟨v,hv⟩ := d.translates dist hq
    rw [tensor_ket,← Matrix.mul_assoc U,j,Matrix.smul_mul,Matrix.mul_assoc,
      l,hv,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc]
    apply Submodule.sum_mem
    intro u _
    apply Submodule.smul_mem
    have into : fibre ((b'.boundary d E).chart r) (d.label hq,z,u) * V ∈
        Submodule.span ℂ (Set.range fun i => fibre ((b'.boundary d E).chart r) i * V) :=
      Submodule.subset_span ⟨(d.label hq,z,u),rfl⟩
    rw [b'.column d (d.label hq) z u] at into
    have ks (W : Op (Word L) A) (t : ℂ) : ket (t • W) u = t • ket W u := by
      ext; simp [ket,mul_ite]
    rw [ks,ks,ks,ket_mul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ into))
  | zero => simp
  | add _ _ _ _ x y => rw [Matrix.add_mul]; exact Submodule.add_mem _ x y
  | smul _ _ _ x => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ x

end Ports

/-- Interface to scheduling. Every field is a list of real layers
with an identity on unencoded binary basis vectors. -/
structure Schedule {L J A : Type} [DecidableEq L] [Fintype L] [Fintype J] [DecidableEq J]
    (b : Ports L I J) (G : Hardware L) {c : CSS I A} (M : Checks c J J) (d : ℕ) where
  first : List (Slice L)
  second : List (Slice L)
  correct : Error I → List (Slice L)
  leg₁ : legal G first
  leg₂ : legal G second
  leg₃ : ∀ e, legal G (correct e)
  cost₁ : first.length ≤ d
  cost₂ : second.length ≤ d
  cost₃ : ∀ e, (correct e).length ≤ d
  bit : eval first = b.embed (shear M.bit)
  phase : eval second = b.embed (ancillaX M.phase)
  paulis : ∀ e y, eval (correct e) * b.port y = b.port y * pauli e

namespace Schedule

variable {A L J : Type} [Fintype L] [Fintype J] [DecidableEq L] [DecidableEq J]
  {b : Ports L I J} {graph : Hardware L} {c : CSS I A} {M : Checks c J J} {d : ℕ}
  (u : Schedule b graph M d) (ax az : Word J → Word I)

def circuit : Program L Unit :=
  (sample b.mask u.first b.mask b.answer).bind fun s =>
    (sample b.mask u.second b.mask b.answer).bind fun t =>
      run (u.correct (ax s,az t))

theorem valid : (u.circuit ax az).Every (Layer.physical .cliffordT graph) :=
  Program.every_bind (sample_legal _ _ _ u.leg₁) fun _ =>
    Program.every_bind (sample_legal _ _ _ u.leg₂) fun _ => allowed (u.leg₃ _)

theorem depth : (u.circuit ax az).depth ≤ 3*d+4 := by
  unfold circuit
  have a := sample_time (l:=u.first) b.mask b.mask b.answer
  have g := sample_time (l:=u.second) b.mask b.mask b.answer
  apply le_trans (Program.depth_bind _ (a:=d+2+d) ?_)
  · have := u.cost₁; omega
  intro j
  apply le_trans (Program.depth_bind _ (a:=d) ?_)
  · have := u.cost₂; omega
  intro k
  rw [duration]
  exact u.cost₃ _

def allowance (d p : ℕ) := 4*(p+charge d p p) + charge d p 0

theorem linear (d p : ℕ) : allowance d p = allowance d 1 * p := by
  unfold allowance charge
  ring

def expanded (M : Checks c J J) (ax az : Word J → Word I) (q : ℕ)
    (s : Word J × Word J) (T : Mat (Word I)) :=
  ∃ f : RecoveryFault I J J, f.charge ≤ q ∧ T = f.actual M ax az s

theorem paths (noise : Program.Noise L E p) (h : Past L)
    (a : ((u.circuit ax az).execute noise h).priv ()) :
    ∃ s, ((u.circuit ax az).execute noise h).K () a ∈
      cloud E E (b.shadow b (expanded M ax az (allowance d p) s)) := by
  unfold circuit at *
  obtain ⟨s,j,f,i,e⟩ := Program.bind_path
    (sample b.mask u.first b.mask b.answer)
    (fun s => (sample b.mask u.second b.mask b.answer).bind fun t =>
      run (u.correct (ax s,az t))) noise h () a
  obtain ⟨t,r,g,k,l⟩ := Program.bind_path (sample b.mask u.second b.mask b.answer)
    (fun t => run (u.correct (ax s,az t))) noise j () i
  refine ⟨(s,t),?_⟩
  rw [e,l,Matrix.mul_assoc]
  let z := 2*(p + charge u.first.length p p)
  let x := 2*(p + charge u.second.length p p)
  let q (T : Mat (Word I)) := ∃ U V, Ports.sector (shear M.bit) s z U ∧
    Ports.sector (ancillaX M.phase) t x V ∧ T = V*U
  have both : ((sample b.mask u.second b.mask b.answer).execute noise j).K t g *
      ((sample b.mask u.first b.mask b.answer).execute noise h).K s f ∈
      cloud E E (b.shadow b q) := by
    apply cloud_pair (b.run_probe _ u.leg₂ u.phase noise j t g)
      (b.run_probe _ u.leg₁ u.bit noise h s f)
    exact fun _ h₁ _ h₂ W => cloud_in (b.through h₁ h₂
      (C:=q) (fun U a V b => ⟨U,V,a,b,rfl⟩)) W
  apply cloud_pair (whole _ (u.leg₃ (ax s,az t)) noise r k) both
  intro X hx Y hy W
  apply cloud_in
  apply b.through hx (b.command _ _ (u.paulis _) hy)
  rintro _ ⟨_,_,⟨e₁,n₁,h₁,rfl⟩,⟨e₂,n₂,h₂,rfl⟩,rfl⟩ _ ⟨e₃,h₃,rfl⟩
  refine ⟨⟨e₁,n₁,e₂,n₂,e₃⟩,?_,Matrix.mul_assoc _ _ _⟩
  have f₁ := cost_mono (p:=p) (w:=p) u.cost₁
  have f₂ := cost_mono (p:=p) (w:=p) u.cost₂
  have f₃ := cost_mono (p:=p) (w:=0) (u.cost₃ (ax s,az t))
  unfold z at h₁
  unfold x at h₂
  simp only [allowance,RecoveryFault.charge]
  omega

variable [Fintype A] [DecidableEq A] {ax az} {bad radius U X Y deg w r : ℕ}

def scale (d U deg : ℕ) := (1+U*(1+deg))*allowance d 1

/-- The installed physical recovery, with no hypothesis on a fault
expansion of the circuit. Every noise choice is made at the real past.
Only the per-slot bound and the numerical promises of R2 enter. -/
theorem recovery (hx : Check.Reliable M.bit ax bad radius U X Y)
    (hz : Check.Reliable M.phase az bad radius U X Y)
    (spread : Check.Spread M.phase deg) (dist : c.Corrects r)
    (hm : (1+deg)*allowance d p ≤ bad)
    (hs : w + U*((1+deg)*allowance d p) ≤ radius)
    (hc : (1+2*X)*w + (Y+U)*((1+deg)*allowance d p) ≤ 2*r)
    (exit : scale d U deg * p ≤ r)
    (noise : Program.Noise L E p) (h : Past L)
    (a : ((u.circuit ax az).execute noise h).priv ()) :
    Termwise ((b.boundary c E).chart w) ((b.boundary c E).chart (scale d U deg * p))
      (1 : Mat A) (((u.circuit ax az).execute noise h).K () a) := by
  obtain ⟨s,mem⟩ := u.paths ax az noise h a
  apply b.coherent b c c (dist.mono exit) _ mem
  rintro _ ⟨f,hf,rfl⟩ e he
  have j := Nat.mul_le_mul_left (1+deg) hf
  obtain ⟨q,k,t,hq⟩ := f.fresh_exit M hx hz spread dist e s (j.trans hm)
    ((Nat.add_le_add he (Nat.mul_le_mul_left _ j)).trans hs)
    ((Nat.add_le_add (Nat.mul_le_mul_left _ he) (Nat.mul_le_mul_left _ j)).trans hc)
  refine ⟨q,k.trans ?_,t,by rw [Matrix.mul_one,hq]⟩
  rw [scale,mul_assoc,← linear]
  exact Nat.mul_le_mul_left _ hf

end Schedule

/-! ## Bounded-depth scheduling on the installation graph -/

def realizes (G : Hardware I) (d : ℕ) (U : Mat (Word I)) : Prop :=
  ∃ l : List (Slice I), legal G l ∧ l.length ≤ d ∧ eval l = U

theorem serial (l r : List (Slice I)) : eval (l++r) = eval r * eval l := by
  induction l with
  | nil => simp [eval]
  | cons a l ih => simp [eval,ih,Matrix.mul_assoc]

namespace realizes
variable {a d : ℕ} {V U : Mat (Word I)}

theorem relax (h : realizes G a U) (le : a ≤ d) : realizes G d U := by
  obtain ⟨l,h,j,e⟩ := h
  exact ⟨l,h,j.trans le,e⟩

theorem id (G : Hardware I) : realizes G 0 1 := ⟨[],by simp [legal],le_rfl,rfl⟩

theorem mul (h : realizes G a U) (k : realizes G d V) : realizes G (a+d) (U*V) := by
  obtain ⟨l,hl,u,rfl⟩ := h
  obtain ⟨r,hr,v,rfl⟩ := k
  refine ⟨r++l,?_,by rw [List.length_append,add_comm]; exact Nat.add_le_add u v,serial r l⟩
  intro g hg
  exact (List.mem_append.mp hg).elim (hr g) (hl g)

theorem pow (h : realizes G a U) (n : ℕ) : realizes G (n*a) (U^n) := by
  induction n with
  | zero => simpa using id G
  | succ n ih => rw [Nat.succ_mul,pow_succ]; exact ih.mul h

theorem singleton (G : Hardware I) (l : List I) (no : l.Nodup)
    (g : I → Gate I) (pos : ∀ i, (g i).onSites = {i})
    (ok : ∀ i, (g i).allowed .cliffordT true) :
    realizes G 1 (gatesOp (l.map g)) := by
  have d : (l.map g).Pairwise fun u v => Disjoint u.onSites v.onSites :=
    List.pairwise_map.mpr (no.imp fun {i j} ne => by simp [pos,ne])
  refine ⟨[⟨_,d⟩],?_,le_rfl,by simp [eval]⟩
  intro s hs
  obtain rfl := List.mem_singleton.mp hs
  intro u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  exact ⟨ok i,by simp [Gate.local,pos]⟩

open Grouped

theorem had (G : Hardware I) (S : Finset I) : realizes G 1 (H S) := by
  have e (l : List I) (hl : l.Nodup) : gatesOp (l.map Gate.had) = H l.toFinset := by
    induction l with
    | nil => simp [gatesOp]
    | cons i l ih =>
      obtain ⟨u,v⟩ := List.nodup_cons.mp hl
      rw [List.map_cons,gatesOp,ih v,List.toFinset_cons,H_insert (by simpa using u)]
      rfl
  simpa only [e S.toList S.nodup_toList,Finset.toList_toFinset] using
    singleton G S.toList S.nodup_toList Gate.had (fun _ => rfl) (fun _ => trivial)

theorem all (G : Hardware I) : realizes G 1 (fourier I) := by
  rw [← H_all]
  exact had G _

theorem lamps (G : Hardware I) (S : Finset I) :
    realizes G 4 (diagonal fun x => sgn (∑ i ∈ S, x i)) := by
  let T := Gate.rot (I:=I) 3
  have e (l : List I) (hl : l.Nodup) :
      ∃ f : Word I → ℂ, gatesOp (l.map T) = diagonal f ∧
        ∀ x, f x ^ 4 = sgn (∑ i ∈ l.toFinset, x i) := by
    induction l with
    | nil => exact ⟨fun _ => 1,by simp [gatesOp],by simp⟩
    | cons i l ih =>
      obtain ⟨u,v⟩ := List.nodup_cons.mp hl
      obtain ⟨f,h,k⟩ := ih v
      refine ⟨f * (fun x => if x i = 0 then 1 else omegaPhase 3),?_,?_⟩
      · rw [List.map_cons,gatesOp,h]
        exact diagonal_mul_diagonal _ _
      intro x
      rw [Pi.mul_apply,mul_pow,k,List.toFinset_cons,Finset.sum_insert (by simpa using u),
        sgn_add,mul_comm]
      have v : omegaPhase 3 ^ 4 = omegaPhase 1 := by
        rw [show 4 = 2*2 from rfl,pow_mul,lower 2,lower 1]
      rcases (show ∀ c : Bit, c = 0 ∨ c = 1 by decide) (x i) with a | a
      · simp [a]
      · simp [a,v,← sign_bit]
  obtain ⟨f,h,k⟩ := e S.toList S.nodup_toList
  have g := (singleton G S.toList S.nodup_toList T (fun _ => rfl) (fun _ => Or.inl rfl)).pow 4
  rw [h,diagonal_pow] at g
  have j : f^4 = (fun x => sgn (∑ i ∈ S, x i)) := funext fun x => by simpa using k x
  rwa [j] at g

theorem z (G : Hardware I) (v : Word I) : realizes G 4 (pauli (0,v)) := by
  let S := Finset.univ.filter fun i => v i ≠ 0
  have j (x : Word I) : pair v x = ∑ i ∈ S, x i := by
    unfold S pair
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by
      rcases (show ∀ c : Bit, c = 0 ∨ c = 1 by decide) (v i) with a | a <;> simp [a]
  have e : pauli (0,v) = (diagonal fun x => sgn (∑ i ∈ S, x i)) := by
    ext x y
    by_cases h : x = y
    · subst x; simp [pauli,j]
    simp [pauli,Ne.symm h,h]
  rw [e]
  exact lamps G S

theorem paulis (G : Hardware I) (p : Error I) : realizes G 10 (pauli p) := by
  have e : fourier I * pauli (0,p.1) * fourier I * pauli (0,p.2) = pauli p := by
    rw [fourier_pauli]
    simp [Matrix.mul_assoc,fourier_sq,pauli_mul]
  rw [← e]
  exact (((all G).mul (z G p.1)).mul (all G)).mul (z G p.2)

end realizes

/-- Finite incidence scheduling, also applicable to sign terms with
more than two sites. The permitted graph is specified independently. -/
theorem color {U L : Type} [DecidableEq L] (s : Finset U) (foot : U → Finset L)
    {D k : ℕ} (arity : ∀ i ∈ s, (foot i).card ≤ k)
    (degree : ∀ v, (s.filter fun i => v ∈ foot i).card ≤ D) :
    ∃ a : U → Fin (k*D+1), ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = a j → Disjoint (foot i) (foot j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i s ne ih =>
    have small (v) : (s.filter fun i => v ∈ foot i).card ≤ D :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert i s))).trans (degree v)
    obtain ⟨a,h⟩ := ih (fun j hj => arity _ (Finset.mem_insert_of_mem hj)) small
    let hit := (foot i).biUnion fun v => s.filter fun j => v ∈ foot j
    have size : (hit.image a).card ≤ k*D := by
      refine Finset.card_image_le.trans (Finset.card_biUnion_le.trans ?_)
      apply le_trans (Finset.sum_le_sum (fun v (_ : v ∈ foot i) => small v))
      simpa using Nat.mul_le_mul_right D (arity i (Finset.mem_insert_self _ _))
    obtain ⟨c,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (hit.image a).card < (Finset.univ : Finset (Fin (k*D+1))).card by simp; omega)
    have safe (j) (hj : j ∈ s) (e : a j = c) : Disjoint (foot i) (foot j) :=
      Finset.disjoint_left.mpr fun v u w => hc.2 (Finset.mem_image.mpr
        ⟨j,Finset.mem_biUnion.mpr ⟨v,u,Finset.mem_filter.mpr ⟨hj,w⟩⟩,e⟩)
    refine ⟨Function.update a i c,?_⟩
    intro x hx y hy n e
    rcases Finset.mem_insert.mp hx with rfl | p <;> rcases Finset.mem_insert.mp hy with rfl | q
    · contradiction
    · exact safe y q (by simpa [n.symm] using e.symm)
    · exact (safe x p (by simpa [n] using e)).symm
    · have xi : x ≠ i := fun j => ne (j ▸ p)
      have yi : y ≠ i := fun j => ne (j ▸ q)
      exact h x p y q n (by simpa [xi,yi] using e)

/-- A batch of additions in any additive representation can be paid
one layer per color. The dimension of the representation plays no role. -/
theorem batch {U A : Type} [AddCommMonoid A] {D k : ℕ} (G : Hardware I)
    (s : Finset U) (g : U → Gate I) (a : U → A) (f : A → Mat (Word I))
    (zero : f 0 = 1) (add : ∀ x y, f (x+y) = f x * f y)
    (acts : ∀ i ∈ s, (g i).op = f (a i))
    (ok : ∀ i ∈ s, (g i).allowed .cliffordT true ∧ (g i).local G)
    (arity : ∀ i ∈ s, (g i).onSites.card ≤ k)
    (degree : ∀ v, (s.filter fun i => v ∈ (g i).onSites).card ≤ D) :
    realizes G (k*D+1) (f (∑ i ∈ s, a i)) := by
  classical
  obtain ⟨c,hc⟩ := color s (fun i => (g i).onSites) arity degree
  let part (j) := s.filter fun i => c i = j
  have action (l : List U) (sub : ∀ i ∈ l, i ∈ s) (nd : l.Nodup) :
      gatesOp (l.map g) = f (∑ i ∈ l.toFinset, a i) := by
    induction l with
    | nil => simp [gatesOp,zero]
    | cons i l ih =>
      obtain ⟨u,v⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,gatesOp,ih (fun z hz => sub z (by simp [hz])) v,
        acts _ (sub i (by simp)),List.toFinset_cons,Finset.sum_insert (by simpa using u),
        add_comm,add]
  have one (j) : realizes G 1 (f (∑ i ∈ part j, a i)) := by
    let l := (part j).toList
    have p (i) (e : i ∈ l) : i ∈ s ∧ c i = j := by simpa [l,part] using e
    have n : l.Nodup := Finset.nodup_toList _
    have d : (l.map g).Pairwise (fun u v => Disjoint u.onSites v.onSites) := by
      rw [List.pairwise_map]
      exact n.imp_of_mem (fun {x y} hx hy ne =>
        hc x (p x hx).1 y (p y hy).1 ne ((p x hx).2.trans (p y hy).2.symm))
    refine ⟨[⟨_,d⟩],?_,le_rfl,?_⟩
    · intro b hb
      obtain rfl := List.mem_singleton.mp hb
      intro u hu
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
      exact ok _ (p i hi).1
    simpa [eval,l] using action l (fun i hi => (p i hi).1) n
  have all (r : Finset (Fin (k*D+1))) :
      realizes G r.card (f (∑ j ∈ r, ∑ i ∈ part j, a i)) := by
    induction r using Finset.induction_on with
    | empty => simpa [zero] using realizes.id G
    | @insert i r ne ih =>
      rw [Finset.sum_insert ne,Finset.card_insert_of_notMem ne,add_comm,add]
      exact (one i).mul ih
  simpa [part,Finset.sum_fiberwise] using all Finset.univ

/-- Uniform row and column bounds are tested on the very same bit
matrix that is implemented. -/
def contacts {J : Type} [Fintype J] (M : Check I J) : Finset (I × J) :=
  Finset.univ.filter fun a => M (Pi.single a.1 1) a.2 ≠ 0

variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]

def term (a : I × J) (x : Word I) : Word J := Pi.single a.2 (x a.1)

omit [Fintype I] in
theorem coeff (M : Check I J) (i : I) (j : J) :
    Check.trans M (Pi.single j 1) i = M (Pi.single i 1) j := by
  change pair (Pi.single j 1) _ = _
  rw [pair_comm,pair_single]

theorem weight_point (i : J) : weight (Pi.single i 1) = 1 := by
  have h : (Finset.univ.filter fun j => (Pi.single i 1 : Word J) j ≠ 0) = {i} := by
    ext j
    by_cases e : j = i <;> simp [e]
  rw [weight,h,Finset.card_singleton]

theorem total (M : Check I J) : (∑ i ∈ contacts M, term i) = (M : Word I → Word J) := by
  funext x j
  have h : pair (Check.trans M (Pi.single j 1)) x = M x j := by
    rw [Check.paired,pair_comm,pair_single]
  rw [← h,pair,contacts,Finset.sum_filter,Finset.sum_apply,Finset.sum_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · rw [coeff]
    have e : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
    rcases e (M (Pi.single i 1) j) with u | u <;> simp [u,term]
  · intro y _ ne
    split <;> simp [term,ne.symm]
  simp

namespace Ports

variable (b : Ports L I J)

omit [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem apart (i : I) (j : J) : b.data i ≠ b.work j :=
  fun h => Sum.inl_ne_inr (b.site.symm.injective h)

def link (a : I × J) : Gate L := .cx (b.data a.1) (b.work a.2) (b.apart _ _)

def covered (graph : Hardware L) (M : Check I J) :=
  ∀ i j, M (Pi.single i 1) j ≠ 0 → graph.adj (b.data i) (b.work j) = true

omit [Fintype L] in
theorem incidence {D : ℕ} (M : Check I J) (cols : Check.Spread M D)
    (rows : Check.Spread (Check.trans M) D) (v : L) :
    ((contacts M).filter fun i => v ∈ (b.link i).onSites).card ≤ D := by
  obtain ⟨i,rfl⟩ := b.site.symm.surjective v
  cases i with
  | inl i =>
    change ((contacts M).filter fun a => b.data i ∈ (b.link a).onSites).card ≤ D
    have e := cols (Pi.single i 1)
    rw [weight_point,mul_one] at e
    refine le_trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_) e
    · rintro ⟨x,y⟩ h
      simp [contacts,link,Gate.onSites,b.apart] at h
      simpa [h.2] using h.1
    · rintro ⟨x,y⟩ h ⟨z,t⟩ k j
      simp [contacts,link,Gate.onSites,b.apart] at h k
      exact Prod.ext (h.2.symm.trans k.2) j
  | inr i =>
    change ((contacts M).filter fun a => b.work i ∈ (b.link a).onSites).card ≤ D
    have e := rows (Pi.single i 1)
    rw [weight_point,mul_one] at e
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) e
    · rintro ⟨x,y⟩ h
      simp [contacts,link,Gate.onSites,Ne.symm (b.apart _ _)] at h
      simpa [coeff,h.2] using h.1
    · rintro ⟨x,y⟩ h ⟨z,t⟩ k j
      simp [contacts,link,Gate.onSites,Ne.symm (b.apart _ _)] at h k
      exact Prod.ext j (h.2.symm.trans k.2)

omit [DecidableEq L] in
theorem at_embed (U : Mat (Word I × Word J)) (y x : Word L) :
    b.embed U y x = U (b.split y) (b.split x) := by
  rw [embed,wire_mul_entry,wire_left,Equiv.symm_symm]

omit [DecidableEq L] in
theorem embed_one : b.embed 1 = 1 := by
  ext x y
  simp [b.at_embed,Matrix.one_apply]

theorem product (U V : Mat (Word I × Word J)) :
    b.embed (U*V) = b.embed U * b.embed V := by
  ext x y
  rw [b.at_embed,Matrix.mul_apply,Matrix.mul_apply,
    ← Equiv.sum_comp b.split (fun z => U (b.split x) z * V z (b.split y))]
  simp only [b.at_embed]

theorem each (a : I × J) : (b.link a).op = b.embed (shear (term a)) := by
  have e (x : Word L) :
      b.split (controller (b.work a.2) (fun y => y (b.data a.1)) x) =
        addPair (term a) (b.split x) := by
    apply Prod.ext
    · funext i
      change x (b.data i) + (Pi.single (b.work a.2) (x (b.data a.1)) : Word L) (b.data i) = x (b.data i)
      simp [b.apart]
    funext j
    change x (b.work j) + (Pi.single (b.work a.2) (x (b.data a.1)) : Word L) (b.work j) =
      x (b.work j) + (Pi.single a.2 (x (b.data a.1)) : Word J) j
    simp [Pi.single_apply]
  ext y x
  rw [b.at_embed,link,Gate.op,shear]
  simp only [wire,of_apply,← e,b.split.injective.eq_iff]

theorem network {G : Hardware L} {D : ℕ} {M : Check I J}
    (allowed : b.covered G M) (cols : Check.Spread M D) (rows : Check.Spread (Check.trans M) D) :
    realizes G (2*D+1) (b.embed (shear M)) := by
  rw [← total M]
  refine batch G (contacts M) b.link term (fun r => b.embed (shear r)) ?_ ?_
    (fun a _ => b.each a) ?_ ?_ (b.incidence M cols rows)
  · have j : shear (0 : Word I → Word J) = 1 := by
      ext ⟨x,y⟩ ⟨i,j⟩
      simp [shear,wire,addPair,Matrix.one_apply]
    rw [j,b.embed_one]
  · intro f g
    rw [← b.product]
    congr 1
    rw [shear,shear,shear,wire_mul]
    congr 1
    funext x
    simp [addPair,add_comm,add_left_comm]
  · rintro ⟨i,j⟩ h
    have e := allowed i j (Finset.mem_filter.mp h).2
    exact ⟨trivial,by
      simp [Gate.local,link,Gate.onSites,e,G.symm (b.work j) (b.data i)]⟩
  · intro a _
    simp [link,Gate.onSites,b.apart]

open Grouped

theorem fourier_data (G : Hardware L) :
    realizes G 1 (b.embed (fourier I ⊗ₖ (1 : Mat (Word J)))) := by
  let S := Finset.univ.map b.data
  have a (y x : Word L) : Agree S y x ↔ (b.split y).2 = (b.split x).2 := by
    constructor
    · intro h
      refine funext fun j => h (b.work j) ?_
      simp [S,b.apart]
    intro e i hi
    obtain ⟨r,rfl⟩ := b.site.symm.surjective i
    cases r with
    | inl i => exact (hi (Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩)).elim
    | inr j => exact congrFun e j
  have e : H S = b.embed (fourier I ⊗ₖ (1 : Mat (Word J))) := by
    ext y x
    rw [b.at_embed,kronecker_apply,← H_all,Matrix.one_apply]
    simp only [H,of_apply,a,show S.card = (Finset.univ : Finset I).card from Finset.card_map b.data,
      show (∑ j ∈ S, y j*x j) = ∑ i, (b.split y).1 i * (b.split x).1 i from
        Finset.sum_map _ _ _,mul_ite,mul_one,mul_zero]
    simp [Agree]
  rw [← e]
  exact realizes.had _ _

omit [DecidableEq J] in
theorem correct (G : Hardware L) (p : Error I) :
    ∃ l : List (Slice L), legal G l ∧ l.length ≤ 10 ∧ ∀ y,
      eval l * b.port y = b.port y * pauli p := by
  let q : Error L := (b.split.symm (p.1,0),b.split.symm (p.2,0))
  obtain ⟨l,h,j,k⟩ := realizes.paulis G q
  refine ⟨l,h,j,fun y => ?_⟩
  rw [k,b.translate]
  simp [left,right,q]

def window (D : ℕ) := 2*D+10

theorem schedule {G : Hardware L} {A : Type} {c : CSS I A} (M : Checks c J J)
    {D : ℕ} (x : b.covered G M.bit) (z : b.covered G M.phase)
    (xc : Check.Spread M.bit D) (xr : Check.Spread (Check.trans M.bit) D)
    (zc : Check.Spread M.phase D) (zr : Check.Spread (Check.trans M.phase) D) :
    Nonempty (Schedule b G M (window D)) := by
  obtain ⟨l,le,lc,lv⟩ := b.network x xc xr
  have f := b.fourier_data G
  have g := f.mul ((b.network z zc zr).mul f)
  rw [← b.product,← b.product,← ancillaX_eq] at g
  obtain ⟨r,re,rc,rv⟩ := g
  choose fix ok bound law using b.correct G
  refine ⟨⟨l,r,fix,le,re,ok,?_,?_,fun e => ?_,lv,rv,law⟩⟩
  · unfold window; omega
  · unfold window; omega
  · exact (bound e).trans (by unfold window; omega)

end Ports

/-- The graph includes every pair used by a gate, independent of the
recorded history, choice of logical operation or scheduling order. -/
def links {U : Type} (s : Finset U) (foot : U → Finset I) : Hardware I where
  adj i j := decide (i ≠ j ∧ ∃ a ∈ s, i ∈ foot a ∧ j ∈ foot a)
  simple i := by simp
  symm i j := by simp [ne_comm, and_comm]

theorem links_degree {U : Type} (s : Finset U) (foot : U → Finset I) {k D : ℕ}
    (arity : ∀ u ∈ s, (foot u).card ≤ k)
    (deg : ∀ i, (s.filter fun u => i ∈ foot u).card ≤ D) :
    (links s foot).bounded (D*k) := by
  intro i
  let t := s.filter fun u => i ∈ foot u
  have sub : (Finset.univ.filter fun j => (links s foot).adj i j) ⊆ t.biUnion foot := by
    intro j hj
    obtain ⟨_,a,ha,hi,hj'⟩ := (by simpa [links] using hj :
      i ≠ j ∧ ∃ a ∈ s, i ∈ foot a ∧ j ∈ foot a)
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hi⟩,hj'⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (fun u (h : u ∈ t) => arity u (Finset.mem_filter.mp h).1)).trans ?_
  simpa [t] using Nat.mul_le_mul_right k (deg i)

def overlay (G H : Hardware I) : Hardware I where
  adj i j := G.adj i j || H.adj i j
  simple i := by simp [G.simple,H.simple]
  symm i j := by rw [G.symm,H.symm]

theorem overlay_degree {G H : Hardware I} {r s : ℕ} (h : G.bounded r) (k : H.bounded s) :
    (overlay G H).bounded (r+s) := by
  intro i
  rw [show (Finset.univ.filter fun j => (overlay G H).adj i j) =
    (Finset.univ.filter fun j => G.adj i j) ∪ (Finset.univ.filter fun j => H.adj i j)
    by ext; simp [overlay]]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h i) (k i))

namespace Ports
variable (b : Ports L I J) {A B : Type} {c : CSS I A}

def fabric (M : Check I J) := links (contacts M) fun a => (b.link a).onSites

theorem fabric_degree {D : ℕ} (M : Check I J) (x : Check.Spread M D)
    (y : Check.Spread (Check.trans M) D) : (b.fabric M).bounded (D*2) := by
  apply links_degree _ _ _ (b.incidence M x y)
  intro a _
  simp [link,Gate.onSites,b.apart]

def patch (M : Checks c J J) := overlay (b.fabric M.bit) (b.fabric M.phase)

theorem patch_degree {D : ℕ} (M : Checks c J J)
    (xc : Check.Spread M.bit D) (xr : Check.Spread (Check.trans M.bit) D)
    (zc : Check.Spread M.phase D) (zr : Check.Spread (Check.trans M.phase) D) :
    (b.patch M).bounded (4*D) := by
  rw [show 4*D = D*2+D*2 by omega]
  exact overlay_degree (b.fabric_degree _ xc xr) (b.fabric_degree _ zc zr)

def includes (G H : Hardware L) := ∀ i j, H.adj i j → G.adj i j

theorem mount {D : ℕ} (M : Checks c J J) (G : Hardware L) (h : includes G (b.patch M))
    (xc : Check.Spread M.bit D) (xr : Check.Spread (Check.trans M.bit) D)
    (zc : Check.Spread M.phase D) (zr : Check.Spread (Check.trans M.phase) D) :
    Nonempty (Schedule b G M (window D)) := by
  have edge (N : Check I J) (i : I) (j : J) (ne : N (Pi.single i 1) j ≠ 0) :
      (b.fabric N).adj (b.data i) (b.work j) := by
    apply decide_eq_true
    exact ⟨b.apart _ _,(i,j),by simp [contacts,ne],by simp [link,Gate.onSites],
      by simp [link,Gate.onSites]⟩
  refine b.schedule M (fun i j v => h _ _ ?_) (fun i j v => h _ _ ?_) xc xr zc zr
  · simp [patch,overlay,edge M.bit i j v]
  · simp [patch,overlay,edge M.phase i j v]

/- Extend an entrance error by the identity on reset work. -/
omit [DecidableEq J] in
theorem entrance (q : Error I) :
    ∃ u : Error L, wt u ≤ wt q ∧ ∀ y, pauli u * b.port y = b.port y * pauli q := by
  let u : Error L := (b.split.symm (q.1,0),b.split.symm (q.2,0))
  have hl : b.left u = q := by simp [left,u]
  have hr : b.right u = 0 := by simp [right,u]
  refine ⟨u,?_,fun y => by rw [b.translate,hl,hr]; simp⟩
  unfold wt
  rw [← Finset.card_map b.data]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨i,rfl⟩ := b.site.symm.surjective v
  cases i with
  | inl i =>
    refine Finset.mem_map.mpr ⟨i,?_,rfl⟩
    rw [← hl]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
  | inr j =>
    have hh : j ∈ sites (b.right u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
    simp [hr,sites] at hh

variable {graph : Hardware L} {l : List (Slice L)} {w r : ℕ}

omit [DecidableEq J] in
/-- At this cut the work has just been reset. No assumption is made
about its state before reset or about its entanglement with memory. -/
theorem begin_column (ok : legal graph l) (noise : Program.Noise L E p)
    (h : Past L) (a : ((beginRun b.mask l).execute noise h).priv ())
    (T : Op (Word I) A) (y : Word J) {q : Error I} (hq : wt q ≤ w) :
    ((beginRun b.mask l).execute noise h).K () a *
      ((b.port y * (pauli q * T)) ⊗ₖ (1 : Mat E)) ∈
        cloud E E (near (eval l * (b.port 0 * T)) (charge l.length p (p+w))) := by
  revert a
  rw [beginRun,Program.execute]
  rintro ⟨t,⟨s,d⟩,k⟩
  change (((run l).execute noise (⟨eraseSlot b.mask,t⟩ :: h)).K () k *
    ((eraseSlot b.mask).actual (noise h (eraseSlot b.mask))).K t (s,d)) *
      ((b.port y * (pauli q * T)) ⊗ₖ (1 : Mat E)) ∈
        cloud E E (near (eval l * (b.port 0 * T)) (charge l.length p (p+w)))
  rw [Matrix.mul_assoc]
  apply forward l ok noise (⟨eraseSlot b.mask,t⟩ :: h) k
  obtain ⟨W,e⟩ := (noise h (eraseSlot b.mask)).small d
  rw [Layer.actual_eq]
  change (readK (blank L) t ⊗ₖ (1 : Mat E)) *
    ((noise h (eraseSlot b.mask)).K d * ((gatesOp [] * resetK b.mask s) ⊗ₖ (1 : Mat E))) *
      ((b.port y * (pauli q * T)) ⊗ₖ (1 : Mat E)) ∈
        cloud E E (near (b.port 0 * T) (p+w))
  rw [no_read,one_kronecker_one,Matrix.one_mul,gatesOp,Matrix.one_mul,Matrix.mul_assoc,
    ← mul_kronecker_mul,← Matrix.mul_assoc,b.reset]
  split
  · obtain ⟨u,hu,m⟩ := b.entrance q
    rw [← Matrix.mul_assoc,← m,Matrix.mul_assoc,e,Matrix.sum_mul]
    apply Submodule.sum_mem
    intro i _
    rw [← mul_kronecker_mul,← Matrix.mul_assoc,pauli_mul,Matrix.smul_mul,smul_kronecker]
    exact Submodule.smul_mem _ _ (after_error _ ((wt_add _ _).trans
      (Nat.add_le_add i.property (hu.trans hq))) _)
  · simp

def branch (t : Mask L) {Z : Type} (f : Report t → Z) (z : Z)
    (U : Op (Word L) A) (r : ℕ) (V : Op (Word L) A) :=
  ∃ a e, f a = z ∧ wt e ≤ r ∧ V = readK t a * (pauli e * U)

def budget (d p w : ℕ) := p + charge d p (p+w)

omit [DecidableEq J] in
lemma capture (t : Mask L) (f : Report t → Z) (ok : legal graph l)
    (noise : Program.Noise L E p) (h : Past L) (z : Z)
    (a : ((sample b.mask l t f).execute noise h).priv z)
    (T : Op (Word I) A) (y : Word J) {q : Error I} (hq : wt q ≤ w) :
    ((sample b.mask l t f).execute noise h).K z a *
      ((b.port y * (pauli q * T)) ⊗ₖ (1 : Mat E)) ∈
        cloud E E (branch t f z (eval l * (b.port 0 * T)) (budget l.length p w)) := by
  obtain ⟨⟨⟩,j,u,v,eq⟩ := Program.bind_path (beginRun b.mask l) (fun _ => measure t f) noise h z a
  unfold sample
  rw [eq,Matrix.mul_assoc]
  apply cloud_pair (measures t f noise j z v) (b.begin_column ok noise h u T y hq)
  rintro _ ⟨e,he,rfl⟩ _ ⟨i,d,hz,hd,rfl⟩ W
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (pauli d),pauli_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_kronecker]
  exact Submodule.smul_mem _ _ (cloud_in ⟨i,d+e,hz,(wt_add _ _).trans (Nat.add_le_add hd he),rfl⟩ _)

variable {I' J' X Y : Type} [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def exit (d : CSS I B) (N : Op B Y) (V : Op Y X) (r : ℕ) (T : Op (Word L) X) :=
  ∃ (z : Word J) (q : Error I) (a : ℂ), wt q ≤ r ∧
    T = a • (b.port z * (pauli q * d.encode * N) * V)

omit [DecidableEq Y] in
/-- Both sides may be proper promises inside full CSS spaces. The
ancillary vector and the leader are summed only after fixing the
logical operation on this record. -/
theorem transfer (b' : Ports L I' J') (c : CSS I A) (d : CSS I' B) (M : Op A X)
    (N : Op B Y) (V : Op Y X) (dist : d.Corrects r) {K : Mat (Word L × E)}
    (h : ∀ (y : Word J) (q : Error I), wt q ≤ w →
      K * ((b.port y * (pauli q * (c.encode * M))) ⊗ₖ (1 : Mat E)) ∈
        cloud E E (b'.exit d N V r)) :
    Termwise (promise ((b.boundary c E).chart w) M)
      (promise ((b'.boundary d E).chart r) N) V K := by
  rintro ⟨s,y,e⟩
  rw [fibre_mul,promise_fibre,b.column c s y e,c.column,← ket_mul,Matrix.mul_assoc,
    Matrix.mul_assoc]
  let U := b.port y * (pauli (c.leader s.val) * (c.encode * M))
  have eq : ket U e = (U ⊗ₖ (1 : Mat E)) * ket (1 : Mat X) e := by
    rw [tensor_ket,Matrix.mul_one]
    simp [Matrix.one_apply,ite_smul]
  rw [eq,← Matrix.mul_assoc]
  have mem := h y _ s.property
  generalize K * (U ⊗ₖ (1 : Mat E)) = R at mem ⊢
  induction mem using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨_,W,⟨z,q,a,hq,rfl⟩,rfl⟩ := ha
    obtain ⟨v,hv⟩ := d.translates dist hq
    rw [tensor_ket,Matrix.mul_one,hv,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      ← Matrix.mul_assoc,smul_smul]
    apply Submodule.sum_mem
    intro u _
    apply Submodule.smul_mem
    have into : fibre (promise ((b'.boundary d E).chart r) N) (d.label hq,z,u) * V ∈
        Submodule.span ℂ (Set.range fun i => fibre (promise ((b'.boundary d E).chart r) N) i * V) :=
      Submodule.subset_span ⟨(d.label hq,z,u),rfl⟩
    rw [promise_fibre,b'.column d (d.label hq) z u] at into
    have ks (R : Op (Word L) X) (t : ℂ) : ket (t • R) u = t • ket R u := by
      ext; simp [ket,mul_ite]
    rw [ks,ket_mul,ket_mul]
    exact Submodule.smul_mem _ _ into
  | zero => simp
  | add _ _ _ _ i j => rw [Matrix.add_mul]; exact Submodule.add_mem _ i j
  | smul _ _ _ i => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ i

omit [DecidableEq Y] in
theorem stage (b' : Ports L I' J') (c : CSS I A) (d : CSS I' B) (M : Op A X)
    (N : Op B Y) (V : Z → Op Y X) (dist : d.Corrects r) (t : Mask L)
    (f : Report t → Z) (ok : legal graph l)
    (effect : ∀ a e, wt e ≤ budget l.length p w →
      b'.exit d N (V (f a)) r
        (readK t a * (pauli e * (eval l * (b.port 0 * (c.encode * M))))))
    (noise : Program.Noise L E p) (h : Past L) (z : Z)
    (a : ((sample b.mask l t f).execute noise h).priv z) :
    Termwise (promise ((b.boundary c E).chart w) M)
      (promise ((b'.boundary d E).chart r) N) (V z)
      (((sample b.mask l t f).execute noise h).K z a) := by
  refine b.transfer b' c d M N _ dist (fun y q hq =>
    change_cloud ?_ (b.capture t f ok noise h z a _ y hq))
  rintro _ ⟨i,e,rfl,he,rfl⟩
  exact effect i e he

omit [DecidableEq J] [DecidableEq B] [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem unobserved (d : CSS I B) (N : Op B Y) (V : Op Y X) (u : Word J)
    (a : Report (blank L)) (e : Error L) (he : wt e ≤ r) :
    b.exit d N V r (readK (blank L) a *
      (pauli e * (b.port u * (d.encode * N) * V))) := by
  rw [no_read,Matrix.one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,b.translate,
    Matrix.smul_mul,Matrix.smul_mul]
  refine ⟨u+(b.right e).1,b.left e,sgn (pair (b.right e).2 u),(wt_restrict b.data e).trans he,?_⟩
  simp only [Matrix.mul_assoc]

end Ports

namespace Schedule

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {b : Ports L I J} {graph : Hardware L} {c : CSS I A} {M : Checks c J J}
    {d C deg w r t : ℕ} (u : Schedule b graph M d)

def fee (d C deg : ℕ) := scale d (2*C) deg

def ask (d C deg w p : ℕ) := 3*w + 4*C*((1+deg)*allowance d p)

include u in
theorem nearest (hx : Check.Fills M.bit C) (hz : Check.Fills M.phase C)
    (sp : Check.Spread M.phase deg) (dist : c.Corrects r) :
    ∃ π : Program L Unit, π.Every (Layer.physical .cliffordT graph) ∧ π.depth ≤ 3*d+4 ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] (p w t : ℕ),
      ask d C deg w p ≤ 2*r → fee d C deg * p ≤ t → t ≤ r →
      ∀ (noise : Program.Noise L E p) (h : Past L) (a : (π.execute noise h).priv ()),
        Termwise ((b.boundary c E).chart w) ((b.boundary c E).chart t) (1 : Mat A)
          ((π.execute noise h).K () a) := by
  obtain ⟨x,ux⟩ := Check.nearest _ hx
  obtain ⟨z,uz⟩ := Check.nearest _ hz
  refine ⟨u.circuit x z,u.valid x z,u.depth x z,?_⟩
  intro E _ _ p w t small price ht noise h a
  have e := u.recovery (w:=w) (ux ((1+deg)*allowance d p) (w + 2*C*((1+deg)*allowance d p)))
    (uz _ _) sp dist le_rfl le_rfl (by
      rw [show 2*C+2*C = 4*C by omega]
      exact small) (price.trans ht) noise h a
  unfold fee at price
  obtain ⟨f,_,hf⟩ := (b.boundary c E).nested price
  intro i
  refine Submodule.span_mono ?_ (e i)
  rintro _ ⟨j,rfl⟩
  exact ⟨f j,by dsimp only; rw [hf]⟩

end Schedule

namespace Ports

variable {I' J' A B X Y : Type} [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {graph : Hardware L} {w t r d : ℕ} (b : Ports L I J)

/-- It suffices to inspect a single ordinary read with a Pauli directly
in front of it. The Pauli correction depends on its entire raw record,
even if the output is coarser. -/
def effectAt (c : CSS I A) (M : Op A X) (s : Mask L) (U : Mat (Word L))
    (b' : Ports L I' J') (d : CSS I' B) (N : Op B Y) (V : Z → Op Y X)
    (f : Report s → Z) (action : Report s → Error I') (w r : ℕ) :=
  ∀ a e, wt e ≤ w → ∃ (z : Word J') (R : Op (Word I') X), readK s a * (pauli e * (U * (b.port 0 * (c.encode * M)))) =
    b'.port z * R ∧ ∃ (q : Error I') (k : ℂ), wt q ≤ r ∧
      pauli (action a) * R = k • (pauli q * d.encode * N * V (f a))

omit [Fintype Z] [DecidableEq Y] [DecidableEq J] [Fintype J] [DecidableEq J']
  [DecidableEq A] [DecidableEq B] [Fintype X] [DecidableEq X] in
theorem corrected (c : CSS I A) (M : Op A X) (s : Mask L) {l : List (Slice L)}
    (b' : Ports L I' J') (d : CSS I' B) (N : Op B Y)
    (V : Z → Op Y X) (f : Report s → Z) (action : Report s → Error I')
    (law : b.effectAt c M s (eval l) b' d N V f action t r)
    {a : Report s} {T : Op (Word L) X} {W : Mat (Word L)} {v : ℕ}
    (u : branch s id a (eval l * (b.port 0 * (c.encode * M))) t T)
    (h : b'.shadow b' (near (pauli (action a)) v) W) :
    b'.exit d N (V (f a)) (v+r) (W*T) := by
  obtain ⟨a,e,rfl,he,rfl⟩ := u
  obtain ⟨z,R,eq,q,k,hq,hR⟩ := law a e he
  obtain ⟨j,_,α,⟨u,hu,rfl⟩,hw⟩ := h z
  refine ⟨j,u+q,α*(k*sgn (pair u.2 q.1)),(wt_add _ _).trans (Nat.add_le_add hu hq),?_⟩
  rw [eq,← Matrix.mul_assoc,hw,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,id_eq,hR,
    Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc (pauli u),← Matrix.mul_assoc (pauli u),
    ← Matrix.mul_assoc (pauli u),pauli_mul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,smul_smul]

omit [DecidableEq Y] in
theorem procedure (c : CSS I A) (M : Op A X) (s : Mask L) {l : List (Slice L)}
    (ok : legal graph l) (b' : Ports L I' J') (d : CSS I' B) (N : Op B Y)
    (V : Z → Op Y X) (f : Report s → Z) (action : Report s → Error I')
    (law : b.effectAt c M s (eval l) b' d N V f action t r) :
    ∃ π : Program L Z, π.Every (Layer.physical .cliffordT graph) ∧ π.depth ≤ l.length+12 ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] (p w u : ℕ), budget l.length p w ≤ t →
      charge 10 p 0 + r ≤ u → d.Corrects u →
      ∀ (noise : Program.Noise L E p) (h : Past L) (z : Z) (a : (π.execute noise h).priv z),
        Termwise (promise ((b.boundary c E).chart w) M)
          (promise ((b'.boundary d E).chart u) N) (V z) ((π.execute noise h).K z a) := by
  choose corr good time value using b'.correct graph
  let next (i : Report s) : Program L Z :=
    (run (corr (action i))).bind fun _ => .done (f i)
  refine ⟨(sample b.mask l s id).bind next,
    Program.every_bind (sample_legal _ _ _ ok) (fun _ =>
      Program.every_bind (allowed (good _)) (fun _ => trivial)),?_,?_⟩
  · apply le_trans (Program.depth_bind _ (a:=10) ?_)
    · have := sample_time (l:=l) b.mask s id
      omega
    intro i
    unfold next
    refine (Program.depth_bind _ (a:=0) (fun _ => le_rfl)).trans ?_
    rw [duration,Nat.add_zero]
    exact time _
  intro E _ _ p w u cut small dist noise h z a
  obtain ⟨i,h',k,b₁,hk⟩ := Program.bind_path (sample b.mask l s id) next noise h z a
  obtain ⟨⟨⟩,h'',j,b₂,hj⟩ := Program.bind_path (run (corr (action i))) (fun _ => .done (f i))
    noise h' z b₁
  rw [hk]
  change _ = ((Program.done (f i)).execute noise h'').K z b₂ *
    ((run (corr (action i))).execute noise h').K () j at hj
  change ((next i).execute noise h').K z b₁ = _ at hj
  rw [hj]
  by_cases out : z = f i
  · subst z
    have last : ((Program.done (f i)).execute noise h'').K (f i) b₂ = 1 := by
      simp [Program.execute,Instrument.pure]
    rw [last,Matrix.one_mul]
    apply b.transfer b' c d M N _ dist
    intro y q hq
    rw [Matrix.mul_assoc]
    apply cloud_pair (whole _ (good _) noise h' j) (b.capture s id ok noise h i k _ y hq)
    rintro T ⟨a,e,ha,he,hT⟩ W hW D
    have hW' := b'.command (action i) _ (value (action i)) (show near (eval (corr (action i))) (u-r) W from by
      obtain ⟨m,hm,rfl⟩ := hW
      exact ⟨m,(hm.trans (cost_mono (time (action i)))).trans (by omega),rfl⟩)
    have ht := b.corrected c M s b' d N V f action law (a:=i) (T:=T)
      ⟨a,e,ha,he.trans cut,hT⟩ hW'
    rw [Nat.sub_add_cancel (by omega : r ≤ u)] at ht
    exact cloud_in ht D
  · have last : ((Program.done (f i)).execute noise h'').K z b₂ = 0 := by
      simp [Program.execute,Instrument.pure,out]
    intro j'
    rw [last,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]
    exact Submodule.zero_mem _

omit [Fintype J] [DecidableEq J] [DecidableEq J'] [DecidableEq A] [DecidableEq B]
  [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem reversible (c : CSS I A) (M : Op A X) (U : Mat (Word L)) (b' : Ports L I' J')
    (d : CSS I' B) (N : Op B Y) (V : Op Y X) (z : Word J')
    (eq : U * (b.port 0 * (c.encode * M)) = b'.port z * (d.encode * N * V)) (w : ℕ) :
    b.effectAt c M (blank L) U b' d N (fun _ : Unit => V) (fun _ => ()) (fun _ => 0) w w := by
  intro a e he
  let k := sgn (pair (b'.right e).2 z)
  refine ⟨z+(b'.right e).1,k • (pauli (b'.left e) * d.encode * N * V),?_,
    b'.left e,k,(wt_restrict b'.data e).trans he,by simp⟩
  rw [no_read,Matrix.one_mul,eq,← Matrix.mul_assoc,b'.translate,Matrix.smul_mul,
    Matrix.mul_smul]
  simp only [k,Matrix.mul_assoc]

theorem budget_mono {a b u v x y : ℕ} (d : a ≤ b) (h : u ≤ v) (j : x ≤ y) :
    budget a u x ≤ budget b v y := by
  refine Nat.add_le_add h ((cost_mono d).trans ?_)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add h j) (Nat.mul_le_mul_left _ h))

end Ports

open Compiler

/-- All geometry for the refresh of one full protected space. The
same matrices determine the class tests and the two contact lists. -/
structure Ready {A : Type} (b : Ports L I J) (c : CSS I A)
    (G : Hardware L) (D C R : ℕ) where
  matrices : Checks c J J
  wiring : Ports.includes G (b.patch matrices)
  bitCol : Check.Spread matrices.bit D
  bitRow : Check.Spread (Check.trans matrices.bit) D
  phaseCol : Check.Spread matrices.phase D
  phaseRow : Check.Spread (Check.trans matrices.phase) D
  bitFill : Check.Fills matrices.bit C
  phaseFill : Check.Fills matrices.phase C
  dist : c.Corrects R

namespace Ready
open Ports Schedule

variable {m n D C R d t : ℕ} {g : Bank m n}
    {A B X Y I' J' : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype I'] [Fintype J']
    [DecidableEq I'] [DecidableEq J']

abbrev frame (b : Ports (Fin n) I J) (c : CSS I A) : Frame n A :=
  ⟨fun E _ _ => b.boundary c E⟩

def inside (r cap : ℕ) := charge 10 cap 0 + r

structure Terms (g : Bank m n) (D C R d r : ℕ) : Prop where
  price : d+12+(3 * window D + 4) ≤ g.price
  margin : g.Margin
  slots : 1 ≤ g.slots
  fee : Schedule.fee (window D) C D ≤ g.b * g.slots
  room : g.cap ≤ R
  middle : inside r g.cap ≤ R
  comparison : ask (window D) C D (inside r g.cap) g.cap ≤ 2*R

variable {b : Ports (Fin n) I J} {b' : Ports (Fin n) I' J'} {c : CSS I A} {c' : CSS I' B}

/-- A single physical interval, from a clean-input matrix calculation
to the compiler's fresh-exit contract. In particular all code promises
are made before normalization of the complete logical instrument. -/
theorem interval (u : Ready b' c' g.layout.graph D C R) (terms : Terms g D C R d t)
    (M : Op A X) (hM : Mᴴ * M = 1) (N : Op B Y) (hN : Nᴴ * N = 1)
    (s : Mask (Fin n)) {U : Mat (Bits n)} (net : realizes g.layout.graph d U)
    (V : Z → Op Y X) (f : Report s → Z) (action : Report s → Error I')
    (law : b.effectAt c M s U b' c' N V f action (budget d g.cap g.cap) t) :
    g.Paths ((frame b c).sub M hM) ((frame b' c').sub N hN) 1 V := by
  obtain ⟨l,ok,len,rfl⟩ := net
  obtain ⟨π,hw,ht,hv⟩ := b.procedure c M s ok b' c' N V f action law
  obtain ⟨a⟩ := b'.mount u.matrices g.layout.graph u.wiring u.bitCol u.bitRow u.phaseCol u.phaseRow
  obtain ⟨ρ,rw',rt,rv⟩ := a.nearest u.bitFill u.phaseFill u.phaseCol u.dist
  let back (z : Z) : Program (Fin n) Z := ρ.bind fun _ => .done z
  refine ⟨π.bind back,Program.every_bind hw (fun _ =>
    Program.every_bind rw' (fun _ => trivial)),?_,?_⟩
  · rw [one_mul]
    refine (Program.depth_bind _ (a:=3 * window D + 4) ?_).trans
      ((Nat.add_le_add_right (ht.trans (Nat.add_le_add_right len _)) _).trans terms.price)
    intro z
    unfold back
    exact (Program.depth_bind ρ (a:=0) (fun _ => le_rfl)).trans (by omega)
  intro E _ _ _ p hp noise h w gate z k
  have pc : p ≤ g.cap := by
    have j : p ≤ g.slots*p := by simpa using Nat.mul_le_mul_right p terms.slots
    omega
  have wc : w ≤ g.cap := by omega
  have mid := terms.middle
  have upto : charge 10 p 0 + t ≤ inside t g.cap := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left 10 pc) 0)) _
  have need : ask (window D) C D (inside t g.cap) p ≤ 2*R := by
    refine le_trans ?_ terms.comparison
    unfold ask
    rw [linear _ p,linear _ g.cap]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ pc))) _
  have paid : Schedule.fee (window D) C D*p ≤ g.b*(g.slots*p) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ terms.fee
  have fresh : g.b*(g.slots*p) ≤ R :=
    ((Nat.le_add_right _ _).trans (terms.margin.admission _ hp)).trans terms.room
  obtain ⟨i,h',v,b₁,hk⟩ := Program.bind_path π back noise h z k
  obtain ⟨⟨⟩,h'',j,b₂,hj⟩ := Program.bind_path ρ (fun _ => .done i) noise h' z b₁
  change ((back i).execute noise h').K z b₁ =
    ((Program.done i).execute noise h'').K z b₂ * (ρ.execute noise h').K () j at hj
  rw [hk,hj]
  by_cases out : z = i
  · subst z
    have last : ((Program.done i).execute noise h'').K i b₂ = 1 := by
      simp [Program.execute,Instrument.pure]
    rw [last,Matrix.one_mul]
    have first := hv E p w (inside t g.cap) (budget_mono len pc wc) upto
      (u.dist.mono mid) noise h i v
    have second := Boundary.sub_path (s:=b'.boundary c' E) (t:=b'.boundary c' E) hN hN
      (rv E p _ _ need paid fresh noise h' j) (W:=(1 : Mat Y)) (by simp)
    rw [Boundary.sub_chart,Boundary.sub_chart] at second
    have e := first.then_path second
    rw [Matrix.one_mul] at e
    change Termwise (((b.boundary c E).sub M hM).chart w)
      (((b'.boundary c' E).sub N hN).chart (g.b*(g.slots*p))) _ _
    rw [Boundary.sub_chart,Boundary.sub_chart]
    exact e
  · have last : ((Program.done i).execute noise h'').K z b₂ = 0 := by
      simp [Program.execute,Instrument.pure,out]
    intro j'
    rw [last,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]
    exact Submodule.zero_mem _

theorem move (u : Ready b' c' g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap))
    (M : Op A X) (hM : Mᴴ * M = 1) (N : Op B Y) (hN : Nᴴ * N = 1)
    {U : Mat (Bits n)} (net : realizes g.layout.graph d U)
    (V : Op Y X) (z : Word J')
    (eq : U * (b.port 0 * (c.encode * M)) = b'.port z * (c'.encode * N * V)) :
    g.Lift ((frame b c).sub M hM) ((frame b' c').sub N hN) 1 V :=
  u.interval terms M hM N hN _ net _ _ _ (b.reversible c M U b' c' N V z eq _)

theorem identity (s : Frame n A) :
    s.sub (1 : Mat A) (by simp) = s := by
  cases s with
  | mk f =>
    unfold Frame.sub
    congr 1
    funext E i j
    have h : ∀ s : Boundary (Bits n × E) A, s.sub (1 : Mat A) (by simp) = s := by
      rintro ⟨⟩
      simp [Boundary.sub]
    exact h _

theorem full (u : Ready b' c' g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap))
    {U : Mat (Bits n)} (net : realizes g.layout.graph d U)
    (V : Op B A) (z : Word J')
    (eq : U * (b.port 0 * c.encode) = b'.port z * (c'.encode * V)) :
    g.Lift (frame b c) (frame b' c') 1 V := by
  have j := u.move (b:=b) (c:=c) terms (1 : Mat A) (by simp) (1 : Mat B) (by simp)
    net V z (by simpa using eq)
  rw [identity,identity] at j
  exact j

theorem rest (u : Ready b c g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap)) :
    g.Lift (frame b c) (frame b c) 1 (1 : Mat A) :=
  u.full terms ((realizes.id _).relax (Nat.zero_le _)) _ 0 (by simp)

theorem pauli_step (u : Ready b c g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap)) (depth : 10 ≤ d)
    (e : Error I) (V : Mat A) (eq : pauli e * c.encode = c.encode * V) :
    g.Lift (frame b c) (frame b c) 1 V := by
  obtain ⟨l,k,t,j⟩ := b.correct g.layout.graph e
  refine u.full terms (U:=eval l) ⟨l,k,t.trans depth,rfl⟩ V 0 ?_
  rw [← Matrix.mul_assoc,j,Matrix.mul_assoc,eq]

theorem normalizer (u : Ready b c g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap)) (depth : 10 ≤ d)
    (e : Error I) (h : e.1 ∈ c.words) (k : kills c.shifts e.2) :
    g.Lift (frame b c) (frame b c) 1 (c.logical e) :=
  u.pauli_step terms depth e _ (c.normalizer h k)

theorem dual {a : CSS I B} (u : Ready b a g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap)) (depth : 1 ≤ d)
    (h : c.DualTo a) :
    g.Lift (frame b c) (frame b a) 1 (c.classFourier a) := by
  refine u.full terms ((b.fourier_data _).relax depth) _ 0 ?_
  have k : b.embed (fourier I ⊗ₖ (1 : Mat (Word J))) * b.port 0 = b.port 0 * fourier I := by
    rw [b.port_eq,embed,Matrix.mul_assoc,← Matrix.mul_assoc (wire b.split),wire_inv,
      Matrix.one_mul,Matrix.mul_assoc,attach_comm,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,k,Matrix.mul_assoc,c.fourier_classes a h]

/-- A multiplicative reserve independent of the length of the run,
the size of a block, the memory and the number of reports. -/
def reserve (D C t : ℕ) :=
  1 + inside t 1 + ask (window D) C D (inside t 1) 1

theorem Terms.of_rate {k : ℕ}
    (marg : g.Margin) (pos : 1 ≤ g.slots)
    (price : d+12+(3 * window D + 4) ≤ g.price)
    (paid : Schedule.fee (window D) C D ≤ g.b * g.slots)
    (dist : reserve D C k * g.cap ≤ R) :
    Terms g D C R d (k*g.cap) := by
  have h : inside (k*g.cap) g.cap = inside k 1 * g.cap := by
    unfold inside charge
    ring
  have small : ask (window D) C D (inside (k*g.cap) g.cap) g.cap =
      ask (window D) C D (inside k 1) 1 * g.cap := by
    rw [h,ask,ask,linear _ g.cap]
    ring
  rw [reserve,add_mul,add_mul,one_mul] at dist
  exact ⟨price,marg,pos,paid,by omega,by omega,by omega⟩

theorem rate (d q : ℕ) : budget d q q = budget d 1 1 * q := by
  unfold budget charge
  ring

theorem ready_at_ports (g : Bank m n) (c : CSS (Fin g.layout.k) A) :
    frame (⟨g.layout.ports⟩ : Ports (Fin n) (Fin g.layout.k) (Fin g.layout.work)) c =
      g.layout.atPorts c (1 : Mat A) (by simp) := rfl

theorem board_refresh {l r : ℕ} {plan : Scale.Plan l m r} (u : Sheet l m r plan)
    (c : CSS (Fin g.layout.k) (Word u.J))
    (rec : Ready (⟨g.layout.ports⟩ : Ports (Fin n) (Fin g.layout.k) (Fin g.layout.work))
      c g.layout.graph D C R)
    (terms : Terms (Sheet.clock plan g) D C R d (budget d g.cap g.cap)) :
    (Sheet.clock plan g).Lift (u.source g c).full (u.source g c).full 1
      (1 : Mat (Word u.J)) :=
  rec.rest (g:=Sheet.clock plan g) terms

end Ready

namespace Ports
variable {A B I' J' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J'] (b : Ports L I J)

omit [DecidableEq J] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Fintype J] in
theorem component (y : Word J) (V : Op (Word L) A) (x : Word I) (i : A) :
    ((b.port y)ᴴ * V) x i = V (b.split.symm (x,y)) i := by
  simp [port,wire,Matrix.mul_apply,apply_ite star,ite_mul]

omit [DecidableEq J] [Fintype A] [DecidableEq A] in
theorem flip (y : Word J) (V : Op (Word L) A) (e : Error L) :
    (b.port y)ᴴ * (pauli e * V) = sgn (pair (b.right e).2 (y+(b.right e).1)) •
      (pauli (b.left e) * ((b.port (y+(b.right e).1))ᴴ * V)) := by
  ext x i
  rw [b.component,pauli_apply,Matrix.smul_apply,smul_eq_mul,pauli_apply,b.component,b.pair_split]
  have he : b.split (b.split.symm (x,y) + e.1) = (x+(b.left e).1,y+(b.right e).1) := by
    change ((b.split (b.split.symm (x,y))).1 + (b.split e.1).1,
      (b.split (b.split.symm (x,y))).2 + (b.split e.1).2) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have eq : b.split.symm (x+(b.left e).1,y+(b.right e).1) = b.split.symm (x,y) + e.1 :=
    b.split.symm_apply_eq.mpr he.symm
  rw [he,sgn_add,eq]
  change sgn (pair (b.left e).2 _) * sgn (pair (b.right e).2 _) * _ = _
  ring

theorem interchange (e f : Error I) : ∃ a : ℂ, pauli e * pauli f = a • (pauli f * pauli e) := by
  refine ⟨sgn (pair e.2 f.1) * sgn (pair f.2 e.1),?_⟩
  rw [pauli_mul,pauli_mul,smul_smul,mul_assoc,← sgn_add,CharTwo.add_self_eq_zero,sgn_zero,
    mul_one,add_comm]

/-- A clean conditional calculation on the surviving blocks. The
recovery proof only needs a classical bound on the displacement of the
record, even though the physical fault can be a coherent joint operator. -/
def records (c : CSS I A) (U : Mat (Word L)) (b' : Ports L I' J') (d : CSS I' B)
    (V : Z → Op B A) (f : Word J' → Z) (action : Word J' → Error I') (t r : ℕ) :=
  ∀ (z x : Word J'), weight x ≤ t → ∃ (q : Error I') (k : ℂ), wt q ≤ r ∧
    pauli (action (z+x)) * ((b'.port z)ᴴ * (U * (b.port 0 * c.encode))) =
      k • (pauli q * d.encode * V (f (z+x)))

omit [Fintype Z] [Fintype J] [DecidableEq J] [DecidableEq J'] in
theorem lift_records (c : CSS I A) (U : Mat (Word L)) (b' : Ports L I' J')
    (d : CSS I' B) (V : Z → Op B A) (f : Word J' → Z)
    (action : Word J' → Error I') {t r : ℕ} (law : b.records c U b' d V f action t r) :
    b.effectAt c 1 b'.mask U b' d 1 V (f ∘ b'.answer) (action ∘ b'.answer) t (t+r) := by
  intro a e he
  let y := b'.answer a
  let x := (b'.right e).1
  let z := y+x
  let v := b'.left e
  let k := sgn (pair (b'.right e).2 z)
  let T := (b'.port z)ᴴ * (U * (b.port 0 * c.encode))
  have hx := (wt_parts (b'.right e)).1.trans ((wt_restrict b'.work e).trans he)
  obtain ⟨q,α,hq,eq⟩ := law z x hx
  rw [show z+x=y from add_twice _ _] at eq
  obtain ⟨β,hβ⟩ := interchange (action y) v
  refine ⟨y,k • (pauli v * T),?_,v+q,k*(β*(α*sgn (pair v.2 q.1))),
    (wt_add _ _).trans (Nat.add_le_add ((wt_restrict b'.data e).trans he) hq),?_⟩
  · rw [Matrix.mul_one,b'.readout,Matrix.mul_assoc,b'.flip]
  · rw [Matrix.mul_one,Function.comp_apply,Function.comp_apply,Matrix.mul_smul,
      ← Matrix.mul_assoc,hβ,Matrix.smul_mul,Matrix.mul_assoc]
    change k • β • (pauli v * (pauli (action y) * T)) = _
    change pauli (action y) * T = _ at eq
    rw [eq,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,pauli_mul]
    simp only [Matrix.smul_mul,smul_smul,y]

end Ports

namespace Ready
open Ports
variable {m n C D d R r : ℕ} {g : Bank m n} {A B I' J' : Type}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']
  {b : Ports (Fin n) I J} {b' : Ports (Fin n) I' J'} {c : CSS I A} {c' : CSS I' B}

theorem perform (u : Ready b' c' g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap+r))
    {U : Mat (Bits n)} (net : realizes g.layout.graph d U)
    (V : Z → Op B A) (f : Word J' → Z) (action : Word J' → Error I')
    (law : b.records c U b' c' V f action (budget d g.cap g.cap) r) :
    g.Paths (frame b c) (frame b' c') 1 V := by
  have j := u.interval terms _ (by simp : (1 : Mat A)ᴴ * 1 = 1) _
    (by simp : (1 : Mat B)ᴴ * 1 = 1) _ net _ _ _ (b.lift_records c U b' c' V f action law)
  rw [identity,identity] at j
  exact j

end Ready

/-! ## Adding and reading a block with arbitrary survivors -/

namespace Rack
variable {K P A B : Type} [Fintype K] [Fintype P] [DecidableEq K] [DecidableEq P]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Decode once per actual raw string. Compatible strings agree on
the class, so no nearest-neighbour tie can affect a contributing path. -/
theorem decoder {c : CSS K (Word I)} (add : c.Additive) (X : Bool) {t : ℕ}
    (dist : c.Corrects t) :
    ∃ f : Word K → Word I, ∀ z x, weight x ≤ t → ∃ k : ℂ, ∀ i,
      (CSS.basis K X * c.encode) z i = k * CSS.basis I X (f (z+x)) i := by
  classical
  let U := if X then perp c.shifts else c.words
  let hit := fun y : Word K => ∃ z ∈ U, weight (y+z) ≤ t
  let pick := fun y => if h : hit y then h.choose else 0
  refine ⟨fun y => c.outcome X (pick y),fun z x hx => ?_⟩
  by_cases hz : z ∈ U
  · have h : hit (z+x) := ⟨z,hz,by rw [add_comm z,add_twice]; exact hx⟩
    let u := pick (z+x)
    have hu : u ∈ U ∧ weight (z+x+u) ≤ t := by
      simpa only [u,pick,dite_eq_left h] using h.choose_spec
    have close : weight (z+u) ≤ 2*t := by
      rw [two_mul,show z+u = x+(z+x+u) by rw [← add_assoc,← add_assoc,add_comm x,add_twice]]
      exact (weight_add _ _).trans (Nat.add_le_add hx hu.2)
    have same : c.outcome X u = c.outcome X z := by
      have both := U.add_mem hz hu.1
      cases X
      · have j := c.shifts.add_mem (dist.1 _ both close) (c.rep_class hz)
        rw [add_add_add_comm,twiceWord,zero_add] at j
        exact c.class_eq j
      funext i
      have j := dist.2 _ both close _ (c.word (Pi.single i 1))
      rw [add_pair,bit_add_zero] at j
      exact j.symm
    obtain ⟨a,ha⟩ := add.bra X z
    dsimp only
    rw [same]
    exact ⟨a,ha⟩
  refine ⟨0,fun i => ?_⟩
  cases X
  · have j : c.encode z i = 0 := by
      by_contra ne
      exact hz (c.supported _ _ ne)
    simp [CSS.basis,j]
  have j : ¬ kills c.shifts z := hz
  simp [CSS.basis,c.fourier_row,j]

variable (o : Ports L A J) (p : Ports A K P)

/-- Reassociate the actual physical sites, preserving an idle survivor
and a check work area. -/
def focus : Ports L K (P ⊕ J) :=
  ⟨(o.site.trans (Equiv.sumCongr p.site (Equiv.refl _))).trans (Equiv.sumAssoc _ _ _)⟩

def retire : Ports L P (K ⊕ J) :=
  ⟨(o.site.trans (Equiv.sumCongr (p.site.trans (Equiv.sumComm _ _)) (Equiv.refl _))).trans
    (Equiv.sumAssoc _ _ _)⟩

def pack (x : Word K) (y : Word P) (z : Word J) : Word L :=
  o.split.symm (p.split.symm (x,y),z)

def join (x : Word K) (z : Word J) : Word (K ⊕ J) := Sum.elim x z

abbrev first (x : Word (K ⊕ J)) : Word K := x ∘ Sum.inl
abbrev last (x : Word (K ⊕ J)) : Word J := x ∘ Sum.inr

omit [Fintype A] [Fintype L] [Fintype J] [Fintype K] [Fintype P]
  [DecidableEq A] [DecidableEq L] [DecidableEq J] [DecidableEq K] [DecidableEq P] in
theorem separated (x : Word K) (y : Word P) (z : Word J) :
    (focus o p).split (pack o p x y z) = (x,join y z) ∧
    (retire o p).split (pack o p x y z) = (y,join x z) := by
  have h : o.split (pack o p x y z) = (p.split.symm (x,y),z) := o.split.apply_symm_apply _
  have j := p.split.apply_symm_apply (x,y)
  have e : p.split (o.split (pack o p x y z)).1 = (x,y) := by rw [h]; exact j
  have i (k : K) : pack o p x y z (o.data (p.data k)) = x k :=
    congrFun (congrArg Prod.fst e) k
  have l (k : P) : pack o p x y z (o.data (p.work k)) = y k :=
    congrFun (congrArg Prod.snd e) k
  have v (k : J) : pack o p x y z (o.work k) = z k := congrFun (congrArg Prod.snd h) k
  constructor
  · exact Prod.ext (funext i) (funext fun a => by cases a; exact l _; exact v _)
  · exact Prod.ext (funext l) (funext fun a => by cases a; exact i _; exact v _)

omit [Fintype A] [Fintype L] [Fintype J] [Fintype K] [Fintype P]
  [DecidableEq A] [DecidableEq L] [DecidableEq J] [DecidableEq K] [DecidableEq P] in
theorem retired (y : Word P) (w : Word (K ⊕ J)) :
    (retire o p).split.symm (y,w) = pack o p (first w) y (last w) := by
  apply (retire o p).split.symm_apply_eq.mpr
  rw [(separated o p _ _ _).2]
  exact Prod.ext rfl (funext fun i => by cases i <;> rfl)

omit [Fintype A] [DecidableEq A] in
theorem partial_h (X : Bool) (G : Hardware L) :
    realizes G 1 ((focus o p).embed (CSS.basis K X ⊗ₖ (1 : Mat (Word (P ⊕ J))))) := by
  cases X
  · simp only [CSS.basis,Bool.false_eq_true,ite_false,one_kronecker_one,Ports.embed_one]
    exact (realizes.id G).relax (by decide)
  exact (focus o p).fourier_data _

abbrev localBasis (X : Bool) :=
  (focus o p).embed (CSS.basis K X ⊗ₖ (1 : Mat (Word (P ⊕ J))))

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem transformed (X : Bool) (V : Op (Word L) B) (x : Word K) (y : Word P) (z : Word J) (a : B) :
    (localBasis o p X * V) (pack o p x y z) a =
      ∑ u, CSS.basis K X x u * V (pack o p u y z) a := by
  let b := focus o p
  have j (u : Word K) : b.split.symm (u,join y z) = pack o p u y z :=
    b.split.symm_apply_eq.mpr (separated o p _ _ _).1.symm
  rw [Matrix.mul_apply,← Equiv.sum_comp b.split.symm,Fintype.sum_prod_type]
  simp only [localBasis,Ports.at_embed,(separated o p x y z).1,b,Equiv.apply_symm_apply,
    kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact Finset.sum_congr rfl fun u _ => by rw [j]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Use the full tensor product of the two codes in the specified
order on real sites. Logical coordinates may be permuted. -/
def Together (p : Ports A K P) (joint : CSS A B) (new : CSS K (Word I)) (old : CSS P Y)
    (e : B ≃ Word I × Y) :=
  ∀ x y a, joint.encode (p.split.symm (x,y)) a =
    new.encode x (e a).1 * old.encode y (e a).2

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem read_entry (old : CSS P Y) (X : Bool) (e : B ≃ Word I × Y)
    (i : Word I) (y : Word P) (a : B) :
    (old.encode * CSS.measure X e i) y a =
      CSS.basis I X i (e a).1 * old.encode y (e a).2 := by
  rw [CSS.measure,← Matrix.mul_assoc,← Matrix.mul_assoc,wire_mul_entry]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,read,Matrix.one_apply,ite_mul,mul_ite,mul_comm]

omit [DecidableEq J] [DecidableEq K] in
theorem project_weight (w : Word (K ⊕ J)) : weight (first w) ≤ weight w := by
  let i : K ↪ K ⊕ J := ⟨Sum.inl,Sum.inl_injective⟩
  simpa [wt,weight,sites,first,i,Function.comp_def] using wt_restrict i (w,0)

omit [Fintype B] [DecidableEq B] in
theorem read_block (joint : CSS A B) (new : CSS K (Word I)) (old : CSS P Y)
    (e : B ≃ Word I × Y) (pairing : Together p joint new old e) (add : new.Additive)
    (X : Bool) {t : ℕ} (dist : new.Corrects t) :
    ∃ f : Word (K ⊕ J) → Word I, o.records joint (localBasis o p X)
      (retire o p) old (CSS.measure X e) f (fun _ => 0) t 0 := by
  obtain ⟨f,hf⟩ := decoder add X dist
  refine ⟨f ∘ first,fun z x hx => ?_⟩
  obtain ⟨a,ha⟩ := hf (first z) (first x) ((project_weight x).trans hx)
  refine ⟨0,if last z = 0 then a else 0,by simp [wt,sites],?_⟩
  rw [pauli_zero,Matrix.one_mul,Matrix.one_mul]
  ext y j
  rw [Ports.component,retired,transformed,Matrix.smul_apply,smul_eq_mul,read_entry]
  have k (u : Word K) :
      (o.port 0 * joint.encode) (pack o p u y (last z)) j = if last z = 0 then
        new.encode u (e j).1 * old.encode y (e j).2 else 0 := by
    rw [o.at_port,pack,Equiv.apply_symm_apply,pairing]
  by_cases hz : last z = 0
  · simp only [k,ite_eq_left hz,← mul_assoc,← Finset.sum_mul,← Matrix.mul_apply,ha]
    rfl
  simp [k,hz]

open Ready Ports

theorem observe {m n D C R d : ℕ} {g : Bank m n} {o : Ports (Fin n) A J}
    {joint : CSS A B} {new : CSS K (Word I)} {old : CSS P Y}
    (u : Ready (retire o p) old g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap)) (dep : 1 ≤ d)
    (e : B ≃ Word I × Y) (pairing : Together p joint new old e) (add : new.Additive)
    (X : Bool) (dist : new.Corrects (budget d g.cap g.cap)) :
    g.Paths (frame o joint) (frame (retire o p) old) 1 (CSS.measure X e) := by
  obtain ⟨f,hf⟩ := read_block o p joint new old e pairing add X dist
  exact u.perform (r:=0) terms ((partial_h o p X _).relax dep) _ f _ hf

def put (x : Word K) := p.split.symm (x,0)

def place (e : Error K) : Error A := (put p e.1,put p e.2)

def load (M : Check K J) : Check A J where
  toFun x := M (p.split x).1
  map_add' _ _ := map_add M _ _
  map_smul' _ _ := map_smul M _ _

omit [DecidableEq A] [DecidableEq K] [Fintype P] [DecidableEq P] in
theorem put_weight (x : Word K) : weight (put p x) ≤ weight x := by
  have h : p.split (put p x) = (x,0) := p.split.apply_symm_apply _
  rw [weight,weight,← Finset.card_map p.data]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨i,rfl⟩ := p.site.symm.surjective a
  have k := (Finset.mem_filter.mp ha).2
  cases i with
  | inl i =>
    refine Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    rw [← show put p x (p.data i) = x i from congrFun (congrArg Prod.fst h) i]
    exact k
  | inr i => exact (k (congrFun (congrArg Prod.snd h) i)).elim

omit [DecidableEq A] [DecidableEq K] [Fintype P] [DecidableEq P] in
theorem place_weight (e : Error K) : wt (place p e) ≤ wt e := by
  have j : ∀ x, p.split (put p x) = (x,0) := fun x => p.split.apply_symm_apply _
  have hl : p.left (place p e) = e := by simp [left,place,j]
  have hr : p.right (place p e) = 0 := by simp [right,place,j]
  unfold wt
  rw [← Finset.card_map p.data]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨i,rfl⟩ := p.site.symm.surjective v
  cases i with
  | inl i =>
    refine Finset.mem_map.mpr ⟨i,?_,rfl⟩
    rw [← hl]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
  | inr j =>
    have hh : (p.right (place p e)).1 j ≠ 0 ∨ (p.right (place p e)).2 j ≠ 0 :=
      (Finset.mem_filter.mp hv).2
    simp [hr] at hh

omit [DecidableEq J] [DecidableEq P] in
theorem rows (M : Check K J) (x : Word J) :
    Check.trans (load p M) x = put p (Check.trans M x) := by
  apply pair_ext
  intro y
  rw [Check.paired,p.pair_split (put _ _)]
  simp [put,Check.paired,load]
  rfl

omit [DecidableEq J] [DecidableEq P] in
theorem bounds (M : Check K J) {D : ℕ} (h : Check.Spread M D)
    (k : Check.Spread (Check.trans M) D) :
    Check.Spread (load p M) D ∧ Check.Spread (Check.trans (load p M)) D := by
  constructor
  · intro x
    apply le_trans (h (p.split x).1)
    apply Nat.mul_le_mul_left
    have t : weight (x ∘ p.data) ≤ weight x := by
      simpa [wt,weight,sites] using wt_restrict p.data (x,0)
    exact t
  intro y
  rw [rows]
  exact (put_weight _ _).trans (k _)

def start (M : Check K J) (X : Bool) :=
  localBasis o p (!X) * (o.embed (shear (load p M)) * localBasis o p true)

theorem start_depth (M : Check K J) (X : Bool) {D : ℕ} (h : Check.Spread M D)
    (k : Check.Spread (Check.trans M) D) (G : Hardware L)
    (w : o.covered G (load p M)) : realizes G (2*D+3) (start o p M X) := by
  obtain ⟨a,b⟩ := bounds p M h k
  exact ((partial_h o p (!X) _).mul ((o.network w a b).mul
    (partial_h o p true _))).relax (by omega)

omit [Fintype K] [Fintype P] [DecidableEq K] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem passthrough (M : Check K J) (V : Op (Word L) B)
    (x : Word K) (y : Word P) (z : Word J) (a : B) :
    (o.embed (shear (load p M)) * V) (pack o p x y z) a =
      V (pack o p x y (z + M x)) a := by
  rw [embed,shear,Matrix.mul_assoc,Matrix.mul_assoc,wire_left,wire_left,wire_left,
    Equiv.symm_symm,pack,Equiv.apply_symm_apply]
  change V (o.split.symm (p.split.symm (x,y),z+M (p.split (p.split.symm (x,y))).1)) a = _
  rw [Equiv.apply_symm_apply]
  rfl

def seedMatrix (M : Check K J) (X : Bool) (z : Word J) :=
  CSS.basis K (!X) * (Check.observe M z * fourier K)

omit [Fintype Y] [DecidableEq Y] in
theorem start_entry (M : Check K J) (X : Bool) (T : Op (Word P) Y)
    (x : Word K) (y : Word P) (z : Word J) (a : Y) :
    ((o.port z)ᴴ * (start o p M X * ((retire o p).port 0 * T))) (p.split.symm (x,y)) a =
      seedMatrix M X z x 0 * T y a := by
  have z₀ (i : Word K) (u : Word J) :
      ((retire o p).port 0 * T) (pack o p i y u) a = if i = 0 ∧ u = 0 then T y a else 0 := by
    rw [at_port,(separated o p i y u).2]
    have e : join i u = 0 ↔ i = 0 ∧ u = 0 := by
      constructor
      · intro h
        exact ⟨funext fun j => congrFun h (.inl j),funext fun j => congrFun h (.inr j)⟩
      rintro ⟨rfl,rfl⟩
      funext i
      cases i <;> rfl
    simp [e]
  have plus (i : Word K) (u : Word J) :
      (localBasis o p true * ((retire o p).port 0 * T)) (pack o p i y u) a =
        if u = 0 then fourier K i 0 * T y a else 0 := by
    rw [transformed]
    by_cases h : u = 0 <;> simp [h,z₀,CSS.basis,mul_ite]
  rw [component,start,Matrix.mul_assoc,Matrix.mul_assoc]
  change (localBasis o p (!X) * (_ : Op (Word L) Y)) (pack o p x y z) a = _
  rw [transformed,seedMatrix,Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [passthrough,plus,Check.observe_apply]
  simp only [sum_zero_iff]
  by_cases h : z = M i
  · simp [h,mul_assoc]
  simp [h,Ne.symm h]

def test {c : CSS K (Word I)} (M : Checks c J J) (X : Bool) := if X then M.bit else M.phase

theorem cancel (M : Check K J) (X : Bool) (z : Word J) (ne : z ∉ LinearMap.range M)
    (q : Error K) (y : Word K) : (pauli q * seedMatrix M X z) y 0 = 0 := by
  rw [pauli_apply]
  cases X
  · change _ * Check.observePhase M z _ 0 = _
    simp [Check.phase_on_zero,ne]
  have a : M (y+q.1) ≠ z := fun h => ne (LinearMap.mem_range.mpr ⟨_,h⟩)
  change _ * ((1 : Mat (Word K)) * (Check.observe M z * fourier K)) (y+q.1) 0 = 0
  rw [Matrix.one_mul,Check.observe_apply,ite_eq_right a,mul_zero]

theorem prepare_class {c : CSS K (Word I)} (M : Checks c J J) (add : c.Additive)
    (X : Bool) {C t : ℕ} (fill : Check.Fills (test M X) C) :
    ∃ f : Word J → Error K, ∀ z x, weight x ≤ t → ∃ (q : Error K) (k : ℂ),
      wt q ≤ 2*C*t ∧ ∀ y, (pauli (f (z+x)) * seedMatrix (test M X) X z) y 0 =
        k * (pauli q * (c.encode * CSS.basis I X)) y 0 := by
  classical
  obtain ⟨f,hf⟩ := Check.nearest _ fill
  refine ⟨(fun w => if X then (f w,0) else (0,f w)),fun z x hx => ?_⟩
  by_cases hz : z ∈ LinearMap.range (test M X)
  · obtain ⟨a,rfl⟩ := LinearMap.mem_range.mp hz
    cases X
    · obtain ⟨u,hu,he⟩ := M.corrected_zero (hf t 0) a x hx
      refine ⟨(0,u),M.preparationFactor,?_,?_⟩
      · simpa [wt,sites,weight] using hu.trans (Nat.mul_le_mul_left (2*C) hx)
      intro y
      change (pauli (0,f (M.phase a+x)) * Check.observePhase M.phase (M.phase a)) y 0 = _
      rw [he,add.class_zero]
      simp [CSS.basis,pauli_apply,mul_assoc]
    obtain ⟨u,hu,he⟩ := M.corrected_plus c.dual_spec (hf t 0) a x hx
    refine ⟨(u,0),(CSS.dualChecks c.dual_spec M).preparationFactor,?_,?_⟩
    · simpa [wt,sites,weight] using hu.trans (Nat.mul_le_mul_left (2*C) hx)
    intro y
    change (pauli (f (M.bit a+x),0) * ((1 : Mat (Word K)) *
      (Check.observe M.bit (M.bit a) * fourier K))) y 0 = _
    rw [Matrix.one_mul,← Matrix.mul_assoc,he,← Matrix.mul_assoc,Matrix.mul_apply]
    simp [CSS.basis,fourier]
  exact ⟨0,0,by simp [wt,sites],fun y => by rw [cancel _ _ _ hz,zero_mul]⟩

omit [DecidableEq K] [DecidableEq P] [Fintype Y] [DecidableEq Y] in
theorem local_pauli (q : Error K) (T : Op (Word A) Y) (x : Word K) (y : Word P) (a : Y) :
    (pauli (place p q) * T) (p.split.symm (x,y)) a =
      sgn (pair q.2 (x+q.1)) * T (p.split.symm (x+q.1,y)) a := by
  have j : p.split (p.split.symm (x,y) + put p q.1) = (x+q.1,y) := by
    change ((p.split (p.split.symm (x,y))).1 + (p.split (put p q.1)).1,
      (p.split (p.split.symm (x,y))).2 + (p.split (put p q.1)).2) = _
    simp [put]
  have k : p.split.symm (x,y) + put p q.1 = p.split.symm (x+q.1,y) :=
    p.split.eq_symm_apply.mpr j
  rw [pauli_apply,place,p.pair_split]
  rw [k]
  simp [put]

omit [Fintype K] [Fintype P] [DecidableEq K] [DecidableEq P] [Fintype A] [DecidableEq A] in
theorem seed_entry (joint : CSS A B) (new : CSS K (Word I)) (old : CSS P Y)
    (e : B ≃ Word I × Y) (pairing : Together p joint new old e)
    (X : Bool) (x : Word K) (y : Word P) (a : Y) :
    (joint.encode * CSS.seed X e) (p.split.symm (x,y)) a =
      (new.encode * CSS.basis I X) x 0 * old.encode y a := by
  rw [Matrix.mul_apply,← Equiv.sum_comp e.symm,Fintype.sum_prod_type,Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [pairing x y,CSS.seed_entry,Matrix.one_apply,mul_ite]
  ring

theorem plant (joint : CSS A B) (new : CSS K (Word I)) (old : CSS P Y)
    (e : B ≃ Word I × Y) (pairing : Together p joint new old e) (add : new.Additive)
    (M : Checks new J J) (X : Bool) {C t : ℕ} (fill : Check.Fills (test M X) C) :
    ∃ f : Word J → Error A, (retire o p).records old (start o p (test M X) X)
      o joint (fun _ : Unit => CSS.seed X e) (fun _ => ()) f t (2*C*t) := by
  obtain ⟨f,hf⟩ := prepare_class (t:=t) M add X fill
  refine ⟨place p ∘ f,fun z x hx => ?_⟩
  obtain ⟨q,k,hq,eq⟩ := hf z x hx
  refine ⟨place p q,k,(place_weight p q).trans hq,?_⟩
  ext u a
  obtain ⟨⟨i,y⟩,rfl⟩ := p.split.symm.surjective u
  have h := eq i
  rw [pauli_apply,pauli_apply] at h
  rw [Function.comp_apply,local_pauli,start_entry,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_assoc (pauli (place p q)),local_pauli,seed_entry p joint new old e pairing]
  rw [← mul_assoc,h]
  ring

theorem feed {m n D C R d D' C' : ℕ} {g : Bank m n} {o : Ports (Fin n) A J}
    {joint : CSS A B} {new : CSS K (Word I)} {old : CSS P Y}
    (u : Ready o joint g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap + 2*C'*budget d g.cap g.cap))
    (dep : 2*D'+3 ≤ d) (e : B ≃ Word I × Y)
    (pairing : Together p joint new old e) (add : new.Additive)
    (M : Checks new J J) (X : Bool) (fill : Check.Fills (test M X) C')
    (a : Check.Spread (test M X) D') (b : Check.Spread (Check.trans (test M X)) D')
    (w : o.covered g.layout.graph (load p (test M X))) :
    g.Lift (frame (retire o p) old) (frame o joint) 1 (CSS.seed X e) := by
  obtain ⟨f,hf⟩ := plant o p joint new old e pairing add M X (t:=budget d g.cap g.cap) fill
  exact u.perform terms ((start_depth o p _ X a b _ w).relax dep) _ _ _ hf

end Rack

/-! ## Parallel closure of the quantitative block hypotheses

Both input and output index spaces have actual port partitions. Thus
the tensor argument uses the same embedding for row weights, column
weights, distance, logical representatives, reports and addresses.
-/

namespace Ports

variable {X Y A B S T : Type} (p : Ports L I J)

def duo (U : Submodule Bit (Word I)) (V : Submodule Bit (Word J)) :
    Submodule Bit (Word L) where
  carrier := {x | (p.split x).1 ∈ U ∧ (p.split x).2 ∈ V}
  zero_mem' := ⟨U.zero_mem,V.zero_mem⟩
  add_mem' h k := ⟨U.add_mem h.1 k.1,V.add_mem h.2 k.2⟩
  smul_mem' a _ h := ⟨U.smul_mem a h.1,V.smul_mem a h.2⟩

def together (c : CSS I A) (d : CSS J B) (e : X ≃ A × B) : CSS L X where
  words := p.duo c.words d.words
  shifts := p.duo c.shifts d.shifts
  sub _ h := ⟨c.sub h.1,d.sub h.2⟩
  rep a := p.split.symm (c.rep (e a).1,d.rep (e a).2)
  word a := by
    change (p.split (p.split.symm _)).1 ∈ c.words ∧ (p.split (p.split.symm _)).2 ∈ d.words
    rw [Equiv.apply_symm_apply]
    exact ⟨c.word _,d.word _⟩
  distinct a b h := by
    let f x := p.split.symm (c.rep (e x).1,d.rep (e x).2)
    change (p.split (f a)).1 + (p.split (f b)).1 ∈ c.shifts ∧
      (p.split (f a)).2 + (p.split (f b)).2 ∈ d.shifts at h
    simp only [f,Equiv.apply_symm_apply] at h
    exact e.injective (Prod.ext (c.distinct _ _ h.1) (d.distinct _ _ h.2))
  onto x h := by
    obtain ⟨a,ha⟩ := c.onto _ h.1
    obtain ⟨b,hb⟩ := d.onto _ h.2
    refine ⟨e.symm (a,b),?_⟩
    simp only [Equiv.apply_symm_apply]
    let y := p.split.symm (c.rep a,d.rep b)
    change (p.split x).1 + (p.split y).1 ∈ c.shifts ∧ (p.split x).2 + (p.split y).2 ∈ d.shifts
    simp only [y,Equiv.apply_symm_apply]
    exact ⟨ha,hb⟩

def pieces (U : Submodule Bit (Word I)) (V : Submodule Bit (Word J)) :
    p.duo U V ≃ U × V where
  toFun x := (⟨(p.split x.val).1,x.property.1⟩,⟨(p.split x.val).2,x.property.2⟩)
  invFun y := ⟨p.split.symm (y.1.val,y.2.val),by
    change (p.split (p.split.symm _)).1 ∈ U ∧ (p.split (p.split.symm _)).2 ∈ V
    rw [Equiv.apply_symm_apply]
    exact ⟨y.1.property,y.2.property⟩⟩
  left_inv x := Subtype.ext (p.split.symm_apply_apply x.val)
  right_inv y := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact congrArg Prod.fst (p.split.apply_symm_apply (y.1.val,y.2.val))
    · exact congrArg Prod.snd (p.split.apply_symm_apply (y.1.val,y.2.val))

omit [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem together_encode (c : CSS I A) (d : CSS J B) (e : X ≃ A × B)
    (x : Word I) (y : Word J) (a : X) :
    (p.together c d e).encode (p.split.symm (x,y)) a =
      c.encode x (e a).1 * d.encode y (e a).2 := by
  have h : Nat.card (p.together c d e).shifts = Nat.card c.shifts * Nat.card d.shifts :=
    (Nat.card_congr (p.pieces c.shifts d.shifts)).trans (Nat.card_prod _ _)
  have j : (p.together c d e).norm = c.norm * d.norm := by
    simp only [CSS.norm,h,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),Complex.ofReal_mul,
      mul_inv]
  have k : p.split.symm (x,y) + (p.together c d e).rep a ∈ (p.together c d e).shifts ↔
      x + c.rep (e a).1 ∈ c.shifts ∧ y + d.rep (e a).2 ∈ d.shifts := by
    let f := p.split.symm (c.rep (e a).1,d.rep (e a).2)
    change ((p.split (p.split.symm (x,y))).1 + (p.split f).1 ∈ c.shifts ∧
      (p.split (p.split.symm (x,y))).2 + (p.split f).2 ∈ d.shifts) ↔ _
    simp only [f,Equiv.apply_symm_apply]
  simp only [CSS.encode,of_apply,j,k]
  split_ifs <;> simp_all

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem separated_kills (U : Submodule Bit (Word I)) (V : Submodule Bit (Word J)) (x : Word L) :
    kills (p.duo U V) x ↔ kills U (p.split x).1 ∧ kills V (p.split x).2 := by
  constructor
  · intro h
    have j (a) (ha : a ∈ U) (b) (hb : b ∈ V) :
        pair (p.split x).1 a + pair (p.split x).2 b = 0 := by
      have hv : p.split.symm (a,b) ∈ p.duo U V := by
        change (p.split (p.split.symm (a,b))).1 ∈ U ∧ (p.split (p.split.symm (a,b))).2 ∈ V
        rw [Equiv.apply_symm_apply]
        exact ⟨ha,hb⟩
      simpa only [p.pair_split x,Equiv.apply_symm_apply] using h _ hv
    exact ⟨fun y hy => by simpa using j y hy 0 V.zero_mem,
      fun y hy => by simpa using j 0 U.zero_mem y hy⟩
  rintro ⟨h,k⟩ y hy
  rw [p.pair_split,h _ hy.1,k _ hy.2,add_zero]

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem split_weight (x : Word L) :
    weight x = weight (p.split x).1 + weight (p.split x).2 := by
  have a {T : Type} [Fintype T] (v : Word T) :
      weight v = ∑ i, if v i ≠ 0 then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [weight]
  rw [a,a,a,← Equiv.sum_comp p.site.symm,Fintype.sum_sum_type]
  rfl

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem together_dist {r : ℕ} {c : CSS I A} {d : CSS J B} (e : X ≃ A × B)
    (u : c.Corrects r) (v : d.Corrects r) : (p.together c d e).Corrects r := by
  constructor
  · intro x h w
    rw [p.split_weight] at w
    exact ⟨u.1 _ h.1 (by omega),v.1 _ h.2 (by omega)⟩
  intro x h w
  rw [p.split_weight] at w
  obtain ⟨h₁,h₂⟩ := (p.separated_kills _ _ _).mp h
  exact (p.separated_kills _ _ _).mpr ⟨u.2 _ h₁ (by omega),v.2 _ h₂ (by omega)⟩

variable (q : Ports Y S T)

def coord : Word L ≃ₗ[Bit] Word I × Word J :=
  { p.split with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def parallel (f : Check I S) (g : Check J T) : Check L Y :=
  q.coord.symm.toLinearMap.comp ((f.prodMap g).comp p.coord.toLinearMap)

omit [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem at_parallel (f : Check I S) (g : Check J T) (x : Word L) :
    q.split (p.parallel q f g x) = (f (p.split x).1,g (p.split x).2) :=
  q.split.apply_symm_apply _

omit [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem parallel_zero (f : Check I S) (g : Check J T) (x : Word L) :
    p.parallel q f g x = 0 ↔ f (p.split x).1 = 0 ∧ g (p.split x).2 = 0 := by
  rw [← q.split.injective.eq_iff,at_parallel,show q.split 0 = (0,0) from rfl,Prod.mk.injEq]

variable [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  {D C R : ℕ}

omit [DecidableEq Y] [DecidableEq S] [DecidableEq T] in
theorem dual_parallel (f : Check I S) (g : Check J T) :
    Check.trans (p.parallel q f g) = q.parallel p (Check.trans f) (Check.trans g) := by
  apply LinearMap.ext
  intro x
  apply pair_ext
  intro y
  rw [Check.paired,p.pair_split _ y,q.pair_split x,at_parallel,at_parallel]
  simp only [Check.paired]

omit [DecidableEq J] [DecidableEq Y] [DecidableEq S] [DecidableEq T] [DecidableEq I] [DecidableEq L] in
theorem parallel_spread {f : Check I S} {g : Check J T}
    (h : Check.Spread f D) (k : Check.Spread g D) :
    Check.Spread (p.parallel q f g) D := by
  intro x
  rw [q.split_weight,p.split_weight,at_parallel,mul_add]
  exact Nat.add_le_add (h _) (k _)

omit [DecidableEq J] [DecidableEq Y] [DecidableEq S] [DecidableEq T] [DecidableEq I] [DecidableEq L] in
theorem parallel_fills {f : Check I S} {g : Check J T}
    (h : Check.Fills f C) (k : Check.Fills g C) :
    Check.Fills (p.parallel q f g) C := by
  intro x
  obtain ⟨a,ha,wa⟩ := h (p.split x).1
  obtain ⟨b,hb,wb⟩ := k (p.split x).2
  refine ⟨p.split.symm (a,b),?_,?_⟩
  · apply q.split.injective
    rw [at_parallel,at_parallel,Equiv.apply_symm_apply]
    exact Prod.ext ha hb
  rw [p.split_weight,Equiv.apply_symm_apply,q.split_weight,at_parallel,mul_add]
  exact Nat.add_le_add wa wb

variable {c : CSS I A} {d : CSS J B}

def checks (e : X ≃ A × B) (M : Checks c S S) (N : Checks d T T) :
    Checks (p.together c d e) Y Y where
  bit := p.parallel q M.bit N.bit
  phase := p.parallel q M.phase N.phase
  bit_ker x := by
    rw [parallel_zero,M.bit_ker,N.bit_ker]
    rfl
  phase_ker x := by
    rw [parallel_zero,M.phase_ker,N.phase_ker]
    exact (p.separated_kills _ _ _).symm

end Ports

/-- The quantitative R1 inputs used by the existence controller. -/
structure Block {A : Type} {c : CSS I A} (M : Checks c J J) (D C R : ℕ) : Prop where
  bitCol : Check.Spread M.bit D
  bitRow : Check.Spread (Check.trans M.bit) D
  phaseCol : Check.Spread M.phase D
  phaseRow : Check.Spread (Check.trans M.phase) D
  bitFill : Check.Fills M.bit C
  phaseFill : Check.Fills M.phase C
  dist : c.Corrects R

namespace Block
open Ports

variable {A B X S T Y : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  [Fintype Y] [DecidableEq Y] {c : CSS I A} {d : CSS J B} {M : Checks c S S}
  {N : Checks d T T} {C D R : ℕ}

omit [DecidableEq S] [DecidableEq T] [DecidableEq Y] in
theorem product (h : Block M D C R) (k : Block N D C R)
    (p : Ports L I J) (q : Ports Y S T) (e : X ≃ A × B) :
    Block (p.checks q e M N) D C R := by
  refine ⟨p.parallel_spread q h.bitCol k.bitCol,?_,p.parallel_spread q h.phaseCol k.phaseCol,?_,
    p.parallel_fills q h.bitFill k.bitFill,p.parallel_fills q h.phaseFill k.phaseFill,
    p.together_dist e h.dist k.dist⟩
  · change Check.Spread (Check.trans (p.parallel q M.bit N.bit)) D
    rw [dual_parallel]
    exact q.parallel_spread p h.bitRow k.bitRow
  change Check.Spread (Check.trans (p.parallel q M.phase N.phase)) D
  rw [dual_parallel]
  exact q.parallel_spread p h.phaseRow k.phaseRow

def install (h : Block M D C R) (p : Ports L I S) {G : Hardware L}
    (w : includes G (p.patch M)) : Ready p c G D C R :=
  ⟨M,w,h.bitCol,h.bitRow,h.phaseCol,h.phaseRow,h.bitFill,h.phaseFill,h.dist⟩

theorem degree (h : Block M D C R) (p : Ports L I S) :
    (p.patch M).bounded (4*D) :=
  p.patch_degree M h.bitCol h.bitRow h.phaseCol h.phaseRow

omit [DecidableEq S] in
theorem restrict (h : Block M D C R) {r : ℕ} (e : r ≤ R) : Block M D C r :=
  { h with dist := h.dist.mono e }

omit [DecidableEq S] in
theorem dual {a : CSS I B} (h : Block M D C R) (u : c.DualTo a) :
    Block (CSS.dualChecks u M) D C R :=
  ⟨h.phaseCol,h.phaseRow,h.bitCol,h.bitRow,h.phaseFill,h.bitFill,u.distance h.dist⟩

def extend (q : Ports Y S T) (f : Check I S) : Check I Y :=
  q.coord.symm.toLinearMap.comp (f.prod 0)

omit [Fintype I] [Fintype S] [Fintype Y] [Fintype T]
  [DecidableEq I] [DecidableEq S] [DecidableEq Y] [DecidableEq T] in
theorem extend_at (q : Ports Y S T) (f : Check I S) (x : Word I) :
    q.split (extend q f x) = (f x,0) := q.split.apply_symm_apply _

omit [Fintype I] [Fintype S] [Fintype Y] [Fintype T]
  [DecidableEq I] [DecidableEq S] [DecidableEq Y] [DecidableEq T] in
theorem extend_zero (q : Ports Y S T) (f : Check I S) (x : Word I) :
    extend q f x = 0 ↔ f x = 0 := by
  rw [← q.split.injective.eq_iff,extend_at,show q.split 0 = (0,0) from rfl,Prod.mk.injEq]
  simp

def pad (M : Checks c S S) (q : Ports Y S T) : Checks c Y Y where
  bit := extend q M.bit
  phase := extend q M.phase
  bit_ker x := (extend_zero _ _ x).trans (M.bit_ker _)
  phase_ker x := (extend_zero _ _ x).trans (M.phase_ker _)

omit [DecidableEq S] [DecidableEq T] [DecidableEq Y] in
theorem extension (q : Ports Y S T) (f : Check I S) (a : Check.Spread f D)
    (b : Check.Spread (Check.trans f) D) (k : Check.Fills f C) :
    Check.Spread (extend q f) D ∧ Check.Spread (Check.trans (extend q f)) D ∧
      Check.Fills (extend q f) C := by
  have u (x) : weight (extend q f x) = weight (f x) := by
    rw [q.split_weight,extend_at]
    simp [weight]
  refine ⟨fun x => (u x).le.trans (a x),?_,?_⟩
  · intro x
    have j : Check.trans (extend q f) x = Check.trans f (q.split x).1 := by
      apply pair_ext
      intro y
      rw [Check.paired,Check.paired,q.pair_split x,extend_at]
      simp
    rw [j,q.split_weight]
    exact (b _).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  intro x
  obtain ⟨y,hy,h⟩ := k x
  refine ⟨y,q.split.injective ?_,by rw [u]; exact h⟩
  rw [extend_at,extend_at,hy]

omit [DecidableEq S] [DecidableEq T] [DecidableEq Y] in
theorem padded (h : Block M D C R) (q : Ports Y S T) : Block (pad M q) D C R := by
  obtain ⟨a,b,j⟩ := extension q M.bit h.bitCol h.bitRow h.bitFill
  obtain ⟨x,y,k⟩ := extension q M.phase h.phaseCol h.phaseRow h.phaseFill
  exact ⟨a,b,x,y,j,k,h.dist⟩

end Block

namespace Ports

variable {A : Type} (b : Ports L I J) {G : Hardware L} {c : CSS I A}

omit [Fintype L] in
omit [DecidableEq J] in
theorem wires (M : Check I J) : includes G (b.fabric M) ↔ b.covered G M := by
  constructor
  · intro h i j ne
    apply h
    apply decide_eq_true
    exact ⟨b.apart _ _,(i,j),by simp [contacts,ne],by simp [link,Gate.onSites],
      by simp [link,Gate.onSites]⟩
  intro h x y e
  obtain ⟨ne,⟨i,j⟩,v,h₁,h₂⟩ := of_decide_eq_true e
  have edge := h i j (Finset.mem_filter.mp v).2
  simp only [link,Gate.onSites,Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · contradiction
  · exact edge
  · rw [G.symm]; exact edge
  · contradiction

omit [Fintype L] [DecidableEq J] in
theorem covers (M : Checks c J J) :
    includes G (b.patch M) ↔ b.covered G M.bit ∧ b.covered G M.phase := by
  rw [← wires,← wires]
  constructor
  · intro h
    exact ⟨fun i j k => h i j (by simp [patch,overlay,k]),
      fun i j k => h i j (by simp [patch,overlay,k])⟩
  rintro ⟨h,k⟩ i j e
  simp only [patch,overlay,Bool.or_eq_true] at e
  exact e.elim (h i j) (k i j)

end Ports

namespace Rack
open Ports Block Ready
variable {A B Y K P S T : Type} [Fintype A] [Fintype K] [Fintype P] [DecidableEq A]
  [DecidableEq K] [DecidableEq P] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  (o : Ports L A J) (p : Ports A K P) (q : Ports J S T) {G : Hardware L}

def other : Ports (K ⊕ J) T (K ⊕ S) :=
  ⟨((Equiv.sumCongr (Equiv.refl K) q.site).trans (Equiv.sumAssoc _ _ _).symm).trans
    (Equiv.sumComm _ _)⟩

omit [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L] [Fintype A] [Fintype K]
    [Fintype P] [DecidableEq K] [DecidableEq P] [Fintype S] [Fintype T] [DecidableEq S]
    [DecidableEq T] in
theorem loaded {f : Check K S} {g : Check P T}
    (h : o.covered G (p.parallel q f g)) :
    o.covered G (load p (extend q f)) := by
  intro i j ne
  obtain ⟨v,rfl⟩ := q.site.symm.surjective j
  cases v with
  | inl s =>
    apply h
    have he : (p.parallel q f g (Pi.single i 1)) (q.data s) =
        load p (extend q f) (Pi.single i 1) (q.data s) := by
      change (q.split (p.parallel q f g (Pi.single i 1))).1 s =
        (q.split (extend q f (p.split (Pi.single i 1)).1)).1 s
      rw [at_parallel,extend_at]
    exact fun h0 => ne (he.symm.trans h0)
  | inr t =>
    exact (ne (congrFun (congrArg Prod.snd (extend_at q f (p.split (Pi.single i 1)).1)) t)).elim

omit [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L] [Fintype A] [Fintype K]
    [Fintype P] [DecidableEq K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] in
theorem left_over {f : Check K S} {g : Check P T}
    (h : o.covered G (p.parallel q f g)) :
    (retire o p).covered G (extend (other (K:=K) q) g) := by
  let a := other (K:=K) q
  intro i j ne
  obtain ⟨v,rfl⟩ := a.site.symm.surjective j
  cases v with
  | inl s =>
    have he : (p.parallel q f g (Pi.single (p.work i) 1)) (q.work s) =
        extend a g (Pi.single i 1) (a.data s) := by
      have u : (p.split (Pi.single (p.work i) 1)).2 = Pi.single i 1 := by
        funext j
        change (Pi.single (p.work i) 1 : Word A) (p.work j) = _
        simp [Pi.single_apply]
      change (q.split (p.parallel q f g (Pi.single (p.work i) 1))).2 s =
        (a.split (extend a g (Pi.single i 1))).1 s
      rw [at_parallel,extend_at]
      simp only [u]
    exact h (p.work i) (q.work s) (by rw [he]; exact ne)
  | inr t =>
    exact (ne (congrFun (congrArg Prod.snd (extend_at a g (Pi.single i 1))) t)).elim

variable [Fintype B] [Fintype Y] [DecidableEq B] [DecidableEq Y]

theorem less {m n D C R d t v : ℕ} {g : Bank m n}
    (terms : Terms g D C R d t) (h : v ≤ t) : Terms g D C R d v := by
  have k : inside v g.cap ≤ inside t g.cap := Nat.add_le_add_left h _
  exact ⟨terms.price,terms.margin,terms.slots,terms.fee,terms.room,k.trans terms.middle,
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 k) _).trans terms.comparison⟩

omit [DecidableEq S] [DecidableEq T] in
/-- Simultaneous preparation and destructive read guarantees for a new
block in front of arbitrary retained blocks. The common physical graph
only has to contain the recovery patch of the combined block. -/
theorem service {m n D C R d : ℕ} {g : Bank m n} (o : Ports (Fin n) A J)
    {new : CSS K (Word I)} {old : CSS P Y} {M : Checks new S S} {N : Checks old T T}
    (h : Block M D C R) (k : Block N D C R) (add : new.Additive) (e : B ≃ Word I × Y)
    (wire : includes g.layout.graph (o.patch (p.checks q e M N)))
    (terms : Terms g D C R d (budget d g.cap g.cap + 2*C*budget d g.cap g.cap))
    (dep : 2*D+3 ≤ d) :
    let live := frame o (p.together new old e)
    let before := frame (retire o p) old
    (Address.Protected g live ∧ Address.Protected g before) ∧
    ∀ X, g.Lift before live 1 (CSS.seed X e) ∧ g.Paths live before 1 (CSS.measure X e) := by
  let joint := p.together new old e
  have both := h.product k p q e
  have hw := (o.covers _).mp wire
  have separate : includes g.layout.graph
      ((retire o p).patch (pad N (other (K:=K) q))) :=
    ((retire o p).covers _).mpr
      ⟨left_over o p q (f:=M.bit) (g:=N.bit) hw.1,
        left_over o p q (f:=M.phase) (g:=N.phase) hw.2⟩
  have interaction : Together p joint new old e := p.together_encode new old e
  let a := both.install o wire
  let b := (k.padded (other (K:=K) q)).install (retire o p) separate
  have work := less terms (Nat.le_add_right _ _)
  have enough : budget d g.cap g.cap ≤ R :=
    (Nat.le_add_left _ _).trans work.middle
  have j := h.padded q
  refine ⟨⟨fun _ _ _ _ => both.dist.mono terms.room,
    fun _ _ _ _ => k.dist.mono terms.room⟩,fun X =>
    ⟨?_,observe p b work (by omega) e interaction add X (h.dist.mono enough)⟩⟩
  cases X
  · exact feed p a terms dep e interaction add (pad M q) false j.phaseFill
      j.phaseCol j.phaseRow (loaded o p q (f:=M.phase) (g:=N.phase) hw.2)
  exact feed p a terms dep e interaction add (pad M q) true j.bitFill j.bitCol j.bitRow
    (loaded o p q (f:=M.bit) (g:=N.bit) hw.1)

end Rack

namespace Ports
variable (b : Ports L I J)

def within (G : Hardware L) : Hardware I where
  adj i j := G.adj (b.data i) (b.data j)
  simple _ := G.simple _
  symm _ _ := G.symm _ _

def liftSlice (u : Slice I) : Slice L :=
  ⟨(Padding.request b.data u.layer).gates,(Padding.request b.data u.layer).disjoint⟩

omit [Fintype J] [DecidableEq J] in
omit [DecidableEq I] in
theorem port_zero : b.port 0 = wire (Padding.put b.data) := by
  unfold port
  congr 1
  funext x
  apply b.split.symm_apply_eq.mpr
  apply Prod.ext
  · exact funext fun i => (Padding.at_image b.data x i).symm
  exact funext fun j => (Padding.off_image b.data x
    (show ¬∃ i, b.data i = b.work j from fun ⟨i,h⟩ => b.apart i j h)).symm

omit [Fintype J] [DecidableEq J] in
theorem embed_run {G : Hardware L} {d : ℕ} {U : Mat (Word I)}
    (h : realizes (b.within G) d U) :
    ∃ V, realizes G d V ∧ V * b.port 0 = b.port 0 * U := by
  obtain ⟨l,hl,t,rfl⟩ := h
  refine ⟨eval (l.map b.liftSlice),⟨_,?_,by simpa using t,rfl⟩,?_⟩
  · intro v hv g hg
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    have hw := hl u hu f hf
    refine ⟨by have a := hw.1; cases f <;> exact a,?_⟩
    intro i hi j hj ne
    rw [Padding.sites] at hi hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hj
    exact hw.2 _ hx _ hy (fun e => ne (congrArg b.data e))
  rw [b.port_zero]
  clear hl t
  induction l with
  | nil => simp [eval]
  | cons u l ih =>
    rw [List.map_cons,eval,eval]
    change eval (l.map b.liftSlice) * gatesOp (u.ops.map (Padding.move b.data)) *
        wire (Padding.put b.data) = _
    rw [Padding.gates,ih,Matrix.mul_assoc]

end Ports

namespace Ready
open Ports

variable {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
  {m n D C R d : ℕ} {g : Bank m n} {c : CSS I A} {c' : CSS I B}
  {b : Ports (Fin n) I J}

theorem logical (u : Ready b c' g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap))
    {U : Mat (Word I)} (net : realizes (b.within g.layout.graph) d U) (V : Op B A)
    (act : U * c.encode = c'.encode * V) :
    g.Lift (frame b c) (frame b c') 1 V := by
  obtain ⟨W,hw,w⟩ := b.embed_run net
  exact u.full terms hw V 0 (by rw [← Matrix.mul_assoc,w,Matrix.mul_assoc,act])

theorem diagonal_gate (u : Ready b c g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap))
    (f : Word I → ℂ) (v : A → ℂ)
    (net : realizes (b.within g.layout.graph) d (diagonal f))
    (eq : ∀ x a, x + c.rep a ∈ c.shifts → f x = v a) :
    g.Lift (frame b c) (frame b c) 1 (diagonal v) :=
  u.logical terms net _ (c.descends f v eq)

theorem addition {K P : Type} [Fintype K] [Fintype P] [DecidableEq K] [DecidableEq P]
    {a : CSS K X} {t : CSS P Y} (p : Ports I K P) (e : A ≃ X × Y)
    (u : Ready b (p.together a t e) g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap)) {D' : ℕ} (dep : 2*D'+1 ≤ d)
    (M : Check K P) (h : p.covered (b.within g.layout.graph) M)
    (j : Check.Spread M D') (k : Check.Spread (Check.trans M) D')
    (hw : ∀ x ∈ a.words, M x ∈ t.words) (hs : ∀ x ∈ a.shifts, M x ∈ t.shifts) :
    let F := frame b (p.together a t e)
    g.Lift F F 1 (wire fun z => e.symm ((e z).1,t.addLabel (M (a.rep (e z).1)) (e z).2)) := by
  have law : wire p.split * (p.together a t e).encode = (a.encode ⊗ₖ t.encode) * wire e := by
    ext ⟨x,y⟩ z
    rw [wire_left,wire_mul_entry,kronecker_apply,p.together_encode]
  refine u.logical terms ((p.network h j k).relax dep) _ ?_
  have step := a.full_shear t M hw hs
  rw [embed,Matrix.mul_assoc,law,Matrix.mul_assoc,← Matrix.mul_assoc (shear M),step,
    Matrix.mul_assoc (a.encode ⊗ₖ t.encode),wire_mul]
  rw [show (p.together a t e).encode = wire p.split.symm * ((a.encode ⊗ₖ t.encode) * wire e)
    by rw [← law,← Matrix.mul_assoc,show wire p.split.symm * wire p.split = 1 from wire_inv p.split.symm,Matrix.one_mul]]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,wire_mul]
  simp [Function.comp_def]

end Ready

namespace Ready
open Ports

variable {m n D C R d : ℕ} {g : Bank m n} {c : CSS I (Word L)}
  {b : Ports (Fin n) I J}

theorem translation (u : Ready b c g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap))
    (depth : 10 ≤ d) (add : c.Additive) (x : Word L) :
    g.Lift (frame b c) (frame b c) 1 (wire fun y => y+x) := by
  apply u.pauli_step terms depth (c.rep x,0)
  rw [← add.translate]
  have h : pauli (c.rep x,0) = wire (fun y => y+c.rep x) := by
    ext i j
    have a : j = i + c.rep x ↔ i = j + c.rep x :=
      ⟨fun v => by rw [v,add_twice],fun v => by rw [v,add_twice]⟩
    simp [pauli,wire,a]
  rw [h]

theorem character_witness (add : c.Additive) (φ : Module.Dual Bit (Word L)) :
    ∃ z, pauli (0,z) * c.encode = c.encode * diagonal (fun x => sgn (φ x)) := by
  let f : c.words →ₗ[Bit] Word L :=
    { toFun x := c.classOf x
      map_add' x y := add.class_add x.property y.property
      map_smul' a x := by
        rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) a with rfl|rfl
        · simpa using add.class_zero
        simp }
  obtain ⟨ψ,hψ⟩ := (φ.comp f).exists_extend
  let z : Word I := fun i => ψ (Pi.single i 1)
  have k (x) (hx : x ∈ c.words) : pair z x = φ (c.classOf x) := by
    unfold z
    rw [pair_dual]
    exact DFunLike.congr_fun hψ ⟨x,hx⟩
  refine ⟨z,?_⟩
  have e : pauli (0,z) = diagonal (fun y => sgn (pair z y)) := by
    ext x y
    by_cases hx : x = y
    · simp [pauli,hx]
    simp [pauli,hx,Ne.symm hx]
  rw [e]
  apply c.descends
  intro x y h
  rw [k x ((c.words.add_mem_iff_left (c.word y)).mp (c.sub h)),c.class_eq h]

theorem character (u : Ready b c g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap))
    (depth : 10 ≤ d) (add : c.Additive) (φ : Module.Dual Bit (Word L)) :
    g.Signs (frame b c) 1 φ := by
  obtain ⟨z,h⟩ := character_witness add φ
  exact u.pauli_step terms depth _ _ h

end Ready

/-- The unrestricted version of R3. For a large entrance the logical
Pauli is retained. Above the report cutoff charge the entire support. -/
theorem unrestricted {A K : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
    {c : CSS I A} (M : Checks c J K) (f : RecoveryFault I J K)
    {ax : Word J → Word I} {az : Word K → Word I} {bad rad U X Y D r B : ℕ}
    (hx : Check.Reliable M.bit ax bad rad U X Y)
    (hz : Check.Reliable M.phase az bad rad U X Y)
    (spread : Check.Spread M.phase D) (dist : c.Corrects r)
    (large : Fintype.card I ≤ B*(bad+1)) (p : Error I) (s : Word J × Word K) :
    ∃ (a q : Error I) (t : ℂ), wt a ≤ (1+(U+B)*(1+D))*f.charge ∧
      M.syndrome q = 0 ∧
      f.actual M ax az s * (pauli p * c.encode) = t • (pauli a * c.encode * c.logical q) ∧
      ((1+D)*f.charge ≤ bad → wt p + U*((1+D)*f.charge) ≤ rad →
        (1+2*X)*wt p + (Y+U)*((1+D)*f.charge) ≤ 2*r → c.logical q = 1) := by
  obtain ⟨t,j⟩ := f.path M ax az p s
  have e := f.noise_bound M spread
  rw [add_mul,one_mul,mul_assoc,add_mul]
  by_cases cut : (1+D)*f.charge ≤ bad
  · obtain ⟨a,q,z,w,h,eq,sm⟩ := M.refresh hx hz dist p f.data (f.noise M) (e.trans cut)
    refine ⟨a,q,t*sgn z,w.trans (Nat.add_le_add f.data_bound
      ((Nat.mul_le_mul_left U e).trans (Nat.le_add_right _ _))),h,by rw [j,eq,smul_smul],?_⟩
    exact fun _ v k => sm ((Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _).trans v)
      ((Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _).trans k)
  have eq : c.logical 0 = 1 := c.trivial_logical c.shifts.zero_mem (fun _ _ => zero_pair _)
  refine ⟨f.data + (M.correction ax az p (f.noise M) + p),0,t,?_,by simp [Checks.syndrome],
    by rw [eq,Matrix.mul_one,j],fun _ _ _ => eq⟩
  have cap := large.trans (Nat.mul_le_mul_left B (show bad+1 ≤ (1+D)*f.charge by omega))
  exact Finset.card_le_univ _ |>.trans (cap.trans (by omega))

/-! ## Simultaneous diagonal phases and signs -/

namespace Box
variable {S T : Finset I} {a b d : ℕ} {U V : Mat (Word I)}

def fits (G : Hardware I) (S : Finset I) (l : List (Slice I)) :=
  ∀ r ∈ l, ∀ g ∈ r.ops, (g.allowed .cliffordT true ∧ g.local G) ∧ g.onSites ⊆ S

def built (G : Hardware I) (S : Finset I) (d : ℕ) (V : Mat (Word I)) :=
  ∃ l, fits G S l ∧ l.length ≤ d ∧ eval l = V

theorem support {l : List (Slice I)} (h : fits G S l) : eval l ∈ on S := by
  have one (r : List (Gate I))
      (ok : ∀ g ∈ r, (g.allowed .cliffordT true ∧ g.local G) ∧ g.onSites ⊆ S) :
      gatesOp r ∈ on S := by
    induction r with
    | nil => exact idle _
    | cons g r ih =>
      have k := ok g (by simp)
      have u : g.op ∈ on S := grow k.2 (gate g k.1.1)
      simpa only [Finset.union_idempotent,gatesOp,eval] using
        times (ih (fun v hv => ok _ (by simp [hv]))) u
  induction l with
  | nil => exact idle _
  | cons r l ih =>
    simpa only [Finset.union_idempotent,gatesOp,eval] using
      times (ih (fun v hv => h _ (by simp [hv]))) (one r.ops (h _ (by simp)))

theorem append (l r : List (Gate I)) : gatesOp (l++r) = gatesOp r * gatesOp l := by
  induction l with
  | nil => simp [gatesOp]
  | cons i l h => simp [gatesOp,h,Matrix.mul_assoc]

omit [Fintype I] in
theorem fits.mono {l : List (Slice I)} (h : fits G S l) (sub : S ⊆ T) : fits G T l :=
  fun r hr g hg => ⟨(h r hr g hg).1,(h r hr g hg).2.trans sub⟩

theorem merge {l r : List (Slice I)} (h : fits G S l) (k : fits G T r)
    (e : Disjoint S T) :
    built G (S ∪ T) (max l.length r.length) (eval l * eval r) := by
  induction l generalizing r with
  | nil =>
    rw [eval,Matrix.one_mul]
    exact ⟨r,k.mono Finset.subset_union_right,le_max_right _ _,rfl⟩
  | cons i l ih =>
    cases r with
    | nil =>
      rw [show eval ([] : List (Slice I)) = 1 from rfl,Matrix.mul_one]
      exact ⟨i::l,h.mono Finset.subset_union_left,le_max_left _ _,rfl⟩
    | cons j r =>
      have h' : fits G S l := fun u hu => h u (by simp [hu])
      have k' : fits G T r := fun u hu => k u (by simp [hu])
      have hi := h i (by simp)
      have kj := k j (by simp)
      obtain ⟨u,hu,t,he⟩ := ih h' k'
      have sep : (j.ops++i.ops).Pairwise (fun a b => Disjoint a.onSites b.onSites) :=
        List.pairwise_append.mpr ⟨j.disjoint,i.disjoint,
          fun v hv w hw => e.symm.mono (kj v hv).2 (hi w hw).2⟩
      refine ⟨⟨_,sep⟩::u,?_,by simp only [List.length_cons]; omega,?_⟩
      · intro f hf v hv
        obtain rfl | w := List.mem_cons.mp hf
        · rcases List.mem_append.mp hv with z|z
          · exact ⟨(kj _ z).1,(kj _ z).2.trans Finset.subset_union_right⟩
          · exact ⟨(hi _ z).1,(hi _ z).2.trans Finset.subset_union_left⟩
        exact hu _ w _ hv
      have comm : eval r * gatesOp i.ops = gatesOp i.ops * eval r := by
        have mem := support (l:=[i]) (G:=G) (S:=S) (by simpa [fits] using hi)
        simp only [eval,Matrix.one_mul] at mem
        exact commute (support k') mem e.symm
      change eval u * gatesOp (j.ops++i.ops) = eval (i::l) * eval (j::r)
      rw [he,append,eval,eval,Matrix.mul_assoc,← Matrix.mul_assoc (eval r),comm]
      simp only [Matrix.mul_assoc]

namespace built

theorem realize (h : built G S d U) : realizes G d U := by
  obtain ⟨l,k,t,rfl⟩ := h
  exact ⟨l,fun i hi g hg => (k _ hi _ hg).1,t,rfl⟩

theorem relax (h : built G S a U) (he : a ≤ b) : built G S b U := by
  obtain ⟨l,k,t,rfl⟩ := h
  exact ⟨l,k,t.trans he,rfl⟩

theorem id (G : Hardware I) (S : Finset I) : built G S 0 1 :=
  ⟨[],by simp [fits],le_rfl,rfl⟩

theorem mul (h : built G S a U) (k : built G S b V) : built G S (a+b) (U*V) := by
  obtain ⟨l,hl,u,rfl⟩ := h
  obtain ⟨r,hr,v,rfl⟩ := k
  exact ⟨r++l,fun g hg => (List.mem_append.mp hg).elim (hr g) (hl g),
    by rw [List.length_append,add_comm]; exact Nat.add_le_add u v,serial r l⟩

theorem pow (h : built G S a U) (n : ℕ) : built G S (n*a) (U^n) := by
  induction n with
  | zero => simpa using id G S
  | succ n ih => rw [Nat.succ_mul,pow_succ]; exact ih.mul h

theorem pair_up (h : built G S d U) (k : built G T d V)
    (e : Disjoint S T) : built G (S∪T) d (U*V) := by
  obtain ⟨l,hl,u,rfl⟩ := h
  obtain ⟨r,hr,v,rfl⟩ := k
  exact (merge hl hr e).relax (max_le u v)

theorem one (g : Gate I) (ok : g.allowed .cliffordT true) (touch : g.local G)
    (hs : g.onSites ⊆ S) : built G S 1 g.op := by
  exact ⟨[⟨[g],by simp⟩],by simpa [fits] using And.intro (And.intro ok touch) hs,le_rfl,
    by simp [eval,gatesOp]⟩

end built

theorem phases {X : Type} (s : Finset X) (foot : X → Finset I) {k D : ℕ}
    (arity : ∀ i ∈ s, (foot i).card ≤ k)
    (degree : ∀ v, (s.filter fun i => v ∈ foot i).card ≤ D)
    (f : X → Word I → ℂ) (h : ∀ j ∈ s, built G (foot j) d (diagonal (f j))) :
    realizes G ((k*D+1)*d) (diagonal fun x => ∏ i ∈ s, f i x) := by
  classical
  obtain ⟨c,hc⟩ := color s foot arity degree
  let part j := s.filter fun i => c i = j
  have parallel (j) (u : Finset X) (sub : u ⊆ part j) :
      built G (u.biUnion foot) d (diagonal fun x => ∏ i ∈ u, f i x) := by
    induction u using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,diagonal_one]
      exact (built.id _ _).relax (Nat.zero_le _)
    | @insert i u ne ih =>
      obtain ⟨hi,ci⟩ := Finset.mem_filter.mp (sub (Finset.mem_insert_self _ _))
      have tail : u ⊆ part j := (Finset.subset_insert i u).trans sub
      have sep : Disjoint (foot i) (u.biUnion foot) := by
        apply Finset.disjoint_left.mpr
        intro y hy t
        obtain ⟨a,ha,w⟩ := Finset.mem_biUnion.mp t
        obtain ⟨sa,ca⟩ := Finset.mem_filter.mp (tail ha)
        exact Finset.disjoint_left.mp (hc i hi a sa (by rintro rfl; contradiction)
          (ci.trans ca.symm)) hy w
      have e := (h _ hi).pair_up (ih tail) sep
      rw [diagonal_mul_diagonal] at e
      simpa only [Finset.biUnion_insert,Finset.prod_insert ne] using e
  have all (u : Finset (Fin (k*D+1))) :
      realizes G (u.card*d) (diagonal fun x => ∏ j ∈ u, ∏ i ∈ part j, f i x) := by
    induction u using Finset.induction_on with
    | empty => simp [realizes.id]
    | @insert i u ne ih =>
      have e := (parallel i _ (Finset.Subset.refl _)).realize.mul ih
      rw [diagonal_mul_diagonal] at e
      simpa only [Finset.card_insert_of_notMem ne,Finset.prod_insert ne,add_mul,one_mul,
        add_comm d] using e
  simpa [part,Finset.prod_fiberwise] using all Finset.univ

open Grouped

def phaseT (x : Bit) := omegaPhase 3 ^ x.val

def complete (G : Hardware I) (S : Finset I) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.adj i j

theorem single (G : Hardware I) {i : I} (hi : i ∈ S) :
    built G S 1 (diagonal fun x : Word I => phaseT (x i)) := by
  have e : diagonal (fun x : Word I => phaseT (x i)) = (Gate.rot 3 i).op := by
    rw [Gate.op,rotK]
    congr 1
    funext x
    rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) (x i) with u|u <;> simp [phaseT,u]
  rw [e]
  exact built.one _ (Or.inl rfl) (by simp [Gate.local,Gate.onSites]) (by simpa [Gate.onSites])

theorem toggle (w : complete G S) {i j : I} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    {f : Word I → ℂ} (h : built G S d (diagonal f)) :
    built G S (1+d+1) (diagonal fun x => f (controller j (fun y => y i) x)) := by
  let a := Gate.cx i j ne
  have sub : a.onSites ⊆ S := by
    intro v hv
    simp [a,Gate.onSites] at hv
    rcases hv with rfl|rfl <;> assumption
  have k := built.one (G:=G) a (by trivial)
    (fun x hx y hy => w _ (sub hx) _ (sub hy)) sub
  have t := (k.mul h).mul k
  have e : a.op * diagonal f * a.op = diagonal fun x => f (controller j (fun y => y i) x) := by
    ext y x
    change (wire (controller j (fun y => y i)) * diagonal f *
      wire (controller j (fun y => y i))) y x = _
    rw [wire_mul_entry,mul_diagonal]
    have v : controller j (fun y => y i) (controller j (fun y => y i) x) = x := by
      simp [controller,ne,add_twice]
    by_cases he : y=x <;> simp [wire,v,he]
  rwa [e] at t

theorem duo (w : complete G S) {i j : I} (hi : i ∈ S) (hj : j ∈ S) :
    built G S 3 (diagonal fun x : Word I => phaseT (x i+x j)) := by
  by_cases e : i = j
  · subst i
    simp only [CharTwo.add_self_eq_zero,show phaseT 0 = 1 by simp [phaseT],diagonal_one]
    exact (built.id _ _).relax (by decide)
  have t := toggle w hj hi (Ne.symm e) (single _ hi)
  simpa [controller] using t

theorem trio (w : complete G S) {i j k : I} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
    built G S 5 (diagonal fun x : Word I => phaseT (x i+x j+x k)) := by
  by_cases e : i = j
  · subst i
    simp only [CharTwo.add_self_eq_zero,zero_add]
    exact (single G hk).relax (by decide)
  by_cases h : i = k
  · subst k
    have j (x y : Bit) : x+y+x = y := by rw [add_comm x,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    simp only [j]
    exact (single G hj).relax (by decide)
  have t := toggle w hk hi (Ne.symm h) (duo w hi hj)
  simpa [controller,Ne.symm e,add_right_comm] using t

theorem triple (w : complete G S) {i j k : I} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
    built G S 71 (diagonal fun x : Word I => sgn (x i*x j*x k)) := by
  have m := (((single G hi).mul (single G hj)).mul (single G hk)).mul (trio w hi hj hk)
  have n := (((duo w hi hj).mul (duo w hi hk)).mul (duo w hj hk)).pow 7
  have h := m.mul n
  simp only [diagonal_mul_diagonal,diagonal_pow,Pi.pow_apply] at h
  have law (a b c : Bit) :
      phaseT a * phaseT b * phaseT c * phaseT (a+b+c) *
      (phaseT (a+b) * phaseT (a+c) * phaseT (b+c))^7 = sgn (a*b*c) := by
    rw [← clifford_ccz]
    dsimp only [phaseT]
    rw [mul_pow,mul_pow,mul_inv,mul_inv,← inv_pow,← inv_pow,← inv_pow,inverse_t]
    simp only [← pow_mul]
    simp [Nat.mul_comm]
  simp only [law] at h
  exact h

end Box

/-- One table of triples. A repeated coordinate gives a quadratic
or a linear monomial. All masks, including coefficient sums, use the
same incidence lists. -/
structure Table (I X : Type) [DecidableEq I] (D : ℕ) where
  terms : Finset X
  i : X → I
  j : X → I
  k : X → I
  degree : ∀ v, (terms.filter fun x => v ∈ ({i x,j x,k x} : Finset I)).card ≤ D

namespace Table
variable {D : ℕ} {X : Type} (a : Table I X D)

def support (x : X) : Finset I := {a.i x,a.j x,a.k x}
def graph := links a.terms a.support
def phase (v : X → Bit) (y : Word I) :=
  ∑ x ∈ a.terms, v x * (y (a.i x) * y (a.j x) * y (a.k x))

omit [Fintype I] in
theorem arity (x) (_ : x ∈ a.terms) : (a.support x).card ≤ 3 := by
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem fixed : a.graph.bounded (D*3) := links_degree _ _ a.arity a.degree

theorem compile (h : Ports.includes G a.graph) (v : X → Bit) :
    realizes G ((3*D+1)*71) (diagonal fun x => sgn (a.phase v x)) := by
  unfold phase
  simp only [Grouped.Mix.sgn_sum]
  apply Box.phases _ _ a.arity a.degree
  intro j hj
  have ok : Box.complete G (a.support j) := by
    intro x hx y hy ne
    exact h _ _ (decide_eq_true ⟨ne,j,hj,hx,hy⟩)
  rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) (v j) with t|t
  · simp only [t,zero_mul,sgn_zero,diagonal_one]
    exact (Box.built.id _ _).relax (by decide)
  simp only [t,one_mul]
  exact Box.triple ok (by simp [support]) (by simp [support]) (by simp [support])

open Ready Ports

theorem signs {m n d C R H : ℕ} {g : Bank m n} {A : Type} [Fintype A] [DecidableEq A]
    {c : CSS I A} {b : Ports (Fin n) I J}
    (u : Ready b c g.layout.graph H C R)
    (terms : Terms g H C R d (budget d g.cap g.cap)) (depth : (3*D+1)*71 ≤ d)
    (h : includes (b.within g.layout.graph) a.graph) (v : X → Bit) (f : A → Bit)
    (common : ∀ y z, y + c.rep z ∈ c.shifts → a.phase v y = f z) :
    g.Signs (frame b c) 1 f :=
  u.diagonal_gate terms _ _ ((a.compile h v).relax depth)
    (fun y z hz => congrArg sgn (common y z hz))

/-- The conclusion applies to a sum with arbitrarily many chosen
coefficients without serializing the summands. -/
theorem sum {m n d C R H : ℕ} {g : Bank m n} {A : Type} [Fintype A] [DecidableEq A]
    {c : CSS I A} {b : Ports (Fin n) I J}
    (u : Ready b c g.layout.graph H C R)
    (terms : Terms g H C R d (budget d g.cap g.cap)) (depth : (3*D+1)*71 ≤ d)
    (h : includes (b.within g.layout.graph) a.graph)
    {Y : Type} (s : Finset Y) (v : Y → X → Bit) (f : Y → A → Bit)
    (common : ∀ i ∈ s, ∀ y z, y + c.rep z ∈ c.shifts → a.phase (v i) y = f i z) :
    g.Signs (frame b c) 1 (fun z => ∑ i ∈ s, f i z) := by
  apply a.signs u terms depth h (fun x => ∑ i ∈ s, v i x)
  intro y z hz
  unfold phase
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => common _ hi _ _ hz

end Table

/-! ## Arbitrary bounded local functions in the length-four calculation

One zero target and one borrowed bit suffice. The auxiliary bit is
restored for both starting values. Its role is exchanged with the
target on each recursive call. Every occurrence of a controlled gate
below is synthesized in the specified row.
-/

namespace Box
open Grouped
variable {S : Finset I} {t u : I} {d : ℕ}

theorem conditioned (ht : t ∈ S) (f : Word I → Bit)
    (ind : ∀ x y, (∀ i, i ≠ t → x i = y i) → f x = f y)
    (phase : built G S d (diagonal fun x => sgn (x t*f x))) :
    built G S (1+(d+1)) (wire (controller t f)) := by
  have a : built G S 1 (H {t}) := by
    rw [show ({t} : Finset I) = insert t ∅ from rfl,H_insert (by simp),H_empty,Matrix.one_mul]
    exact built.one (.had t) trivial (by simp [Gate.local,Gate.onSites]) (by simpa [Gate.onSites])
  have eq : H {t} * wire (controller t f) = diagonal (fun x => sgn (x t*f x)) * H {t} := by
    ext y x
    rw [wire_mul_entry,controller,H_shift (by simp),diagonal_mul]
    by_cases h : Agree {t} y x
    · rw [ind y x (fun i e => h i (by simpa using e))]
    simp [H,h]
  have j := a.mul (phase.mul a)
  rwa [← eq,← Matrix.mul_assoc,H_sq,Matrix.one_mul] at j

theorem and_gate (w : complete G S) (ht : t ∈ S) (hu : u ∈ S)
    {i : I} (hi : i ∈ S) (ut : u ≠ t) (it : i ≠ t) (b : Bit) :
    built G S 144 (wire (controller t fun x => x u*(x i+b))) := by
  refine conditioned (d:=142) ht _ (fun x y h => by rw [h u ut,h i it]) ?_
  have a := triple w ht hu hi
  rcases (show ∀ z : Bit, z = 0 ∨ z = 1 by decide) b with rfl | rfl
  · simp only [add_zero,← mul_assoc]
    exact a.relax (by decide)
  have k := a.mul (triple w ht hu hu)
  have sq : ∀ z : Bit, z*z = z := by decide
  rw [diagonal_mul_diagonal] at k
  simp only [mul_assoc,sq,← sgn_add,← mul_add] at k
  simpa only [mul_add,mul_one,mul_assoc,sgn_add] using k

def matchBit (T : Finset I) (z x : Word I) : Bit :=
  ∏ i ∈ T, (x i+(1+z i))

omit [Fintype I] in
theorem unaffected (T : Finset I) (z x : Word I) (v : Bit) (h : t ∉ T) :
    matchBit T z (x + Pi.single t v) = matchBit T z x := by
  unfold matchBit
  apply Finset.prod_congr rfl
  intro i hi
  simp [show i ≠ t from fun e => h (e ▸ hi)]

theorem commutator {i : I} (T : Finset I) (z : Word I)
    (ut : u ≠ t) (it : i ≠ t) (iu : i ≠ u) (off₁ : t ∉ T) (off₂ : u ∉ T)
    (fresh : i ∉ T) :
    let g := controller u (matchBit T z)
    let f := controller t (fun x => x u * (x i+(1+z i)))
    wire f * wire g * wire f * wire g = wire (controller t (matchBit (insert i T) z)) := by
  intro g f
  rw [wire_mul,wire_mul,wire_mul]
  congr 1
  funext x
  let a := matchBit T z x
  let b := x i+(1+z i)
  have same : matchBit T z (f (g x)) = a := by
    unfold f g controller
    rw [unaffected _ _ _ _ off₁,unaffected _ _ _ _ off₂]
  have v : f (g x) = x + Pi.single u a + Pi.single t ((x u+a)*b) := by
    simp [f,g,controller,iu,b,a]
  have j : g (f (g x)) = x + Pi.single t ((x u+a)*b) := by
    change f (g x) + Pi.single u (matchBit T z (f (g x))) = _
    rw [same,v,add_right_comm,add_twice]
  have e : matchBit (insert i T) z x = a*b := by
    unfold matchBit
    rw [Finset.prod_insert fresh,mul_comm]
    rfl
  change f (g (f (g x))) = x + Pi.single t (matchBit (insert i T) z x)
  rw [j,e]
  simp only [f,controller,Pi.add_apply,Pi.single_eq_of_ne ut,Pi.single_eq_of_ne it,add_zero]
  change x + Pi.single t ((x u+a)*b) + Pi.single t (x u*b) = _
  rw [add_assoc,← Pi.single_add,add_mul,add_comm (x u * b),add_assoc (a*b),CharTwo.add_self_eq_zero,add_zero]

def steps : ℕ → ℕ
  | 0 => 73
  | n+1 => 144 + steps n + 144 + steps n

theorem mark (w : complete G S) (T : Finset I) (z : Word I)
    (sub : T ⊆ S) {t u : I} (ht : t ∈ S) (hu : u ∈ S)
    (ne : u ≠ t) (ot : t ∉ T) (ou : u ∉ T) :
    built G S (steps T.card) (wire (controller t (matchBit T z))) := by
  induction T using Finset.induction_on generalizing t u with
  | empty =>
    refine conditioned (d:=71) ht _ (fun x y _ => by simp [matchBit]) ?_
    have sq : ∀ x : Bit, x*x = x := by decide
    simpa only [matchBit,Finset.prod_empty,mul_one,sq] using triple w ht ht ht
  | @insert i T h ih =>
    simp only [Finset.mem_insert,not_or] at ot ou
    obtain ⟨it,ot⟩ := ot
    obtain ⟨iu,ou⟩ := ou
    have g := ih ((Finset.subset_insert i T).trans sub) hu ht ne.symm ou ot
    have f := and_gate w ht hu (sub (Finset.mem_insert_self _ _)) ne (Ne.symm it) (1+z i)
    have k := ((f.mul g).mul f).mul g
    rw [Finset.card_insert_of_notMem h,steps,← commutator T z ne (Ne.symm it) (Ne.symm iu) ot ou h]
    exact k

def restriction (T : Finset I) (x : Word I) : Word T := fun i => x i

def pattern (T : Finset I) (z : Word T) : Word I :=
  fun i => if h : i ∈ T then z ⟨i,h⟩ else 0

omit [Fintype I] in
theorem match_correct (T : Finset I) (z : Word T) (x : Word I) :
    matchBit T (pattern T z) x = if restriction T x = z then 1 else 0 := by
  unfold matchBit
  by_cases h : restriction T x = z
  · subst z
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro i hi
    have a : ∀ b : Bit, b+(1+b) = 1 := by decide
    simp [pattern,hi,restriction,a]
  rw [ite_eq_right h]
  obtain ⟨⟨i,hi⟩,u⟩ := Function.ne_iff.mp h
  apply Finset.prod_eq_zero hi
  have a : ∀ b c : Bit, b ≠ c → b+(1+c) = 0 := by decide
  simpa only [pattern,dite_eq_left hi,restriction] using a _ _ u

def price (n : ℕ) := 2^n * (steps n + 7 + steps n)

theorem series {Y : Type} (s : Finset Y) (f : Y → Word I → ℂ)
    (h : ∀ i, built G S d (diagonal (f i))) :
    built G S (s.card*d) (diagonal fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using built.id G S
  | @insert i s hi ih =>
    have k := (h i).mul ih
    rw [diagonal_mul_diagonal] at k
    simpa only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm d] using k

open Letter.Phase

theorem local_function (w : complete G S) (T : Finset I) (sub : T ⊆ S)
    (ht : t ∈ S) (hu : u ∈ S) (ne : u ≠ t) (ot : t ∉ T) (ou : u ∉ T)
    (v : Word T → Digit) :
    ∃ f : Word I → ℂ, built G S (price T.card) (diagonal f) ∧ ∀ x, x t = 0 →
      f x = omegaPhase 3 ^ (v (restriction T x)).val := by
  let g (z : Word T) := controller t (matchBit T (pattern T z))
  let h (z : Word T) (x : Word I) := phaseT (g z x t) ^ (v z).val
  have one (z : Word T) : built G S (steps T.card + 7 + steps T.card) (diagonal (h z)) := by
    have j := mark w T (pattern T z) sub ht hu ne ot ou
    have k := (single G ht).pow (v z).val
    rw [diagonal_pow] at k
    have l := (j.mul (k.relax (show (v z).val * 1 ≤ 7 by
      have := (v z).val_lt; omega))).mul j
    have e : wire (g z) * diagonal ((fun x : Word I => phaseT (x t)) ^ (v z).val) *
        wire (g z) = diagonal (h z) := by
      ext y x
      have a : g z (g z x) = x := by
        simp only [g,controller,unaffected T _ _ _ ot,add_twice]
      rw [wire_mul_entry,mul_diagonal]
      by_cases eq : y=x <;> simp [wire,a,eq,h]
    rw [← e]
    exact l
  refine ⟨fun x => ∏ z, h z x,?_,fun x zero => ?_⟩
  · have k := series Finset.univ h one
    simpa [price,Word,Bit,ZMod.card] using k
  dsimp only
  rw [Finset.prod_eq_single (restriction T x)]
  · simp [h,phaseT,g,controller,zero,match_correct]
  · intro z _ hz
    simp [h,phaseT,g,controller,zero,match_correct,Ne.symm hz]
  simp

theorem price_mono {a b : ℕ} (h : a ≤ b) : price a ≤ price b := by
  have e : steps a ≤ steps b := by
    induction h with
    | refl => exact le_rfl
    | step _ ih => rw [steps]; omega
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) h) (by omega)

end Box

/-- The same incidence table is used for every choice of truth tables.
Its target and borrowed bit are both counted as work positions. -/
structure Local (I J X : Type) [Fintype X] [DecidableEq I] (k D : ℕ) where
  input : X → Finset I
  registers : X × Bool ↪ J
  arity : ∀ x, (input x).card ≤ k
  degree : ∀ i, (Finset.univ.filter fun x => i ∈ input x).card ≤ D

namespace Local
open Ports Box Letter.Phase

variable {X A : Type} [Fintype X] {k D : ℕ} (s : Local I J X k D) (b : Ports L I J)

def data (x : X) := (s.input x).map b.data
def tmp (x : X) (a : Bool) := b.work (s.registers (x,a))
def patch (x : X) : Finset L := insert (s.tmp b x false) (insert (s.tmp b x true) (s.data b x))
def graph := links Finset.univ (s.patch b)

def depth (k D : ℕ) := ((k+2)*(D+1)+1)*price k

omit [Fintype I] [Fintype J] [Fintype L] [DecidableEq J] in
theorem width (x : X) (_ : x ∈ (Finset.univ : Finset X)) : (s.patch b x).card ≤ k+2 := by
  have h : (s.data b x).card ≤ k := by simpa [data] using s.arity x
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ h)))

omit [Fintype I] [Fintype J] [Fintype L] in
theorem incidence (v : L) : (Finset.univ.filter fun x => v ∈ s.patch b x).card ≤ D+1 := by
  obtain ⟨i,rfl⟩ := b.site.symm.surjective v
  cases i with
  | inl i =>
    change (Finset.univ.filter fun x => b.data i ∈ s.patch b x).card ≤ _
    simpa [patch,tmp,data,b.apart] using (s.degree i).trans (Nat.le_succ D)
  | inr j =>
    let u := Finset.univ.filter fun x => b.work j ∈ s.patch b x
    have h : u.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have pair (z) (hz : z ∈ u) : ∃ a, s.registers (z,a) = j := by
        simp [u,patch,tmp,data,b.apart] at hz
        rcases hz with q|q
        · exact ⟨false,q.symm⟩
        exact ⟨true,q.symm⟩
      obtain ⟨a,ha⟩ := pair x hx
      obtain ⟨c,hc⟩ := pair y hy
      exact congrArg Prod.fst (s.registers.injective (ha.trans hc.symm))
    exact h.trans (by omega)

omit [Fintype I] [Fintype J] in
theorem bounded : (s.graph b).bounded ((D+1)*(k+2)) :=
  links_degree _ _ (s.width b) (s.incidence b)

def supported (v : X → Word I → Digit) := ∀ j, ∀ x y : Word I,
  (∀ i ∈ s.input j, x i = y i) → v j x = v j y

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem one {G : Hardware L} (w : includes G (s.graph b))
    (v : X → Word I → Digit) (h : s.supported v) (j : X) :
    ∃ f : Word L → ℂ, built G (s.patch b j) (price k) (diagonal f) ∧
      ∀ x : Word I, f (b.split.symm (x,0)) = omegaPhase 3 ^ (v j x).val := by
  have w' : complete G (s.patch b j) := fun x hx y hy e =>
    w _ _ (decide_eq_true ⟨e,j,Finset.mem_univ _,hx,hy⟩)
  have aux (a : Bool) : s.tmp b j a ∉ s.data b j := by simp [tmp,data,b.apart]
  let φ : Word (s.data b j) → Digit :=
    fun z => v j (b.split (pattern (s.data b j) z)).1
  obtain ⟨f,kf,hf⟩ := local_function w' (s.data b j)
    (by intro i hi; simp [patch,hi])
    (t:=s.tmp b j false) (u:=s.tmp b j true)
    (by simp [patch]) (by simp [patch]) (by simp [tmp]) (aux _) (aux _) φ
  refine ⟨f,kf.relax (price_mono (by simpa [data] using s.arity j)),fun x => ?_⟩
  have e : b.split.symm (x,0) (s.tmp b j false) = 0 :=
    congrFun (congrArg Prod.snd (b.split.apply_symm_apply (x,0))) (s.registers (j,false))
  rw [hf _ e]
  have z : φ (restriction (s.data b j) (b.split.symm (x,0))) = v j x := by
    apply h j
    intro i hi
    have mem : b.data i ∈ s.data b j := Finset.mem_map.mpr ⟨i,hi,rfl⟩
    change pattern (s.data b j) _ (b.data i) = _
    rw [pattern,dite_eq_left mem]
    exact congrFun (congrArg Prod.fst (b.split.apply_symm_apply (x,0))) i
  rw [z]

def phase (v : X → Word I → Digit) (x : Word I) := ∏ j, omegaPhase 3 ^ (v j x).val

omit [Fintype J] in
theorem compile {G : Hardware L} (w : includes G (s.graph b))
    (v : X → Word I → Digit) (h : s.supported v) :
    ∃ V, realizes G (depth k D) V ∧ V * b.port 0 = b.port 0 * diagonal (phase v) := by
  choose f ok val using s.one b w v h
  refine ⟨_,phases _ _ (s.width b) (s.incidence b) f (fun j _ => ok j),?_⟩
  ext y x
  rw [diagonal_mul,mul_diagonal,port]
  by_cases e : y = b.split.symm (x,0)
  · subst y
    simp [wire,val,phase]
  simp [wire,e]

open Ready
variable [Fintype A] [DecidableEq A] {m n H C R d : ℕ} {g : Bank m n}
    {c : CSS I A} {o : Ports (Fin n) I J}

/-- Lifting with equality on the full physical fibres. This also lets
a length-four phase include a correcting character. -/
theorem lift (u : Ready o c g.layout.graph H C R)
    (terms : Terms g H C R d (budget d g.cap g.cap)) (dep : depth k D ≤ d)
    (w : includes g.layout.graph (s.graph o))
    (v : X → Word I → Digit) (h : s.supported v) (q : A → ℂ)
    (eq : ∀ x a, x + c.rep a ∈ c.shifts → phase v x = q a) :
    g.Lift (frame o c) (frame o c) 1 (diagonal q) := by
  obtain ⟨U,hU,j⟩ := s.compile o w v h
  exact u.full terms (hU.relax dep) _ 0 (by
    rw [← Matrix.mul_assoc,j,Matrix.mul_assoc,c.descends _ _ eq])

end Local

open Ready Ports

def Table.place {m n d C R H D r : ℕ} {g : Bank m n} {A X Y U : Type}
    [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    {c : CSS I A} {b : Ports (Fin n) I J} {src : Frame n X} {load : X → A}
    (a : Table I Y D) (u : Ready b c g.layout.graph H C R)
    (terms : Terms g H C R d (budget d g.cap g.cap)) (depth : (3*D+1)*71 ≤ d)
    (w : includes (b.within g.layout.graph) a.graph)
    (path : g.Load src (frame b c) r load) (hr : 1 ≤ r)
    (v : U → Y → Bit) (f : U → A → Bit)
    (common : ∀ i y z, y + c.rep z ∈ c.shifts → a.phase (v i) y = f i z) :
    Address.Placement g src r U where
  Y := A
  temp := frame b c
  load := load
  path := path
  localBit := f
  available := fun _ s k => Bank.Lift.weaken
    (a.sum u terms depth w s (v ∘ k) (f ∘ k) (fun i _ => common (k i))) hr

namespace Local
open Letter.Phase

omit [Fintype I] [DecidableEq I] in
theorem phase_eq {X : Type} [Fintype X] (v : X → Word I → Digit) (x : Word I) :
    phase v x = omegaPhase 3 ^ (∑ j, v j x).val := by
  classical
  have root : omegaPhase 3 ^ 8 = 1 := by
    rw [show 8 = 2*2*2 from rfl,pow_mul,pow_mul,Grouped.lower 2,Grouped.lower 1,Grouped.minus_one]
    norm_num
  have r (n : ℕ) : omegaPhase 3 ^ (n%8) = omegaPhase 3 ^ n := by
    calc
      _ = omegaPhase 3 ^ (n%8 + 8*(n/8)) := by rw [pow_add,pow_mul,root,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  unfold phase
  induction (Finset.univ : Finset X) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,ih,ZMod.val_add,r,pow_add]

/-- The Pauli sign in the normalization is applied inside the same
interval. In particular no extra sweep or second copy of the load is
required when the permitted number of passes is one. -/
theorem fixed {m n H C R d D k : ℕ} {g : Bank m n} {X K : Type} [Fintype X]
    {c : CSS I (Word L)} {o : Ports (Fin n) I J} (s : Local I J X k D)
    (u : Ready o c g.layout.graph H C R)
    (terms : Terms g H C R d (budget d g.cap g.cap)) (dep : 10+depth k D ≤ d)
    (w : includes g.layout.graph (s.graph o)) (add : c.Additive)
    (slot : Word L →ₗ[Bit] Word K) (q : Word K → Digit)
    (v : X → Word I → Digit) (h : s.supported v)
    (eq : ∀ x a, x + c.rep a ∈ c.shifts → (∑ j, v j x) = q (slot a))
    (χ : Module.Dual Bit (Word K)) :
    g.Lift (frame o c) (frame o c) 1
      (diagonal fun y => sgn (χ (slot y)) * omegaPhase 3 ^ (q (slot y)).val) := by
  obtain ⟨U,hU,l⟩ := s.compile o w v h
  obtain ⟨z,kz⟩ := Ready.character_witness add (χ.comp slot)
  obtain ⟨r,ok,j,k⟩ := o.correct g.layout.graph (0,z)
  have hz : realizes g.layout.graph 10 (eval r) := ⟨r,ok,j,rfl⟩
  have hv : diagonal (phase v) * c.encode =
      c.encode * diagonal (fun y => omegaPhase 3 ^ (q (slot y)).val) :=
    c.descends _ _ (fun x a ha => by rw [phase_eq,eq x a ha])
  refine u.full terms ((hz.mul hU).relax dep) _ 0 ?_
  rw [Matrix.mul_assoc,← Matrix.mul_assoc U,l,Matrix.mul_assoc _ (diagonal _),hv,
    ← Matrix.mul_assoc,k,Matrix.mul_assoc,← Matrix.mul_assoc (pauli _),kz,
    Matrix.mul_assoc c.encode,diagonal_mul_diagonal]
  rfl

end Local

namespace Local
open Letter Letter.Phase

variable {V H T : Type} [AddCommGroup V] [Module Bit V] [AddCommGroup H] [Module Bit H]
  [AddCommGroup T] [Module Bit T] {form : Form V H} {f : V →ₗ[Bit] T} {w₀ : V}
  {sel : form.Choice f w₀} {Z₀ X A B U K : Type} [Fintype Z₀] [DecidableEq Z₀]
  [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype U]
  {m l n t r D C R d k F : ℕ} {g : Bank l n}
  {p : Raw Z₀ (FieldOfSites m t) V} {view : B → A → Word (FieldOfSites m t)}
  {store : Address.Store p sel n X A B view} {c : CSS I (Word L)} {o : Ports (Fin n) I J}

/-- Convert an actual loaded coordinate and a local integral into
the exact resource used by the address compiler. -/
def pulse (s : Local I J U k F) (u : Ready o c g.layout.graph D C R)
    (terms : Terms g D C R d (budget d g.cap g.cap)) (dep : 10+depth k F ≤ d)
    (w : includes g.layout.graph (s.graph o)) (add : c.Additive)
    (i : B) (pos : FieldOfSites m t) (π : V →ₗ[Bit] Word K)
    (prepare : X → Word L) (slot : Word L →ₗ[Bit] Word K)
    (extract : g.Load store.full (frame o c) r prepare) (hr : 1 ≤ r)
    (access : ∀ x, store.raw i x ∈ p.domain → slot (prepare x) = π (p.entry (store.raw i x) pos))
    (q : Word K → Digit) (v : U → Word I → Digit) (h : s.supported v)
    (eq : ∀ x a, x + c.rep a ∈ c.shifts → (∑ j, v j x) = q (slot a))
    (χ : Module.Dual Bit (Word K)) :
    Address.Store.Pulse g store r i pos K π (fun y => sgn (χ y) * omegaPhase 3 ^ (q y).val) where
  Y := Word L
  temp := frame o c
  prepare := prepare
  slot := slot
  extract := extract
  access := access
  fixed := (s.fixed u terms dep w add slot q v h eq χ).weaken hr

end Local

namespace Costs
open Ready

/-- One normalization of the fresh charge. The factor per physical
slot has already been summed in Schedule.fee. -/
def gain (D C : ℕ) := 1 + Schedule.fee (window D) C D
def period (D d : ℕ) := d+12+(3 * window D + 4)
def space (D C d : ℕ) := reserve D C ((1+2*C)*budget d 1 1)
def threshold (D C loss : ℕ) := (gain D C+1)*loss

variable {m n : ℕ}

def bank (a : Installation m n) (D C d loss : ℕ) : Bank m n where
  layout := a
  price := period D d
  slots := 1
  b := gain D C
  cap := n / loss
  denom := threshold D C loss

theorem fitted (a : Installation m n) {D C d R loss : ℕ} (pos : 0 < loss)
    (size : space D C d * n ≤ R * loss) :
    let g := bank a D C d loss
    n < (g.cap+1)*loss ∧ 1 ≤ g.b ∧ 1 ≤ g.slots ∧ (g.b+1)*g.slots*loss ≤ g.denom ∧
    Terms g D C R d (budget d g.cap g.cap + 2*C*budget d g.cap g.cap) := by
  intro g
  have hi : n < (g.cap+1)*loss := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have eq : (g.b+1)*g.slots*loss ≤ g.denom := by simp [g,bank,threshold]
  have u : g.Margin := ⟨fun _ hp => margin hi eq hp⟩
  have dist : space D C d * g.cap ≤ R := by
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self n loss)).trans size
  have gate := Terms.of_rate (D:=D) (C:=C) (d:=d) u le_rfl le_rfl
    (by simp [g,bank,gain]) dist
  refine ⟨hi,Nat.le_add_right _ _,le_rfl,eq,?_⟩
  rw [show budget d g.cap g.cap + 2*C*budget d g.cap g.cap =
    (1+2*C)*budget d 1 1*g.cap by rw [rate d g.cap]; ring]
  exact gate

end Costs
