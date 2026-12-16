module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! Finite Kraus adjoints, the symmetric order, and coding in the converse direction. -/
noncomputable section
namespace Variance.Channel
open Matrix
open scoped ComplexOrder

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable {I J : Type*} [Fintype I] [Fintype J]

abbrev Op (A : Type*) := Matrix A A ℂ
abbrev Heis (A B : Type*) := Op B →ₗ[ℂ] Op A

/-- The pullback of a receiver matrix through a finite Kraus list. -/
def pull (K : I → Matrix B A ℂ) : Heis A B where
  toFun T := ∑ i, (K i)ᴴ * T * K i
  map_add' T S := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' z T := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

omit [Fintype A] in
theorem pull_apply (K : I → Matrix B A ℂ) (T : Op B) :
    pull K T = ∑ i, (K i)ᴴ * T * K i := rfl

def symmCost (T : Op B) : Op B := (2 : ℂ)⁻¹ • (Tᴴ * T + T * Tᴴ)

def deficit (Φ : Heis A B) (T : Op B) : Op A :=
  Φ (symmCost T) - (Φ T)ᴴ * Φ T

def Holds (Φ : Heis A B) : Prop := ∀ T, (deficit Φ T).PosSemidef

omit [Fintype A] in
theorem pull_star (K : I → Matrix B A ℂ) (T : Op B) :
    pull K Tᴴ = (pull K T)ᴴ := by
  simp only [pull_apply, conjTranspose_sum, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem pull_positive (K : I → Matrix B A ℂ) {T : Op B} (h : T.PosSemidef) :
    (pull K T).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => h.conjTranspose_mul_mul_same (K i)

theorem symmCost_hermitian (T : Op B) : (symmCost T).IsHermitian := by
  simp [symmCost, Matrix.IsHermitian]

theorem deficit_hermitian (K : I → Matrix B A ℂ) (T : Op B) :
    (deficit (pull K) T).IsHermitian := by
  apply Matrix.IsHermitian.sub _ (isHermitian_conjTranspose_mul_self _)
  rw [Matrix.IsHermitian, ← pull_star, (symmCost_hermitian T).eq]

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Fintype A] in
theorem pull_one (K : I → Matrix B A ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    pull K 1 = 1 := by simpa [pull_apply] using hK

omit [DecidableEq B] in
/-- The full matrix difference is a sum of squares of residuals. -/
theorem schwarz_identity (K : I → Matrix B A ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (T : Op B) :
    pull K (Tᴴ * T) - (pull K T)ᴴ * pull K T =
      ∑ i, (T * K i - K i * pull K T)ᴴ * (T * K i - K i * pull K T) := by
  let S := pull K T
  have key (i : I) :
      (T * K i - K i * S)ᴴ * (T * K i - K i * S) =
        (K i)ᴴ * (Tᴴ*T) * K i - ((K i)ᴴ * Tᴴ * K i) * S -
          Sᴴ * ((K i)ᴴ * T * K i) + Sᴴ * ((K i)ᴴ * K i) * S := by
    simp only [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  simp only [S] at key
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
    hK, Matrix.mul_one, ← pull_apply, ← pull_apply, ← pull_apply, pull_star]
  abel

omit [DecidableEq B] in
theorem schwarz (K : I → Matrix B A ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (T : Op B) : (pull K (Tᴴ * T) - (pull K T)ᴴ * pull K T).PosSemidef := by
  rw [schwarz_identity K hK T]
  exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_conjTranspose_mul_self _

omit [DecidableEq B] in
theorem cost_schwarz (K : I → Matrix B A ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (T : Op B) : (pull K (symmCost T) - symmCost (pull K T)).PosSemidef := by
  have g := (schwarz K hK T).add (schwarz K hK Tᴴ)
  rw [conjTranspose_conjTranspose, pull_star K T, conjTranspose_conjTranspose,
    sub_add_sub_comm] at g
  have hp : 0 ≤ (2:ℂ)⁻¹ := by
    rw [show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) by push_cast; rfl, Complex.nonneg_iff]
    simp
  rw [symmCost, symmCost, map_smul, map_add, ← smul_sub]
  exact g.smul hp

omit [DecidableEq B] [DecidableEq C] in
/-- A transmitter before the tested channel preserves the order. -/
theorem preprocess (K : I → Matrix B A ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (Φ : Heis B C) (h : Holds Φ) : Holds ((pull K).comp Φ) := by
  intro T
  have g := (pull_positive K (h T)).add (schwarz K hK (Φ T))
  rw [deficit, map_sub, sub_add_sub_cancel] at g
  exact g

omit [DecidableEq A] [DecidableEq C] in
/-- A receiver after a channel satisfying the order also preserves it. -/
theorem postprocess (K : I → Matrix B A ℂ) (L : J → Matrix C B ℂ)
    (hL : ∑ j, (L j)ᴴ * L j = 1) (h : Holds (pull K)) :
    Holds ((pull K).comp (pull L)) := by
  intro T
  have g := (pull_positive K (cost_schwarz L hL T)).add (h (pull L T))
  rw [deficit, map_sub, sub_add_sub_cancel] at g
  exact g

theorem centered_identity (K : I → Matrix B A ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (T : Op B) (z : ℂ) :
    deficit (pull K) (T - z • 1) = deficit (pull K) T := by
  simp only [deficit, symmCost, map_smul, map_add, map_sub, pull_one K hK,
    conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
    pull_star]
  module

omit [DecidableEq A] [DecidableEq B] in
theorem scale_identity (Φ : Heis A B) (T : Op B) (c : ℂ) :
    deficit Φ (c • T) = (star c * c) • deficit Φ T := by
  simp only [deficit, symmCost, map_smul, map_add, conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul]
  module

end Variance.Channel
end

noncomputable section
namespace Variance.Channel
open Matrix
open scoped ComplexOrder

variable {A B : Type*} [Fintype A] [Fintype B] {I : Type*} [Fintype I]

theorem real_expectation (T : Op A) (h : T.IsHermitian) (u : A → ℂ) :
    ((star u ⬝ᵥ (T *ᵥ u)).re : ℂ) = star u ⬝ᵥ (T *ᵥ u) := by
  apply Complex.conj_eq_iff_re.mp
  change star (star u ⬝ᵥ T *ᵥ u) = _
  rw [← Matrix.star_dotProduct, star_mulVec, h.eq, dotProduct_mulVec]

theorem real_norm (u : A → ℂ) : ((star u ⬝ᵥ u).re : ℂ) = star u ⬝ᵥ u := by
  apply Complex.conj_eq_iff_re.mp
  exact (Matrix.star_dotProduct u u).symm

theorem norm_pos (u : A → ℂ) (hu : u ≠ 0) : 0 < (star u ⬝ᵥ u).re := by
  have hn := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg u)).1
  refine lt_of_le_of_ne hn ?_
  intro h
  apply hu
  rw [← dotProduct_star_self_eq_zero, ← real_norm u, ← h, Complex.ofReal_zero]

theorem normalize (u : A → ℂ) (hu : u ≠ 0) :
    ∃ (v : A → ℂ) (c : ℝ), 0 < c ∧ v = (c : ℂ) • u ∧ star v ⬝ᵥ v = 1 := by
  have hg := norm_pos u hu
  let c := (Real.sqrt (star u ⬝ᵥ u).re)⁻¹
  have hs : c^2 * (star u ⬝ᵥ u).re = 1 := by
    unfold c
    rw [inv_pow, Real.sq_sqrt hg.le, inv_mul_cancel₀ hg.ne']
  refine ⟨(c : ℂ) • u, c, by unfold c; positivity, rfl, ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← real_norm u, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← sq]
  exact_mod_cast hs

theorem violation_iff (K : I → Matrix B A ℂ) :
    ¬ Holds (pull K) ↔ ∃ (T : Op B) (u : A → ℂ),
      star u ⬝ᵥ u = 1 ∧ (star u ⬝ᵥ (deficit (pull K) T *ᵥ u)).re < 0 := by
  constructor
  · intro h
    obtain ⟨T,ht⟩ := not_forall.mp h
    rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right (deficit_hermitian K T)] at ht
    obtain ⟨x,hx⟩ := not_forall.mp ht
    have hx0 : x ≠ 0 := by intro he; subst x; exact hx (by simp)
    have hn : (star x ⬝ᵥ (deficit (pull K) T *ᵥ x)).re < 0 := by
      by_contra! he
      apply hx
      rw [← real_expectation _ (deficit_hermitian K T) x, Complex.nonneg_iff]
      exact ⟨he,rfl⟩
    obtain ⟨v,c,hc,rfl,hv⟩ := normalize x hx0
    refine ⟨T,_,hv,?_⟩
    rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
      Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc hn)
  · rintro ⟨T,u,_,h⟩ hh
    exact h.not_ge (Complex.nonneg_iff.mp ((hh T).dotProduct_mulVec_nonneg u)).1

theorem transition (K : I → Matrix B A ℂ) (T : Op B) (u : A → ℂ)
    (h : (star u ⬝ᵥ (deficit (pull K) T *ᵥ u)).re < 0) :
    (star u ⬝ᵥ (pull K (symmCost T) *ᵥ u)).re <
    (star (pull K T *ᵥ u) ⬝ᵥ (pull K T *ᵥ u)).re := by
  rw [deficit, sub_mulVec, dotProduct_sub, Complex.sub_re, sub_neg, ← mulVec_mulVec,
    dotProduct_mulVec (star u) (pull K T)ᴴ] at h
  rwa [star_mulVec]

theorem symmCost_positive (T : Op B) : (symmCost T).PosSemidef := by
  have hp : 0 ≤ (2:ℂ)⁻¹ := by
    rw [show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) by push_cast; rfl, Complex.nonneg_iff]
    simp
  exact ((posSemidef_conjTranspose_mul_self T).add (posSemidef_self_mul_conjTranspose T)).smul hp

theorem centered_transition [DecidableEq A] [DecidableEq B] (K : I → Matrix B A ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (h : ¬ Holds (pull K)) :
    ∃ (T : Op B) (u w : A → ℂ) (a : ℝ),
      star u ⬝ᵥ u = 1 ∧ star w ⬝ᵥ w = 1 ∧ star u ⬝ᵥ w = 0 ∧
      star u ⬝ᵥ (pull K T *ᵥ u) = 0 ∧ 0 < a ∧
      pull K T *ᵥ u = (a : ℂ) • w ∧
      (star u ⬝ᵥ (pull K (symmCost T) *ᵥ u)).re < a^2 := by
  obtain ⟨X,u,hu,hx⟩ := (violation_iff K).mp h
  let z := star u ⬝ᵥ (pull K X *ᵥ u)
  let T := X - z • 1
  let t := pull K T *ᵥ u
  have hc : star u ⬝ᵥ t = 0 := by
    unfold t T
    rw [map_sub, map_smul, pull_one _ hK, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, hu, smul_eq_mul, mul_one, sub_self]
  have ht := transition K T u (by unfold T; rwa [centered_identity _ hK])
  have hcost := (Complex.nonneg_iff.mp ((pull_positive K
    (symmCost_positive T)).dotProduct_mulVec_nonneg u)).1
  have ht0 : t ≠ 0 := by
    intro he
    have hp : 0 < (star t ⬝ᵥ t).re := lt_of_le_of_lt hcost ht
    simp [he] at hp
  obtain ⟨w,c,hc',hw,hww⟩ := normalize t ht0
  have hcw : star u ⬝ᵥ w = 0 := by rw [hw, dotProduct_smul, hc, smul_zero]
  have htw : t = ((c⁻¹ : ℝ) : ℂ) • w := by
    rw [hw, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc'.ne',
      Complex.ofReal_one, one_smul]
  refine ⟨T,u,w,c⁻¹,hu,hww,hcw,hc,inv_pos.mpr hc',htw,?_⟩
  change _ < (star t ⬝ᵥ t).re at ht
  rw [htw, star_smul, smul_dotProduct, dotProduct_smul, hww, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, mul_one, ← Complex.ofReal_mul,
    Complex.ofReal_re, ← sq] at ht
  exact ht

end Variance.Channel
end

noncomputable section
namespace Variance.Channel
open Matrix
open scoped ComplexOrder

def raiseQ : Op (Fin 2) := !![0,0;1,0]

theorem raising_cost : symmCost raiseQ = (2 : ℂ)⁻¹ • (1 : Op (Fin 2)) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    norm_num [symmCost, raiseQ, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem qubit_obstruction (Φ : Heis (Fin 2) (Fin 2)) (hun : Φ 1 = 1)
    (h : Holds Φ) : ((Φ raiseQ) 1 0).re < 3/4 := by
  have hh := (Complex.nonneg_iff.mp ((h raiseQ).diag_nonneg (i:=0))).1
  rw [deficit, raising_cost, map_smul, hun] at hh
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    mul_one, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.star_def,
    Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hh
  rw [show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) by push_cast; rfl, Complex.ofReal_re] at hh
  by_contra! hn
  nlinarith [sq_nonneg ((Φ raiseQ) 0 0).re, sq_nonneg ((Φ raiseQ) 0 0).im,
    sq_nonneg ((Φ raiseQ) 1 0).im]

variable {A B I J L : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype L] [DecidableEq A] [DecidableEq B]

/-- A single sufficiently accurate qubit code forces failure on the tested physical block.
The encoder and decoder can have several Kraus operators. -/
theorem converse (U : I → Matrix A (Fin 2) ℂ) (K : J → Matrix B A ℂ)
    (V : L → Matrix (Fin 2) B ℂ)
    (hU : ∑ i, (U i)ᴴ * U i = 1) (hK : ∑ j, (K j)ᴴ * K j = 1)
    (hV : ∑ l, (V l)ᴴ * V l = 1)
    (good : 3/4 ≤ (pull U (pull K (pull V raiseQ)) 1 0).re) : ¬ Holds (pull K) := by
  intro h
  have ho := preprocess U hU _ (postprocess K V hV h)
  have hu : ((pull U).comp ((pull K).comp (pull V))) 1 = 1 := by
    simp only [LinearMap.comp_apply, pull_one _ hU, pull_one _ hK, pull_one _ hV]
  exact good.not_gt (qubit_obstruction _ hu ho)

end Variance.Channel
end

noncomputable section
namespace Variance.Channel
open Matrix
open scoped ComplexOrder

variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

theorem norm_expand (x : A → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖^2 := by
  rw [dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.normSq_apply, Complex.sq_norm, Complex.mul_re]

theorem frobenius_bound (T : Op A) (x : A → ℂ) :
    (star (T *ᵥ x) ⬝ᵥ (T *ᵥ x)).re ≤
    (∑ i, ∑ j, ‖T i j‖^2) * (star x ⬝ᵥ x).re := by
  rw [norm_expand, norm_expand, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖T i j‖)
    (fun j => ‖x j‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [mulVec, dotProduct, norm_mul] using norm_sum_le Finset.univ (fun j => T i j * x j)

theorem normalize_receiver [DecidableEq A] [DecidableEq B]
    (K : I → Matrix B A ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (h : ¬ Holds (pull K)) :
    ∃ (T : Op B) (u : A → ℂ) (h : ℝ),
    star u ⬝ᵥ u = 1 ∧ star u ⬝ᵥ (pull K T *ᵥ u) = 0 ∧
    (∀ x : B → ℂ, (star (T *ᵥ x) ⬝ᵥ (T *ᵥ x)).re ≤ (star x ⬝ᵥ x).re) ∧
    0 < h ∧ h ≤ 1 ∧ (star u ⬝ᵥ (deficit (pull K) T *ᵥ u)).re ≤ -h := by
  obtain ⟨X,u,hu,hx⟩ := (violation_iff K).mp h
  let z := star u ⬝ᵥ (pull K X *ᵥ u)
  let Y := X - z • 1
  let n := ∑ i, ∑ j, ‖Y i j‖^2
  have hn : 0 ≤ n := by unfold n; positivity
  let c := (Real.sqrt (n+1))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have he : c^2 * (n+1) = 1 := by
    unfold c
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  let T := (c : ℂ) • Y
  have ht : (∑ i, ∑ j, ‖T i j‖^2) ≤ 1 := by
    simp only [T, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc, mul_pow, ← Finset.mul_sum]
    change c^2 * n ≤ 1
    nlinarith
  have hc0 : star u ⬝ᵥ (pull K T *ᵥ u) = 0 := by
    unfold T Y
    rw [map_smul, smul_mulVec, dotProduct_smul, map_sub, map_smul, pull_one _ hK,
      sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, hu,
      smul_eq_mul z, mul_one, sub_self, smul_zero]
  have hd : (star u ⬝ᵥ (deficit (pull K) T *ᵥ u)).re < 0 := by
    unfold T Y
    rw [scale_identity, centered_identity _ hK, smul_mulVec, dotProduct_smul,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (mul_pos hc hc) hx
  refine ⟨T,u,min 1 (-(star u ⬝ᵥ (deficit (pull K) T *ᵥ u)).re),hu,hc0,?_,
    lt_min one_pos (neg_pos.mpr hd),min_le_left _ _,?_⟩
  · intro x
    exact (frobenius_bound T x).trans (mul_le_of_le_one_left
      (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).1 ht)
  · exact le_neg.mpr (min_le_right _ _)

end Variance.Channel
end
