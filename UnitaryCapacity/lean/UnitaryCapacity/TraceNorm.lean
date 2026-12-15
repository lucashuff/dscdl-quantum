module

public import UnitaryCapacity.Coding
public import UnitaryCapacity.Polar
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The diamond hypothesis in the primal trace norm. Every test is an
arbitrary complex matrix, including on an arbitrary finite amplification.
The trace norm is computed by the finite-dimensional functional calculus. -/
namespace UnitaryCapacity.TraceNorm
open Operators Spectral Channel Estimates Distance Polar Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A]

def traceNorm (X : Matrix A A ℂ) := (cfc Real.sqrt (Xᴴ*X)).trace.re

theorem nonneg (X : Matrix A A ℂ) : 0 ≤ traceNorm X :=
  (Complex.nonneg_iff.mp (root_props (posSemidef_conjTranspose_mul_self X)).1.trace_nonneg).1

theorem norm_contract {D : Matrix A A ℂ} (hd : Dᴴ*D ≤ 1) : ‖D‖ ≤ 1 := by
  have h := (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (posSemidef_conjTranspose_mul_self D).nonneg).mpr hd
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h
  nlinarith

theorem dual_test (X : Matrix A A ℂ) :
    ∃ D : Matrix A A ℂ,‖D‖ ≤ 1 ∧ traceNorm X=(D*X).trace.re := by
  obtain ⟨D,hD,h⟩ := polar X
  exact ⟨D,norm_contract hD,by rw [h,traceNorm]⟩

theorem factor (X : Matrix A A ℂ) :
    ∃ D W : Matrix A A ℂ,Dᴴ*D ≤ 1 ∧ hsSq W=traceNorm X ∧ X=D*W*Wᴴ := by
  let V := cfc Real.sqrt (Xᴴ*X)
  have hv := root_props (posSemidef_conjTranspose_mul_self X)
  obtain ⟨D,hD,h⟩ := polar X
  have h' : D*X=V := h
  have he : Xᴴ*(1-Dᴴ*D)*X=0 := by
    have h₁ : (D*X)ᴴ*(D*X)=Xᴴ*X := by rw [h,hv.1.1.eq,hv.2]
    rw [conjTranspose_mul,Matrix.mul_assoc] at h₁
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,h₁,sub_self]
  obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hD)
  change 1-Dᴴ*D=Zᴴ*Z at hZ
  have hz : Z*X=0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ,← hZ,he,trace_zero]
  have hx : X=Dᴴ*V := by
    have hx' := congrArg (fun T => T*X) hZ
    change (1-Dᴴ*D)*X=Zᴴ*Z*X at hx'
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,hz,
      Matrix.mul_zero,sub_eq_zero,h'] at hx'
    exact hx'
  obtain ⟨hw,hw'⟩ := root_props hv.1
  refine ⟨Dᴴ,cfc Real.sqrt V,?_,?_,?_⟩
  · exact flip (by rw [conjTranspose_conjTranspose];exact hD)
  · rw [hsSq,hw.1.eq,hw']
    rfl
  · rw [Matrix.mul_assoc,hw.1.eq,hw']
    exact hx

theorem trace_le (Y X : Matrix A A ℂ) : (Y*X).trace.re ≤ ‖Y‖ * traceNorm X := by
  obtain ⟨D,W,hD,hW,h⟩ := factor X
  have he : (Y*X).trace=(Wᴴ*(Y*(D*W))).trace := by
    rw [h,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [he]
  have hh := inner_cauchy W (Y*(D*W))
  have hc := contraction (square_upper Y (le_refl _)) (D*W)
  have hd : hsSq (D*W) ≤ hsSq W := by
    simpa using contraction (V := D) (v := 1) (by simpa using hD) W
  have hu := hh.trans (mul_le_mul_of_nonneg_left
    (hc.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))) (hsSq_nonneg W))
  rw [Complex.normSq_apply,hW] at hu
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (nonneg _))
  nlinarith [sq_nonneg ((Wᴴ*(Y*(D*W))).trace.im)]

theorem represent (f : Matrix A A ℂ →L[ℂ] ℂ) :
    ∃ X : Matrix A A ℂ,∀ Y : Matrix A A ℂ,f Y=(Y*X).trace := by
  let X := Matrix.of fun i j : A => f (Matrix.single j i 1)
  refine ⟨X,fun Y => ?_⟩
  rw [Matrix.matrix_eq_sum_single Y]
  simp only [map_sum,Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [trace_single_mul]
  have h : Matrix.single i j (Y i j)=Y i j • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [h,map_smul]
  rfl

theorem norm_test (Y : Matrix A A ℂ) :
    ∃ X : Matrix A A ℂ, traceNorm X ≤ 1 ∧ ‖Y‖=(Y*X).trace.re := by
  obtain ⟨f,hf,he⟩ := exists_dual_vector'' ℂ Y
  obtain ⟨X,hX⟩ := represent f
  obtain ⟨D,hD,h⟩ := dual_test X
  refine ⟨X,?_,by rw [← hX,he]; rfl⟩
  rw [h,← hX]
  exact (Complex.re_le_norm _).trans ((f.le_opNorm D).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hD).trans hf))

omit [DecidableEq A] in
theorem pairing (K : E → Matrix A A ℂ) (U X Y : Matrix A A ℂ) :
    ((dual K Y-Uᴴ*Y*U)*X).trace=(Y*(recv K X-U*X*Uᴴ)).trace := by
  rw [Matrix.sub_mul,Matrix.mul_sub,trace_sub,trace_sub,trace_dual]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Uᴴ]
  simp only [Matrix.mul_assoc]

theorem switches (K : E → Matrix A A ℂ) (U : Matrix A A ℂ) {a : ℝ} (ha : 0 ≤ a) :
    (∀ Y : Matrix A A ℂ, ‖dual K Y-Uᴴ*Y*U‖ ≤ a*‖Y‖) ↔
      ∀ X : Matrix A A ℂ, traceNorm (recv K X-U*X*Uᴴ) ≤ a*traceNorm X := by
  constructor
  · intro h X
    obtain ⟨Y,hY,he⟩ := dual_test (recv K X-U*X*Uᴴ)
    rw [he,← pairing]
    exact (trace_le _ _).trans (mul_le_mul_of_nonneg_right
      ((h Y).trans (mul_le_of_le_one_right ha hY)) (nonneg X))
  · intro h Y
    obtain ⟨X,hX,he⟩ := norm_test (dual K Y-Uᴴ*Y*U)
    rw [he,pairing,mul_comm a]
    exact (trace_le _ _).trans (mul_le_mul_of_nonneg_left
      ((h X).trans (mul_le_of_le_one_right ha hX)) (norm_nonneg _))

theorem diamond (K : E → Matrix A A ℂ) (U : Matrix A A ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    diamondAtMost K U δ ↔
    (∀ X : Matrix A A ℂ,traceNorm (recv K X-U*X*Uᴴ) ≤ 2*δ*traceNorm X) ∧
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ),
      let W := U ⊗ₖ (1 : Matrix R R ℂ)
      traceNorm (recv (amp K R) X-W*X*Wᴴ) ≤ 2*δ*traceNorm X := by
  have h : 0 ≤ 2*δ := by positivity
  rw [diamondAtMost,switches K U h]
  apply and_congr_right
  intro _
  constructor
  · exact fun h₁ R _ _ => (switches (amp K R) (U ⊗ₖ 1) h).mp (h₁ R)
  · exact fun h₁ R _ _ => (switches (amp K R) (U ⊗ₖ 1) h).mpr (h₁ R)

end UnitaryCapacity.TraceNorm

