module

public import UnitaryCapacity.TraceNorm

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Trace norm estimates for rectangular matrix products. The two
side factors can have different supports. All spaces are finite. -/
namespace UnitaryCapacity.Sandwich
open Operators Spectral Estimates TraceNorm Polar
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D]

theorem split (X : Matrix A B ℂ) :
    ∃ (Q : Matrix A B ℂ) (V : Matrix B B ℂ),
    Qᴴ*Q ≤ 1 ∧ X=Q*V ∧ hsSq V=hsSq X := by
  obtain ⟨D,hD,h⟩ := polar X
  let V := cfc Real.sqrt (Xᴴ*X)
  have hv := root_props (posSemidef_conjTranspose_mul_self X)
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
  refine ⟨Dᴴ,V,flip (by rw [conjTranspose_conjTranspose];exact hD),?_,?_⟩
  · have hx := congrArg (fun T => T*X) hZ
    change (1-Dᴴ*D)*X=Zᴴ*Z*X at hx
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,hz,
      Matrix.mul_zero,sub_eq_zero,h'] at hx
    exact hx
  rw [hsSq,hsSq,show Vᴴ=V from hv.1.1.eq,show V*V=Xᴴ*X from hv.2]

omit [DecidableEq B] in
theorem pair (X Y : Matrix A B ℂ) :
    traceNorm (X*Yᴴ) ≤ (hsSq X+hsSq Y)/2 := by
  obtain ⟨Z,hZ,he⟩ := dual_test (X*Yᴴ)
  have hc : hsSq (Z*X) ≤ hsSq X := by
    simpa using contraction (V := Z) (square_upper Z
      (by nlinarith [norm_nonneg Z] : ‖Z‖^2 ≤ 1)) X
  have hh := (hs_cauchy Y (Z*X)).trans (mul_le_mul_of_nonneg_left hc (hsSq_nonneg Y))
  rw [he,← Matrix.mul_assoc,Matrix.trace_mul_comm]
  apply le_of_sq_le_sq _ (by linarith [hsSq_nonneg X,hsSq_nonneg Y])
  nlinarith [sq_nonneg (hsSq X-hsSq Y)]

omit [DecidableEq A] [DecidableEq D] in
theorem bound {V : Matrix A B ℂ} {v : ℝ}
    (h : Vᴴ*V ≤ (v:ℂ) • (1 : Matrix B B ℂ)) (K : Matrix B D ℂ) :
    hsSq (V*K) ≤ v*hsSq K := by
  have hh := trace_order h (Matrix.posSemidef_self_mul_conjTranspose K)
  rw [Matrix.mul_smul,Matrix.mul_one,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Matrix.trace_mul_comm K,
    Matrix.trace_mul_comm (K*Kᴴ)] at hh
  rw [hsSq,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,Matrix.trace_mul_comm]
  simpa only [Matrix.mul_assoc,hsSq] using hh

theorem ideal {L R : Matrix A B ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hl : Lᴴ*L ≤ (a:ℂ) • (1 : Matrix B B ℂ))
    (hr : Rᴴ*R ≤ (b:ℂ) • (1 : Matrix B B ℂ)) (X : Matrix B B ℂ) :
    traceNorm (L*X*Rᴴ) ≤ (a+b)/2*traceNorm X := by
  obtain ⟨D,W,hD,hW,h⟩ := TraceNorm.factor X
  have hd : hsSq (D*W) ≤ hsSq W := by
    simpa using contraction (V := D) (v := 1) (by simpa using hD) W
  have hh := (bound hl (D*W)).trans (mul_le_mul_of_nonneg_left hd ha)
  rw [show L*X*Rᴴ=L*(D*W)*(R*W)ᴴ by rw [h,conjTranspose_mul];simp only [Matrix.mul_assoc]]
  refine (pair _ _).trans ?_
  rw [← hW]
  linarith [bound hr W]

omit [DecidableEq A] in
theorem lift (D : Type) [Fintype D] [DecidableEq D]
    {L : Matrix A B ℂ} {a : ℝ} (hl : Lᴴ*L ≤ (a:ℂ) • (1 : Matrix B B ℂ)) :
    let U := (1 : Matrix D D ℂ) ⊗ₖ L
    Uᴴ*U ≤ (a:ℂ) • (1 : Matrix (D × B) (D × B) ℂ) := by
  intro U
  have hp := (Matrix.PosSemidef.one (n := D) (R := ℂ)).kronecker (Matrix.le_iff.mp hl)
  have hs (M N : Matrix B B ℂ) : (1 : Matrix D D ℂ) ⊗ₖ (M-N)=
      1 ⊗ₖ M-1 ⊗ₖ N := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.sub_apply,Matrix.kronecker_apply,mul_sub]
  rw [hs,kronecker_smul,one_kronecker_one] at hp
  unfold U
  rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
  exact Matrix.le_iff.mpr hp

omit [DecidableEq A] in
theorem trace_cap (T : Matrix A B ℂ) : Tᴴ*T ≤ (hsSq T:ℂ) • (1 : Matrix B B ℂ) :=
  let h := posSemidef_conjTranspose_mul_self T
  Spectral.upper h.1 (norm_le_trace h)

end UnitaryCapacity.Sandwich
