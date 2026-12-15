module

public import UnitaryCapacity.Operators

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Finite spectral identities, with matrix functional calculus from mathlib.
Entropies use natural logs. The trace expression for relative entropy is
used only on the support of its second argument. -/
namespace UnitaryCapacity.Spectral
open Operators
open scoped ComplexOrder Matrix.Norms.L2Operator

section Single
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def diagR (x : A → ℝ) := Matrix.diagonal (fun i => (x i:ℂ))

def entropy (X : Matrix A A ℂ) := - (X * cfc Real.log X).trace.re

def rel (X Y : Matrix A A ℂ) := -entropy X - (X * cfc Real.log Y).trace.re

omit [Fintype A] in
theorem diagR_self (x : A → ℝ) : (diagR x).IsHermitian := by
  simp [diagR,Matrix.IsHermitian]

theorem diagonalize {X : Matrix A A ℂ} (h : X.IsHermitian) :
    X = h.eigenvectorUnitary.val * diagR h.eigenvalues * h.eigenvectorUnitary.valᴴ :=
  h.spectral_theorem

theorem fc_diag {X : Matrix A A ℂ} (h : X.IsHermitian) (f : ℝ → ℝ) :
    cfc f X = h.eigenvectorUnitary.val * diagR (f ∘ h.eigenvalues) *
      h.eigenvectorUnitary.valᴴ := h.cfc_eq f

theorem right_unitary (U : Matrix.unitaryGroup A ℂ) : U.val*U.valᴴ = 1 := U.property.2
theorem left_unitary (U : Matrix.unitaryGroup A ℂ) : U.valᴴ*U.val = 1 := U.property.1

theorem diag_action {x : A → ℝ} {y : B → ℝ} {L : Matrix A B ℂ}
    (h : diagR x * L = L * diagR y) (f : ℝ → ℝ) :
    diagR (f ∘ x)*L = L*diagR (f ∘ y) := by
  ext i j
  have h' := congrArg (fun M => M i j) h
  simp only [diagR, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply] at h' ⊢
  by_cases h0 : L i j = 0
  · simp [h0]
  · rw [mul_comm (L i j)] at h'
    rw [Complex.ofReal_injective (mul_right_cancel₀ h0 h'),mul_comm]

theorem fc_action {X : Matrix A A ℂ} (h : X.IsHermitian)
    {y : B → ℝ} {L : Matrix A B ℂ} (hL : X*L = L*diagR y) (f : ℝ → ℝ) :
    cfc f X*L = L*diagR (f ∘ y) := by
  let U := h.eigenvectorUnitary
  have hh : diagR h.eigenvalues * (U.valᴴ * L) = (U.valᴴ * L) * diagR y := by
    rw [diagonalize h] at hL
    have h' := congrArg (fun Z => U.valᴴ * Z) hL
    change U.valᴴ * (U.val * _ * U.valᴴ * L) = _ at h'
    simpa only [← Matrix.mul_assoc,left_unitary, Matrix.one_mul] using h'
  rw [fc_diag h]
  change (U.val * _ * U.valᴴ) * L = _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,diag_action hh,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,right_unitary,Matrix.one_mul]

theorem spectral_fc {U : Matrix A A ℂ} (hu : Uᴴ*U = 1) (hv : U*Uᴴ=1)
    {x : A → ℝ} {X : Matrix A A ℂ} (h : X = U * diagR x * Uᴴ) (f : ℝ → ℝ) :
    cfc f X = U * diagR (f ∘ x) * Uᴴ := by
  have hx : X.IsHermitian := by
    rw [h,Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,(diagR_self x).eq, Matrix.mul_assoc]
  have hL : X*U = U*diagR x := by rw [h, Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one]
  rw [← fc_action hx hL, Matrix.mul_assoc,hv,Matrix.mul_one]

theorem unit_trace {U : Matrix A A ℂ} (hu : Uᴴ*U=1) (X : Matrix A A ℂ) :
    (U*X*Uᴴ).trace=X.trace := by
  rw [Matrix.trace_mul_cycle,hu,Matrix.one_mul]

theorem spectrum_sum {X : Matrix A A ℂ} (h : X.IsHermitian) :
    X.trace.re = ∑ i, h.eigenvalues i := by
  rw [h.trace_eq_sum_eigenvalues,Complex.re_sum]
  rfl

theorem entropy_formula {U : Matrix A A ℂ} (hu : Uᴴ*U = 1) (hv : U*Uᴴ=1)
    {x : A → ℝ} {X : Matrix A A ℂ} (h : X = U * diagR x * Uᴴ) :
    entropy X = -∑ i, x i*Real.log (x i) := by
  rw [entropy,spectral_fc hu hv h,h]
  rw [Matrix.mul_assoc _ Uᴴ,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc U,unit_trace hu]
  simp [diagR, diagonal_mul_diagonal,Complex.re_sum,trace_diagonal]

theorem entropy_eigen {X : Matrix A A ℂ} (h : X.IsHermitian) :
    entropy X = -∑ i, h.eigenvalues i*Real.log (h.eigenvalues i) :=
  entropy_formula (left_unitary _) (right_unitary _) (diagonalize h)

theorem spectrum_norm {X : Matrix A A ℂ} (h : X.IsHermitian) :
    ‖X‖ = ‖fun i => (h.eigenvalues i:ℂ)‖ := by
  calc
    ‖X‖ = ‖h.eigenvectorUnitary.val * diagR h.eigenvalues * h.eigenvectorUnitary.valᴴ‖ :=
      congrArg norm (diagonalize h)
    _ = ‖diagR h.eigenvalues‖ := by
      exact (CStarRing.norm_mul_coe_unitary _ (star h.eigenvectorUnitary)).trans
        (CStarRing.norm_coe_unitary_mul h.eigenvectorUnitary _)
    _ = _ := Matrix.l2_opNorm_diagonal _

theorem eigen_bound {X : Matrix A A ℂ} (h : X.IsHermitian) (i : A) :
    |h.eigenvalues i| ≤ ‖X‖ := by
  have H := (pi_norm_le_iff_of_nonneg (norm_nonneg X)).mp (spectrum_norm h).ge i
  simpa using H

theorem norm_le_trace {X : Matrix A A ℂ} (h : X.PosSemidef) :
    ‖X‖ ≤ X.trace.re := by
  rw [spectrum_norm h.1, spectrum_sum h.1]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => h.eigenvalues_nonneg i)).mpr
  intro i
  simpa [abs_of_nonneg (h.eigenvalues_nonneg i)] using Finset.single_le_sum
    (f := h.1.eigenvalues) (fun j _ => h.eigenvalues_nonneg j) (mem_univ i)

theorem op_le_hs (X : Matrix A A ℂ) : ‖X‖^2 ≤ hsSq X := by
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self]
  exact norm_le_trace (posSemidef_conjTranspose_mul_self X)

theorem eigen_sq {X : Matrix A A ℂ} (h : X.IsHermitian) :
    hsSq X = ∑ i, h.eigenvalues i^2 := by
  let U := h.eigenvectorUnitary
  let D := diagR h.eigenvalues
  have he : X = U.val * D * U.valᴴ := diagonalize h
  have h' : (Xᴴ * X).trace=(D*D).trace := by
    rw [h.eq,he,Matrix.mul_assoc _ U.valᴴ,← Matrix.mul_assoc U.valᴴ,
      ← Matrix.mul_assoc U.valᴴ,left_unitary,Matrix.one_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc U.val,unit_trace (left_unitary U)]
  rw [hsSq,h']
  simp [D,diagR,diagonal_mul_diagonal,Complex.re_sum,pow_two]

theorem purity_le_one {X : Matrix A A ℂ} (h : X.PosSemidef) (ht : X.trace=1) :
    hsSq X ≤ 1 := by
  rw [eigen_sq h.1,← show (∑ i, h.1.eigenvalues i)=1 by rw [← spectrum_sum h.1,ht]; rfl]
  refine Finset.sum_le_sum fun i _ => ?_
  have h' := (le_abs_self _).trans ((eigen_bound h.1 i).trans (norm_le_trace h))
  rw [ht, Complex.one_re] at h'
  exact pow_le_of_le_one (h.eigenvalues_nonneg i) h' (by decide)

omit [Fintype A] in
theorem diagR_sub (x y : A → ℝ) :
    diagR (fun i => x i - y i) = diagR x - diagR y := by
  ext i j
  by_cases hij : i=j <;> simp [diagR,hij]

theorem scalar_form (c : ℝ) (U : Matrix A A ℂ) (hu : U*Uᴴ=1) :
    (c:ℂ) • (1 : Matrix A A ℂ) = U*diagR (fun _ => c)*Uᴴ := by
  have h : diagR (fun _ : A => c) = (c:ℂ) • (1 : Matrix A A ℂ) := by
    ext i j
    by_cases he : i=j <;> simp [diagR,he]
  rw [h, Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu]

theorem upper {X : Matrix A A ℂ} (h : X.IsHermitian) {c : ℝ} (hm : ‖X‖ ≤ c) :
    X ≤ (c:ℂ) • (1 : Matrix A A ℂ) := by
  have ha : (diagR (fun i => c - h.eigenvalues i)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr
      ⟨sub_nonneg.mpr ((le_abs_self _).trans ((eigen_bound h i).trans hm)),rfl⟩
  rw [Matrix.le_iff, scalar_form c _ (right_unitary h.eigenvectorUnitary)]
  have hh := ha.mul_mul_conjTranspose_same h.eigenvectorUnitary.val
  rw [diagR_sub (fun _ => c) h.eigenvalues,Matrix.mul_sub,Matrix.sub_mul,
    ← diagonalize h] at hh
  exact hh

theorem lower {X : Matrix A A ℂ} (h : X.IsHermitian) {c : ℝ} (hm : ‖X‖ ≤ c) :
    -(c:ℂ) • (1 : Matrix A A ℂ) ≤ X := by
  rw [neg_smul,neg_le]
  exact upper h.neg ((norm_neg X).le.trans hm)

theorem square_upper (X : Matrix A A ℂ) {v : ℝ} (h : ‖X‖^2 ≤ v) :
    Xᴴ*X ≤ (v:ℂ) • (1 : Matrix A A ℂ) :=
  upper (posSemidef_conjTranspose_mul_self X).1 (by
    rwa [Matrix.l2_opNorm_conjTranspose_mul_self,← pow_two])

omit [Fintype A] in
theorem of_floor {X : Matrix A A ℂ} {c : ℝ} (hc : 0 < c)
    (hx : (c:ℂ) • (1 : Matrix A A ℂ) ≤ X) : X.PosDef := by
  have hp := (Matrix.PosDef.one (n := A) (R := ℂ)).smul
    (lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨hc.le,rfl⟩ : (0:ℂ) ≤ c)
      (Ne.symm (Complex.ofReal_ne_zero.mpr hc.ne')))
  simpa only [sub_add_cancel] using Matrix.PosDef.posSemidef_add (Matrix.le_iff.mp hx) hp

theorem strict_perturbation {X : Matrix A A ℂ} (h : X.IsHermitian) (hm : ‖X‖ < 1) :
    ((1 : Matrix A A ℂ)+X).PosDef := by
  apply of_floor (sub_pos.mpr hm)
  rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,sub_eq_add_neg]
  exact add_le_add le_rfl (by simpa only [neg_smul] using lower h le_rfl)

omit [Fintype A] in
theorem scalar_mono {a b : ℝ} (h : a ≤ b) :
    (a:ℂ) • (1 : Matrix A A ℂ) ≤ (b:ℂ) • (1 : Matrix A A ℂ) := by
  rw [Matrix.le_iff,← sub_smul,← Complex.ofReal_sub]
  exact Matrix.PosSemidef.one.smul
    (Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr h,rfl⟩ : 0 ≤ ((b-a:ℝ):ℂ))

theorem expectation_upper {θ : Matrix A A ℂ} (hp : θ.PosSemidef) (ht : θ.trace = 1)
    {X : Matrix A A ℂ} (hx : X.IsHermitian) :
    (θ * X).trace.re ≤ ‖X‖ := by
  have h := trace_order (upper hx le_rfl) hp
  simpa [Matrix.mul_smul,trace_smul,ht] using h

theorem expectation_abs {θ : Matrix A A ℂ} (hp : θ.PosSemidef) (ht : θ.trace = 1)
    {X : Matrix A A ℂ} (hx : X.IsHermitian) :
    ‖(θ * X).trace‖ ≤ ‖X‖ := by
  rw [← trace_real hp.1 hx,Complex.norm_real,Real.norm_eq_abs,abs_le]
  refine ⟨?_,expectation_upper hp ht hx⟩
  simpa only [Matrix.mul_neg,trace_neg,Complex.neg_re,norm_neg,neg_le] using
    expectation_upper hp ht hx.neg

omit [Fintype A] in
theorem scalar_const (a : ℝ) :
    (a:ℂ) • (1 : Matrix A A ℂ) = diagR (fun _ => a) := by
  ext i j
  by_cases he : i=j <;> simp [diagR,he]

theorem entropy_diagonal (x : A → ℝ) :
    entropy (diagR x) = -∑ i, x i*Real.log (x i) :=
  entropy_formula (U := 1) (by simp) (by simp) (by simp)

theorem trace_spectral {X : Matrix A A ℂ} (h : X.IsHermitian)
    (Y : Matrix A A ℂ) (f : ℝ → ℝ) :
    (Y*cfc f X).trace.re =
      ∑ i, ((h.eigenvectorUnitary.valᴴ*Y*h.eigenvectorUnitary.val) i i).re * f (h.eigenvalues i) := by
  rw [fc_diag h,← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  rw [← Matrix.mul_assoc]
  simp [Matrix.trace,Matrix.diag,diagR, Matrix.mul_diagonal, Complex.re_sum]

theorem diagonal_trace (Y : Matrix A A ℂ) (x : A → ℝ) :
    (Y * diagR x).trace.re = ∑ i, (Y i i).re * x i := by
  simp [Matrix.trace,Matrix.diag,diagR, Matrix.mul_diagonal, Complex.re_sum]

theorem fc_diagonal (x : A → ℝ) (f : ℝ → ℝ) :
    cfc f (diagR x) = diagR (f ∘ x) := by
  simpa using spectral_fc (U := (1 : Matrix A A ℂ)) (by simp) (by simp)
    (X := diagR x) (x := x) (by simp) f

theorem rel_self (X : Matrix A A ℂ) : rel X X = 0 := by simp [rel,entropy]

end Single

end UnitaryCapacity.Spectral

