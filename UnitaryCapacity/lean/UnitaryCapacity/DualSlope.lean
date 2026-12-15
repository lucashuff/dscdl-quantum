module

public import UnitaryCapacity.DualBoundary

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Differentiating the explicit finite exponential polynomial.
Its derivative at zero carries minus one half of relative entropy. -/
namespace UnitaryCapacity.DualSlope
open Operators Channel Strip Spectral SpectralTest DualBoundary
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem formula (U V : Matrix.unitaryGroup A ℂ) (p : A → ℝ)
    (a b c v : A → ℂ) :
    (∑ s, terms U.val (resolution V) s*(p s.2.2.1:ℂ)*
      (a s.2.2.1 * b s.2.1 * c s.1 * v s.2.2.2)) =
    ((U.val * diagR p * U.valᴴ) * ((U.val * diagonal a * U.valᴴ) *
      (diagonal b * (V.val * diagonal v * V.valᴴ) * diagonal c))).trace := by
  rw [← Matrix.mul_assoc (U.val*diagR p*U.valᴴ),← diagonal_factor,
    ← apply_weights V v,← multilinear]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem reference (r : A → ℝ) :
    cfc Real.log (spec r) = (4:ℂ) • diagR (fun i => Real.log (r i)) := by
  have he : spec r = diagR (fun i => (r i)^4) := by simp [spec,diagR]
  rw [he,fc_diagonal]
  ext i j
  by_cases hij : i=j
  · subst j
    simp [diagR,Real.log_pow]
  simp [diagR,hij]

theorem evaluation (U V : Matrix.unitaryGroup A ℂ) (p r h : A → ℝ) :
    (∑ s, terms U.val (resolution V) s*(p s.2.2.1:ℂ)*((-rates p r h s:ℝ):ℂ)).re =
      -rel (U.val*diagR p*U.valᴴ) (spec r)/2 -
      ((U.val*diagR p*U.valᴴ)*cfc Real.log (V.val * diagR h * V.valᴴ)).trace.re := by
  let o (_ : A) : ℂ := 1
  have h₁ := formula U V p (fun i => (Real.log (p i):ℂ)) o o o
  have h₂ := formula U V p o (fun i => (Real.log (r i):ℂ)) o o
  have h₃ := formula U V p o o (fun i => (Real.log (r i):ℂ)) o
  have h₄ := formula U V p o o o (fun i => (Real.log (h i):ℂ))
  simp only [o,one_mul,mul_one,diagonal_one,right_unitary] at h₁ h₂ h₃ h₄
  let t (s) := terms U.val (resolution V) s*(p s.2.2.1:ℂ)
  have ht (s) :
      t s*((-rates p r h s:ℝ):ℂ) =
      t s*(Real.log (p s.2.2.1):ℂ)*(((-1:ℝ)/2):ℂ) + t s*(Real.log (r s.2.1):ℂ)
        + t s*(Real.log (r s.1):ℂ) - t s*(Real.log (h s.2.2.2):ℂ) := by
    unfold rates
    push_cast
    ring
  unfold t at ht
  simp_rw [ht]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    h₁,h₂,h₃,h₄,rel,entropy,reference,
    spectral_fc (left_unitary U) (right_unitary U) (x := p) rfl,
    spectral_fc (left_unitary V) (right_unitary V) (x := h) rfl,Matrix.mul_smul,trace_smul]
  norm_num [diagR,Function.comp_apply,smul_eq_mul,Complex.mul_re]
  ring

theorem lower {X Z : Matrix A A ℂ} (hx : X.PosSemidef) (ht : X.trace.re=1)
    (hz : Z.PosDef) {r : A → ℝ} (hr : ∀ i, 0 < r i)
    (hw : (root r*Z⁻¹*root r*Z⁻¹).trace.re ≤ 1) :
    -2*(X*cfc Real.log Z).trace.re ≤ rel X (spec r) := by
  let U := hx.1.eigenvectorUnitary
  let V := hz.1.eigenvectorUnitary
  let p := hx.1.eigenvalues
  let h := hz.1.eigenvalues
  have he : X=U.val*diagR p*U.valᴴ := diagonalize hx.1
  have hf : Z=V.val*diagR h*V.valᴴ := diagonalize hz.1
  have hh : ∀ j, 0 < h j := hz.eigenvalues_pos
  have ha := DualBoundary.slope U V (p := p) (by rw [← he]; exact hx) (by rw [← he,ht])
    hx.eigenvalues_nonneg ((spectrum_sum hx.1).symm.trans ht) hr hh (by
      rw [average_inv V hh,← hf,receiver_square r hz.1.inv]
      exact hw)
  rw [evaluation,← he,← hf] at ha
  linarith only [ha]

end UnitaryCapacity.DualSlope
