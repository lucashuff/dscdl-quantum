module

public import UnitaryCapacity.SpectralTest

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The second strip, read from the receiver end.  A zero eigenvalue
contributes zero even on the boundary.  There is no negative power
of a singular matrix. -/
namespace UnitaryCapacity.DualBoundary
open Operators Channel Strip Spectral SpectralTest
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem diagonal_factor (U : Matrix.unitaryGroup A ℂ) (p : A → ℝ) (a : A → ℂ) :
    U.val * diagonal (fun i => (p i:ℂ)*a i) * U.valᴴ =
      (U.val * diagR p * U.valᴴ) * (U.val * diagonal a * U.valᴴ) := by
  rw [Matrix.mul_assoc _ U.valᴴ,← Matrix.mul_assoc U.valᴴ,
    ← Matrix.mul_assoc U.valᴴ,left_unitary,Matrix.one_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc U.val (diagR p),diagR,diagonal_mul_diagonal]

theorem expand (U : Matrix.unitaryGroup A ℂ) (W : A → Matrix A A ℂ)
    (p r h : A → ℝ) (z : ℂ) :
    wave (fun s => terms U.val W s * (p s.2.2.1:ℂ)) (fun s => -rates p r h s) z =
      (U.val * diagonal (fun i => (p i:ℂ)*phase (Real.log (p i)/2) (-z)) * U.valᴴ *
        (diagonal (fun i => phase (-Real.log (r i)) (-z)) *
         (∑ j, phase (Real.log (h j)) (-z) • W j) *
         diagonal (fun i => phase (-Real.log (r i)) (-z)))).trace := by
  rw [← multilinear,wave]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hneg (x : ℝ) : phase (-x) z = phase x (-z) := by simp [phase]
  rw [hneg,rates,phase_sum]
  ring

theorem left (U V : Matrix.unitaryGroup A ℂ) {p : A → ℝ}
    (hx : (U.val*diagR p*U.valᴴ).PosSemidef) (ht : (U.val*diagR p*U.valᴴ).trace.re=1)
    (a b v : A → ℂ)
    (ha : ∀ i, ‖a i‖=1) (hb : ∀ i, ‖b i‖=1) (hv : ∀ i, ‖v i‖=1) :
    ‖(U.val * diagonal (fun i => (p i:ℂ)*a i) * U.valᴴ *
      (diagonal b * (∑ j, v j • resolution V j) * diagonal b)).trace‖ ≤ 1 := by
  have hmul {C D : Matrix A A ℂ} (hc : ‖C‖ ≤ 1) (hd : ‖D‖ ≤ 1) : ‖C*D‖ ≤ 1 :=
    (norm_mul_le C D).trans ((mul_le_mul hc hd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hu : ‖U.val * diagonal a * U.valᴴ‖ ≤ 1 := by
    rw [unit_norm,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (ha i).le
  have hv' : ‖V.val * diagonal v * V.valᴴ‖ ≤ 1 := by
    rw [unit_norm,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (hv i).le
  have hd : ‖diagonal b‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (hb i).le
  rw [diagonal_factor,apply_weights,Matrix.mul_assoc (U.val*diagR p*U.valᴴ),
    Matrix.trace_mul_comm]
  exact (trace_contraction (hmul hu (hmul (hmul hd hv') hd)) hx).trans_eq ht

theorem mass {p : ℝ} (hp : 0 ≤ p) (z : ℂ) (hz : z.re=1) :
    Complex.normSq ((p:ℂ)*phase (Real.log p/2) (-z)) = p := by
  rcases hp.eq_or_lt with hp|hp
  · simp [← hp]
  rw [Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq,phase_norm,
    Complex.neg_re,hz,sq,← Real.exp_add]
  have he : (-1:ℝ)*(Real.log p/2) + -1*(Real.log p/2) = -Real.log p := by ring
  rw [he,Real.exp_neg,Real.exp_log hp,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]

theorem slope (U V : Matrix.unitaryGroup A ℂ) {p r h : A → ℝ}
    (hx : (U.val*diagR p*U.valᴴ).PosSemidef) (ht : (U.val*diagR p*U.valᴴ).trace.re=1)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i=1)
    (hr : ∀ i, 0 < r i) (hh : ∀ j, 0 < h j)
    (hw : hsSq (filterD (fun i => (r i)⁻¹)*avg (resolution V) (fun j => (h j)⁻¹)*
      filterD (fun i => (r i)⁻¹)) ≤ 1) :
    (∑ s, terms U.val (resolution V) s * (p s.2.2.1:ℂ) * ((-rates p r h s:ℝ):ℂ)).re ≤ 0 := by
  refine wave_derivative (fun s => terms U.val (resolution V) s * (p s.2.2.1:ℂ))
    (fun s => -rates p r h s) ?_ ?_ ?_
  · intro z hz
    rw [expand]
    exact left U V hx ht _ _ _ (fun _ => by simp [phase_norm,hz])
      (fun _ => by simp [phase_norm,hz]) (fun _ => by simp [phase_norm,hz])
  · intro z hz
    rw [expand]
    refine Strip.right U (positive V) hw _ _ _ ?_ ?_ ?_
    · exact (Finset.sum_congr rfl (fun i _ => mass (hp i) z hz)).trans hn
    · exact fun i => by simp [phase_norm,hz,Real.exp_log (hr i)]
    exact fun j => by simp [phase_norm,hz,Real.exp_neg,Real.exp_log (hh j)]
  rw [expand]
  simpa [phase,diagonal_one,total,diagR] using ht

end UnitaryCapacity.DualBoundary
