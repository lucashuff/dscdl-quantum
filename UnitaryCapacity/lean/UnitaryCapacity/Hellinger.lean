module

public import UnitaryCapacity.TraceNorm
public import UnitaryCapacity.Quadratic

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A dimension-independent trace estimate from square roots.
The second state is faithful and the first may be singular. -/
namespace UnitaryCapacity.Hellinger
open Operators Spectral Estimates TraceNorm Measurement Quadratic
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem scalar {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (p-q)+(Real.sqrt p-Real.sqrt q)^2 ≤ p*(Real.log p-Real.log q) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    simp [Real.sq_sqrt hq.le]
  have ht := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hq) (Real.sqrt_pos.mpr h))
  rw [Real.log_div (Real.sqrt_pos.mpr hq).ne' (Real.sqrt_pos.mpr h).ne',
      Real.log_sqrt hq.le,Real.log_sqrt h.le] at ht
  have hc : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
    have hh := Real.sqrt_pos.mpr h
    field_simp
    rw [Real.sq_sqrt hp]
  nlinarith [mul_le_mul_of_nonneg_left ht hp,Real.sq_sqrt hp,Real.sq_sqrt hq.le]

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Matrix A A ℂ}

theorem roots (hx : X.PosSemidef) (hy : Y.PosDef) (tx : X.trace=1) (ty : Y.trace=1) :
    ∃ P Q : Matrix A A ℂ,P*P=X ∧ Q*Q=Y ∧ hsSq P=1 ∧ hsSq Q=1 ∧ hsSq (P-Q) ≤ rel X Y := by
  let U := hx.1.eigenvectorUnitary
  let V := hy.1.eigenvectorUnitary
  obtain ⟨hp,hp'⟩ := Polar.spectral_sqrt (left_unitary U) (diagonalize hx.1) hx.eigenvalues_nonneg
  obtain ⟨hq,hq'⟩ := Polar.spectral_sqrt (left_unitary V) (diagonalize hy.1)
    (fun i => (hy.eigenvalues_pos i).le)
  refine ⟨_,_,hp',hq',?_,?_,?_⟩
  · rw [hsSq,hp.1.eq,hp',tx,Complex.one_re]
  · rw [hsSq,hq.1.eq,hq',ty,Complex.one_re]
  have hl := linear_sum (diagonalize hx.1) (diagonalize hy.1)
    (right_unitary _) (right_unitary _) (tx.trans ty.symm)
  rw [square_sum rfl rfl (left_unitary U) (right_unitary U) (left_unitary V) (right_unitary V),
    spectral_rel (diagonalize hx.1) (diagonalize hy.1) (left_unitary U)
      (right_unitary U) (left_unitary V) (right_unitary V)]
  rw [← zero_add (∑ _ : A × A, _),← hl,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (scalar (hx.eigenvalues_nonneg _) (hy.eigenvalues_pos _))
    (Complex.normSq_nonneg _)

theorem product {D : Matrix A A ℂ} (h : ‖D‖ ≤ 1) (P Q : Matrix A A ℂ) :
    ((D*(P*Q)).trace.re)^2 ≤ hsSq Q*hsSq P := by
  have ht := inner_cauchy Qᴴ (D*P)
  have hc := contraction (v := 1)
    (square_upper D (by simpa using pow_le_pow_left₀ (norm_nonneg D) h 2)) P
  rw [one_mul] at hc
  rw [adjoint_sq,conjTranspose_conjTranspose,Matrix.trace_mul_comm,Matrix.mul_assoc,
    Complex.normSq_apply] at ht
  have hu := ht.trans (mul_le_mul_of_nonneg_left hc (hsSq_nonneg Q))
  nlinarith [sq_nonneg ((D*(P*Q)).trace.im)]

theorem trace_bound (hx : X.PosSemidef) (hy : Y.PosDef) (tx : X.trace=1) (ty : Y.trace=1) :
    traceNorm (X-Y)^2 / 4 ≤ rel X Y := by
  obtain ⟨P,Q,hp,hq,hp',hq',he⟩ := roots hx hy tx ty
  obtain ⟨D,hD,h⟩ := dual_test (X-Y)
  have h₁ := product hD P (P-Q)
  have h₂ := product hD (P-Q) Q
  rw [hp',mul_one] at h₁
  rw [hq',one_mul] at h₂
  have hu : X-Y=P*(P-Q)+(P-Q)*Q := by
    rw [Matrix.mul_sub,Matrix.sub_mul,hp,hq]
    abel
  rw [h,hu,Matrix.mul_add,trace_add,Complex.add_re]
  nlinarith [sq_nonneg ((D*(P*(P-Q))).trace.re-(D*((P-Q)*Q)).trace.re)]

end UnitaryCapacity.Hellinger
