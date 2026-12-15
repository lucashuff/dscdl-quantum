module

public import UnitaryCapacity.ChoiOuter
public import UnitaryCapacity.Diamond

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Arbitrary input matrices reduce to pairs of columns. The polar
factorization bounds the sum of their arithmetic mean costs by the
trace norm, without any lower bound on singular values. -/
namespace UnitaryCapacity.TraceReduction
open Operators Spectral Estimates TraceNorm Choi ChoiOuter
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B R J : Type} [Fintype A] [Fintype B] [Fintype R] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]

def strip (X : Matrix (A × R) J ℂ) (j : J) : Matrix R A ℂ :=
  Matrix.of fun r a => X (a,r) j

omit [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R] in
theorem columns (X Y : Matrix (A × R) J ℂ) :
    X*Yᴴ=∑ j,ket (strip X j)*(ket (strip Y j))ᴴ := by
  ext ⟨a,r⟩ ⟨b,s⟩
  simp [Matrix.mul_apply,Matrix.sum_apply,ket,strip]

omit [DecidableEq A] [DecidableEq R] in
theorem weight (X : Matrix (A × R) J ℂ) :
    ∑ j,hsSq (strip X j)=hsSq X := by
  simp only [hsSq_entries,strip,Matrix.of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

omit [Fintype A] [Fintype B] [Fintype R] [DecidableEq A] [DecidableEq B] [DecidableEq R] in
theorem all_sums (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (X : J → Matrix (A × R) (A × R) ℂ) :
    amplify Φ R (∑ j,X j)=∑ j,amplify Φ R (X j) := by
  ext ⟨b,r⟩ ⟨c,s⟩
  have he : Matrix.of (fun i j => (∑ k,X k) (i,r) (j,s))=
      ∑ k,Matrix.of (fun i j => X k (i,r) (j,s)) := by
    ext
    simp [Matrix.sum_apply]
  rw [amplify,Matrix.of_apply,he,map_sum]
  simp only [Matrix.sum_apply,amplify,Matrix.of_apply]

theorem trace_sum_bound (X : J → Matrix B B ℂ) :
    traceNorm (∑ j,X j) ≤ ∑ j,traceNorm (X j) := by
  obtain ⟨Y,hY,he⟩ := dual_test (∑ j,X j)
  rw [he,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  exact Finset.sum_le_sum fun j _ => Diamond.upper_pair hY _

theorem reduction (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ T U : Matrix R A ℂ,traceNorm (amplify Φ R (ket T*(ket U)ᴴ)) ≤
       a*((hsSq T+hsSq U)/2)) (X : Matrix (A × R) (A × R) ℂ) :
    traceNorm (amplify Φ R X) ≤ a*traceNorm X := by
  obtain ⟨D,W,hD,hW,hx⟩ := TraceNorm.factor X
  have hd : hsSq (D*W) ≤ hsSq W := by
    simpa using contraction (V := D) (v := 1) (by simpa using hD) W
  conv_lhs => rw [hx,columns,all_sums]
  refine (trace_sum_bound _).trans ((Finset.sum_le_sum fun j _ =>
    h (strip (D*W) j) (strip W j)).trans ?_)
  rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib,weight,weight,← hW]
  exact mul_le_mul_of_nonneg_left (by linarith) ha

theorem stabilized (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ X,traceNorm (amplify Φ A X) ≤ a*traceNorm X)
    (X : Matrix (A × R) (A × R) ℂ) :
    traceNorm (amplify Φ R X) ≤ a*traceNorm X :=
  reduction Φ ha (ChoiOuter.polar ha Φ h) X

theorem from_choi (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix (A × R) (A × R) ℂ) :
    traceNorm (amplify Φ R X) ≤ traceNorm (choi Φ)*traceNorm X :=
  reduction Φ (TraceNorm.nonneg _) (ChoiOuter.via_choi Φ) X

end UnitaryCapacity.TraceReduction
