module

public import UnitaryCapacity.TraceNorm
public import UnitaryCapacity.Mixture
public import UnitaryCapacity.Choi

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The diamond norm as a single real supremum. We prove boundedness
and agreement with the pointwise formulation for differences of
channels, with arbitrary finite ancillas and arbitrary complex tests. -/
namespace UnitaryCapacity.Diamond
open Operators Spectral Channel Stationary Distance Exchange Choi TraceNorm
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E F : Type} [Fintype A] [DecidableEq A] [Fintype E] [Fintype F]

theorem zero : traceNorm (0 : Matrix A A ℂ)=0 := by
  obtain ⟨Y,_,h⟩ := dual_test (0 : Matrix A A ℂ)
  simpa using h

theorem upper_pair {Y : Matrix A A ℂ} (hY : ‖Y‖ ≤ 1) (X : Matrix A A ℂ) :
    (Y*X).trace.re ≤ traceNorm X :=
  (trace_le _ _).trans (mul_le_of_le_one_left (TraceNorm.nonneg X) hY)

theorem scale {a : ℝ} (ha : 0 ≤ a) (X : Matrix A A ℂ) :
    traceNorm ((a:ℂ) • X)=a*traceNorm X := by
  have hp (Y : Matrix A A ℂ) :
      (Y*((a:ℂ) • X)).trace.re=a*(Y*X).trace.re := by
    simp [trace_smul]
  obtain ⟨Y,hY,h⟩ := dual_test ((a:ℂ) • X)
  obtain ⟨Z,hZ,h'⟩ := dual_test X
  refine le_antisymm ?_ ?_
  · rw [h,hp]
    exact mul_le_mul_of_nonneg_left (upper_pair hY _) ha
  rw [h',← hp]
  exact upper_pair hZ _

theorem triangle (X Y : Matrix A A ℂ) :
    traceNorm (X-Y) ≤ traceNorm X+traceNorm Y := by
  obtain ⟨Z,hZ,h⟩ := dual_test (X-Y)
  rw [h,Matrix.mul_sub,trace_sub,Complex.sub_re,sub_eq_add_neg]
  have hz : ‖-Z‖ ≤ 1 := by rwa [norm_neg]
  exact add_le_add (upper_pair hZ X) (by simpa using upper_pair hz Y)

theorem contract {K : E → Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1)
    (X : Matrix A A ℂ) : traceNorm (recv K X) ≤ traceNorm X := by
  obtain ⟨Y,hY,h⟩ := dual_test (recv K X)
  rw [h,trace_dual]
  exact upper_pair ((Mixture.contraction ht Y).trans hY) X

def tests (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) : Set ℝ :=
  {y | ∃ (R : Type) (_f : Fintype R) (_d : DecidableEq R) (X : Matrix (A × R) (A × R) ℂ),
    traceNorm X ≤ 1 ∧ traceNorm (amplify Φ R X)=y}

def diamondNorm (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) := sSup (tests Φ)

theorem zero_mem (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) : 0 ∈ tests Φ := by
  have h : amplify Φ Unit 0=0 := by
    ext i j
    change Φ 0 i.1 j.1=0
    rw [map_zero];rfl
  exact ⟨Unit,inferInstance,inferInstance,0,by rw [zero];norm_num,by rw [h,zero]⟩

omit [Fintype A] [DecidableEq A] in
theorem linear {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ}
    (R : Type) (X : Matrix (A × R) (A × R) ℂ) :
    amplify (Φ-Ψ) R X=amplify Φ R X-amplify Ψ R X := by
  ext i j
  simp [amplify]

omit [Fintype A] [DecidableEq A] in
theorem scales (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)
    (R : Type) (a : ℂ) (X : Matrix (A × R) (A × R) ℂ) :
    amplify Φ R (a • X)=a • amplify Φ R X := by
  have h (i j : R) :
      Matrix.of (fun x y => (a • X) (x,i) (y,j)) =
      a • Matrix.of (fun x y => X (x,i) (y,j)) := by ext; rfl
  ext i j
  unfold amplify
  rw [Matrix.of_apply,h,map_smul,Matrix.smul_apply,Matrix.smul_apply,Matrix.of_apply]

theorem two {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ}
    (hK : ∑ e,(K e)ᴴ*K e=1) (hL : ∑ e,(L e)ᴴ*L e=1)
    (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ) :
    traceNorm (amplify (recvL K-recvL L) R X) ≤ 2*traceNorm X := by
  rw [linear,amplified,amplified,two_mul]
  exact (triangle _ _).trans (add_le_add (contract (amp_tp hK _) X) (contract (amp_tp hL _) X))

theorem bounded {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ}
    (hK : ∑ e,(K e)ᴴ*K e=1) (hL : ∑ e,(L e)ᴴ*L e=1) :
    2 ∈ upperBounds (tests (recvL K-recvL L)) := by
  rintro y ⟨R,f,d,X,hx,rfl⟩
  exact (two hK hL R X).trans (mul_le_of_le_one_right (by norm_num) hx)

theorem range_bound {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ}
    (hK : ∑ e,(K e)ᴴ*K e=1) (hL : ∑ e,(L e)ᴴ*L e=1) :
    0 ≤ diamondNorm (recvL K-recvL L) ∧ diamondNorm (recvL K-recvL L) ≤ 2 :=
  ⟨le_csSup ⟨_,bounded hK hL⟩ (zero_mem _),
    csSup_le ⟨_,zero_mem _⟩ (fun _ h => bounded hK hL h)⟩

theorem controls {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ}
    (hK : ∑ e,(K e)ᴴ*K e=1) (hL : ∑ e,(L e)ᴴ*L e=1)
    (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ) :
    traceNorm (amplify (recvL K-recvL L) R X) ≤ diamondNorm (recvL K-recvL L)*traceNorm X := by
  rcases (TraceNorm.nonneg X).eq_or_lt with h|h
  · exact (two hK hL R X).trans (by rw [← h,mul_zero,mul_zero])
  have hx : traceNorm ((((traceNorm X)⁻¹:ℝ):ℂ) • X) ≤ 1 := by
    rw [scale (inv_nonneg.mpr h.le),inv_mul_cancel₀ h.ne']
  have hp := le_csSup (show BddAbove (tests (recvL K-recvL L)) from ⟨_,bounded hK hL⟩)
    (show traceNorm (amplify (recvL K-recvL L) R ((((traceNorm X)⁻¹:ℝ):ℂ) • X)) ∈
      tests (recvL K-recvL L) from ⟨R,inferInstance,inferInstance,_,hx,rfl⟩)
  rw [scales,scale (inv_nonneg.mpr h.le),← div_eq_inv_mul] at hp
  exact (div_le_iff₀ h).mp hp

theorem least {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ}
    (hK : ∑ e,(K e)ᴴ*K e=1) (hL : ∑ e,(L e)ᴴ*L e=1) {r : ℝ} (hr : 0 ≤ r) :
    diamondNorm (recvL K-recvL L) ≤ r ↔
      ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ),
        traceNorm (amplify (recvL K-recvL L) R X) ≤ r*traceNorm X := by
  constructor
  · exact fun h R _ _ X => (controls hK hL R X).trans
      (mul_le_mul_of_nonneg_right h (TraceNorm.nonneg X))
  intro h
  refine csSup_le ⟨_,zero_mem _⟩ ?_
  rintro y ⟨R,f,d,X,hx,rfl⟩
  exact (h R X).trans (mul_le_of_le_one_right hr hx)

end UnitaryCapacity.Diamond

