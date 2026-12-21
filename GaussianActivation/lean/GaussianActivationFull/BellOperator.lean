module

public import GaussianActivationFull.PrivateMeasurement

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology ENNReal

variable {H K I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {d : ℕ}

namespace Bell

open scoped Matrix

/-- Normalized maximally entangled projector. -/
def bell (d : ℕ) : Mat (Fin d × Fin d) :=
  (d:ℂ)⁻¹ • vecMulVec (maximallyEntangled (Fin d)) (star (maximallyEntangled (Fin d)))

/-- Identity on the first system, with the given map on the second. -/
def extend (T : Mat (Fin d) →ₗ[ℂ] Mat (Fin d))
    (M : Mat (Fin d × Fin d)) : Mat (Fin d × Fin d) :=
  Matrix.of fun x y => T (M.submatrix (Prod.mk x.1) (Prod.mk y.1)) x.2 y.2

lemma block_bell (i j : Fin d) :
    (bell d).submatrix (Prod.mk i) (Prod.mk j) = (d:ℂ)⁻¹ • Matrix.single i j 1 := by
  ext x y
  simp only [bell,submatrix_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    maximallyEntangled,Pi.star_apply,Matrix.one_apply,Matrix.single_apply]
  by_cases h : i = x <;> by_cases g : j = y <;> simp [h,g]

lemma extend_bell (T : Mat (Fin d) →ₗ[ℂ] Mat (Fin d)) :
    extend T (bell d) = (d:ℂ)⁻¹ • choiMatrix T := by
  ext i j
  simp only [extend,of_apply,block_bell,map_smul,Matrix.smul_apply,choiMatrix]

lemma bell_trace (hd : 0 < d) : (bell d).trace = 1 := by
  rw [bell,Matrix.trace_smul]
  simp [Matrix.trace,Fintype.sum_prod_type,Matrix.vecMulVec_apply,maximallyEntangled,Matrix.one_apply,
    show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne']

theorem overlap (T : Mat (Fin d) →ₗ[ℂ] Mat (Fin d)) :
    entanglementFidelity T = ((bell d * extend T (bell d)).trace).re := by
  rw [extend_bell,bell,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,Matrix.trace_smul,
    Matrix.vecMulVec_mul,Matrix.trace_vecMulVec,dotProduct_comm,← dotProduct_mulVec]
  simp only [entanglementFidelity,smul_eq_mul,Fintype.card_fin]
  rw [← mul_assoc,← mul_inv,← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_inv,
    Complex.re_ofReal_mul]
  ring

end Bell

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology ENNReal

variable {H K I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {d : ℕ}

namespace Bell

lemma bell_positive (d : ℕ) : (bell d).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star _).smul (by positivity)

lemma marginal (i j : Fin d) :
    ((bell d).submatrix (Prod.mk i) (Prod.mk j)).trace = ((d:ℂ)⁻¹ • (1 : Mat (Fin d))) i j := by
  rw [block_bell,Matrix.trace_smul,Matrix.smul_apply,Matrix.one_apply]
  by_cases h : i = j <;> simp [Matrix.trace,h]

theorem projector (hd : 0 < d) : bell d * bell d = bell d := by
  have hh := bell_trace hd
  rw [bell,Matrix.trace_smul,Matrix.trace_vecMulVec,dotProduct_comm] at hh
  rw [bell,smul_mul_assoc,mul_smul_comm,Matrix.vecMulVec_mul_vecMulVec]
  congr 1
  ext i j
  rw [Matrix.smul_apply,vecMulVec_apply,Pi.smul_apply,vecMulVec_apply]
  simp only [smul_eq_mul] at hh ⊢
  rw [mul_left_comm (_:ℂ) (maximallyEntangled _ _),← mul_assoc (d:ℂ)⁻¹,hh,one_mul]

omit [CompleteSpace H] [CompleteSpace K]
variable (T : Channel H K) (E : Encoder H (Fin d)) (R : Readout K (Fin d))

def through := R.D.comp (T.T.comp E.E)

theorem positive (M : Mat (Fin d × Fin d)) (h : M.PosSemidef) :
    (extend (through T E R) M).PosSemidef := by
  have hp := T.cp _ (E.cp M h)
  exact R.cp _ hp

theorem trace (M : Mat (Fin d × Fin d)) :
    (extend (through T E R) M).trace = M.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [extend,Matrix.of_apply,through,LinearMap.comp_apply,R.tp,T.tp,E.tp,Matrix.submatrix_apply]

theorem output_state (hd : 0 < d) :
    (extend (through T E R) (bell d)).PosSemidef ∧
    (extend (through T E R) (bell d)).trace = 1 :=
  ⟨positive T E R _ (bell_positive _),(trace T E R _).trans (bell_trace hd)⟩

theorem transmission (A : (Fin d → Trace H) → Prop) (ε : ℝ) :
    Quantum T d A ε ↔ ∃ (U : Encoder H (Fin d)) (D : Readout K (Fin d)),
      A (fun i => units U.E i i) ∧
      1-ε ≤ ((bell d * extend (through T U D) (bell d)).trace).re := by
  simp only [Quantum,through,overlap]

end Bell

end GaussianActivation.Oscillator

end
