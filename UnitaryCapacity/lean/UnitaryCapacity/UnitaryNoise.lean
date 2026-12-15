module

public import UnitaryCapacity.Mixture

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Random unitary channels. The bound works in particular for a
unit weight, without division by the total noncentral weight. -/
namespace UnitaryCapacity.UnitaryNoise
open Channel Distance Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

def kraus (p : E → ℝ) (U : E → Matrix A A ℂ) (i : E) := (Real.sqrt (p i):ℂ) • U i

theorem single {p : E → ℝ} {U : E → Matrix A A ℂ} (hp : ∀ i,0 ≤ p i)
    (hm : ∑ i,p i=1) (hu : ∀ i,(U i)ᴴ*U i=1) (c : E) (X : Matrix A A ℂ) :
    ‖dual (kraus p U) X-(U c)ᴴ*X*U c‖ ≤ 2*(1-p c)*‖X‖ := by
  let Y i := (U i)ᴴ*X*U i
  have hn (i) : ‖Y i‖ ≤ ‖X‖ := by
    simpa [Y,dual] using Mixture.contraction (K := fun _ : Unit => U i) (by simp [hu]) X
  have hd : dual (kraus p U) X=∑ i,(p i:ℂ) • Y i := by
    simp only [dual,kraus,Y,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt (hp _)]
  have he : dual (kraus p U) X-Y c=∑ i,(p i:ℂ) • (Y i-Y c) := by
    rw [hd]
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,← Complex.ofReal_sum,
      hm,Complex.ofReal_one,one_smul]
  change ‖dual (kraus p U) X-Y c‖ ≤ _
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have hs : ∑ i,(p i-(if i=c then p i else 0))*(2*‖X‖)=2*(1-p c)*‖X‖ := by
    rw [← Finset.sum_mul,Finset.sum_sub_distrib,hm,Finset.sum_ite_eq',ite_eq_left (mem_univ _)]
    ring
  rw [← hs]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i=c
  · simp [hi]
  rw [ite_eq_right hi,sub_zero,norm_smul,Complex.norm_real,Real.norm_of_nonneg (hp _)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hn i,hn c])) (hp i)

theorem bound {p : E → ℝ} {U : E → Matrix A A ℂ} (hp : ∀ i,0 ≤ p i)
    (hm : ∑ i,p i=1) (hu : ∀ i,(U i)ᴴ*U i=1) (c : E) :
    diamondAtMost (kraus p U) (U c) (1-p c) := by
  refine ⟨single hp hm hu c,?_⟩
  intro R _ _ X W
  let V i := U i ⊗ₖ (1 : Matrix R R ℂ)
  have hv (i) : (V i)ᴴ*V i=1 := by
    rw [show V i=U i ⊗ₖ (1 : Matrix R R ℂ) from rfl,Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul,hu,conjTranspose_one,Matrix.one_mul,Matrix.one_kronecker_one]
  have he : amp (kraus p U) R=kraus p V := by
    funext i
    simp [amp,kraus,Matrix.smul_kronecker,V]
  rw [he]
  exact single hp hm hv c X

end UnitaryCapacity.UnitaryNoise

