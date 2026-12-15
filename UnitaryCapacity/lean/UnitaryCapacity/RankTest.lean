module

public import UnitaryCapacity.ZeroOutcome
public import UnitaryCapacity.Exchange

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Rank and entropy of the two outputs of a pure signal, and
existence of a test detecting a missing environmental direction. -/
namespace UnitaryCapacity.RankTest
open Operators Spectral Stationary Exchange ZeroOutcome Channel
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]

theorem detector {σ ω : Matrix E E ℂ} (hσ : σ.PosDef) (hω : ω.PosSemidef)
    (hs : ¬ω.PosDef) :
    ∃ P : Matrix E E ℂ,P.PosSemidef ∧ (1-P).PosSemidef ∧
      (ω*P).trace.re=0 ∧ 0 < (σ*P).trace.re := by
  obtain ⟨v,hv,hz⟩ : ∃ v : E → ℂ,v ≠ 0 ∧ star v ⬝ᵥ (ω *ᵥ v)=0 := by
    by_contra h
    apply hs
    exact Matrix.PosDef.of_dotProduct_mulVec_pos hω.1
      fun x hx => lt_of_le_of_ne' (hω.dotProduct_mulVec_nonneg x)
        (fun h0 => h ⟨x,hx,h0⟩)
  let P := vecMulVec v (star v)
  let r := (1+‖P‖)⁻¹
  have hr : 0 < r := by unfold r;positivity
  have hp : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hv' := hp.smul (Complex.zero_le_real.mpr hr.le)
  have hnorm : ‖(r:ℂ) • P‖ < 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    unfold r
    rw [← div_eq_inv_mul]
    exact (div_lt_one (by positivity : 0 < 1+‖P‖)).mpr (by linarith)
  refine ⟨_,hv',?_,?_,?_⟩
  · rw [sub_eq_add_neg]
    exact (strict_perturbation hv'.1.neg (by rwa [norm_neg])).posSemidef
  · rw [Matrix.mul_smul,trace_smul]
    simp [P,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm _ (star v),hz]
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  apply mul_pos hr
  rw [show P=vecMulVec v (star v) from rfl,Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec,dotProduct_comm]
  exact hσ.re_dotProduct_pos hv

def vectorImage (K : E → Matrix B A ℂ) (v : A → ℂ) : Matrix B E ℂ :=
  Matrix.of fun i e => (K e *ᵥ v) i

omit [DecidableEq A] [DecidableEq E] in
theorem outputs (K : E → Matrix B A ℂ) (v : A → ℂ) :
    let Y := vectorImage K v
    recv K (vecMulVec v (star v))=Y*Yᴴ ∧
    env K (vecMulVec v (star v))=(Yᴴ*Y)ᵀ := by
  intro Y
  have he (k l) : K k*vecMulVec v (star v)*(K l)ᴴ=
      vecMulVec (K k *ᵥ v) (star (K l *ᵥ v)) := by
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]
  constructor
  · ext i j
    simp only [recv,he,Matrix.sum_apply,vecMulVec_apply,Pi.star_apply,Y,vectorImage,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply]
  ext k l
  simp only [env,joint,of_apply,Matrix.one_mul,he,trace_vecMulVec,Y,vectorImage,
    Matrix.transpose_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,dotProduct,Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq A] in
theorem pure (K : E → Matrix B A ℂ) (v : A → ℂ) :
    coherent K (vecMulVec v (star v))=0 := by
  obtain ⟨hr,he⟩ := outputs K v
  rw [coherent,hr,he,entropy_transpose (posSemidef_conjTranspose_mul_self _).1,
    entropy_swap,sub_self]

omit [DecidableEq A] in
theorem missing {K : E → Matrix B A ℂ}
    (hd : Fintype.card B < Fintype.card E) (v : A → ℂ) :
    ¬(env K (vecMulVec v (star v))).PosDef := by
  intro h
  have he := Matrix.rank_of_isUnit _ h.isUnit
  rw [(outputs K v).2,Matrix.rank_transpose] at he
  have h' := (Matrix.rank_mul_le_right (vectorImage K v)ᴴ (vectorImage K v)).trans
    (Matrix.rank_le_card_height _)
  exact hd.not_ge (he ▸ h')

theorem test {K : E → Matrix B A ℂ} {θ : Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (hθ : θ.PosSemidef) (hs : θ.trace=1)
    (he : (env K θ).PosDef) (hd : Fintype.card B < Fintype.card E)
    {v : A → ℂ} (hv : (vecMulVec v (star v)).trace=1)
    (hr : (recv K (vecMulVec v (star v))).PosDef) :
    ∃ ξ : Matrix A A ℂ,ξ.PosSemidef ∧ ξ.trace=1 ∧ coherent K ξ < 0 := by
  have hp := posSemidef_vecMulVec_self_star v
  obtain ⟨P,hP,hP',hz,ha⟩ :=
    detector he (env_pos K hp) (missing hd v)
  obtain ⟨t,_,_,ht',hs',h⟩ := negative ht hp hv hθ hs (pure K v) hr he hP hP' hz ha
  exact ⟨_,ht',hs',h⟩

end UnitaryCapacity.RankTest

