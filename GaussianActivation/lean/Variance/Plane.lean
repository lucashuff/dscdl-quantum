module

public import Variance.Coordinates
public import Variance.Moments

@[expose] public section

noncomputable section
namespace Variance.Plane

open Matrix Channel Operator Phase Reduction
open scoped ComplexConjugate Matrix.Norms.L2Operator
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    {K : I → Matrix B A ℂ} {u w : A → ℂ} {L P : Op B} {a z j : ℝ}

/-- The symmetric flip, zero on the orthogonal complement of the plane. -/
def flip (u w : A → ℂ) : Op A :=
  vecMulVec w (star u) + vecMulVec u (star w)

omit [Fintype A] in
lemma flip_star (u w : A → ℂ) : (flip u w).IsHermitian := by
  simp [IsHermitian,flip,conjTranspose_vecMulVec,add_comm]

lemma rank_one (u w x : A → ℂ) :
    vecMulVec w (star u) *ᵥ x = (star u ⬝ᵥ x) • w := by
  funext i
  simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma flip_apply (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1)
    (huw : star u ⬝ᵥ w = 0) :
    flip u w *ᵥ u = w ∧ flip u w *ᵥ w = u := by
  have hwu : star w ⬝ᵥ u = 0 := by rw [Matrix.star_dotProduct,huw,star_zero]
  simp only [flip,add_mulVec,rank_one,hu,hw,huw,hwu,one_smul,zero_smul,zero_add,add_zero,
    and_self]

lemma rank_one_bound [DecidableEq A] (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1) :
    ‖vecMulVec w (star u)‖ ≤ 1 := by
  rw [norm_vectors _ zero_le_one]
  intro x
  rw [rank_one,star_smul,smul_dotProduct,dotProduct_smul,hw]
  simp only [smul_eq_mul,mul_one,Complex.star_def,Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re,one_pow,one_mul]
  exact element_bound hu

lemma flip_bound [DecidableEq A] (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1) :
    ‖flip u w‖ ≤ 2 := by
  unfold flip
  exact (norm_add_le _ _).trans ((add_le_add (rank_one_bound hu hw)
    (rank_one_bound hw hu)).trans_eq (by norm_num))

lemma moments (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1) (huw : star u ⬝ᵥ w = 0)
    (hL : L.IsHermitian) (hP : P.IsHermitian)
    (hl : mean K u L = 0) (hp : mean K u P = 0)
    (hql : element K u w L = 1) (hqp : element K u w P = Complex.I)
    (hll : mean K u (L*L) = ((1+a^2:ℝ):ℂ)) (hpp : mean K u (P*P) = ((1+z:ℝ):ℂ))
    (hlp : mean K u (L*P) = (j:ℂ)*Complex.I) :
    Moments K u (flip u w) L P a z j := by
  have he := (flip_apply hu hw huw).1
  have hs := (flip_star u w).eq
  have hf : expect u (flip u w * pull K L) = 1 := by
    rw [expect_mul,hs,he]
    exact hql
  have hg : expect u (flip u w * pull K P) = Complex.I := by
    rw [expect_mul,hs,he]
    exact hqp
  refine ⟨?_,hl,hp,?_,hll,hpp,hf,hg,hlp,?_,?_,?_⟩
  · change star u ⬝ᵥ flip u w *ᵥ u = 0
    rwa [he]
  · rw [expect_mul,hs,he,hw]
  · have hh := expect_star u (flip u w * pull K L)
    rw [conjTranspose_mul,hs, ← pull_star, hL.eq,hf,map_one] at hh
    exact hh
  · have hh := expect_star u (flip u w * pull K P)
    rw [conjTranspose_mul,hs, ← pull_star, hP.eq,hg,Complex.conj_I] at hh
    exact hh
  · change mean K u (P*L) = _
    rw [mean_reverse K u hL hP,hlp,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]

end Variance.Plane
end
