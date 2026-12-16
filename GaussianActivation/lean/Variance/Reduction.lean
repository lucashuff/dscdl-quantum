module

public import Variance.Operator

@[expose] public section

noncomputable section
namespace Variance.Reduction

open Channel Operator Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    {K : I → Matrix B A ℂ} {u w : A → ℂ} {T L P : Op B} {h : ℝ}

/-- Linear matrix element on the observable algebra. The second vector
is in the bra. -/
def element (K : I → Matrix B A ℂ) (u w : A → ℂ) : Op B →ₗ[ℂ] ℂ where
  toFun T := star w ⬝ᵥ (pull K T *ᵥ u)
  map_add' T U := by rw [map_add,add_mulVec,dotProduct_add]
  map_smul' z T := by rw [map_smul,smul_mulVec,dotProduct_smul]; rfl

def mean (K : I → Matrix B A ℂ) (u : A → ℂ) := (expect u).comp (pull K)

lemma mean_star (K : I → Matrix B A ℂ) (u : A → ℂ) (T : Op B) :
    mean K u Tᴴ = conj (mean K u T) := by
  rw [mean, LinearMap.comp_apply,LinearMap.comp_apply,pull_star,expect_star]

lemma mean_real (K : I → Matrix B A ℂ) (u : A → ℂ) (h : T.IsHermitian) :
    ((mean K u T).re:ℂ) = mean K u T :=
  Complex.conj_eq_iff_re.mp (by rw [← mean_star, h.eq])

lemma mean_reverse (K : I → Matrix B A ℂ) (u : A → ℂ)
    (hL : L.IsHermitian) (hP : P.IsHermitian) :
    mean K u (P*L) = conj (mean K u (L*P)) := by
  rw [← mean_star,conjTranspose_mul,hL.eq,hP.eq]

lemma mean_nonneg (K : I → Matrix B A ℂ) (u : A → ℂ) (T : Op B) :
    0 ≤ (mean K u (Tᴴ*T)).re := by
  exact (Complex.nonneg_iff.mp ((pull_positive K
    (posSemidef_conjTranspose_mul_self T)).dotProduct_mulVec_nonneg u)).1

lemma element_bound {x : A → ℂ} (hw : star w ⬝ᵥ w = 1) :
    ‖star w ⬝ᵥ x‖^2 ≤ (star x ⬝ᵥ x).re := by
  have he := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 w) (WithLp.toLp 2 x)
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at he
  rw [dot_norm,Complex.ofReal_eq_one] at hw
  rw [dot_norm,Complex.ofReal_re]
  have h := pow_le_pow_left₀ (norm_nonneg _) he 2
  rwa [mul_pow,hw,one_mul] at h

variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
lemma schwarz_element (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hw : star w ⬝ᵥ w = 1) (u : A → ℂ) (T : Op B) :
    ‖element K u w T‖^2 ≤ (mean K u (Tᴴ*T)).re := by
  have hs := (Complex.nonneg_iff.mp ((schwarz K hK T).dotProduct_mulVec_nonneg u)).1
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re,← mulVec_mulVec,
    dotProduct_mulVec _ (pull K T)ᴴ,← star_mulVec] at hs
  exact (element_bound (x := pull K T *ᵥ u) hw).trans (sub_nonneg.mp hs)

lemma mean_bound (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    (T : Op B) : ‖mean K u T‖ ≤ ‖T‖ :=
  (expect_norm hu (pull K T)).trans (pull_norm hK T)

omit [DecidableEq A] [DecidableEq B] in
lemma margin_eq (K : I → Matrix B A ℂ) (u : A → ℂ) (T : Op B) :
    (expect u (deficit (pull K) T)).re = (mean K u (symmCost T)).re -
      (star (pull K T *ᵥ u) ⬝ᵥ (pull K T *ᵥ u)).re := by
  rw [deficit,map_sub,expect_mul,conjTranspose_conjTranspose, Complex.sub_re]
  rfl

omit [DecidableEq A] [DecidableEq B] in
lemma select_vector (hu : star u ⬝ᵥ (pull K T *ᵥ u) = 0)
    (hp : 0 < h) (ht : (expect u (deficit (pull K) T)).re ≤ -h) :
    ∃ w : A → ℂ, star w ⬝ᵥ w = 1 ∧ star u ⬝ᵥ w = 0 ∧
      h + (mean K u (symmCost T)).re ≤ ‖element K u w T‖^2 := by
  rw [margin_eq] at ht
  let x := pull K T *ᵥ u
  have hc : 0 ≤ (mean K u (symmCost T)).re :=
    (Complex.nonneg_iff.mp ((pull_positive K (symmCost_positive T)).dotProduct_mulVec_nonneg u)).1
  have h₁ : h+(mean K u (symmCost T)).re ≤ (star x ⬝ᵥ x).re := by unfold x; linarith
  have hx : x ≠ 0 := by
    intro he
    rw [he,dotProduct_zero,Complex.zero_re] at h₁
    linarith
  obtain ⟨w,c,hc',hw,hw'⟩ := normalize x hx
  have hwx : x = ((c⁻¹ : ℝ) : ℂ) • w := by
    rw [hw,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hc'.ne',Complex.ofReal_one, one_smul]
  refine ⟨w, hw', ?_, h₁.trans_eq ?_⟩
  · rw [hw,dotProduct_smul,hu,smul_zero]
  · change (star x ⬝ᵥ x).re = ‖star w ⬝ᵥ x‖^2
    rw [hwx,star_smul,smul_dotProduct,dotProduct_smul,hw']
    simp only [smul_eq_mul,mul_one,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc'),sq]

lemma split (T : Op B) (hn : ‖T‖ ≤ 1) :
    ∃ L P : Op B, L.IsHermitian ∧ P.IsHermitian ∧
      ‖L‖ ≤ 1 ∧ ‖P‖ ≤ 1 ∧ T = L+Complex.I • P ∧ symmCost T = L*L+P*P := by
  let L := (2:ℂ)⁻¹ • (T+Tᴴ)
  let P := (-Complex.I/2) • (T-Tᴴ)
  have hL : L.IsHermitian := by
    simp [L,IsHermitian,add_comm]
  have hP : P.IsHermitian := by
    unfold P
    rw [ IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose]
    simp only [Complex.star_def,map_div₀,map_neg,Complex.conj_I,neg_neg,map_ofNat]
    rw [← neg_sub T,smul_neg,← neg_smul,← neg_div]
  have h₂ : ‖(2:ℂ)‖ = 2 := by simp
  refine ⟨L,P,hL,hP,?_,?_,?_,?_⟩
  · unfold L
    rw [norm_smul,norm_inv,h₂]
    linarith [norm_add_le T Tᴴ,l2_opNorm_conjTranspose T]
  · unfold P
    rw [norm_smul,norm_div,norm_neg,Complex.norm_I,h₂]
    linarith [norm_sub_le T Tᴴ,l2_opNorm_conjTranspose T]
  · unfold P
    rw [smul_smul,show Complex.I*(-Complex.I/2) = (2:ℂ)⁻¹ by
      rw [← mul_div_assoc,mul_neg,← sq,Complex.I_sq]; ring]
    unfold L
    module
  · unfold L P symmCost
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [← sq (-Complex.I/2),div_pow,neg_sq,Complex.I_sq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    module

omit [DecidableEq A] [DecidableEq B] in
lemma center_parts (hc : mean K u T = 0)
    (hL : L.IsHermitian) (hP : P.IsHermitian) (he : T = L+Complex.I • P) :
    mean K u L = 0 ∧ mean K u P = 0 := by
  rw [he,map_add,map_smul,smul_eq_mul,← mean_real K u hL, ← mean_real K u hP] at hc
  have h := Complex.ext_iff.mp hc
  simp at h
  exact ⟨by rw [← mean_real K u hL,h.1,Complex.ofReal_zero],
    by rw [← mean_real K u hP,h.2,Complex.ofReal_zero]⟩

lemma observables (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    (hw : star w ⬝ᵥ w = 1) (hc : mean K u T = 0) (hn : ‖T‖ ≤ 1)
    (hp : 0 < h) (ht : h+(mean K u (symmCost T)).re ≤ ‖element K u w T‖^2) :
    ∃ L P : Op B,
      let m := (mean K u (L*L)).re
      let n := (mean K u (P*P)).re
      let f := element K u w L
      let g := element K u w P
      L.IsHermitian ∧ P.IsHermitian ∧ mean K u L = 0 ∧ mean K u P = 0 ∧
      ‖L‖ ≤ 1 ∧ ‖P‖ ≤ 1 ∧
      f.re^2+f.im^2 ≤ m ∧ g.re^2+g.im^2 ≤ n ∧ m+n ≤ 1 ∧
      h+m+n ≤ (f.re-g.im)^2+(f.im+g.re)^2 := by
  obtain ⟨L,P,hL,hP,nL,nP,he,hs⟩ := split T hn
  obtain ⟨mL,mP⟩ := center_parts hc hL hP he
  have hh := schwarz_element hK hw u T
  have hh' : h+(mean K u (symmCost T)).re ≤ 1 := by
    apply (ht.trans hh).trans
    apply (Complex.re_le_norm _).trans
    apply (mean_bound hK hu (Tᴴ*T)).trans
    apply (norm_mul_le _ _).trans
    rw [l2_opNorm_conjTranspose]
    nlinarith [norm_nonneg T]
  rw [hs,map_add,Complex.add_re] at ht hh'
  rw [he,map_add,map_smul,smul_eq_mul,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.I_mul_re,Complex.I_mul_im] at ht
  refine ⟨L,P,hL,hP,mL,mP,nL,nP,?_,?_,?_,?_⟩
  · have hb := schwarz_element hK hw u L
    rw [hL.eq,Complex.sq_norm,Complex.normSq_apply] at hb
    linarith only [hb]
  · have hb := schwarz_element hK hw u P
    rw [hP.eq,Complex.sq_norm,Complex.normSq_apply] at hb
    linarith only [hb]
  · linarith only [hh',hp]
  · linarith only [ht]

end Variance.Reduction
end
