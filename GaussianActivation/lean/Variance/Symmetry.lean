module

public import Variance.Bridge

@[expose] public section

noncomputable section
namespace Variance.Symmetry

open Channel Windows Matrix Tensor Plane Coefficients
variable {κ A q : Type*} [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype q]
    [DecidableEq A] [DecidableEq q] {Q : q → Op A} {u w : A → ℂ}

lemma isolate (hQ : Resolution Q) (x : q → ℝ) (j : q) :
    Q j * multiplier Q (fun i => (x i:ℂ)) = (x j:ℂ) • Q j := by
  simp [multiplier,Matrix.mul_sum,hQ.product,smul_ite]

lemma eig_zero (hQ : Resolution Q) (x : q → ℝ) (v : A → ℂ) (r : ℝ)
    (he : multiplier Q (fun i => (x i : ℂ)) *ᵥ v = (r:ℂ) • v)
    (j : q) (hn : x j ≠ r) : Q j *ᵥ v = 0 := by
  have ht : (x j:ℂ) • (Q j *ᵥ v) = (r:ℂ) • (Q j *ᵥ v) := by
    rw [← smul_mulVec, ← isolate hQ x j, ← mulVec_mulVec,he,mulVec_smul]
  have hz := sub_eq_zero.mpr ht
  rw [← sub_smul,smul_eq_zero] at hz
  exact hz.resolve_left (sub_ne_zero.mpr (by exact_mod_cast hn))

lemma one_value (hQ : Resolution Q) (x : q → ℝ) (H : ℝ → ℝ) (v : A → ℂ) (r : ℝ)
    (hv : ∀ j, x j ≠ r → Q j *ᵥ v = 0) :
    encode Q x H v = (H r : ℂ) • v := by
  have he : ∑ j, Q j *ᵥ v = v := by rw [← Matrix.sum_mulVec,hQ.total,one_mulVec]
  calc
    _ = (H r : ℂ) • ∑ j, Q j *ᵥ v := by
      rw [encode,multiplier,Matrix.sum_mulVec,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_mulVec]
      by_cases h : x j = r
      · rw [h]; rfl
      · rw [hv j h,smul_zero,smul_zero]
    _ = _ := by rw [he]

lemma product_eigen (hQ : Resolution Q) (x : q → ℝ)
    (v : κ → A → ℂ) (r : κ → ℝ) (t : ℝ) (H : ℝ → ℝ)
    (he : ∀ i, multiplier Q (fun j => (x j:ℂ)) *ᵥ v i = (r i:ℂ) • v i) :
    encode (family κ Q) (spectrumSum t x) H (Tensor.vec v) =
      (H (t*∑ i, r i) : ℂ) • Tensor.vec v := by
  apply one_value (Tensor.resolution hQ)
  intro z hz
  have h : ∃ i, x (z i) ≠ r i := by
    by_contra! h
    exact hz (by simp [spectrumSum,h])
  obtain ⟨i,hi⟩ := h
  rw [family,pack_vec]
  funext a
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun (eig_zero hQ x _ _ (he i) _ hi) (a i))

def polarity (b : Bool) : ℝ := if b then 1 else -1
def half (u w : A → ℂ) (b : Bool) : A → ℂ :=
  (2:ℂ)⁻¹ • (u + (polarity b : ℂ) • w)

omit [Fintype A] [DecidableEq A] in
lemma half_sum (u w : A → ℂ) : ∑ b, half u w b = u := by
  rw [Fintype.sum_bool]
  simp only [half,polarity,ite_true,Bool.false_eq_true,ite_false,Complex.ofReal_one,
    Complex.ofReal_neg]
  module

omit [DecidableEq A] in
lemma half_pair (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1)
    (huw : star u ⬝ᵥ w = 0) (s t : Bool) :
    star (half u w s) ⬝ᵥ half u w t = if s = t then (2:ℂ)⁻¹ else 0 := by
  have hwu : star w ⬝ᵥ u = 0 := by rw [Matrix.star_dotProduct,huw,star_zero]
  simp only [half, star_smul,star_add,smul_dotProduct, dotProduct_smul, dotProduct_add,
    add_dotProduct,hu,hw,huw,hwu,Complex.star_def,smul_eq_mul,
    map_inv₀,map_ofNat,Complex.conj_ofReal]
  cases s <;> cases t <;> norm_num [polarity]

omit [DecidableEq A] in
lemma half_value (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1)
    (huw : star u ⬝ᵥ w = 0) (b : Bool) :
    flip u w *ᵥ half u w b = (polarity b:ℂ) • half u w b := by
  obtain ⟨ha,hb⟩ := flip_apply hu hw huw
  rw [half,mulVec_smul,mulVec_add,mulVec_smul,ha,hb]
  cases b <;> norm_num [polarity] <;> module

def mode (u w : A → ℂ) (s : κ → Bool) := Tensor.vec (fun i => half u w (s i))
def level (t : ℝ) (s : κ → Bool) := t * ∑ i, polarity (s i)

omit [Fintype A] [DecidableEq A] in
lemma seed_modes (u w : A → ℂ) :
    seed κ u = ∑ s : κ → Bool, mode u w s := by
  funext x
  simp only [seed,mode,Tensor.vec,Finset.sum_apply]
  have hh := Fintype.prod_sum (fun i b => half u w b (x i))
  simp only [← Finset.sum_apply,half_sum] at hh
  exact hh

omit [DecidableEq A] in
lemma mode_pair (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1)
    (huw : star u ⬝ᵥ w = 0) (s t : κ → Bool) :
    star (mode u w s) ⬝ᵥ mode u w t =
      if s = t then (2:ℂ)⁻¹ ^ Fintype.card κ else 0 := by
  rw [mode,mode,vec_pair]
  simp only [half_pair hu hw huw]
  split
  next h => subst t; simp
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

open Block Phase

theorem word_expansion (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1)
    (huw : star u ⬝ᵥ w = 0) (m : ℕ) (H : ℝ → ℝ) :
    word m (flip_star u w) u H =
      ∑ s : Fin m → Bool, (H (level (step m) s):ℂ) • mode u w s := by
  rw [word,encode,seed_modes u w,Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact product_eigen (Windows.resolution (flip_star u w)) _
    (fun i => half u w (s i)) (fun i => polarity (s i)) (step m) H
    (fun i => by rw [Windows.expansion]; exact half_value hu hw huw _)

theorem word_inner (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1)
    (huw : star u ⬝ᵥ w = 0) (m : ℕ) (H G : ℝ → ℝ) :
    star (word m (flip_star u w) u H) ⬝ᵥ word m (flip_star u w) u G =
      ∑ s : Fin m → Bool, (H (level (step m) s):ℂ) * G (level (step m) s) * (2:ℂ)⁻¹ ^ m := by
  rw [word_expansion hu hw huw,word_expansion hu hw huw,star_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [dotProduct_sum, star_smul,smul_dotProduct,dotProduct_smul,
    mode_pair hu hw huw,mul_assoc]
  ring

def complement (κ : Type*) : Equiv.Perm (κ → Bool) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

omit [DecidableEq κ] in
lemma complement_level (t : ℝ) (s : κ → Bool) :
    level t (complement κ s) = -level t s := by
  have he (i : κ) : polarity (complement κ s i) = -polarity (s i) := by
    change polarity (!(s i)) = _
    cases s i <;> simp [polarity]
  simp only [level, he, Finset.sum_neg_distrib, mul_neg]

theorem equal_weight (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1)
    (huw : star u ⬝ᵥ w = 0) (m : ℕ) (H G : ℝ → ℝ)
    (h : ∀ t, G t = H (-t)) :
    let X := word m (flip_star u w) u H
    let Y := word m (flip_star u w) u G
    star X ⬝ᵥ X = star Y ⬝ᵥ Y := by
  dsimp only
  rw [word_inner hu hw huw, word_inner hu hw huw]
  apply Fintype.sum_equiv (complement (Fin m))
  intro s
  rw [h,complement_level,neg_neg]

theorem invariant (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1)
    (huw : star u ⬝ᵥ w = 0) (m : ℕ) (H : ℝ → ℝ)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → A) :
    word m (flip_star u w) u H (x ∘ σ) = word m (flip_star u w) u H x := by
  rw [word_expansion hu hw huw]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let e := Equiv.arrowCongr σ (Equiv.refl Bool)
  apply Fintype.sum_equiv e
  intro s
  have h₁ : level (step m) (e s) = level (step m) s :=
    congrArg (step m * ·) (σ.symm.sum_comp (fun i => polarity (s i)))
  rw [h₁]
  congr 1
  have hh := Equiv.prod_comp σ (fun i => half u w (e s i) (x i))
  simpa only [e, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_apply_apply,
    mode,Tensor.vec,Function.comp_apply] using hh

/-- A concrete span of tensor products with both local directions specified. -/
theorem in_plane (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1)
    (huw : star u ⬝ᵥ w = 0) (m : ℕ) (H : ℝ → ℝ) :
    word m (flip_star u w) u H ∈ Submodule.span ℂ
      {x : (Fin m → A) → ℂ | ∃ f : Fin m → A → ℂ, x = Tensor.vec f ∧
        ∀ i, f i ∈ Submodule.span ℂ ({u,w} : Set (A → ℂ))} := by
  rw [word_expansion hu hw huw]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨fun j => half u w (i j),rfl,fun j => ?_⟩
  unfold half
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

end Variance.Symmetry
end
