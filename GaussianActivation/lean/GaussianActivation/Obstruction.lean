module

public import GaussianActivation.Finite

@[expose] public section
noncomputable section
namespace GaussianActivation
open Matrix Variance
open scoped ComplexOrder MatrixOrder Kronecker InnerProductSpace ComplexConjugate

section Choi
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

/-- Finite Choi kernel, conjugate-linear in the first label. -/
def choi (K : I → Matrix B A ℂ) : Mat (A × B) :=
  Matrix.of fun x y => ∑ i, star (K i x.2 x.1) * K i y.2 y.1

lemma factor {M : Mat A} (h : M.PosSemidef) : ∃ X : Mat A, M = Xᴴ * X := by
  classical
  simpa only [star_eq_conjTranspose] using CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg

theorem realize {M : Mat (A × B)} (h : M.PosSemidef) :
    ∃ K : A × B → Matrix B A ℂ, choi K = M := by
  obtain ⟨X, hX⟩ := factor h
  refine ⟨fun i => Matrix.of (fun b a => X i (a,b)), ?_⟩
  rw [hX]
  rfl

omit [Fintype A] in
lemma choi_tp (K : I → Matrix B A ℂ) (a d : A) :
    ∑ b, choi K (a,b) (d,b) = (∑ i, (K i)ᴴ * K i) a d := by
  simp only [choi,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply]
  exact Finset.sum_comm

omit [Fintype A] in
lemma pull_choi (K : I → Matrix B A ℂ) (T : Mat B) (a d : A) :
    Channel.pull K T a d = ∑ b, ∑ e, T b e * choi K (a,b) (d,e) := by
  rw [Channel.pull_apply]
  simp only [Matrix.mul_assoc,Matrix.sum_apply,Matrix.mul_apply,
    choi,Matrix.of_apply,Finset.mul_sum,conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  ring

end Choi

namespace Device
def PPT (D : Device) : Prop :=
  (Matrix.of fun x y : D.A × D.B => choi D.K (x.1,y.2) (y.1,x.2)).PosSemidef

theorem PPT.holds {D : Device} (h : D.PPT) : Channel.Holds (Channel.pull D.K) := by
  obtain ⟨L,hL⟩ := realize h
  have ht : ∀ T : D.Obs, Channel.pull L T = Channel.pull D.K Tᵀ := by
    intro T
    ext a d
    rw [pull_choi,pull_choi,Finset.sum_comm,hL]
    rfl
  have hu : ∑ i, (L i)ᴴ * L i = 1 := by
    have := ht 1
    simpa only [transpose_one,Channel.pull_one _ D.tp,Channel.pull_apply,Matrix.mul_one] using this
  intro T
  have ha := Channel.schwarz D.K D.tp T
  have hb := Channel.schwarz L hu Tᵀ
  rw [ht,ht,transpose_transpose,transpose_mul,transpose_transpose,conjTranspose_transpose] at hb
  change (Channel.pull D.K (T * Tᴴ) - (Channel.pull D.K T)ᴴ * Channel.pull D.K T).PosSemidef at hb
  rw [Channel.deficit,Channel.symmCost,map_smul,map_add]
  convert (ha.add hb).smul (show 0 ≤ (2:ℂ)⁻¹ by positivity) using 1
  module

lemma choi_prod (D E : Device) (a d : (D.prod E).A) (b e : (D.prod E).B) :
    choi (D.prod E).K (a,b) (d,e) =
      choi D.K (a.1,b.1) (d.1,e.1) * choi E.K (a.2,b.2) (d.2,e.2) := by
  simp only [choi,prod,Matrix.of_apply,Fintype.sum_prod_type,kroneckerMap_apply,star_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma choi_power (D : Device) (n : ℕ) (a d : (D.power n).A) (b e : (D.power n).B) :
    choi (D.power n).K (a,b) (d,e) = ∏ i, choi D.K (a i,b i) (d i,e i) := by
  simp only [choi,power,Matrix.of_apply,Tensor.family,Tensor.pack,Complex.star_def,map_prod,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => conj (D.K j (b i) (a i)) * D.K j (e i) (d i))).symm

theorem PPT.prod {D E : Device} (h : D.PPT) (k : E.PPT) : (D.prod E).PPT := by
  unfold PPT at *
  convert (h.kronecker k).submatrix (fun x : (D.prod E).A × (D.prod E).B =>
    ((x.1.1,x.2.1),(x.1.2,x.2.2))) using 1
  ext x y
  exact choi_prod D E x.1 y.1 y.2 x.2

lemma psd_power {A : Type} [Fintype A] (n : ℕ) {M : Mat A} (h : M.PosSemidef) :
    (Tensor.power (Fin n) M).PosSemidef := by
  obtain ⟨X,rfl⟩ := factor h
  rw [← Tensor.power_mul]
  simpa only [Tensor.power,Tensor.pack_star] using
    posSemidef_conjTranspose_mul_self (Tensor.power (Fin n) X)

theorem PPT.power {D : Device} (h : D.PPT) (n : ℕ) : (D.power n).PPT := by
  unfold PPT at *
  convert (psd_power n h).submatrix (fun x : (D.power n).A × (D.power n).B =>
    fun i => (x.1 i,x.2 i)) using 1
  ext x y
  exact choi_power D n x.1 y.1 y.2 x.2

end Device
end GaussianActivation

namespace GaussianActivation
open Matrix Variance
open scoped ComplexOrder MatrixOrder Kronecker InnerProductSpace ComplexConjugate

/-- The second output of a joint extension. The ordinary marginal is used
for quantum codes. We keep the transposed version separate. -/
def partner {A B : Type} (M : Mat (A × B)) (t : Bool) (a d : A) (b e : B) :=
  if t then M (a,e) (d,b) else M (a,b) (d,e)

def Compatible {A B : Type} [Fintype B] (M : Mat (A × B)) (t : Bool) : Prop :=
  ∃ J : Mat (A × B × B), J.PosSemidef ∧
    (∀ a d b e, ∑ i, J (a,b,i) (d,e,i) = M (a,b) (d,e)) ∧
    (∀ a d b e, ∑ i, J (a,i,b) (d,i,e) = partner M t a d b e)

namespace Device
def Extend (D : Device) (t : Bool) := Compatible (choi D.K) t

theorem Extend.kraus {D : Device} {t : Bool} (h : D.Extend t) :
    ∃ L : D.A × D.B × D.B → Matrix (D.B × D.B) D.A ℂ,
      (∑ i, (L i)ᴴ * L i = 1) ∧
      (∀ T, Channel.pull L (Joint.left T) = Channel.pull D.K T) ∧
      (∀ T, Channel.pull L (Joint.right T) = Channel.pull D.K (if t then Tᵀ else T)) := by
  obtain ⟨J,hJ,hL,hR⟩ := h
  obtain ⟨L,he⟩ := realize hJ
  have hl (T : D.Obs) : Channel.pull L (Joint.left T) = Channel.pull D.K T := by
    ext a d
    rw [pull_choi,pull_choi,he]
    simp only [Fintype.sum_prod_type,Joint.left,Matrix.of_apply,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hL]
  refine ⟨L,?_,hl,?_⟩
  · have hu := hl 1
    rw [Joint.left_unit,Channel.pull_one _ D.tp,Channel.pull_apply] at hu
    simpa only [Matrix.mul_one] using hu
  · intro T
    ext a d
    rw [pull_choi,pull_choi,he]
    have ht (p : Prop) [Decidable p] (f : D.B → ℂ) :
        (∑ k, if p then f k else 0) = if p then ∑ k, f k else 0 := by
      by_cases hp : p <;> simp [hp]
    simp only [Fintype.sum_prod_type,Joint.right,Matrix.of_apply,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,ht]
    rw [Finset.sum_comm]
    have hh : ∀ b, (∑ i, ∑ e, T b e * J (a,i,b) (d,i,e)) =
        ∑ e, T b e * partner (choi D.K) t a d b e := by
      intro b
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,hR]
    simp_rw [hh]
    cases t
    · rfl
    · rw [Finset.sum_comm]; rfl

theorem Extend.holds {D : Device} (h : D.Extend false) : Channel.Holds (Channel.pull D.K) := by
  obtain ⟨L,hu,hl,hr⟩ := h.kraus
  exact Joint.compatible (Equiv.refl _) L _ hu hl hr

theorem Extend.prod {D E : Device} {t : Bool} (h : D.Extend t) (k : E.Extend t) :
    (D.prod E).Extend t := by
  obtain ⟨J,hJ,lJ,rJ⟩ := h
  obtain ⟨M,hM,lM,rM⟩ := k
  let f : (D.prod E).A × (D.prod E).B × (D.prod E).B →
      (D.A × D.B × D.B) × (E.A × E.B × E.B) :=
    fun x => ((x.1.1,x.2.1.1,x.2.2.1),(x.1.2,x.2.1.2,x.2.2.2))
  refine ⟨_,(hJ.kronecker hM).submatrix f,?_,?_⟩
  · intro a d b e
    simp only [submatrix_apply,f,kronecker_apply,Fintype.sum_prod_type,← Finset.mul_sum,
      ← Finset.sum_mul,lJ,lM]
    exact (choi_prod D E a d b e).symm
  · intro a d b e
    simp only [submatrix_apply,f,kronecker_apply,Fintype.sum_prod_type,← Finset.mul_sum,
      ← Finset.sum_mul,rJ,rM]
    cases t
    · exact (choi_prod D E a d b e).symm
    · exact (choi_prod D E a d e b).symm

theorem Extend.power {D : Device} {t : Bool} (h : D.Extend t) (n : ℕ) :
    (D.power n).Extend t := by
  obtain ⟨J,hJ,hl,hr⟩ := h
  let f : (D.power n).A × (D.power n).B × (D.power n).B → Fin n → D.A × D.B × D.B :=
    fun x i => (x.1 i,x.2.1 i,x.2.2 i)
  refine ⟨_, (psd_power n hJ).submatrix f,?_,?_⟩
  · intro a d b e
    rw [choi_power]
    simp_rw [← hl]
    exact (Fintype.prod_sum (fun i j => J (a i,b i,j) (d i,e i,j))).symm
  · intro a d b e
    refine (Fintype.prod_sum (fun i j => J (a i,j,b i) (d i,j,e i))).symm.trans ?_
    simp_rw [hr]
    cases t
    · exact (choi_power D n a d b e).symm
    · exact (choi_power D n a d e b).symm

end Device

theorem ppt_holds {S : Alphabet} (h : ∀ D c, S D c → D.PPT) :
    ∀ D b c, Circuit S D b c → Channel.Holds (Channel.pull D.K) := by
  intro D b c hd
  apply Device.PPT.holds
  induction hd with
  | one hD => exact h _ _ hD
  | tensor _ _ ih ik => exact ih.prod ik
  | reps n _ ih => exact ih.power n

theorem ppt_zero {S : Alphabet} (h : ∀ D c, S D c → D.PPT) : ¬Unrestricted S :=
  no_transmission (ppt_holds h)

theorem joint_holds {S : Alphabet} (h : ∀ D c, S D c → D.Extend false) :
    ∀ D b c, Circuit S D b c → Channel.Holds (Channel.pull D.K) := by
  intro D b c hd
  apply Device.Extend.holds
  induction hd with
  | one hD => exact h _ _ hD
  | tensor _ _ ih ik => exact ih.prod ik
  | reps n _ ih => exact ih.power n

theorem joint_zero {S : Alphabet} (h : ∀ D c, S D c → D.Extend false) : ¬Unrestricted S :=
  no_transmission (joint_holds h)

theorem ppt_parallel {S T : Alphabet} (h : ∀ D c, S D c → D.PPT)
    (k : ∀ D c, T D c → D.PPT) : ∀ D c, parallel S T D c → D.PPT := by
  rintro D c (hs|ht|⟨E,F,d,e,rfl,rfl,hs,ht⟩)
  · exact h _ _ hs
  · exact k _ _ ht
  · exact (h _ _ hs).prod (k _ _ ht)

end GaussianActivation

namespace GaussianActivation
open Matrix Variance Variance.Channel Variance.Converse Filter
open scoped ComplexOrder ComplexConjugate

section
variable {D : Type} [Fintype D] [DecidableEq D]

/-- Entanglement fidelity at the maximally mixed logical input, in the
matrix-unit expansion of the normalized maximally entangled projector. -/
def Fe (Φ : Heis D D) : ℝ :=
  (∑ i, ∑ j, (Φ (single j i 1) j i).re) / (Fintype.card D : ℝ)^2

omit [Fintype D] in
lemma upper_diag (Φ : Heis D D) (hun : Φ 1 = 1)
    (hpos : ∀ T, T.PosSemidef → (Φ T).PosSemidef)
    {T} (ht : (1-T).PosSemidef) (k : D) : (Φ T k k).re ≤ 1 := by
  have hg := (Complex.nonneg_iff.mp ((hpos _ ht).diag_nonneg (i := k))).1
  simpa only [map_sub, hun, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
    sub_nonneg] using hg

lemma entry_lower (Φ : Heis D D) (hun : Φ 1 = 1)
    (hpos : ∀ T, T.PosSemidef → (Φ T).PosSemidef) (hstar : ∀ T, Φ Tᴴ = (Φ T)ᴴ)
    {ε : ℝ} (he : 0 ≤ ε)
    (hrel : ∀ x : D → ℂ, star x ⬝ᵥ x = 1 →
      1-ε ≤ (star x ⬝ᵥ (Φ (Converse.pure x) *ᵥ x)).re) (i j : D) :
    1 - 2*ε ≤ (Φ (single j i 1) j i).re := by
  by_cases hij : i = j
  · subst j
    have h := hrel (Pi.single i 1) (by simp)
    rw [Converse.pure,Pi.star_single,star_one,← single_eq_single_vecMulVec_single,
      single_dotProduct,one_mul,mulVec_single_one,col_apply] at h
    linarith
  have hp (z : ℂ) (hz : conj z*z = 1) :
      1-ε ≤ (sample i j z (Φ (pairProj i j z))).re := by
    have hi := hrel _ (Converse.pair_norm hij hz)
    rw [pair_pure i j hz,pair_sample i j hz] at hi
    exact hi
  have hsum := sample_sum Φ hstar i j
  simp only [Complex.add_re] at hsum
  have hb := upper_diag Φ hun hpos (plane_le hij)
  linarith [hb i, hb j, hp 1 (by simp), hp (-1) (by simp),
    hp Complex.I (by simp), hp (-Complex.I) (by simp)]

theorem fidelity_of_worst [Nonempty D] (Φ : Heis D D) (hun : Φ 1 = 1)
    (hpos : ∀ T, T.PosSemidef → (Φ T).PosSemidef) (hstar : ∀ T, Φ Tᴴ = (Φ T)ᴴ)
    {ε : ℝ} (he : 0 ≤ ε)
    (hrel : ∀ x : D → ℂ, star x ⬝ᵥ x = 1 →
      1-ε ≤ (star x ⬝ᵥ (Φ (Converse.pure x) *ᵥ x)).re) :
    1 - 2*ε ≤ Fe Φ := by
  rw [Fe,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => entry_lower Φ hun hpos hstar he hrel i j)))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The order forbids high entanglement fidelity too. The entry argument
here and the equatorial test above adapt Variance.Converse.obstruction. -/
lemma entry_upper (Φ : Heis D D) (hun : Φ 1 = 1)
    (hpos : ∀ T, T.PosSemidef → (Φ T).PosSemidef) (h : Holds Φ) (i j : D) :
    (Φ (single j i 1) j i).re ≤ 3/4 + if i = j then 1/4 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl,show (3:ℝ)/4+1/4 = 1 by norm_num]
    apply upper_diag Φ hun hpos
    have hp := posSemidef_conjTranspose_mul_self (1 - single i i (1:ℂ))
    simpa only [conjTranspose_sub,conjTranspose_one,conjTranspose_single,star_one,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,single_mul_single_same,
      one_mul,sub_self,sub_zero] using hp
  rw [ite_eq_right hij,add_zero]
  have hd := (Complex.nonneg_iff.mp ((h (single j i 1)).diag_nonneg (i := i))).1
  have hc : symmCost (single j i (1:ℂ)) = (2:ℂ)⁻¹ • plane i j := by
    simp only [symmCost,plane,conjTranspose_single,star_one,single_mul_single_same,one_mul]
  rw [deficit,hc,map_smul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.sub_re,
    show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) by norm_num,Complex.re_ofReal_mul,Matrix.mul_apply,
    Complex.re_sum] at hd
  let T := Φ (single j i 1)
  have hl (k : D) : (Tᴴ i k * T k i).re = (T k i).re^2 + (T k i).im^2 := by
    rw [conjTranspose_apply,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hs : (T j i).re^2 ≤ ∑ k, (Tᴴ i k * T k i).re := by
    apply le_trans _ (Finset.single_le_sum (f := fun k => (Tᴴ i k * T k i).re)
      (fun k _ => by rw [hl]; positivity) (Finset.mem_univ j))
    rw [hl]
    exact le_add_of_nonneg_right (sq_nonneg _)
  unfold T at hs
  nlinarith [upper_diag Φ hun hpos (plane_le hij) i]

theorem fidelity_bound (Φ : Heis D D) (hun : Φ 1 = 1)
    (hpos : ∀ T, T.PosSemidef → (Φ T).PosSemidef) (h : Holds Φ)
    (hd : 2 ≤ Fintype.card D) : Fe Φ ≤ 7/8 := by
  have hD : (2:ℝ) ≤ Fintype.card D := by exact_mod_cast hd
  have hD' : 0 < (Fintype.card D:ℝ) := by linarith
  rw [Fe,div_le_iff₀ (by positivity)]
  refine le_trans (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => entry_upper Φ hun hpos h i j))) ?_
  simp [Finset.sum_add_distrib]
  nlinarith
end

def entSends (D : Device) (n : ℕ) (r ε : ℝ) : Prop :=
  ∃ d a b : ℕ, ∃ (U : Fin a → Matrix D.A (Fin d) ℂ) (V : Fin b → Matrix (Fin d) D.B ℂ),
    (∑ i, (U i)ᴴ * U i = 1) ∧ (∑ i, (V i)ᴴ * V i = 1) ∧
    1 ≤ d ∧ r*n*Real.log 2 ≤ Real.log d ∧
    1-ε ≤ Fe ((pull U).comp ((pull D.K).comp (pull V)))

theorem worst_to_ent (D : Device) {n : ℕ} {r ε : ℝ} (he : 0 ≤ ε)
    (h : sends D.K n r ε) : entSends D n r (2*ε) := by
  obtain ⟨d,a,b,U,V,hU,hV,hd,hr,hc⟩ := h
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  refine ⟨d,a,b,U,V,hU,hV,hd,hr,fidelity_of_worst _ ?_ ?_ ?_ he hc⟩
  · simp only [LinearMap.comp_apply,pull_one _ hV,pull_one _ D.tp,pull_one _ hU]
  · exact fun _ ht => pull_positive U (pull_positive D.K (pull_positive V ht))
  · exact fun _ => by simp only [LinearMap.comp_apply,pull_star]

theorem ent_failure (D : Device) {n : ℕ} {r ε : ℝ} (hn : 0 < n) (hr : 0 < r)
    (he : ε < 1/8) (h : entSends D n r ε) : ¬Holds (pull D.K) := by
  obtain ⟨d,a,b,U,V,hU,hV,hd,hs,hc⟩ := h
  intro hh
  have hD : 1 < d := by
    have hp : 0 < Real.log (d:ℝ) := lt_of_lt_of_le
      (mul_pos (by positivity) (Real.log_pos (by norm_num))) hs
    by_contra! h'
    rw [le_antisymm h' hd] at hp
    simp at hp
  have hb := fidelity_bound _ (by simp only [LinearMap.comp_apply,pull_one _ hV,
      pull_one _ D.tp,pull_one _ hU])
    (fun _ ht => pull_positive U (pull_positive D.K (pull_positive V ht)))
    (preprocess U hU _ (postprocess D.K V hV hh)) (by rw [Fintype.card_fin]; exact hD)
  linarith only [hb,he,hc]

def EntPositive (S : Alphabet) (E : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ D b c, Circuit S D b c ∧ b ≤ n ∧ c ≤ n * E ∧ entSends D n r ε

theorem Positive.ent {S : Alphabet} {E : ℝ} (h : Positive S E) : EntPositive S E := by
  obtain ⟨r,hr,hh⟩ := h
  refine ⟨r,hr,fun ε hε => ?_⟩
  filter_upwards [hh (ε/2) (by positivity)] with n hn
  obtain ⟨D,b,c,hc,hb,he,hs⟩ := hn
  refine ⟨D,b,c,hc,hb,he,?_⟩
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using worst_to_ent D (by positivity) hs

theorem ent_zero {S : Alphabet} {E : ℝ}
    (h : ∀ D b c, Circuit S D b c → Holds (pull D.K)) : ¬EntPositive S E := by
  rintro ⟨r,hr,hh⟩
  obtain ⟨n,hn,D,b,c,hd,_,_,hs⟩ :=
    ((eventually_gt_atTop 0).and (hh (1/16) (by norm_num))).exists
  exact ent_failure D hn hr (by norm_num) hs (h D b c hd)
end GaussianActivation
end
