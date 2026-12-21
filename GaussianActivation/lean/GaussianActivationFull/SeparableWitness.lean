module

public import GaussianActivationFull.QuantitativeLoss

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


/-- Two matrix conditions on a noise Gram matrix and the imaginary
part of the unsimplified receiver Gram matrix. -/
def Cut (M G : Mat L) : Prop :=
  ∃ P : Mat L, P.PosSemidef ∧ (M-P).PosSemidef ∧ ∀ i j, (P i j).im = (G i j).im

variable {M G M' G' : Mat L}

omit [Fintype L] in
lemma Cut.add (h : Cut M G) (k : Cut M' G') : Cut (M+M') (G+G') := by
  obtain ⟨P,hp,hm,he⟩ := h
  obtain ⟨Q,hq,hn,hf⟩ := k
  exact ⟨P+Q,hp.add hq,by rw [add_sub_add_comm]; exact hm.add hn,fun i j => by simp [he,hf]⟩

omit [Fintype L] in
lemma Cut.scale (h : Cut M G) {r : ℝ} (hr : 0 ≤ r) : Cut (r • M) (r • G) := by
  obtain ⟨P,hp,hm,he⟩ := h
  exact ⟨r • P,hp.smul hr,by rw [← smul_sub]; exact hm.smul hr,fun i j => by
    simp only [Matrix.smul_apply,Complex.real_smul,Complex.im_ofReal_mul,he]⟩

lemma entry_trace (h : M.PosSemidef) (i j : L) :
    ‖M i j‖ ≤ Variance.Entropy.tr M := by
  obtain ⟨X,hX⟩ := factor h
  let v (i : L) : Ket L := WithLp.toLp 2 (fun l => X l i)
  have he (i j : L) : M i j = ⟪v i,v j⟫_ℂ := by rw [hX,ip_eq]; rfl
  have hd (i : L) : ‖v i‖^2 ≤ Variance.Entropy.tr M := by
    rw [Variance.Entropy.tr_sum]
    simp only [he,ip_square,Complex.ofReal_re]
    exact Finset.single_le_sum (f := fun k => ‖v k‖^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  rw [he]
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith only [hd i,hd j,sq_nonneg (‖v i‖-‖v j‖)]

open scoped Matrix.Norms.L2Operator in
lemma cut_closed : IsClosed {S : Mat L × Mat L | Cut S.1 S.2} := by
  classical
  apply isSeqClosed_iff_isClosed.mp
  intro S x hS hx
  change ∀ n, Cut (S n).1 (S n).2 at hS
  unfold Cut at hS
  choose P hp hm hi using hS
  have ha := (continuous_fst.tendsto _).comp hx
  have hb := (continuous_snd.tendsto _).comp hx
  have ht : Continuous (Variance.Entropy.tr (n := L)) := Complex.continuous_re.comp
    continuous_id.matrix_trace
  obtain ⟨r,hr⟩ := ((ht.tendsto _).comp ha).bddAbove_range
  have hle (i : ℕ) (a b : L) : P i a b ∈ Metric.closedBall (0 : ℂ) r := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have hn := Variance.Entropy.nonneg (hm i)
    rw [Variance.Entropy.tr_sub] at hn
    exact (entry_trace (hp i) a b).trans ((sub_nonneg.mp hn).trans (hr (Set.mem_range_self i)))
  obtain ⟨Q,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).matrix.tendsto_subseq hle
  refine ⟨Q,posSemidef_is_closed.mem_of_tendsto ht (Eventually.of_forall fun i => hp _),
    posSemidef_is_closed.mem_of_tendsto ((ha.comp hφ.tendsto_atTop).sub ht)
      (Eventually.of_forall fun i => hm (φ i)),?_⟩
  intro i j
  have hc : Continuous (fun m : Mat L => (m i j).im) :=
    Complex.continuous_im.comp (continuous_id.matrix_elem i j)
  exact tendsto_nhds_unique ((hc.tendsto _).comp ht) (((hc.tendsto _).comp
    (hb.comp hφ.tendsto_atTop)).congr (fun n => (hi (φ n) i j).symm))

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


def grams (w : L → H) : Mat L := Matrix.of fun i j => ⟪w i,w j⟫_ℂ

omit [CompleteSpace H] in
lemma grams_pos (w : L → H) : (grams w).PosSemidef :=
  positive_kernel (show (1 : Op H).IsPositive from ContinuousLinearMap.isPositive_one) w

omit [CompleteSpace H] [Fintype L] in
lemma grams_sum (w x : L → H) (h : ∀ i j, ⟪w i,x j⟫_ℂ = 0) :
    grams (fun i => w i+x i) = grams w + grams x := by
  ext i j
  simp only [grams,of_apply,Matrix.add_apply,inner_add_left,inner_add_right,h,
    ← inner_conj_symm (𝕜 := ℂ) (x i) (w j),map_zero,zero_add,add_zero]

omit [CompleteSpace H] in
lemma cut_product (w : L → H) (x : H) (z : L → ℂ)
    (h : ∀ i j, (conj ⟪x,w i⟫_ℂ * ⟪x,w j⟫_ℂ).im = 0) :
    Cut (grams (fun i => z i • x + w i)) (grams w) := by
  by_cases hx : x = 0
  · subst x
    simp only [smul_zero,zero_add]
    exact ⟨_,grams_pos w,by rw [sub_self]; exact PosSemidef.zero,fun _ _ => rfl⟩
  let d := ‖x‖^2
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  let f (i : L) := ⟪x,w i⟫_ℂ / (d:ℂ)
  let y (i : L) := w i - f i • x
  have hy (i : L) : ⟪x,y i⟫_ℂ = 0 := by
    unfold y
    rw [inner_sub_right,inner_smul_right,ip_square]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd).symm
  have he (a : L → ℂ) : grams (fun i => a i • x + w i) =
      grams (fun i => (a i + f i) • x) + grams y := by
    rw [← grams_sum _ _ (fun i j => by rw [inner_smul_left,hy,mul_zero])]
    simp only [add_smul,y]
    congr 1
    funext i
    abel
  refine ⟨grams y,grams_pos _,?_,?_⟩
  · rw [he,add_sub_cancel_right]
    exact grams_pos _
  have he' := he (fun _ => 0)
  simp only [zero_smul,zero_add] at he'
  intro i j
  rw [he',Matrix.add_apply,Complex.add_im,eq_comm,add_eq_right]
  simp only [grams,of_apply,inner_smul_left,inner_smul_right,ip_square]
  have hz : conj (f i) * (f j * (d:ℂ)) = conj ⟪x,w i⟫_ℂ * ⟪x,w j⟫_ℂ / d := by
    simp only [f,map_div₀,Complex.conj_ofReal,div_mul_cancel₀ _ hd,div_mul_eq_mul_div]
  rw [mul_left_comm (f j)]
  change (conj (f i) * (f j * (d:ℂ))).im = 0
  rw [hz,Complex.div_ofReal_im,h,zero_div]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


def moment (F : L → H →L[ℂ] K) (ρ : Trace H) : Mat L :=
  Matrix.of fun i j => ρ.val ((F i).adjoint.comp (F j))

omit [Fintype L] in
lemma moment_add (F : L → H →L[ℂ] K) (ρ σ : Trace H) :
    moment F (ρ+σ) = moment F ρ + moment F σ := rfl

omit [Fintype L] in
lemma moment_scale (F : L → H →L[ℂ] K) (ρ : Trace H) (r : ℝ) :
    moment F (r • ρ) = r • moment F ρ := rfl

omit [Fintype L] in
lemma moment_continuous (F : L → H →L[ℂ] K) : Continuous (moment F) :=
  continuous_matrix fun i j => (atOp ((F i).adjoint.comp (F j))).continuous

omit [Fintype L] in
lemma moment_pure (F : L → H →L[ℂ] K) (x : H) :
    moment F (pure x x) = grams (fun i => F i x) := by
  ext i j
  rw [moment,of_apply,pure_eval,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem moment_cut (F G : L → Tensor I H →L[ℂ] H)
    (h : ∀ (z : Tensor I ℂ) (x : H), Cut (grams (fun i => F i (place I x z)))
      (grams (fun i => G i (place I x z))))
    {ρ : Trace (Tensor I H)} (hs : Separable ρ) : Cut (moment F ρ) (moment G ρ) := by
  let S := {σ : Trace (Tensor I H) | Cut (moment F σ) (moment G σ)}
  have hS : IsClosed S := cut_closed.preimage ((moment_continuous F).prodMk (moment_continuous G))
  have hc : Convex ℝ S := by
    intro x hx y hy a b ha hb _
    change Cut _ _ at hx hy
    change Cut (moment F _) (moment G _)
    rw [moment_add,moment_add,moment_scale,moment_scale,moment_scale,moment_scale]
    exact (hx.scale ha).add (hy.scale hb)
  refine closure_minimal (convexHull_min ?_ hc) hS hs
  rintro _ ⟨a,x,rfl⟩
  change Cut (moment F _) (moment G _)
  rw [moment_pure,moment_pure]
  exact h a x

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


omit [Fintype L] in
lemma moment_dyad (F : L → H →L[ℂ] K) (x : Tensor I H) :
    moment F (dyad x x) = grams (fun i => amplify I (F i) x) := by
  ext i j
  change ⟪x,amplify I ((F i).adjoint.comp (F j)) x⟫_ℂ =
    ⟪amplify I (F i) x,amplify I (F j) x⟫_ℂ
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [apply_amp,apply_amp,apply_amp,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

def observed (D : L → Op K) (i : L) : Tensor (Option L) K →L[ℂ] K :=
  (D i).comp (coord none)

def corrected (D : L → Op K) (i : L) : Tensor (Option L) K →L[ℂ] K :=
  coord (some i) + observed D i

omit [CompleteSpace K] [Fintype L] in
lemma imaginary_product (x : K) (z : ℂ) (D : L → Op K)
    (h : ∀ i, conj ⟪x,D i x⟫_ℂ = -⟪x,D i x⟫_ℂ) (i j : L) :
    (conj ⟪x,z • D i x⟫_ℂ * ⟪x,z • D j x⟫_ℂ).im = 0 := by
  rw [inner_smul_right,inner_smul_right,map_mul,mul_mul_mul_comm,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.im_ofReal_mul]
  have he (i : L) : (⟪x,D i x⟫_ℂ).re = 0 := by
    have ht := congrArg Complex.re (h i)
    rw [Complex.conj_re,Complex.neg_re] at ht
    linarith
  rw [Complex.mul_im,Complex.conj_re,he,he,zero_mul,mul_zero,zero_add,mul_zero]

lemma separable_cut (D : L → Op K) (h : ∀ i x, conj ⟪x,D i x⟫_ℂ = -⟪x,D i x⟫_ℂ)
    (v : Tensor I (Tensor (Option L) K)) (hs : Separable (dyad v v)) :
    Cut (grams (fun i => cut v (some i) + amplify I (D i) (cut v none)))
      (grams (fun i => amplify I (D i) (cut v none))) := by
  have ha (z : Tensor (Option L) ℂ) (x : K) :
      Cut (grams (fun i => corrected D i (place _ x z))) (grams (fun i => observed D i (place _ x z))) := by
    simp only [corrected,observed,_root_.add_apply,ContinuousLinearMap.comp_apply,coord_apply,
      place_apply,map_smul]
    exact cut_product _ _ _ (imaginary_product x _ D (fun i => h i x))
  have ht := moment_cut (corrected D) (observed D) ha hs
  rw [moment_dyad,moment_dyad] at ht
  have hb (i : L) : amplify I (corrected D i) v =
      cut v (some i) + amplify I (D i) (cut v none) := Tensor.ext fun _ => rfl
  have hc (i : L) : amplify I (observed D i) v =
      amplify I (D i) (cut v none) := Tensor.ext fun _ => rfl
  simp_rw [hb,hc] at ht
  exact ht

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


lemma dyad_product (x y : Tensor I K) (D E : Op K) :
    (dyad x y).val (D.adjoint.comp E) = ⟪amplify I D x,amplify I E y⟫_ℂ := by
  change ⟪x,amplify I (D.adjoint.comp E) y⟫_ℂ = _
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [apply_amp,apply_amp,apply_amp,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

omit [CompleteSpace H] in
theorem observed_cut (T : Channel H K) (v : H) (D : L → Op K) (w : L → H)
    (hs : ∀ i x, conj ⟪x,D i x⟫_ℂ = -⟪x,D i x⟫_ℂ)
    (hw : ∀ i u, (T.T (pure u v)).val (D i) = ⟪u,w i⟫_ℂ)
    (y : Tensor I (Tensor (Option L) K))
    (hy : ∀ i j : Option L, T.T (pure (i.elim v (fun k => -w k)) (j.elim v (fun k => -w k))) =
      dyad (cut y i) (cut y j))
    (ht : Separable (dyad y y)) :
    let M := moment D (T.T (pure v v))
    Cut (M-grams w) M := by

  let X (i : L) := cut y (some i)
  let Y (i : L) := amplify I (D i) (cut y none)
  have hx (i j : L) : ⟪X i,X j⟫_ℂ = ⟪w i,w j⟫_ℂ := by
    rw [← tr_dyad,show dyad (X i) (X j) = T.T (pure (-w i) (-w j)) from
      (hy (some i) (some j)).symm,T.tp,pure_tr,inner_neg_left,inner_neg_right,neg_neg]
  have he (i j : L) : ⟪X i,Y j⟫_ℂ = -⟪w i,w j⟫_ℂ := by
    change (dyad (X i) (cut y none)).val (D j) = _
    rw [show dyad (X i) (cut y none) = T.T (pure (-w i) v) from
      (hy (some i) none).symm,hw j,inner_neg_left]
  have hc (i j : L) : ⟪Y i,X j⟫_ℂ = -⟪w i,w j⟫_ℂ := by
    rw [← inner_conj_symm (𝕜 := ℂ) (Y i) (X j),he,map_neg,inner_conj_symm]
  have hg : grams (fun i => X i + Y i) = grams Y - grams w := by
    ext i j
    rw [grams,of_apply,inner_add_left,inner_add_right,inner_add_right,hx,he,hc,
      Matrix.sub_apply,grams,grams,of_apply,of_apply]
    abel
  have hm : moment D (T.T (pure v v)) = grams Y := by
    ext i j
    rw [moment,of_apply,show T.T (pure v v) = _ from hy none none,dyad_product]
    rfl
  dsimp only
  rw [hm,← hg]
  exact separable_cut D hs y ht

end GaussianActivation.Oscillator

end
