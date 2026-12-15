module

public import UnitaryCapacity.Spectral

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Data processing for finite measurements. A scalar interpolation and
a variance inequality suffice. No quantum data-processing axiom is used. -/
namespace UnitaryCapacity.Measurement
open Operators Spectral
open scoped ComplexOrder

section Scalar
variable {I J : Type*} [Fintype I] [Fintype J]

def bridge (p q t : ℝ) := t*p+(1-t)*q

def score (w p q : I → ℝ) (t : ℝ) :=
  ∑ i, w i*(p i^2 / bridge (p i) (q i) t)

def curve (w p q : I → ℝ) (t : ℝ) :=
  ∑ i, w i*(p i*(Real.log (bridge (p i) (q i) t)-Real.log (q i)))

def divergence (p q : I → ℝ) :=
  ∑ i, p i*(Real.log (p i)-Real.log (q i))

theorem bridge_pos {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    0 < bridge p q t :=
  add_pos_of_nonneg_of_pos (mul_nonneg ht.1.le hp) (mul_pos (sub_pos.mpr ht.2) hq)

theorem scalar_cont {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    ContinuousOn (fun t => p*(Real.log (bridge p q t)-Real.log q)) (Set.Icc (0:ℝ) 1) := by
  rcases hp.eq_or_lt with h|h
  · simp [← h, continuousOn_const]
  have hh : ContinuousOn (bridge p q) (Set.Icc (0:ℝ) 1) := by unfold bridge; fun_prop
  have hne (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : bridge p q t ≠ 0 := by
    obtain ⟨h0,h1⟩ := ht
    rcases h1.eq_or_lt with h2|h2
    · simpa [h2,bridge] using h.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg h0 hp)
        (mul_pos (sub_pos.mpr h2) hq)).ne'
  exact continuousOn_const.mul ((hh.log hne).sub continuousOn_const)

theorem scalar_deriv {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => p*(Real.log (bridge p q x)-Real.log q))
      ((p^2/bridge p q t-p)/(1-t)) t := by
  have hb : HasDerivAt (bridge p q) (p-q) t := by
    unfold bridge
    simpa [sub_eq_add_neg] using ((hasDerivAt_id' t).mul_const p).fun_add
      (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul_const q)
  have h := (((hb.log (bridge_pos hp hq ht).ne').sub_const (Real.log q)).const_mul p)
  convert h using 1
  have h1 := (sub_pos.mpr ht.2).ne'
  have h2 := (bridge_pos hp hq ht).ne'
  field_simp
  unfold bridge
  ring

theorem curve_cont {p q : I → ℝ} (w : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) :
    ContinuousOn (curve w p q) (Set.Icc (0:ℝ) 1) :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (scalar_cont (hp i) (hq i))

theorem curve_deriv {p q : I → ℝ} (w : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 < q i) {t} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (curve w p q) ((score w p q t - ∑ i, w i*p i)/(1-t)) t := by
  have h := HasDerivAt.fun_sum (u := (univ : Finset I))
    (fun i _ => (scalar_deriv (hp i) (hq i) ht).const_mul (w i))
  convert h using 1
  · rfl
  · simp only [score,← mul_div_assoc,mul_sub,Finset.sum_sub_distrib,← Finset.sum_div]

theorem integrate_score {p q w : I → ℝ} {a b : J → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 < b j)
    (hm : (∑ i, w i*p i)=∑ j, a j)
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, score (fun _ => 1) a b t ≤ score w p q t) :
    divergence a b ≤ ∑ i, w i*(p i*(Real.log (p i)-Real.log (q i))) := by
  let g := fun x => curve w p q x - curve (fun _ => 1) a b x
  have hder (t) (ht : t ∈ interior (Set.Icc (0:ℝ) 1)) :
      ∃ r : ℝ, HasDerivAt g r t ∧ 0 ≤ r := by
    rw [interior_Icc] at ht
    refine ⟨_,(curve_deriv w hp hq ht).sub (curve_deriv (fun _ => 1) ha hb ht),?_⟩
    simp only [hm,one_mul]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (sub_le_sub (h t ht) le_rfl)
      (sub_pos.mpr ht.2).le)
  have hmon : MonotoneOn g (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((curve_cont _ hp hq).sub (curve_cont _ ha hb))
    · intro x hx
      obtain ⟨_,h',_⟩ := hder x hx
      exact h'.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_,h',hr⟩ := hder x hx
      change 0 ≤ deriv g x
      rwa [h'.deriv]
  have h' := hmon (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simpa [g,curve,bridge,divergence,sub_nonneg] using h'

end Scalar

section Cross
variable {A : Type*} [Fintype A] [DecidableEq A]
    {X Y U V : Matrix A A ℂ} {p q : A → ℝ}

theorem cross_trace (hx : X = U*diagR p*Uᴴ) (hv : V*Vᴴ=1) (M N : Matrix A A ℂ) :
    (X*(M*Nᴴ)).trace.re =
    ∑ i : A × A, p i.1 * ((Uᴴ*M*V) i.1 i.2 * star ((Uᴴ*N*V) i.1 i.2)).re := by
  have he : (Uᴴ*M*V)*(Uᴴ*N*V)ᴴ = Uᴴ*(M*Nᴴ)*U := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc (Uᴴ*M), ← Matrix.mul_assoc V Vᴴ, hv, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have ht : (X*(M*Nᴴ)).trace = (Uᴴ*(M*Nᴴ)*U * diagR p).trace := by
    rw [hx, Matrix.mul_assoc,Matrix.trace_mul_comm (U*diagR p)]
    simp only [Matrix.mul_assoc]
  rw [ht,← he,diagonal_trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum, mul_comm,Finset.mul_sum]
  simp only [Matrix.conjTranspose_apply]

theorem cross_linear (hx : X = U*diagR p*Uᴴ) (hv : V*Vᴴ=1) (M : Matrix A A ℂ) :
    (X*M).trace.re = ∑ i : A × A, p i.1 *
      ((Uᴴ*M*V) i.1 i.2 * star ((Uᴴ*V) i.1 i.2)).re := by
  simpa only [conjTranspose_one,Matrix.mul_one] using cross_trace hx hv M 1

theorem real_square (z : ℂ) : (z*star z).re = Complex.normSq z := by
  simp [Complex.mul_conj]

theorem cross_square (hx : X = U*diagR p*Uᴴ) (hv : V*Vᴴ=1)
    {M : Matrix A A ℂ} (hm : M.IsHermitian) :
    (X*(M*M)).trace.re =
    ∑ i : A × A, p i.1 * Complex.normSq ((Uᴴ*M*V) i.1 i.2) := by
  simpa only [hm.eq,real_square] using cross_trace hx hv M M

theorem cross_square' (hy : Y = V*diagR q*Vᴴ) (hu : U*Uᴴ=1)
    {M : Matrix A A ℂ} (hm : M.IsHermitian) :
    (Y*(M*M)).trace.re =
    ∑ i : A × A, q i.2 * Complex.normSq ((Uᴴ*M*V) i.1 i.2) := by
  rw [cross_square hy hu hm,← (Equiv.prodComm A A).sum_comp]
  have hc : Vᴴ*M*U = (Uᴴ*M*V)ᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hm.eq, Matrix.mul_assoc]
  simp [hc]

theorem cross_function (hx : X = U*diagR p*Uᴴ) (V : Matrix A A ℂ)
    (f : A → ℝ) :
    (X*(V*diagR f*Vᴴ)).trace.re =
    ∑ i : A × A, Complex.normSq ((Uᴴ*V) i.1 i.2) * (p i.1*f i.2) := by
  have hh := cross_trace hx (V := 1) (by simp) (V*diagR f) V
  simp only [Matrix.mul_one,← Matrix.mul_assoc Uᴴ] at hh
  rw [hh]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagR,Matrix.mul_diagonal,mul_right_comm]
  simp [Complex.mul_conj]
  ring

theorem total_overlap (hv : V*Vᴴ=1) (g : A → ℝ)
    (hu : Uᴴ*U=1) :
    (∑ i : A × A, Complex.normSq ((Uᴴ*V) i.1 i.2)*g i.1) = ∑ j, g j := by
  have hh : (Uᴴ*V)*(Uᴴ*V)ᴴ = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose, Matrix.mul_assoc Uᴴ,
      ← Matrix.mul_assoc V Vᴴ,hv, Matrix.one_mul,hu]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (fun W => (W i i).re) hh
  rw [Matrix.mul_apply] at h
  simp only [Complex.re_sum,conjTranspose_apply,
    real_square,one_apply_eq,Complex.one_re] at h
  change (∑ j, Complex.normSq ((Uᴴ*V) i j)*g i) = g i
  rw [← Finset.sum_mul,h,one_mul]

theorem spectral_rel (hx : X = U*diagR p*Uᴴ) (hy : Y = V*diagR q*Vᴴ)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hv : Vᴴ*V=1) (hv' : V*Vᴴ=1) :
    rel X Y =
      ∑ i : A × A, Complex.normSq ((Uᴴ*V) i.1 i.2) *
        (p i.1*(Real.log (p i.1) - Real.log (q i.2))) := by
  rw [rel,entropy_formula hu hu' hx,neg_neg,spectral_fc hv hv' hy,
    cross_function hx V, ← total_overlap hv' (fun j => p j*Real.log (p j)) hu,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp_apply]; ring

end Cross

section Resolvent
variable {A J : Type*} [Fintype A] [Fintype J] [DecidableEq A]
    {X Y U V : Matrix A A ℂ} {p q : A → ℝ}

theorem optimize (z w : ℂ) (p s : ℝ) (hs : 0 < s) :
    2*p*(z*star w).re - s * Complex.normSq z ≤ Complex.normSq w * (p^2/s) := by
  rw [← mul_div_assoc,le_div_iff₀ hs]
  simp only [Complex.normSq_apply, Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  linarith only [sq_nonneg (p*w.re-s*z.re), sq_nonneg (p*w.im-s*z.im)]

theorem resolvent_bound (hx : X = U*diagR p*Uᴴ) (hy : Y = V*diagR q*Vᴴ)
    (hu : U*Uᴴ=1) (hv : V*Vᴴ=1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 < q j) {t} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    {M : Matrix A A ℂ} (hm : M.IsHermitian) :
    2*(X*M).trace.re-t*(X*(M*M)).trace.re-(1-t)*(Y*(M*M)).trace.re ≤
      score (fun i : A × A => Complex.normSq ((Uᴴ*V) i.1 i.2))
        (fun i => p i.1) (fun i => q i.2) t := by
  rw [cross_linear hx hv, cross_square hx hv hm, cross_square' hy hu hm,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,score]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (optimize ((Uᴴ*M*V) i.1 i.2) ((Uᴴ*V) i.1 i.2) (p i.1)
      (t*p i.1+(1-t)*q i.2) (bridge_pos (hp _) (hq _) ht))
  exact le_of_eq (by ring)

def outcome (X : Matrix A A ℂ) (F : J → Matrix A A ℂ) (i : J) := (X*F i).trace.re

omit [DecidableEq A] in
theorem outcome_avg (X : Matrix A A ℂ) (F : J → Matrix A A ℂ) (r : J → ℝ) :
    (X*avg F r).trace.re = ∑ j, outcome X F j*r j := by
  simp only [avg,outcome,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem outcome_sum (X : Matrix A A ℂ) {F : J → Matrix A A ℂ} (hf : ∑ j, F j=1) :
    (∑ j, outcome X F j) = X.trace.re := by
  unfold outcome
  rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum,hf,Matrix.mul_one]

theorem pullback {F : J → Matrix A A ℂ}
    (hf : ∀ j, (F j).PosSemidef) (hu : ∑ j, F j=1)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (hb : ∀ i, 0 < outcome Y F i)
    {t} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ M : Matrix A A ℂ, M.IsHermitian ∧
      score (fun _ => 1) (outcome X F) (outcome Y F) t ≤
        2*(X*M).trace.re-t*(X*(M*M)).trace.re-(1-t)*(Y*(M*M)).trace.re := by
  let a := outcome X F
  let b := outcome Y F
  let s (j) := bridge (a j) (b j) t
  let r (j) := a j / s j
  have ha (j) : 0 ≤ a j := trace_mul_nonneg hx (hf j)
  have hs (j) : 0 < s j := bridge_pos (ha j) (hb j) ht
  have hr (j) : 0 ≤ r j := div_nonneg (ha j) (hs j).le
  refine ⟨avg F r,(avg_pos hf hr).1,?_⟩
  have hk := kadison hf hu hr
  refine le_trans ?_ (sub_le_sub (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left (trace_order hk hx) ht.1.le))
    (mul_le_mul_of_nonneg_left (trace_order hk hy) (sub_pos.mpr ht.2).le))
  rw [outcome_avg,outcome_avg,outcome_avg,Finset.mul_sum, Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,score]
  refine Finset.sum_le_sum fun j _ => ?_
  change 1 * (a j^2/s j) ≤ 2*(a j*r j)-t*(a j*r j^2)-(1-t)*(b j*r j^2)
  rw [sub_sub,show t*(a j*r j^2)+(1-t)*(b j*r j^2) = s j*r j^2 by unfold s bridge; ring]
  exact le_of_eq (by unfold r; field_simp [hs j]; ring)

end Resolvent

/-- Finite POVM data processing with a faithful second matrix. The first
matrix may be singular. No normalization is required. -/
theorem data_processing {A J : Type*} [Fintype A] [Fintype J] [DecidableEq A]
    {X Y : Matrix A A ℂ} {F : J → Matrix A A ℂ}
    (hf : ∀ j, (F j).PosSemidef) (hu : ∑ j, F j=1)
    (hx : X.PosSemidef) (hy : Y.PosDef) (hb : ∀ i, 0 < outcome Y F i) :
    divergence (outcome X F) (outcome Y F) ≤ rel X Y := by
  rw [spectral_rel (diagonalize hx.1) (diagonalize hy.1)
    (left_unitary _) (right_unitary _) (left_unitary _) (right_unitary _)]
  refine integrate_score (p := fun i : A × A => hx.1.eigenvalues i.1)
    (q := fun i => hy.1.eigenvalues i.2)
    (fun _ => hx.eigenvalues_nonneg _) (fun _ => hy.eigenvalues_pos _)
    (fun i => trace_mul_nonneg hx (hf i)) hb ?_ ?_
  · rw [outcome_sum _ hu,spectrum_sum hx.1]
    exact total_overlap (right_unitary _) _ (left_unitary _)
  · intro t ht
    obtain ⟨M,hm,hM⟩ := pullback hf hu hx hy.posSemidef hb ht
    exact hM.trans (resolvent_bound (diagonalize hx.1) (diagonalize hy.1)
      (right_unitary _) (right_unitary _) hx.eigenvalues_nonneg hy.eigenvalues_pos ht hm)

section Classical
variable {I : Type*} [Fintype I]

theorem log_minor {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p-q ≤ p*(Real.log p-Real.log q) := by
  rcases hp.eq_or_lt with h|h
  · simp [← h,hq.le]
  have h' := Real.log_le_sub_one_of_pos (div_pos hq h)
  rw [Real.log_div hq.ne' h.ne'] at h'
  have hh := mul_le_mul_of_nonneg_left h' h.le
  rw [mul_sub p (q/p),mul_div_cancel₀ _ h.ne'] at hh
  linarith only [hh]

theorem gibbs {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) :
    (∑ i, p i) - (∑ i, q i) ≤ divergence p q := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => log_minor (hp i) (hq i)

theorem log_weight {p q h : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hh : ∀ i, 0 < h i) (hn : ∑ i, p i=1) (hw : ∑ i, q i*(h i)⁻¹^2 = 1) :
    -2*(∑ i, p i*Real.log (h i)) ≤ divergence p q := by
  have hg := gibbs hp (fun i => mul_pos (hq i) (pow_pos (inv_pos.mpr (hh i)) 2))
  rw [hn,hw,sub_self,divergence] at hg
  have hlog (i) : Real.log (q i*(h i)⁻¹^2) = Real.log (q i)-2*Real.log (h i) := by
    rw [Real.log_mul (hq i).ne' (by have := hh i; positivity), Real.log_pow,Real.log_inv]
    push_cast
    ring
  simp_rw [hlog] at hg
  rw [divergence,← sub_nonneg,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine hg.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  ring

end Classical

end UnitaryCapacity.Measurement

