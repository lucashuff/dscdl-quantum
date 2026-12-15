module

public import UnitaryCapacity.Estimates
public import UnitaryCapacity.Measurement

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The fixed-reference entropy comparison via the three-lines theorem.
A positive trial distribution regularizes the possibly singular first state. -/
namespace UnitaryCapacity.Strip
open Operators Spectral Estimates Channel Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

section Waves
open Complex.HadamardThreeLines
variable {J : Type*} [Fintype J]

def phase (s : ℝ) (z : ℂ) := Complex.exp (z*s)

def wave (a : J → ℂ) (r : J → ℝ) (z : ℂ) := ∑ j, a j * phase (r j) z

theorem phase_norm (s : ℝ) (z : ℂ) :
    ‖phase s z‖ = Real.exp (z.re*s) := by simp [phase,Complex.norm_exp]

theorem wave_bdd (a : J → ℂ) (r : J → ℝ) :
    BddAbove ((norm ∘ wave a r) '' verticalClosedStrip 0 1) := by
  refine ⟨∑ j, ‖a j‖ * Real.exp |r j|,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change z.re ∈ Set.Icc (0:ℝ) 1 at hz
  refine (norm_sum_le univ (fun j => a j * phase (r j) z)).trans
    (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul,phase_norm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hz.1).trans
    (mul_le_of_le_one_left (abs_nonneg _) hz.2)

theorem wave_bounded (a : J → ℂ) (r : J → ℝ)
    (hl : ∀ z : ℂ, z.re=0 → ‖wave a r z‖ ≤ 1)
    (hr : ∀ z : ℂ, z.re=1 → ‖wave a r z‖ ≤ 1)
    (z : ℂ) (hz : z.re ∈ Set.Icc (0:ℝ) 1) : ‖wave a r z‖ ≤ 1 := by
  have hd : Differentiable ℂ (wave a r) := by unfold wave phase; fun_prop
  simpa using norm_le_interp_of_mem_verticalClosedStrip₀₁' (wave a r) (z := z)
    hz hd.diffContOnCl (wave_bdd a r) (a := 1) (b := 1) hl hr

theorem right_slope {g : ℝ → ℝ} {b : ℝ} (hg : HasDerivAt g b 0)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, g t ≤ g 0) : b ≤ 0 := by
  have hh := (hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsGT_le_nhdsNE _)
  apply le_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (zero_lt_one : (0:ℝ) < 1))] with t ht ht'
  change 0 < t at ht
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h t ⟨ht.le,le_of_lt ht'⟩))
    (sub_nonneg.mpr ht.le)

theorem wave_derivative (a : J → ℂ) (r : J → ℝ)
    (hl : ∀ z : ℂ, z.re=0 → ‖wave a r z‖ ≤ 1)
    (hr : ∀ z : ℂ, z.re=1 → ‖wave a r z‖ ≤ 1)
    (h0 : (wave a r 0).re=1) : (∑ j, a j*(r j:ℂ)).re ≤ 0 := by
  let g (t : ℝ) := ∑ j, (a j).re*Real.exp (t*r j)
  have he (t : ℝ) : g t = (wave a r (t:ℂ)).re := by
    simp [g,wave,phase,← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.re_sum]
  have hd : HasDerivAt g (∑ j, a j*(r j:ℂ)).re 0 := by
    have h (j) : HasDerivAt (fun t => (a j).re*Real.exp (t*r j))
        (a j*(r j:ℂ)).re (0:ℝ) := by
      simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (r j)).exp.const_mul (a j).re)
    rw [Complex.re_sum]
    exact HasDerivAt.fun_sum fun j _ => h j
  apply right_slope hd
  intro t ht
  rw [he,he,Complex.ofReal_zero,h0]
  exact (Complex.re_le_norm _).trans (wave_bounded a r hl hr _ ht)

end Waves

section Boundaries
variable {A J : Type*} [Fintype A] [Fintype J] [DecidableEq A]

theorem trace_contraction {X : Matrix A A ℂ} (hx : ‖X‖ ≤ 1)
    {Y : Matrix A A ℂ} (hy : Y.PosSemidef) : ‖(X*Y).trace‖ ≤ Y.trace.re := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy.nonneg
  rw [star_eq_conjTranspose] at hB
  have h := inner_cauchy Bᴴ (X*Bᴴ)
  have h1 : ‖X‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hs := contraction (square_upper X h1) Bᴴ
  rw [one_mul] at hs
  rw [conjTranspose_conjTranspose, Matrix.trace_mul_comm, Matrix.mul_assoc,← hB,
    Complex.normSq_eq_norm_sq] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left hs (hsSq_nonneg _))
  have he : hsSq Bᴴ = Y.trace.re := by
    rw [hsSq,conjTranspose_conjTranspose,Matrix.trace_mul_comm,← hB]
  rw [he, ← sq] at h'
  exact le_of_sq_le_sq h' (Complex.nonneg_iff.mp hy.trace_nonneg).1

omit [DecidableEq A] in
theorem twist {W : J → Matrix A A ℂ} (hp : ∀ j, (W j).PosSemidef)
    (v : J → ℂ) :
    hsSq (∑ j, v j • W j) ≤ hsSq (avg W (fun j => ‖v j‖)) := by
  rw [avg,hs_gram_sum,hs_gram_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [hsGram,Matrix.of_apply,conjTranspose_smul,(hp i).1.eq,Matrix.smul_mul,
    Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.star_def,Complex.conj_ofReal]
  rw [← trace_real (hp i).1 (hp j).1, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact (Complex.re_le_norm _).trans (by simp [abs_of_nonneg (trace_mul_nonneg (hp i) (hp j))])

theorem unit_hs (U : Matrix.unitaryGroup A ℂ) (a : A → ℂ) :
    hsSq (U.val * diagonal a * U.valᴴ) = ∑ i, Complex.normSq (a i) := by
  unfold hsSq
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc U.val,Matrix.mul_assoc _ U.valᴴ, ← Matrix.mul_assoc U.valᴴ,
    ← Matrix.mul_assoc U.valᴴ,left_unitary,Matrix.one_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc U.val,unit_trace (left_unitary U)]
  simp [diagonal_mul_diagonal,Complex.re_sum,Complex.normSq_apply]

theorem unit_norm (U : Matrix.unitaryGroup A ℂ) (a : A → ℂ) :
    ‖U.val * diagonal a * U.valᴴ‖ = ‖a‖ :=
  (CStarRing.norm_mul_coe_unitary _ (star U)).trans
    ((CStarRing.norm_coe_unitary_mul U _).trans (Matrix.l2_opNorm_diagonal _))

theorem left (U : Matrix.unitaryGroup A ℂ) {W : J → Matrix A A ℂ}
    (hp : ∀ j, (W j).PosSemidef) (hn : (∑ j, W j).trace.re = 1)
    (a b : A → ℂ) (v : J → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ‖(U.val * diagonal a * U.valᴴ * (diagonal b * (∑ j, v j • W j) * diagonal b)).trace‖ ≤ 1 := by
  let P := U.val * diagonal a * U.valᴴ
  let D := diagonal b
  have hP : ‖P‖ ≤ 1 := by
    unfold P
    rw [unit_norm,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (ha i).le
  have hD : ‖D‖ ≤ 1 := by
    unfold D
    rw [Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (hb i).le
  have hmul {X Y : Matrix A A ℂ} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) : ‖X*Y‖ ≤ 1 :=
    (norm_mul_le X Y).trans ((mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h' : ‖D*P*D‖ ≤ 1 := hmul (hmul hD hP) hD
  change ‖(P*(D*_ *D)).trace‖ ≤ 1
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc (D*P),Matrix.mul_sum,trace_sum,← hn,trace_sum,
    Complex.re_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,norm_mul,hv,one_mul]
  exact trace_contraction h' (hp j)

theorem drop_phase {b : A → ℂ} {r : A → ℝ}
    (hb : ∀ i, ‖b i‖ = (r i)⁻¹) (X : Matrix A A ℂ) :
    hsSq (diagonal b * X * diagonal b) = hsSq (filterD r * X * filterD r) := by
  rw [hsSq_entries,hsSq_entries]
  have he (i) : Complex.normSq (b i) = Complex.normSq ((r i:ℂ)⁻¹) := by
    rw [← Complex.sq_norm,hb,Complex.normSq_inv,Complex.normSq_ofReal]
    simp [pow_two]
  simp only [filterD,Matrix.mul_diagonal,Matrix.diagonal_mul,Complex.normSq_mul,he]

theorem right (U : Matrix.unitaryGroup A ℂ) {W : J → Matrix A A ℂ}
    (hp : ∀ j, (W j).PosSemidef) {r : A → ℝ} {h : J → ℝ}
    (hw : hsSq (filterD r*avg W h*filterD r) ≤ 1)
    (a b : A → ℂ) (v : J → ℂ)
    (ha : ∑ i, Complex.normSq (a i) = 1) (hb : ∀ i, ‖b i‖ = (r i)⁻¹)
    (hv : ∀ j, ‖v j‖ = h j) :
    ‖(U.val * diagonal a * U.valᴴ * (diagonal b * (∑ j, v j • W j) * diagonal b)).trace‖ ≤ 1 := by
  let P := U.val * diagonal a * U.valᴴ
  let F := filterD r
  let Y := diagonal b * (∑ j, v j • W j) * diagonal b
  have hP : hsSq Pᴴ=1 := (adjoint_sq P).trans ((unit_hs U a).trans ha)
  have hF (j) : (F*W j*F).PosSemidef := by
    simpa only [(filter_self r).eq] using (hp j).mul_mul_conjTranspose_same (filterD r)
  have hy : hsSq Y ≤ 1 := by
    unfold Y
    rw [drop_phase hb, Matrix.mul_sum,Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    apply (twist hF v).trans
    unfold F avg
    simp_rw [hv]
    simpa only [avg,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] using hw
  have hcs := inner_cauchy Pᴴ Y
  rw [conjTranspose_conjTranspose, Complex.normSq_eq_norm_sq, hP,one_mul] at hcs
  exact le_of_sq_le_sq ((hcs.trans hy).trans_eq (one_pow 2).symm) zero_le_one

end Boundaries

section Polynomial
variable {A J : Type*} [Fintype A] [Fintype J] [DecidableEq A]

def terms (U : Matrix A A ℂ) (W : J → Matrix A A ℂ) (s : A × A × A × J) :=
  U s.1 s.2.2.1 * star (U s.2.1 s.2.2.1) * W s.2.2.2 s.2.1 s.1

def rates (p r : A → ℝ) (h : J → ℝ) (s : A × A × A × J) :=
  Real.log (p s.2.2.1)/2 - Real.log (r s.2.1) - Real.log (r s.1) + Real.log (h s.2.2.2)

theorem multilinear (U : Matrix A A ℂ) (W : J → Matrix A A ℂ)
    (a b c : A → ℂ) (v : J → ℂ) :
    (∑ s, terms U W s * (a s.2.2.1 * b s.2.1 * c s.1 * v s.2.2.2)) =
    (U * diagonal a * Uᴴ * (diagonal b * (∑ j, v j • W j) * diagonal c)).trace := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.mul_apply,Matrix.sum_apply,
    Finset.sum_mul,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Finset.mul_sum,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_apply,smul_eq_mul]; unfold terms; ring

theorem phase_sum (a b c d : ℝ) (z : ℂ) :
    phase (a-b-c+d) z = phase a z * phase (-b) z * phase (-c) z * phase d z := by
  unfold phase
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expand (U : Matrix A A ℂ) (W : J → Matrix A A ℂ) (p r : A → ℝ) (h : J → ℝ) (z : ℂ) :
    wave (terms U W) (rates p r h) z =
    (U * diagonal (fun i => phase (Real.log (p i)/2) z) * Uᴴ *
      (diagonal (fun i => phase (-Real.log (r i)) z) *
      (∑ j, phase (Real.log (h j)) z • W j) *
      diagonal (fun i => phase (-Real.log (r i)) z))).trace := by
  simp only [wave,rates, phase_sum]
  exact multilinear U W (fun i => phase (Real.log (p i)/2) z)
    (fun i => phase (-Real.log (r i)) z) (fun i => phase (-Real.log (r i)) z)
    (fun j => phase (Real.log (h j)) z)

theorem eval_zero (U : Matrix.unitaryGroup A ℂ) (W : J → Matrix A A ℂ)
    (p r : A → ℝ) (h : J → ℝ) :
    wave (terms U.val W) (rates p r h) 0 = (∑ j, W j).trace := by
  rw [expand]
  simp [phase,diagonal_one, right_unitary]

theorem column_outer (U : Matrix.unitaryGroup A ℂ)
    {W : J → Matrix A A ℂ} (hp : ∀ j, (W j).PosSemidef) (hn : (∑ j, W j).trace.re = 1)
    {p r : A → ℝ} {h : J → ℝ}
    (hp' : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i) (hh : ∀ j, 0 < h j)
    (hn' : ∑ i, p i = 1) (hw : hsSq (filterD r*avg W h*filterD r) ≤ 1) :
    (∑ s, terms U.val W s*(rates p r h s:ℂ)).re ≤ 0 := by
  refine wave_derivative _ _ ?_ ?_ (by rw [eval_zero]; exact hn)
  · intro z hz
    rw [expand]
    exact left U hp hn _ _ _ (fun _ => by simp [phase_norm,hz])
      (fun _ => by simp [phase_norm,hz]) (fun _ => by simp [phase_norm,hz])
  · intro z hz
    rw [expand]
    refine right U hp hw _ _ _ ?_ ?_ ?_
    · refine Eq.trans ?_ hn'
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.normSq_eq_norm_sq,phase_norm,hz,one_mul,sq, ← Real.exp_add,
        add_halves, Real.exp_log (hp' i)]
    · exact fun i => by rw [phase_norm,hz,one_mul, Real.exp_neg,Real.exp_log (hr i)]
    · exact fun j => by rw [phase_norm,hz,one_mul,Real.exp_log (hh j)]

theorem first_variation (U : Matrix.unitaryGroup A ℂ) (W : J → Matrix A A ℂ)
    (p r : A → ℝ) (h : J → ℝ) :
    (∑ s, terms U.val W s*(rates p r h s:ℂ)).re =
      (U.val * diagR (fun i => Real.log (p i)/2) * U.valᴴ * (∑ j, W j)).trace.re -
      2*((∑ j, W j)*diagR (fun i => Real.log (r i))).trace.re +
      (∑ j, (W j).trace.re * Real.log (h j)) := by
  let o (i : A) : ℂ := 1
  let u (j : J) : ℂ := 1
  have h₁ := multilinear U.val W (fun i => ((Real.log (p i)/2:ℝ):ℂ)) o o u
  have h₂ := multilinear U.val W o (fun i => (Real.log (r i):ℂ)) o u
  have h₃ := multilinear U.val W o o (fun i => (Real.log (r i):ℂ)) u
  have h₄ := multilinear U.val W o o o (fun j => (Real.log (h j):ℂ))
  simp only [o,u,one_mul,mul_one,diagonal_one,right_unitary,one_smul] at h₁ h₂ h₃ h₄
  simp only [rates,Complex.ofReal_add,Complex.ofReal_sub,mul_add,mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,h₁,h₂,h₃,h₄, Complex.add_re, Complex.sub_re]
  rw [Matrix.trace_mul_comm (diagonal _)]
  simp only [trace_sum,Complex.re_sum,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,diagR]
  simp_rw [mul_comm (Real.log _)]
  ring

theorem eigen_linear (U : Matrix.unitaryGroup A ℂ) (q f : A → ℝ)
    {X : Matrix A A ℂ} (hx : X=U.val*diagR q*U.valᴴ) :
    (U.val*diagR f*U.valᴴ*X).trace.re = ∑ i, q i*f i := by
  rw [hx,Matrix.mul_assoc _ U.valᴴ,← Matrix.mul_assoc U.valᴴ,
    ← Matrix.mul_assoc U.valᴴ,left_unitary,Matrix.one_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc U.val,unit_trace (left_unitary U),Matrix.trace_mul_comm,
    diagonal_trace]
  simp [diagR]

theorem against_trial (U : Matrix.unitaryGroup A ℂ)
    {W : J → Matrix A A ℂ} (hp : ∀ j, (W j).PosSemidef) (hn : (∑ j, W j).trace.re = 1)
    {p r q : A → ℝ} {h : J → ℝ}
    (hp' : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i) (hh : ∀ j, 0 < h j)
    (hn' : ∑ i, p i = 1) (hw : hsSq (filterD r*avg W h*filterD r) ≤ 1)
    (hx : (∑ j, W j)=U.val*diagR q*U.valᴴ) :
    (∑ i, q i*Real.log (p i)) ≤ ((∑ j, W j)*cfc Real.log (spec r)).trace.re -
      2*(∑ j, (W j).trace.re * Real.log (h j)) := by
  have ha := column_outer U hp hn hp' hr hh hn' hw
  rw [first_variation,eigen_linear U _ _ hx] at ha
  have he : spec r = diagR (fun i => (r i)^4) := by simp [spec,diagR]
  rw [he,fc_diagonal,diagonal_trace]
  rw [diagonal_trace] at ha
  simp only [Function.comp_apply,Real.log_pow, Nat.cast_ofNat,← mul_div_assoc, ← Finset.sum_div] at ha ⊢
  simp_rw [mul_left_comm _ (4:ℝ),← Finset.mul_sum]
  linarith only [ha]

omit [DecidableEq A] in
theorem remove_epsilon {q : A → ℝ} {L : ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i=1)
    (h : ∀ p : A → ℝ, (∀ i, 0 < p i) → (∑ i, p i=1) →
      ∑ i, q i*Real.log (p i) ≤ L) :
    ∑ i, q i*Real.log (q i) ≤ L := by
  let n := (Fintype.card A:ℝ)
  have hn' : 0 ≤ n := Nat.cast_nonneg _
  have ha (ε : ℝ) (hε : 0 < ε) :
      ∑ i, q i*Real.log (q i) ≤ L+n*ε := by
    let p (i) := (q i+ε)/(1+n*ε)
    have ht : 0 < 1+n*ε := by positivity
    have hq' (i) := add_pos_of_nonneg_of_pos (hq i) hε
    have hp (i) : 0 < p i := div_pos (hq' i) ht
    have hpn : ∑ i, p i=1 := by
      unfold p
      rw [← Finset.sum_div,Finset.sum_add_distrib,hn,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul]
      exact div_self ht.ne'
    have hh (i) : q i*Real.log (q i) ≤ q i*Real.log (p i) + q i*(n*ε) := by
      rcases (hq i).eq_or_lt with hi|hi
      · simp [← hi]
      have h₁ := Real.log_le_log hi (le_add_of_nonneg_right hε.le)
      have h₂ := Real.log_le_sub_one_of_pos ht
      unfold p
      rw [Real.log_div (hq' i).ne' ht.ne',← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) hi.le
    apply (Finset.sum_le_sum fun i _ => hh i).trans
    rw [Finset.sum_add_distrib,← Finset.sum_mul,hn,one_mul]
    exact add_le_add_left (h p hp hpn) _
  by_contra! hh
  let ε := ((∑ i, q i*Real.log (q i))-L)/(n+1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hh) (by positivity)
  have he : ε*(n+1) = (∑ i, q i*Real.log (q i))-L := div_mul_cancel₀ _ (by positivity)
  linarith only [ha ε hε,hε,he]

/-- Fixed-reference entropy estimate for an arbitrary finite collection
of unnormalized conditional environment states. -/
theorem comparison
    {W : J → Matrix A A ℂ} (hp : ∀ j, (W j).PosSemidef) (hn : (∑ j, W j).trace.re = 1)
    {r : A → ℝ} {h : J → ℝ}
    (hr : ∀ i, 0 < r i) (hh : ∀ j, 0 < h j)
    (hw : hsSq (filterD r*avg W h*filterD r) ≤ 1) :
    rel (∑ j, W j) (spec r) ≤ -2*(∑ j, (W j).trace.re * Real.log (h j)) := by
  have hx := Matrix.posSemidef_sum univ (fun j _ => hp j)
  have hnq := (spectrum_sum hx.1).symm.trans hn
  have h' := remove_epsilon hx.eigenvalues_nonneg hnq
    (fun _ hp' hn' => against_trial hx.1.eigenvectorUnitary hp hn hp' hr hh hn' hw
      (diagonalize hx.1))
  rw [rel, entropy_eigen hx.1]
  linarith only [h']

end Polynomial

section ChannelComparison
variable {A B E J : Type*} [Fintype A] [Fintype B] [Fintype E] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [Fintype E] [DecidableEq E] [DecidableEq A] in
theorem conditional_sum (K : E → Matrix B A ℂ) (ρ : Matrix A A ℂ)
    {F : J → Matrix B B ℂ} (hu : ∑ j, F j = 1) :
    ∑ j, joint K ρ (F j) = env K ρ := by
  ext k l
  simp only [env,joint, Matrix.sum_apply, Matrix.of_apply,← trace_sum,← Matrix.sum_mul,hu]

omit [Fintype E] [DecidableEq E] [DecidableEq A] [DecidableEq B] in
theorem conditional_test (K : E → Matrix B A ℂ) (ρ : Matrix A A ℂ)
    (F : J → Matrix B B ℂ) (h : J → ℝ) :
    avg (fun j => joint K ρ (F j)) h = joint K ρ (avg F h) := by
  ext k l
  simp [avg,joint, Matrix.sum_apply, Matrix.sum_mul, Matrix.smul_mul,trace_sum,trace_smul]

/-- Transfer a single input-dependent filter to fixed-null relative entropy. -/
theorem fixed_null {K : E → Matrix B A ℂ} (htp : ∑ k, (K k)ᴴ*K k = 1)
    {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (hn : ρ.trace=1)
    {τ : Matrix B B ℂ} (hτ : τ.PosDef) {r : E → ℝ} (hr : ∀ i, 0 < r i)
    {F : J → Matrix B B ℂ} (hf : ∀ j, (F j).PosSemidef) (hu : ∑ j, F j=1)
    (hq : ∀ j, 0 < (τ*F j).trace.re)
    {h : J → ℝ} (hh : ∀ j, 0 < h j)
    (hw : ∑ j, (τ*F j).trace.re * (h j)⁻¹^2 = 1)
    (hc : hsSq (weighted K r ρ (avg F h)) ≤ 1) :
    rel (env K ρ) (spec r) ≤
      Measurement.divergence (Measurement.outcome (recv K ρ) F) (Measurement.outcome τ F) ∧
    rel (env K ρ) (spec r) ≤ rel (recv K ρ) τ := by
  have hp := recv_pos K hρ
  have hn' : (∑ j, Measurement.outcome (recv K ρ) F j) = 1 := by
    rw [Measurement.outcome_sum _ hu,recv_trace htp,hn,Complex.one_re]
  have hg : ∀ j, 0 ≤ Measurement.outcome (recv K ρ) F j :=
    fun j => trace_mul_nonneg hp (hf j)
  have hq' : ∀ j, 0 < Measurement.outcome τ F j := hq
  have h1 := Measurement.log_weight hg hq' hh hn' hw
  have hsum : (∑ j, joint K ρ (F j)).trace.re=1 := by
    rw [conditional_sum _ _ hu,env_trace htp,hn,Complex.one_re]
  have h2 := comparison (fun j => joint_pos K hρ (hf j)) hsum hr hh
    (by rw [conditional_test]; exact hc)
  rw [conditional_sum _ _ hu] at h2
  simp_rw [joint_trace, Matrix.trace_mul_comm (F _)] at h2
  have hm := h2.trans h1
  exact ⟨hm,hm.trans (Measurement.data_processing hf hu hp hτ hq')⟩

end ChannelComparison

section Products

variable {S : Type*} [Fintype S] [DecidableEq S]
    {T A B E : S → Type*}
    [∀ t, Fintype (T t)] [∀ t, DecidableEq (T t)]
    [∀ t, Fintype (A t)] [∀ t, Fintype (B t)] [∀ t, Fintype (E t)]
    [∀ t, DecidableEq (A t)] [∀ t, DecidableEq (B t)] [∀ t, DecidableEq (E t)]
    [DecidableEq (∀ t,A t)] [DecidableEq (∀ t,B t)] [DecidableEq (∀ t,E t)]

open Packing Frames

theorem tensor_definite {τ : ∀ t, Matrix (B t) (B t) ℂ}
    (h : ∀ t, (τ t).PosDef) : (tensor τ).PosDef := by
  have h1 (t) := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (h t).isUnit)
  have h2 : tensor (fun t => (τ t)⁻¹) * tensor τ = 1 := by
    rw [tensor_mul]; simp_rw [h1,tensor_one]
  rw [(tensor_psd (fun t => (h t).posSemidef)).posDef_iff_isUnit,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hx
  have hh := congrArg (fun v => tensor (fun t => (τ t)⁻¹) *ᵥ v) hx
  simpa only [Matrix.mulVec_mulVec,h2,Matrix.one_mulVec] using hh

/-- Quantum relative entropy comparison with one tensor product null.
There is no condition of separability on the alternative. -/
theorem product_comparison
    {K : ∀ t, E t → Matrix (B t) (A t) ℂ} {r : ∀ t, E t → ℝ}
    {D R : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ}
    {V : ∀ t, Option (T t) → Matrix (B t) (B t) ℂ}
    (htp : ∀ t, ∑ k, (K t k)ᴴ*K t k = 1)
    (hτ : ∀ t, (recv (K t) (R t none)).PosDef) 
    (hr : ∀ t k, 0 < r t k) (he : ∀ t, env (K t) (R t none) = spec (r t))
    (hcard : ∀ t, Fintype.card (Option (T t)) = Fintype.card (A t)^2)
    (hd : ∀ t i j, (D t i*R t j).trace = if i=j then 1 else 0)
    (hD : ∀ t i, (D t i).IsHermitian) (hR : ∀ t i, (R t i).IsHermitian)
    (hd₀ : ∀ t, D t none=1) (hv₀ : ∀ t, V t none=1)
    (hDP : ∀ t x, (signs (D t) x).PosSemidef)
    (hVP : ∀ t y, (signs (V t) y).PosSemidef)
    (hc : ∀ t i j, (V t j*recv (K t) (R t i)).trace=(centre i j:ℂ))
    (hb : ∀ t (w : Pair (T t) → ℝ), ∃ b : ℂ,
      hsSq (synthesis (K t) (r t) (R t) (V t) w - b • root (r t)) ≤
      budget (fun i j => w (i,j)))
    {ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ} (hρ : ρ.PosSemidef) (hn : ρ.trace=1) :
    rel (env (prodK K) ρ) (tensor (fun t => env (K t) (R t none))) ≤
      rel (recv (prodK K) ρ) (tensor (fun t => recv (K t) (R t none))) := by
  obtain ⟨h,hh,hw,hc',_⟩ := finite_criterion hr he hcard hd hD hR hd₀ hv₀ hDP hVP hc hb hρ hn
  have hu (t) (i) : (V t i * recv (K t) (R t none)).trace = if i=none then 1 else 0 := by
    rw [hc]; cases i <;> simp [centre]
  have hq (y : Cube T) : 0 < (tensor (fun t => recv (K t) (R t none))*measure V y).trace.re := by
    rw [measure_uniform hu]
    exact inv_pos.mpr size_pos
  have hrr (k) : 0 < prodR r k := Finset.prod_pos fun t _ => hr t _
  have h1 := (fixed_null (prodK_tp htp) hρ hn (tensor_definite hτ)
    hrr (measure_pos hVP) (measure_total hv₀) hq hh hw hc').2
  simp_rw [he]
  rwa [← spec_tensor]

end Products

end UnitaryCapacity.Strip

