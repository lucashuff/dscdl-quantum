module

public import UnitaryCapacity.Optimization
public import UnitaryCapacity.Distance

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Elementary spectral estimates for an optimizer in the unitary ball.
There is no lower bound on the smallest positive complementary eigenvalue. -/
namespace UnitaryCapacity.Interior
open Operators Spectral Channel Quadratic Optimization Stationary Distance Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem scalar_top {x : ℝ} (hx : 0 ≤ x) : -(x*Real.log x) ≤ 1-x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at ht
  nlinarith [mul_le_mul_of_nonneg_left ht hx,mul_inv_cancel₀ h.ne']

theorem scalar_tail {x : ℝ} (hx : 0 ≤ x) : -(x*Real.log x) ≤ 2*Real.sqrt x := by
  have h := scalar_top (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x)
  rw [mul_neg,← mul_assoc,← sq,Real.sq_sqrt hx] at h'
  nlinarith [Real.sq_sqrt hx]

variable {I : Type*} [Fintype I]

theorem entropy_small [DecidableEq I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i,p i=1) (e : I) {δ d t : ℝ} (hδ : 1-p e ≤ δ) (hdt : δ ≤ t^2)
    (hd : 0 < d) (ht : 0 < t) (hc : (Fintype.card I:ℝ) ≤ d^2) :
    -(∑ i,p i*Real.log (p i)) ≤ δ + 2*d*t := by
  let s := univ.erase e
  have hs' : (∑ i ∈ s,p i) ≤ t^2 := by
    have hh : p e + ∑ i ∈ s,p i = 1 := (Finset.add_sum_erase _ _ (mem_univ e)).trans hs
    linarith
  have hh : (s.card:ℝ) ≤ d^2 :=
    le_trans (by exact_mod_cast Finset.card_le_univ s) hc
  have hu : (∑ i ∈ s, Real.sqrt (p i)) ≤ d*t := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => (1:ℝ)) (fun i => Real.sqrt (p i))
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,
      Real.sq_sqrt (hp _)] at h
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact h.trans (mul_le_mul hh hs' (Finset.sum_nonneg fun i _ => hp i) (sq_nonneg _))
  rw [← Finset.sum_neg_distrib,← Finset.add_sum_erase _ _ (mem_univ e)]
  refine add_le_add ((scalar_top (hp e)).trans hδ) ?_
  have h := Finset.sum_le_sum (s := s) (fun i _ => scalar_tail (hp i))
  rw [← Finset.mul_sum] at h
  exact h.trans (by rw [mul_assoc]; gcongr)

variable [DecidableEq I]

theorem max_eigen [Nonempty I] {X : Matrix I I ℂ} (hx : X.PosSemidef) :
    ∃ i, hx.1.eigenvalues i = ‖X‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ hx.1.eigenvalues univ_nonempty
  refine ⟨i,le_antisymm ((le_abs_self _).trans (eigen_bound hx.1 i)) ?_⟩
  rw [spectrum_norm hx.1]
  apply (pi_norm_le_iff_of_nonneg (hx.eigenvalues_nonneg i)).mpr
  intro j
  simpa [abs_of_nonneg (hx.eigenvalues_nonneg j)] using hi j (mem_univ _)

theorem ent_nonneg {X : Matrix I I ℂ} (hx : X.PosSemidef) (ht : X.trace=1) :
    0 ≤ entropy X := by
  rw [entropy_eigen hx.1,neg_nonneg]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hx.eigenvalues_nonneg i)
    (Real.log_nonpos (hx.eigenvalues_nonneg i) (eigen_small hx ht i))

theorem rel_uniform [Nonempty I] {X : Matrix I I ℂ} (ht : X.trace=1) :
    rel X (uniform I) = Real.log (Fintype.card I) - entropy X := by
  rw [rel,uniform,scalar_const,fc_diagonal]
  have hh : diagR (Real.log ∘ fun _ : I => (Fintype.card I:ℝ)⁻¹) =
      (Real.log ((Fintype.card I:ℝ)⁻¹):ℂ) • (1 : Matrix I I ℂ) :=
    (scalar_const _).symm
  rw [hh,Matrix.mul_smul,Matrix.mul_one,trace_smul,ht,smul_eq_mul,mul_one,
    Complex.ofReal_re,Real.log_inv]
  ring

theorem entropy_near [Nonempty I] {X : Matrix I I ℂ} (hx : X.PosSemidef) (ht : X.trace=1)
    {δ : ℝ} (hd : ‖X-uniform I‖ ≤ 2*δ) :
    Real.log (Fintype.card I) - 2*(Fintype.card I:ℝ)*δ ≤ entropy X := by
  let d := (Fintype.card I:ℝ)
  have hd0 : 0 < d := by unfold d; positivity
  have hn : ‖uniform I‖=d⁻¹ := by
    rw [uniform,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd0)]
  have hu : ‖X‖ ≤ 2*δ+d⁻¹ := by
    calc
      _ ≤ ‖X-uniform I‖+‖uniform I‖ := by simpa using norm_add_le (X-uniform I) (uniform I)
      _ ≤ _ := by rw [hn]; exact add_le_add hd le_rfl
  let p := hx.1.eigenvalues
  have hlog (i : I) : p i*Real.log (p i) ≤ p i*(2*d*δ-Real.log d) := by
    rcases (hx.eigenvalues_nonneg i).eq_or_lt with h|h
    · change 0=p i at h
      simp [← h]
    have hs : p i ≤ 2*δ+d⁻¹ := (le_abs_self _).trans ((eigen_bound hx.1 i).trans hu)
    have hl := Real.log_le_sub_one_of_pos (mul_pos hd0 h)
    rw [Real.log_mul hd0.ne' h.ne'] at hl
    apply mul_le_mul_of_nonneg_left _ h.le
    have h' := mul_le_mul_of_nonneg_left hs hd0.le
    rw [mul_add,mul_inv_cancel₀ hd0.ne'] at h'
    change 0<p i at h
    unfold p at *
    linarith
  have hh := Finset.sum_le_sum (s := univ) (fun i _ => hlog i)
  rw [← Finset.sum_mul,show (∑ i,p i) = 1 by rw [← spectrum_sum hx.1,ht,Complex.one_re],
    one_mul] at hh
  rw [entropy_eigen hx.1]
  change Real.log d - 2*d*δ ≤ -(∑ i,p i*Real.log (p i))
  linarith

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {E : Type*}
    [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem purified_norm {K : E → Matrix A A ℂ} (htp : ∑ e, (K e)ᴴ*K e=1)
    {δ : ℝ} (ha : near (amp K A) δ)
    {T : Matrix A A ℂ} (ht : (T*Tᴴ).trace = 1) :
    1-δ ≤ ‖recv (amp K A) (column T * (column T)ᴴ)‖ :=
  projector_test (amp_tp htp _) ha (Matrix.posSemidef_self_mul_conjTranspose _)
    ((column_trace T).trans ht) (column_proj T ht)

theorem complementary_small {K : E → Matrix A A ℂ} (htp : ∑ e, (K e)ᴴ*K e=1)
    {δ t : ℝ} (ha : near (amp K A) δ)
    {X : Matrix A A ℂ} (hx : X.PosSemidef) (ht : X.trace=1)
    (hδ : δ ≤ t^2) (ht' : 0 < t) :
    entropy (env K X) ≤ δ + 2*(Fintype.card A:ℝ)*t := by
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  have he : X=Mᴴ*(Mᴴ)ᴴ := by rw [conjTranspose_conjTranspose]; exact hM
  rw [he] at ht ⊢
  let P := column Mᴴ * (column Mᴴ)ᴴ
  have hp : P.trace=1 := (column_trace _).trans ht
  have hc : (recv (amp K A) P).PosSemidef :=
    recv_pos _ (Matrix.posSemidef_self_mul_conjTranspose _)
  have htr := (recv_trace (amp_tp htp A) P).trans hp
  obtain ⟨e,he'⟩ := max_eigen hc
  have hn := purified_norm htp ha ht
  rw [← exchange_entropy,entropy_eigen hc.1]
  refine entropy_small hc.eigenvalues_nonneg ?_ e ?_ hδ (by positivity) ht' ?_
  · rw [← spectrum_sum hc.1,htr,Complex.one_re]
  · rw [he']
    exact sub_le_comm.mp hn
  · simp [sq]

omit [DecidableEq E] in
theorem diagonal_peak {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
    {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ}
    (htp : ∑ e, (K e)ᴴ*K e=1) (hL : recv K=recv L)
    {δ : ℝ} (ha : near (amp K A) δ)
    {X : Matrix A A ℂ} (hx : X.PosSemidef) (ht : X.trace=1)
    {p : F → ℝ} (hd : env L X=diagR p) (hp : ∀ i, 0 ≤ p i) :
    ∃ i, 1-p i ≤ δ := by
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  have he : X=Mᴴ*(Mᴴ)ᴴ := by rw [conjTranspose_conjTranspose]; exact hM
  rw [he] at ht hd
  have h := purified_norm htp ha ht
  rw [amplified_eq hL,purification] at h
  have ha' (Z : Matrix (A × A) F ℂ) : ‖Z*Zᴴ‖ = ‖Zᴴ*Z‖ := by
    have h' := Matrix.l2_opNorm_conjTranspose_mul_self Zᴴ
    rwa [conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose,
      ← Matrix.l2_opNorm_conjTranspose_mul_self] at h'
  rw [ha',exchange,hd,diagR,Matrix.diagonal_transpose,Matrix.l2_opNorm_diagonal] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ p univ_nonempty
  refine ⟨i,sub_le_comm.mpr (h.trans ((pi_norm_le_iff_of_nonneg (hp i)).mpr ?_))⟩
  intro j
  simpa [abs_of_nonneg (hp j)] using hi j (mem_univ _)

theorem radius_budget {δ d : ℝ} (hd : 2 ≤ d) (hb : δ ≤ 1/(10^10*d^14)) :
    ∃ t : ℝ, 0 < t ∧ δ ≤ t^2 ∧ 2*δ ≤ 1/2 ∧ 2*δ ≤ (4*d)⁻¹ ∧
      2*d*δ + (δ+2*d*t) ≤ (4*d)⁻¹^2 / 4 := by
  have hd0 : 0 < d := by linarith
  let t : ℝ := 1/(10^5*d^7)
  have ht : 0 < t := by unfold t; positivity
  have hpow (i j : ℕ) (h : i ≤ j) : d^i ≤ d^j :=
    pow_le_pow_right₀ (by linarith : 1 ≤ d) h
  have h1 : 1 ≤ d^7 := one_le_pow₀ (by linarith)
  have ht1 : t ≤ 1 := by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
  have hδ : δ ≤ t^2 := by
    unfold t
    rw [div_pow,one_pow,mul_pow,← pow_mul,← pow_mul]
    exact hb
  have hδ' : δ ≤ t := hδ.trans (by nlinarith)
  have hds : 2*δ ≤ (4*d)⁻¹ := by
    refine le_trans (mul_le_mul_of_nonneg_left hδ' (by norm_num : (0:ℝ) ≤ 2)) ?_
    unfold t
    field_simp
    nlinarith [show d ≤ d^7 by simpa using hpow 1 7 (by decide)]
  refine ⟨t,ht,hδ,hds.trans ?_,hds,?_⟩
  · rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith
  have h2 : 2*d*δ+(δ+2*d*t) ≤ 5*d*t := by
    nlinarith [mul_le_mul_of_nonneg_left hδ' hd0.le]
  apply le_trans h2
  unfold t
  field_simp
  nlinarith [one_le_pow₀ (by linarith : 1 ≤ d) (n := 4)]

theorem close_floor {X : Matrix A A ℂ} (hx : X.IsHermitian)
    (hn : ‖X-uniform A‖ ≤ (4*(Fintype.card A:ℝ))⁻¹+(4*(Fintype.card A:ℝ))⁻¹) :
    (((2*(Fintype.card A:ℝ))⁻¹:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ X := by
  let d := (Fintype.card A:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have h := lower (hx.sub (uniform_mem (A := A)).1.1) hn
  apply le_trans _ (le_of_eq (sub_add_cancel X (uniform A)))
  refine le_trans (le_of_eq ?_) (add_le_add h (le_refl (uniform A)))
  rw [uniform,← add_smul,← Complex.ofReal_neg,← Complex.ofReal_add]
  congr 2
  change (2*d)⁻¹ = -((4*d)⁻¹+(4*d)⁻¹)+d⁻¹
  field_simp
  ring

theorem floors {K : E → Matrix A A ℂ} (htp : ∑ e, (K e)ᴴ*K e=1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : 2 ≤ (Fintype.card A:ℝ))
    (hb : δ ≤ 1/(10^10*(Fintype.card A:ℝ)^14))
    (hn : near K δ) (ha : near (amp K A) δ)
    {θ : Matrix A A ℂ} (hθ : θ.PosSemidef) (ht : θ.trace=1)
    (hm : coherent K (uniform A) ≤ coherent K θ) :
    (((2*(Fintype.card A:ℝ))⁻¹:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ θ ∧
      (((2*(Fintype.card A:ℝ))⁻¹:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ recv K θ := by
  obtain ⟨t,ht',hst,_,hδ',hbd⟩ := radius_budget hd hb
  let d := (Fintype.card A:ℝ)
  have hu := uniform_mem (A := A)
  have hud : (uniform A).PosDef :=
    of_floor (inv_pos.mpr (by positivity : 0 < (Fintype.card A:ℝ))) le_rfl
  have hlo := entropy_near (recv_pos K hu.1) ((recv_trace htp _).trans hu.2)
    (output_error hn hδ hu.1 hu.2)
  have hhi := complementary_small htp ha hu.1 hu.2 hst ht'
  have henv := ent_nonneg (env_pos K hθ) ((env_trace htp _).trans ht)
  have hr := recv_pos K hθ
  have htr := (recv_trace htp _).trans ht
  have hh := (sandwich hr hud htr hu.2).1
  rw [rel_uniform htr] at hh
  have hcl : ‖recv K θ-uniform A‖ ≤ (4*d)⁻¹ := by
    apply le_of_sq_le_sq _ (by unfold d; positivity)
    apply le_trans (op_le_hs _)
    unfold coherent at hm
    unfold d
    linarith
  constructor
  · apply close_floor hθ.1
    have h1 := (output_error hn hδ hθ ht).trans hδ'
    rw [norm_sub_rev] at h1
    exact (norm_sub_le_norm_sub_add_norm_sub θ (recv K θ) (uniform A)).trans
      (add_le_add h1 hcl)
  · apply close_floor hr.1
    exact hcl.trans (le_add_of_nonneg_right (by positivity))

theorem interior {K : E → Matrix A A ℂ} (htp : ∑ e, (K e)ᴴ*K e=1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : 2 ≤ (Fintype.card A:ℝ))
    (hb : δ ≤ 1/(10^10*(Fintype.card A:ℝ)^14))
    (hn : near K δ) (ha : near (amp K A) δ)
    {θ : Matrix A A ℂ} (hθ : θ.PosSemidef) (ht : θ.trace=1)
    (hm : coherent K (uniform A) ≤ coherent K θ) :
    (((2*(Fintype.card A:ℝ))⁻¹:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ θ ∧
      (recv K θ).PosDef := by
  obtain ⟨hi,ho⟩ := floors htp hδ hd hb hn ha hθ ht hm
  exact ⟨hi,of_floor (by positivity : 0 < (2*(Fintype.card A:ℝ))⁻¹) ho⟩

end UnitaryCapacity.Interior

