module

public import UnitaryCapacity.Distance

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exact changes of Kraus representation and support compression.
A faithful input detects every nonzero Kraus direction. -/
namespace UnitaryCapacity.Compression
open Operators Spectral Channel Exchange Distance
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E F : Type*} [Fintype A] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq E]

omit [DecidableEq A] [DecidableEq E] in
theorem dual_eq {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ}
    (h : recv K=recv L) : dual K=dual L := by
  funext X
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Y
  rw [← trace_dual,← trace_dual,h]

omit [DecidableEq E] in
theorem tp_eq {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ}
    (h : recv K=recv L) (htp : ∑ e, (K e)ᴴ*K e=1) :
    ∑ e, (L e)ᴴ*L e=1 := by
  have he := congrFun (dual_eq h) 1
  simp only [dual,Matrix.mul_one] at he
  exact he.symm.trans htp

def mix (W : Matrix E E ℂ) (K : E → Matrix A A ℂ) (e : E) :=
  ∑ k, W e k • K k

omit [DecidableEq A] [DecidableEq E] in
theorem joint_mix (W : Matrix E E ℂ) (K : E → Matrix A A ℂ)
    (X Y : Matrix A A ℂ) :
    joint (mix W K) X Y = W*joint K X Y*Wᴴ := by
  ext i j
  simp only [joint,Matrix.of_apply,mix,conjTranspose_sum,conjTranspose_smul,
    Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,
    Matrix.mul_apply,conjTranspose_apply,smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq A] in
theorem recv_mix {W : Matrix E E ℂ} (hW : Wᴴ*W=1) (K : E → Matrix A A ℂ) :
    recv (mix W K) = recv K := by
  funext X
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro Y
  rw [← joint_trace,← joint_trace,joint_mix,Matrix.trace_mul_cycle,hW,Matrix.one_mul]

theorem orthogonalize (K : E → Matrix A A ℂ)
    {θ : Matrix A A ℂ} (hθ : θ.PosSemidef) :
    ∃ (L : E → Matrix A A ℂ) (p : E → ℝ),
      recv K = recv L ∧ env L θ = diagR p ∧ ∀ i, 0 ≤ p i := by
  have h := joint_pos K hθ Matrix.PosSemidef.one
  let U := h.1.eigenvectorUnitary
  refine ⟨mix U.valᴴ K,h.1.eigenvalues,
    (recv_mix (by rw [conjTranspose_conjTranspose,right_unitary]) K).symm,
    ?_,h.eigenvalues_nonneg⟩
  have he := diagonalize h.1
  change joint K θ 1 = U.val*diagR _*U.valᴴ at he
  rw [env,joint_mix,conjTranspose_conjTranspose]
  refine (congrArg (fun Z => U.valᴴ*Z*U.val) he).trans ?_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,left_unitary,Matrix.one_mul,Matrix.mul_assoc,
    left_unitary,Matrix.mul_one]

omit [Fintype E] in
theorem zero_direction {K : E → Matrix A A ℂ} {θ : Matrix A A ℂ} {p : E → ℝ}
    (he : env K θ=diagR p) {c : ℝ} (hc : 0 < c) (hθ : (c:ℂ) • (1 : Matrix A A ℂ) ≤ θ)
    {i : E} (hi : ¬0 < p i) : K i=0 := by
  have h := trace_order hθ (Matrix.posSemidef_conjTranspose_mul_self (K i))
  have hii := congrArg (fun X => X i i) he
  simp only [env,joint,Matrix.of_apply, Matrix.one_mul,diagR, diagonal_apply_eq,
    Matrix.trace_mul_cycle (K i) θ _] at hii
  rw [Matrix.mul_smul,Matrix.mul_one,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hii,Complex.ofReal_re] at h
  have hn : hsSq (K i) ≤ 0 := nonpos_of_mul_nonpos_right (h.trans (not_lt.mp hi)) hc
  exact norm_eq_zero.mp (by nlinarith [op_le_hs (K i),norm_nonneg (K i)])

omit [DecidableEq A] [DecidableEq E] in
theorem recv_trim (K : E → Matrix A A ℂ) {p : E → ℝ}
    (h : ∀ i, ¬0 < p i → K i=0) :
    recv K=recv (fun i : {i // 0 < p i} => K i.val) := by
  funext X
  have he := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < p i)
    (fun i => K i*X*(K i)ᴴ)
  have hz : (∑ i : {i // ¬0 < p i}, K i.val*X*(K i.val)ᴴ) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [h _ i.property,Matrix.zero_mul,Matrix.zero_mul]
  rw [hz,add_zero] at he
  exact he.symm

omit [Fintype E] in
theorem trim_env {K : E → Matrix A A ℂ} {θ : Matrix A A ℂ} {p : E → ℝ}
    (he : env K θ=diagR p) :
    env (fun i : {i // 0 < p i} => K i.val) θ =
      diagR (fun i : {i // 0 < p i} => p i.val) := by
  ext i j
  have h := congrArg (fun X => X i.val j.val) he
  simpa only [env,joint,Matrix.of_apply,diagR,Matrix.diagonal_apply,Subtype.val_inj] using h

theorem card_bound {L : E → Matrix A A ℂ} {θ : Matrix A A ℂ} {p : E → ℝ}
    (he : env L θ=diagR p) (hp : ∀ i, 0 < p i) : Fintype.card E ≤ Fintype.card A^2 := by
  have ht (i j) : (L i*θ*(L j)ᴴ).trace = if i=j then (p i:ℂ) else 0 := by
    simpa [env,joint,diagR,Matrix.diagonal_apply] using congrArg (fun X => X i j) he
  have h : LinearIndependent ℂ L := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have hh := congrArg (fun X => (X*θ*(L i)ᴴ).trace) hg
    simp only [Matrix.zero_mul,trace_zero,Matrix.sum_mul,Matrix.smul_mul,trace_sum,
      trace_smul,smul_eq_mul,ht,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true] at hh
    exact (mul_eq_zero.mp hh).resolve_right (Complex.ofReal_ne_zero.mpr (hp i).ne')
  simpa [Module.finrank_matrix,sq] using h.fintype_card_le_finrank

omit [Fintype E] in
theorem weights {p : E → ℝ} (hp : ∀ i, 0 < p i) :
    ∃ r : E → ℝ, (∀ i, 0 < r i) ∧ (∀ i, r i^4=p i) ∧ spec r = diagR p := by
  let r := fun i => Real.sqrt (Real.sqrt (p i))
  have hh (i) : r i ^ 4=p i := by
    rw [show 4=2*2 from rfl,pow_mul]
    exact (congrArg (fun x : ℝ => x^2) (Real.sq_sqrt (Real.sqrt_nonneg (p i)))).trans
      (Real.sq_sqrt (hp i).le)
  refine ⟨r,fun i => Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hp i)),hh,?_⟩
  simp only [spec,diagR,← Complex.ofReal_pow,hh]

theorem mass_one {r : E → ℝ} (h : (spec r).trace=1) : ∑ i,r i^4=1 := by
  have ht := congrArg Complex.re h
  simpa only [spec,Matrix.trace,Matrix.diag,diagonal_apply_eq,← Complex.ofReal_pow,
    Complex.re_sum,Complex.ofReal_re,Complex.one_re] using ht

theorem compress
    {K : E → Matrix A A ℂ} (htp : ∑ e, (K e)ᴴ*K e=1)
    {θ : Matrix A A ℂ} (hθ : θ.PosSemidef) (ht : θ.trace=1)
    {c : ℝ} (hc : 0 < c) (hf : (c:ℂ) • (1 : Matrix A A ℂ) ≤ θ) :
    ∃ (p : E → ℝ) (L : {i // 0 < p i} → Matrix A A ℂ) (r : {i // 0 < p i} → ℝ),
      recv K=recv L ∧ (∑ i, (L i)ᴴ*L i=1) ∧ env L θ = spec r ∧
      (∀ i, 0 < r i) ∧ (∑ i,r i^4=1) ∧
      Fintype.card {i // 0 < p i} ≤ Fintype.card A^2 ∧ Nonempty {i // 0 < p i} := by
  obtain ⟨M,p,hM,he,_⟩ := orthogonalize K hθ
  let L := fun i : {i // 0 < p i} => M i.val
  have hL : recv K=recv L := hM.trans (recv_trim M (p := p) fun _ => zero_direction he hc hf)
  have htL := tp_eq hL htp
  have hp (i : {i // 0 < p i}) : 0 < p i.val := i.property
  obtain ⟨r,hr,_,he'⟩ := weights hp
  have heL : env L θ=spec r := (trim_env he).trans he'.symm
  have hm := mass_one ((congrArg Matrix.trace heL.symm).trans ((env_trace htL θ).trans ht))
  refine ⟨p,L,r,hL,htL,heL,hr,hm,card_bound (trim_env he) hp,?_⟩
  by_contra! h
  simp at hm

end UnitaryCapacity.Compression

