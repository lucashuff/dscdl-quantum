module

public import UnitaryCapacity.Exchange

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Diamond distance through dual completely bounded operator norm.
Both the unamplified inequality and the inequalities after adjoining
arbitrary finite identity registers are written out. -/
namespace UnitaryCapacity.Distance
open Operators Channel Spectral Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B]

def dual (K : E → Matrix B A ℂ) (X : Matrix B B ℂ) := ∑ k, (K k)ᴴ * X * K k

def dualL (K : E → Matrix B A ℂ) : Matrix B B ℂ →ₗ[ℂ] Matrix A A ℂ where
  toFun := dual K
  map_add' X Y := by simp [dual,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c X := by simp [dual,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

omit [DecidableEq A] [DecidableEq B] in
theorem trace_dual (K : E → Matrix B A ℂ) (X : Matrix B B ℂ) (Y : Matrix A A ℂ) :
    (X * recv K Y).trace = (dual K X * Y).trace := by
  simp only [recv,dual,Matrix.mul_sum,Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem dual_adj (K : E → Matrix B A ℂ) (X : Matrix B B ℂ) :
    (dual K X)ᴴ = dual K Xᴴ := by
  simp [dual,Matrix.conjTranspose_sum,Matrix.mul_assoc]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem dual_self (K : E → Matrix B A ℂ) {X : Matrix B B ℂ} (hx : X.IsHermitian) :
    (dual K X).IsHermitian := (dual_adj K X).trans (congrArg (dual K) hx.eq)

def near (K : E → Matrix A A ℂ) (δ : ℝ) :=
  ∀ X : Matrix A A ℂ, ‖dual K X-X‖ ≤ 2*δ*‖X‖

def diamondAtMost (K : E → Matrix A A ℂ) (U : Matrix A A ℂ) (δ : ℝ) :=
  (∀ X : Matrix A A ℂ, ‖dual K X-Uᴴ*X*U‖ ≤ 2*δ*‖X‖) ∧
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ),
      let W := U ⊗ₖ (1 : Matrix R R ℂ)
      ‖dual (amp K R) X-Wᴴ*X*W‖ ≤ 2*δ*‖X‖

theorem output_error {K : E → Matrix A A ℂ} {δ : ℝ} (hd : near K δ) (hδ : 0 ≤ δ)
    {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace=1) :
    ‖recv K ρ-ρ‖ ≤ 2*δ := by
  let Δ := recv K ρ-ρ
  have hh : Δ.IsHermitian := (recv_pos K hρ).1.sub hρ.1
  have ha := (dual_self K hh).sub hh
  have he : hsSq Δ = (ρ * (dual K Δ - Δ)).trace.re := by
    rw [Matrix.trace_mul_comm ρ,Matrix.sub_mul,trace_sub,← trace_dual,
      ← trace_sub,← Matrix.mul_sub,hsSq,hh.eq]
  have hv : ‖Δ‖^2 ≤ 2*δ*‖Δ‖ :=
    (op_le_hs Δ).trans (he.le.trans ((Complex.re_le_norm _).trans
      ((expectation_abs hρ ht ha).trans (hd Δ))))
  change ‖Δ‖ ≤ _
  by_cases h : ‖Δ‖=0
  · rw [h]
    positivity
  rw [sq] at hv
  exact le_of_mul_le_mul_right hv (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))

theorem recoverable {K : E → Matrix A A ℂ} {δ : ℝ} (hd : near K δ) (hδ : 2*δ ≤ 1/2) :
    Function.Bijective (dualL K) ∧ ∀ X, ‖X‖ ≤ 2*‖dualL K X‖ := by
  have hb (X : Matrix A A ℂ) : ‖X‖ ≤ 2*‖dualL K X‖ := by
    change ‖X‖ ≤ 2*‖dual K X‖
    have h : ‖X‖ ≤ ‖dual K X‖ + ‖dual K X-X‖ :=
      le_trans (by rw [sub_sub_cancel] : ‖X‖ ≤ ‖dual K X-(dual K X-X)‖) (norm_sub_le _ _)
    linarith [hd X,mul_le_mul_of_nonneg_right hδ (norm_nonneg X)]
  have hi : Function.Injective (dualL K) := by
    intro X Y he
    have h := hb (X-Y)
    rw [map_sub,he,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  exact ⟨⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,hb⟩

def rotate (U : Matrix B B ℂ) (K : E → Matrix B A ℂ) := fun i => Uᴴ*K i

omit [Fintype A] in
theorem rotate_tp {K : E → Matrix B A ℂ} {U : Matrix B B ℂ} (h : U*Uᴴ=1)
    (htp : ∑ i, (K i)ᴴ*K i=1) : ∑ i, (rotate U K i)ᴴ*rotate U K i=1 := by
  simp only [rotate,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc U,h,Matrix.one_mul]
  exact htp

omit [DecidableEq A] [DecidableEq B] in
theorem recv_rotate (U : Matrix B B ℂ) (K : E → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    recv (rotate U K) ρ = Uᴴ*recv K ρ*U := by
  simp only [recv,rotate,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem dual_rotate (U : Matrix B B ℂ) (K : E → Matrix B A ℂ) (X : Matrix B B ℂ) :
    dual (rotate U K) X = dual K (U*X*Uᴴ) := by
  simp only [dual,rotate,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Fintype E] [DecidableEq A] in
theorem env_rotate {U : Matrix B B ℂ} (h : U*Uᴴ=1)
    (K : E → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    env (rotate U K) ρ = env K ρ := by
  ext i j
  simp only [env,joint,Matrix.of_apply,Matrix.one_mul,rotate,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Uᴴ]
  simp only [Matrix.mul_assoc,h,Matrix.mul_one]

theorem rotated_near {K : E → Matrix A A ℂ} {δ : ℝ} {U : Matrix A A ℂ}
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (hd : ∀ X, ‖dual K X-Uᴴ*X*U‖ ≤ 2*δ*‖X‖) :
    near (rotate U K) δ := by
  have hU : U ∈ unitary (Matrix A A ℂ) := ⟨hu,hu'⟩
  have hV : Uᴴ ∈ unitary (Matrix A A ℂ) := by
    constructor
    · change (Uᴴ)ᴴ*Uᴴ=1
      rw [conjTranspose_conjTranspose,hu']
    · change Uᴴ*(Uᴴ)ᴴ=1
      rw [conjTranspose_conjTranspose,hu]
  intro X
  rw [dual_rotate]
  have h := hd (U*X*Uᴴ)
  rw [CStarRing.norm_mul_mem_unitary _ hV,CStarRing.norm_mem_unitary_mul _ hU] at h
  have he : Uᴴ*(U*X*Uᴴ)*U=X := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,
      Matrix.mul_one]
  rwa [he] at h

theorem amplification {K : E → Matrix A A ℂ} {δ : ℝ} {U : Matrix A A ℂ}
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hd : diamondAtMost K U δ)
    (R : Type) [Fintype R] [DecidableEq R] : near (amp (rotate U K) R) δ := by
  let W := U ⊗ₖ (1 : Matrix R R ℂ)
  have hW : Wᴴ * W=1 := by
    unfold W
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      hu,Matrix.one_mul,one_kronecker_one]
  have hW' : W * Wᴴ=1 := by
    unfold W
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      hu',Matrix.one_mul,one_kronecker_one]
  have he : amp (rotate U K) R = rotate W (amp K R) := by
    funext i
    simp [amp,rotate,W,conjTranspose_kronecker,← mul_kronecker_mul]
  rw [he]
  exact rotated_near hW hW' (hd.2 R)

theorem projector_test [Nonempty A] {K : E → Matrix A A ℂ} {δ : ℝ}
    (htp : ∑ e, (K e)ᴴ*K e=1) (hd : near K δ)
    {P : Matrix A A ℂ} (hp : P.PosSemidef) (ht : P.trace=1) (hs : P*P=P) :
    1-δ ≤ ‖recv K P‖ := by
  let W := (2:ℂ) • P - 1
  have hw : W.IsHermitian := (hp.1.smul (by simp [IsSelfAdjoint])).sub Matrix.isHermitian_one
  have hh : W*W=1 := by
    unfold W
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,hs]
    simp only [two_smul]
    abel
  have hn : ‖W‖=1 :=
    CStarRing.norm_of_mem_unitary (show W ∈ unitary (Matrix A A ℂ) from
      ⟨by change Wᴴ*W=1; rw [hw.eq,hh],by change W*Wᴴ=1; rw [hw.eq,hh]⟩)
  have h := (expectation_abs hp ht ((dual_self K hw).sub hw)).trans (hd W)
  rw [hn,mul_one,Matrix.trace_mul_comm,Matrix.sub_mul,trace_sub,← trace_dual] at h
  have hh' := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h)
  have hu := (Complex.re_le_norm _).trans (expectation_abs hp ht (recv_pos K hp).1)
  simp only [W,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,hs,trace_sub,trace_smul,
    recv_trace htp,ht,smul_eq_mul,Complex.sub_re,Complex.mul_re] at hh'
  norm_num at hh'
  linarith

omit [DecidableEq A] [DecidableEq B] in
theorem column_proj (T : Matrix A B ℂ) (ht : (T*Tᴴ).trace=1) :
    column T * (column T)ᴴ * (column T * (column T)ᴴ) = column T * (column T)ᴴ := by
  have h : (column T)ᴴ * column T = 1 := by
    have he : ((column T)ᴴ * column T).trace=1 := by
      rw [Matrix.trace_mul_comm,column_trace,ht]
    ext i j
    cases i
    cases j
    simpa [Matrix.trace,Matrix.diag] using he
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (column T)ᴴ,h,Matrix.one_mul]

end UnitaryCapacity.Distance
