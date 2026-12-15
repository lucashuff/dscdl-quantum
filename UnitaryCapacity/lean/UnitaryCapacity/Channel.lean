module

public import UnitaryCapacity.Operators

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A coordinate Stinespring representation. The Kraus family is
trace preserving exactly when the displayed sum of K†K is the identity.
Spectral weights are fourth roots, always with a separate positivity hypothesis. -/
namespace UnitaryCapacity.Channel
open Operators
open scoped ComplexOrder

section One
variable {A B E I : Type*} [Fintype A] [Fintype B] [Fintype E]

def recv (K : E → Matrix B A ℂ) (ρ : Matrix A A ℂ) :=
  ∑ k, K k*ρ*(K k)ᴴ

def joint (K : E → Matrix B A ℂ) (ρ : Matrix A A ℂ) (U : Matrix B B ℂ) :=
  Matrix.of fun k l => (U * (K k*ρ*(K l)ᴴ)).trace

def env [DecidableEq B] (K : E → Matrix B A ℂ) (ρ : Matrix A A ℂ) := joint K ρ 1

def spec [DecidableEq E] (r : E → ℝ) := diagonal (fun k => (r k : ℂ)^4)
def root [DecidableEq E] (r : E → ℝ) := diagonal (fun k => (r k : ℂ)^2)
def filterD [DecidableEq E] (r : E → ℝ) := diagonal (fun k => (r k : ℂ)⁻¹)
def weighted [DecidableEq E] (K : E → Matrix B A ℂ) (r : E → ℝ)
    (ρ : Matrix A A ℂ) (U : Matrix B B ℂ) :=
  filterD r * joint K ρ U * filterD r

theorem recv_pos (K : E → Matrix B A ℂ) {ρ : Matrix A A ℂ} (h : ρ.PosSemidef) :
    (recv K ρ).PosSemidef :=
  posSemidef_sum univ (fun k _ => h.mul_mul_conjTranspose_same (K k))

theorem recv_trace [DecidableEq A] {K : E → Matrix B A ℂ}
    (h : ∑ k, (K k)ᴴ*K k = 1) (ρ : Matrix A A ℂ) :
    (recv K ρ).trace = ρ.trace := by
  unfold recv
  rw [trace_sum]
  simp_rw [Matrix.trace_mul_cycle (K _) ρ _]
  rw [← trace_sum,← Matrix.sum_mul,h, Matrix.one_mul]

theorem joint_trace (K : E → Matrix B A ℂ) (ρ : Matrix A A ℂ) (U : Matrix B B ℂ) :
    (joint K ρ U).trace = (U*recv K ρ).trace := by
  rw [recv,Matrix.mul_sum, trace_sum]
  rfl

omit [Fintype E] in
theorem joint_self (K : E → Matrix B A ℂ) {ρ : Matrix A A ℂ} {U : Matrix B B ℂ}
    (hρ : ρ.IsHermitian) (hu : U.IsHermitian) :
    (joint K ρ U).IsHermitian := by
  ext k l
  simp only [joint, Matrix.conjTranspose_apply,Matrix.of_apply,← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_conjTranspose,hρ.eq,hu.eq]
  rw [Matrix.trace_mul_comm _ U,← Matrix.mul_assoc (K k) ρ]

theorem joint_pos (K : E → Matrix B A ℂ) {ρ : Matrix A A ℂ} {U : Matrix B B ℂ}
    (hρ : ρ.PosSemidef) (hu : U.PosSemidef) :
    (joint K ρ U).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (joint_self K hρ.1 hu.1) fun x => ?_
  let R := ∑ i, (star (x i)) • K i
  have hr := hρ.mul_mul_conjTranspose_same R
  have ht : 0 ≤ (U*(R*ρ*Rᴴ)).trace := by
    rw [← trace_real hu.1 hr.1]
    exact Complex.nonneg_iff.mpr ⟨trace_mul_nonneg hu hr,rfl⟩
  convert ht using 1
  unfold R
  simp only [joint,Matrix.mulVec,dotProduct,Pi.star_apply,Matrix.of_apply,
    Finset.mul_sum,conjTranspose_sum,conjTranspose_smul,star_star,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq E]
omit [Fintype E] in
theorem root_self (r : E → ℝ) : (root r).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst j; simp [root]
  · simp [root,h,Ne.symm h]

omit [Fintype E] in
theorem filter_self (r : E → ℝ) : (filterD r).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst j; simp [filterD]
  · simp [filterD,h,Ne.symm h]

theorem weighted_self (K : E → Matrix B A ℂ) (r : E → ℝ)
    {ρ : Matrix A A ℂ} {U : Matrix B B ℂ} (hρ : ρ.IsHermitian) (hu : U.IsHermitian) :
    (weighted K r ρ U).IsHermitian := by
  unfold weighted Matrix.IsHermitian
  rw [conjTranspose_mul,conjTranspose_mul, (filter_self r).eq,
    (joint_self K hρ hu).eq,Matrix.mul_assoc]

theorem root_sq (r : E → ℝ) : root r*root r = spec r := by
  unfold root spec
  rw [diagonal_mul_diagonal]
  congr 1
  ext
  ring

theorem weighted_entry (K : E → Matrix B A ℂ) (r : E → ℝ)
    (ρ : Matrix A A ℂ) (U : Matrix B B ℂ) (k l : E) :
    weighted K r ρ U k l =
      (r k : ℂ)⁻¹*(U*(K k*ρ*(K l)ᴴ)).trace*(r l : ℂ)⁻¹ := by
  simp [weighted, filterD, joint,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem weighted_ref [DecidableEq B] {K : E → Matrix B A ℂ} {r : E → ℝ}
    (hr : ∀ i, 0 < r i) {θ : Matrix A A ℂ} (he : env K θ = spec r) :
    weighted K r θ 1 = root r := by
  change filterD r * env K θ * filterD r = _
  rw [he, filterD, spec,root,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  ext i
  have hi : (r i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr i).ne'
  field_simp

theorem weighted_trace (K : E → Matrix B A ℂ) {r : E → ℝ} (hr : ∀ i, 0 < r i)
    (ρ : Matrix A A ℂ) (U : Matrix B B ℂ) :
    (root r * weighted K r ρ U).trace = (U * recv K ρ).trace := by
  rw [← joint_trace]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, root, Matrix.diagonal_mul,weighted_entry,joint,Matrix.of_apply]
  have hi : (r i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr i).ne'
  field_simp

theorem weighted_sum [Fintype I] (K : E → Matrix B A ℂ) (r : E → ℝ)
    (ρ : I → Matrix A A ℂ) (U : Matrix B B ℂ) (f : I → ℂ) :
    weighted K r (∑ i, f i • ρ i) U = ∑ i, f i • weighted K r (ρ i) U := by
  ext k l
  simp only [weighted_entry,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_mul,
    Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem weighted_sum_right [Fintype I] (K : E → Matrix B A ℂ) (r : E → ℝ)
    (ρ : Matrix A A ℂ) (U : I → Matrix B B ℂ) (f : I → ℂ) :
    weighted K r ρ (∑ i, f i • U i) = ∑ i, f i • weighted K r ρ (U i) := by
  ext k l
  simp only [weighted_entry,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.smul_mul,trace_sum,trace_smul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem weighted_pos (K : E → Matrix B A ℂ) (r : E → ℝ)
    {ρ : Matrix A A ℂ} {U : Matrix B B ℂ} (hρ : ρ.PosSemidef) (hu : U.PosSemidef) :
    (weighted K r ρ U).PosSemidef := by
  have h := (joint_pos K hρ hu).mul_mul_conjTranspose_same (filterD r)
  rwa [(filter_self r).eq] at h

omit [DecidableEq E] in
theorem env_trace [DecidableEq A] [DecidableEq B] {K : E → Matrix B A ℂ}
    (h : ∑ k, (K k)ᴴ*K k = 1) (ρ : Matrix A A ℂ) :
    (env K ρ).trace = ρ.trace := by
  rw [env,joint_trace,Matrix.one_mul,recv_trace h]

theorem spec_tensor_form (r : E → ℝ) :
    hsSq (root r) = (spec r).trace.re := by
  rw [hsSq, (root_self r).eq,root_sq]

end One

section Product
variable {S : Type*} [Fintype S] [DecidableEq S] {A B E : S → Type*}
    [∀ t, Fintype (A t)] [∀ t, Fintype (B t)] [∀ t, Fintype (E t)]

def prodK (K : ∀ t, E t → Matrix (B t) (A t) ℂ) (k : ∀ t, E t) :=
  tensor (fun t => K t (k t))

def prodR (r : ∀ t, E t → ℝ) (k : ∀ t, E t) := ∏ t, r t (k t)

omit [∀ t, Fintype (A t)] in
theorem prodK_tp [∀ t, DecidableEq (A t)] [DecidableEq (∀ t,A t)]
    {K : ∀ t, E t → Matrix (B t) (A t) ℂ} (htp : ∀ t, ∑ k, (K t k)ᴴ*K t k = 1) :
    ∑ k, (prodK K k)ᴴ * prodK K k = 1 := by
  simp only [prodK,tensor_conj,tensor_mul]
  rw [← tensor_sum (J := E) (fun t k => (K t k)ᴴ*K t k)]
  simp_rw [htp]
  exact tensor_one

omit [∀ t, Fintype (B t)] in
theorem recv_tensor (K : ∀ t, E t → Matrix (B t) (A t) ℂ)
    (ρ : ∀ t, Matrix (A t) (A t) ℂ) :
    recv (prodK K) (tensor ρ) = tensor (fun t => recv (K t) (ρ t)) := by
  simp only [recv,prodK,tensor_conj,tensor_mul]
  exact (tensor_sum (J := E) (fun t k => K t k*ρ t*(K t k)ᴴ)).symm

omit [∀ t, Fintype (E t)] in
theorem joint_tensor (K : ∀ t, E t → Matrix (B t) (A t) ℂ)
    (ρ : ∀ t, Matrix (A t) (A t) ℂ) (U : ∀ t, Matrix (B t) (B t) ℂ) :
    joint (prodK K) (tensor ρ) (tensor U) =
    tensor (fun t => joint (K t) (ρ t) (U t)) := by
  ext k l
  simp only [joint,Matrix.of_apply,prodK,tensor_conj,tensor_mul,tensor_trace]
  rfl

variable [∀ t, DecidableEq (E t)] [DecidableEq (∀ t,E t)]
theorem weighted_tensor (K : ∀ t, E t → Matrix (B t) (A t) ℂ) (r : ∀ t, E t → ℝ)
    (ρ : ∀ t, Matrix (A t) (A t) ℂ) (U : ∀ t, Matrix (B t) (B t) ℂ) :
    weighted (prodK K) (prodR r) (tensor ρ) (tensor U) =
    tensor (fun t => weighted (K t) (r t) (ρ t) (U t)) := by
  ext k l
  rw [weighted_entry]
  change _ = ∏ t, weighted (K t) (r t) (ρ t) (U t) (k t) (l t)
  simp only [weighted_entry, prodR,prodK,tensor_conj,tensor_mul,tensor_trace,
    Complex.ofReal_prod, Finset.prod_mul_distrib,Finset.prod_inv_distrib]

omit [∀ t, DecidableEq (E t)] [DecidableEq (∀ t,E t)] [∀ t,Fintype (E t)] in
theorem env_tensor [∀ t, DecidableEq (B t)] [DecidableEq (∀ t,B t)]
    (K : ∀ t, E t → Matrix (B t) (A t) ℂ) (ρ : ∀ t, Matrix (A t) (A t) ℂ) :
    env (prodK K) (tensor ρ) = tensor (fun t => env (K t) (ρ t)) := by
  have h := joint_tensor K ρ (fun _ => 1)
  rw [tensor_one] at h
  exact h

omit [∀ t,Fintype (E t)] [DecidableEq S] in
theorem spec_tensor (r : ∀ t, E t → ℝ) :
    spec (prodR r) = tensor (fun t => spec (r t)) := by
  simp only [spec, tensor_diag, prodR, Complex.ofReal_prod,Finset.prod_pow]

end Product

end UnitaryCapacity.Channel

