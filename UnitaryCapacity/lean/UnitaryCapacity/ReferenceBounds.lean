module

public import UnitaryCapacity.SingleSite
public import UnitaryCapacity.Interior
public import UnitaryCapacity.Risk
public import UnitaryCapacity.RankTest

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Quantitative site bounds. We derive nonnegativity of the optimal
rate directly from a pure signal, without a coding theorem. -/
namespace UnitaryCapacity.ReferenceBounds
open Operators Channel Spectral Stationary Site Optimization Transport Distance
open scoped ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Witness.finF Witness.decF
variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]
    {K : E → Matrix A A ℂ} {H : ℝ}

theorem rotated {a : ℝ} {X U : Matrix A A ℂ} (hu : Uᴴ*U=1)
    (hh : (a:ℂ) • (1 : Matrix A A ℂ) ≤ X) :
    (a:ℂ) • (1 : Matrix A A ℂ) ≤ Uᴴ*X*U := by
  have h := (Matrix.le_iff.mp hh).conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu] at h
  exact Matrix.le_iff.mpr h

theorem back {a : ℝ} {X U : Matrix A A ℂ} (hu : U*Uᴴ=1)
    (hh : (a:ℂ) • (1 : Matrix A A ℂ) ≤ Uᴴ*X*U) :
    (a:ℂ) • (1 : Matrix A A ℂ) ≤ X := by
  have h := rotated (by rwa [conjTranspose_conjTranspose] : (Uᴴ)ᴴ*Uᴴ=1) hh
  rwa [conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
    Matrix.mul_assoc,hu,Matrix.mul_one] at h

theorem spectrum {a : ℝ} {X U : Matrix A A ℂ} (hu : Uᴴ*U=1)
    {p : A → ℝ} (hy : X=U*diagR p*Uᴴ) (hh : (a:ℂ) • (1 : Matrix A A ℂ) ≤ X) :
    ∀ b,a ≤ p b := by
  have he := rotated hu hh
  rw [hy,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,
    Matrix.mul_one] at he
  intro b
  have hb := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp he).diag_nonneg (i := b))).1
  simpa [diagR] using hb

theorem rank (W : Witness K H) :
    Fintype.card W.F ≤ Fintype.card A^2 :=
  Compression.card_bound (W.diagonal.trans (Risk.spec_diag W.r))
    (fun i => pow_pos (W.weights i) _)

theorem aligned (W : Witness K H) {a : ℝ}
    (hh : (a:ℂ) • (1 : Matrix A A ℂ) ≤ recv K W.θ) :
    (a:ℂ) • (1 : Matrix A A ℂ) ≤ recv W.L W.θ := by
  rw [← W.aligned,recv_rotate]
  exact rotated W.left hh

variable [DecidableEq E]

theorem nonnegative [Nonempty A] (W : Witness K H) : 0 ≤ H := by
  let a := Classical.choice (inferInstance : Nonempty A)
  let v : A → ℂ := Pi.single a 1
  have ht : (vecMulVec v (star v)).trace=1 := by
    simp [v,trace_vecMulVec,dotProduct,Pi.single_apply]
  rw [← (SingleSite.optimized W).1]
  exact (maximizing W.tpK).2
    ⟨_,⟨posSemidef_vecMulVec_self_star v,ht⟩,RankTest.pure K v⟩

theorem binary (W : Witness K H) {U : Matrix A A ℂ} {δ : ℝ}
    (hd : 2 ≤ Fintype.card A) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hδ : 0 ≤ δ)
    (hb : δ ≤ 1/(10^10*(Fintype.card A:ℝ)^14)) (hn : diamondAtMost K U δ)
    {d : ℝ} (hA : (Fintype.card A:ℝ) ≤ d) :
    (((2*d)⁻¹:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ W.θ ∧
      (((2*d)⁻¹:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ recv W.L W.θ := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hm : coherent (rotate U K) (uniform A) ≤ coherent (rotate U K) W.θ := by
    rw [coherent_rotate hu hu' K uniform_mem.1,coherent_rotate hu hu' K W.faithful.posSemidef,
      (SingleSite.optimized W).2.1,← (SingleSite.optimized W).1]
    exact (maximizing W.tpK).2 ⟨_,uniform_mem,rfl⟩
  obtain ⟨hθ,hτ⟩ := Interior.floors (rotate_tp hu' W.tpK) hδ (by exact_mod_cast hd) hb
    (rotated_near hu hu' hn.1) (amplification hu hu' hn A) W.faithful.posSemidef W.normalized hm
  rw [recv_rotate] at hτ
  have he : (2*d)⁻¹ ≤ (2*(Fintype.card A:ℝ))⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hA
      (by norm_num : (0:ℝ) ≤ 2))
  exact ⟨(scalar_mono he).trans hθ,aligned W ((scalar_mono he).trans (back hu' hτ))⟩

end UnitaryCapacity.ReferenceBounds
