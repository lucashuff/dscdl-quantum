module

public import UnitaryCapacity.TraceNorm
public import UnitaryCapacity.Interior

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Uniform reference bounds for a macroscopic parity distortion.
The trace norm remains one even when the entropy deficit is tiny. -/
namespace UnitaryCapacity.UniformGap
open Operators Spectral Stationary Interior TraceNorm Optimization
open scoped ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

theorem upper {X : Matrix A A ℂ} (hp : X.PosSemidef) (ht : X.trace=1) :
    rel X (uniform A) ≤ (Fintype.card A:ℝ)*hsSq X-1 := by
  let d := (Fintype.card A:ℝ)
  let p := hp.1.eigenvalues
  have hd : 0 < d := by unfold d;positivity
  have hs : ∑ i,p i=1 := by rw [show p=hp.1.eigenvalues from rfl,← spectrum_sum,ht,Complex.one_re]
  have hi (i) : p i*(Real.log (p i)+Real.log d) ≤ d*(p i)^2-p i := by
    have hu := Quadratic.upper_scalar (show 0 ≤ p i from hp.eigenvalues_nonneg i)
      (inv_pos.mpr hd) (inv_inv d).le
    have he : p i-d⁻¹+d*(p i-d⁻¹)^2=d*(p i)^2-p i := by field_simp;ring
    rwa [he,Real.log_inv,sub_neg_eq_add] at hu
  have h := Finset.sum_le_sum (s := univ) (fun i _ => hi i)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul,
    Finset.sum_sub_distrib,← Finset.mul_sum] at h
  rw [rel_uniform ht,entropy_eigen hp.1,eigen_sq hp.1,sub_neg_eq_add,add_comm]
  exact h

omit [Nonempty A] in
theorem energy {G : Matrix A A ℂ} (hg : G.IsHermitian) (hz : G.trace=0)
    (hi : G*G=1) (r : ℝ) :
    hsSq (1+(r:ℂ) • G)=(Fintype.card A:ℝ)*(1+r^2) := by
  rw [hsSq,conjTranspose_add,conjTranspose_one,conjTranspose_smul,hg.eq,
    Complex.star_def,Complex.conj_ofReal,Matrix.add_mul,Matrix.one_mul,
    Matrix.mul_add,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,hi]
  simp only [trace_add,trace_smul,trace_one,hz,smul_eq_mul,mul_zero,add_zero,zero_add,
    Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,Complex.natCast_im]
  ring

theorem bound {G X : Matrix A A ℂ} (hg : G.IsHermitian) (hz : G.trace=0)
    (hi : G*G=1) (r : ℝ) (hp : X.PosSemidef) (ht : X.trace=1)
    (hx : X=(((Fintype.card A:ℝ)⁻¹:ℝ):ℂ) • (1+(r:ℂ) • G)) :
    rel X (uniform A) ≤ r^2 := by
  refine (upper hp ht).trans_eq ?_
  rw [hx,hsSq_scale,energy hg hz hi]
  have hd : 0 < (Fintype.card A:ℝ) := by positivity
  field_simp
  ring

theorem parity {G : Matrix A A ℂ} (hg : G.IsHermitian) (hz : G.trace=0)
    (hi : G*G=1) :
    let X := (((Fintype.card A:ℝ)⁻¹:ℝ):ℂ) • (1+G)
    X.PosSemidef ∧ X.trace=1 ∧ traceNorm (X-uniform A)=1 := by
  let b := (Fintype.card A:ℝ)⁻¹
  have hb : 0 ≤ b := by unfold b;positivity
  have h (x : ℝ) (h : 0 ≤ x) : (0:ℂ) ≤ (x:ℂ) := Complex.nonneg_iff.mpr ⟨h,rfl⟩
  have hp : (1+G).PosSemidef := by
    have he : (1+G)=(2:ℂ)⁻¹ • ((1+G)ᴴ*(1+G)) := by
      rw [conjTranspose_add,conjTranspose_one,hg.eq,Matrix.add_mul,
        Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,hi,add_comm G 1,
        ← two_smul ℂ (1+G),smul_smul]
      norm_num
    rw [he]
    exact (posSemidef_conjTranspose_mul_self _).smul (inv_nonneg.mpr (by norm_num : (0:ℂ) ≤ 2))
  intro X
  refine ⟨hp.smul (h b hb),?_,?_⟩
  · simp [X,hz,smul_eq_mul,Fintype.card_ne_zero]
  have hs : X-uniform A=(b:ℂ) • G := by unfold X uniform b;rw [smul_add,add_sub_cancel_left]
  have hs' : cfc Real.sqrt ((X-uniform A)ᴴ*(X-uniform A))=uniform A := by
    rw [hs,conjTranspose_smul,hg.eq,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,Matrix.mul_smul,hi,smul_smul,← Complex.ofReal_mul,
      scalar_const,fc_diagonal,uniform,scalar_const]
    congr 1
    funext i
    exact Real.sqrt_mul_self hb
  rw [traceNorm,hs',uniform_mem.2,Complex.one_re]

end UnitaryCapacity.UniformGap

