module

public import UnitaryCapacity.FiniteDiamond
public import UnitaryCapacity.DiamondResult

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Finite types for the distance test. The Bell state is normalized,
so the sufficient Choi threshold pays one factor of the dimension. -/
namespace UnitaryCapacity.FiniteTest
open Operators Spectral Channel Choi TraceNorm Exchange Diamond DiamondResult
open Transport Coding Operational GenerationCapacity Stationary Additivity
open scoped ComplexOrder
open Filter Topology

variable {A : Type} [Fintype A] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ} {U : Matrix A A ℂ}

theorem exact_test {r : ℝ} (hr : 0 ≤ r) :
    halfDistance Φ U ≤ r ↔
      ∀ X : Matrix (A × A) (A × A) ℂ,
        let W := U ⊗ₖ (1 : Matrix A A ℂ)
        traceNorm (amplify Φ A X-W*X*Wᴴ) ≤ 2*r*traceNorm X := by
  rw [halfDistance,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm r,
    FiniteDiamond.fixed _ (by positivity)]
  simp [Diamond.linear,conjugate,Choi.amplified,recv,Exchange.amp]

theorem normalized (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) :
    amplify Φ A (bell A) = (((Fintype.card A:ℝ)⁻¹:ℝ):ℂ) • choi Φ := by
  have he : column (vector A)=((Real.sqrt (Fintype.card A:ℝ):ℂ))⁻¹ •
      column (1 : Matrix A A ℂ) := by ext; rfl
  have hs : (Real.sqrt (Fintype.card A:ℝ):ℂ)^2=Fintype.card A := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  rw [bell,he,conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,inv_pow,hs,scales,Choi.test,
    Complex.ofReal_inv,Complex.ofReal_natCast]

theorem bell_bounds [Nonempty A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) (U : Matrix A A ℂ) :
    let m := traceNorm (amplify Φ A (bell A)-amplify (conjugate U) A (bell A))/2
    m ≤ halfDistance Φ U ∧ halfDistance Φ U ≤ (Fintype.card A:ℝ)*m := by
  dsimp only [halfDistance]
  rw [← Diamond.linear,normalized,scale (by positivity : 0 ≤ (Fintype.card A:ℝ)⁻¹)]
  obtain ⟨hl,hu⟩ := FiniteDiamond.sandwich (Φ-conjugate U)
  have hd : 0 < (Fintype.card A:ℝ) := by positivity
  constructor
  · exact div_le_div_of_nonneg_right ((inv_mul_le_iff₀ hd).mpr hl) (by norm_num)
  rw [← mul_div_assoc,mul_inv_cancel_left₀ hd.ne']
  exact div_le_div_of_nonneg_right hu (by norm_num)

theorem sufficient (hd : 2 ≤ Fintype.card A) (hcp : (choi Φ).PosSemidef)
    (ht : ∀ X,(Φ X).trace=X.trace) (hu : Uᴴ*U=1) (hv : U*Uᴴ=1)
    (h : traceNorm (amplify Φ A (bell A)-amplify (conjugate U) A (bell A))/2 ≤
      1/(10^10*(Fintype.card A:ℝ)^15)) :
    ∃ K : A × A → Matrix A A ℂ, Φ=recvL K ∧ (∑ i,(K i)ᴴ*K i=1) ∧
      capacity K=Q₁ K ∧ generationCapacity K=Q₁ K ∧
      (∀ n : ℕ,Q₁ (power K n)=n*Q₁ K) ∧
      ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
        ∀ k : ℕ,0 < k → (n:ℝ)*(Q₁ K+g) ≤ Real.log k →
        ∀ f : ℝ,feasible (power K n) k f → f ≤ Real.exp (-((n:ℝ)*c)) := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hb : halfDistance Φ U ≤ 1/(10^10*(Fintype.card A:ℝ)^14) := by
    refine (bell_bounds Φ U).2.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
    have hd' : 0 < (Fintype.card A:ℝ) := by positivity
    field_simp
    exact le_rfl
  obtain ⟨K,hK,hK',hc,hg,_,_,hp,he⟩ :=
    DiamondResult.unitary hd (Choi.cp_iff.mpr hcp) ht hu hv hb
  refine ⟨K,hK,hK',hc,hg,hp,fun g hg => ?_⟩
  obtain ⟨c,hc',he'⟩ := he g hg
  exact ⟨c,hc',he'.mono fun n h' k hk hr => (h' k hk hr).1⟩

end UnitaryCapacity.FiniteTest
