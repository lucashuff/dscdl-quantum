module

public import UnitaryCapacity.Diamond
public import UnitaryCapacity.Primal
public import UnitaryCapacity.GenerationCapacity

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Formulation of the norm hypothesis at the actual half
diamond distance, with both state preparation and transmission. -/
namespace UnitaryCapacity.DiamondResult
open Operators Channel Distance Spectral Stationary Transport Coding
open Additivity Operational Choi TraceNorm Diamond GenerationCapacity
open Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]

def conjugate (U : Matrix A A ℂ) := recvL (fun _ : Unit => U)
def halfDistance (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) (U : Matrix A A ℂ) :=
  diamondNorm (Φ-conjugate U)/2

omit [DecidableEq A] in
theorem action (U X : Matrix A A ℂ) : conjugate U X=U*X*Uᴴ := by
  change recv (fun _ : Unit => U) X=_
  simp [recv]

theorem bounds {K : E → Matrix A A ℂ} {U : Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (hu : Uᴴ*U=1) :
    0 ≤ halfDistance (recvL K) U ∧ halfDistance (recvL K) U ≤ 1 := by
  have hU : ∑ _ : Unit,Uᴴ*U=1 := by simpa using hu
  obtain ⟨hl,hr⟩ := range_bound (L := fun _ : Unit => U) ht hU
  unfold halfDistance conjugate
  constructor <;> linarith

theorem exact_test {K : E → Matrix A A ℂ} {U : Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (hu : Uᴴ*U=1) {δ : ℝ} (hδ : 0 ≤ δ) :
    halfDistance (recvL K) U ≤ δ ↔ diamondAtMost K U δ := by
  have hU : ∑ _ : Unit,Uᴴ*U=1 := by simpa using hu
  rw [halfDistance,conjugate,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm δ,
    least (L := fun _ : Unit => U) ht hU (by positivity),Primal.distance hδ]
  have he (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ) :
      amplify (recvL (fun _ : Unit => U)) R X =
        (U ⊗ₖ (1 : Matrix R R ℂ))*X*(U ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
    simp [amplified,recv,Exchange.amp]
  simp only [Diamond.linear,he]

theorem unitary {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ} {U : Matrix A A ℂ}
    (hd : 2 ≤ Fintype.card A)
    (hcp : ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ),
      X.PosSemidef → (amplify Φ R X).PosSemidef)
    (ht : ∀ X,(Φ X).trace=X.trace)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (hb : halfDistance Φ U ≤ 1/(10^10*(Fintype.card A:ℝ)^14)) :
    ∃ K : A × A → Matrix A A ℂ,Φ=recvL K ∧ (∑ e,(K e)ᴴ*K e=1) ∧
      capacity K=Q₁ K ∧ generationCapacity K=Q₁ K ∧
      (∀ R : ℝ,achievable K R ↔ 0 ≤ R ∧ R ≤ Q₁ K) ∧
      (∀ R : ℝ,achievableRate K R ↔ 0 ≤ R ∧ R ≤ Q₁ K) ∧
      (∀ n : ℕ,Q₁ (power K n)=n*Q₁ K) ∧
      ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
        ∀ k : ℕ,0 < k → (n:ℝ)*(Q₁ K+g) ≤ Real.log k →
        (∀ u : ℝ,feasible (power K n) k u → u ≤ Real.exp (-((n:ℝ)*c))) ∧
        ∀ (G : Type) [Fintype G] (D : G → Matrix (Fin k) (Fin n → A) ℂ),
        (∑ j,(D j)ᴴ*D j=1) →
        ∀ X : Matrix ((Fin n → A) × Fin k) ((Fin n → A) × Fin k) ℂ,
          X.PosSemidef → X.trace=1 →
          (bell (Fin k)*recv (Exchange.amp D (Fin k))
            (recv (Exchange.amp (power K n) (Fin k)) X)).trace.re ≤
            Real.exp (-((n:ℝ)*c)) := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨K,rfl,hK⟩ := Choi.kraus.mp ⟨hcp,ht⟩
  have hδ := (bounds hK hu).1
  have hn := (exact_test hK hu hδ).mp le_rfl
  obtain ⟨hQ,hR,hP,_⟩ := Capacity.unitary hd hK hu hu' hδ hb hn
  refine ⟨K,rfl,hK,hQ,(equal hK).trans hQ,hR,fun R => (rates hK R).trans (hR R),hP,
    fun g hg => ?_⟩
  obtain ⟨c,hc,he⟩ := Generation.exponential hK _
    (BallConverse.exponential hd hK hu hu' hδ hb hn g hg)
  refine ⟨c,hc,he.mono ?_⟩
  intro n h k hk hr
  refine ⟨fun u hf => ?_,h k hk hr⟩
  obtain ⟨a,D,X,hD,hX,htr,hf'⟩ := from_encoder hk hf
  exact hf'.trans (h k hk hr (Fin a) D hD X hX htr)

end UnitaryCapacity.DiamondResult

