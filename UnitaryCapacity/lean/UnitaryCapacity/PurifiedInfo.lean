module

public import UnitaryCapacity.Choi
public import UnitaryCapacity.Transport
public import UnitaryCapacity.Polar

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Coherent information calculated using one copy of the input as
purifying reference.  The formula uses only the channel as a linear
map on matrices. -/
namespace UnitaryCapacity.PurifiedInfo
open Operators Channel Stationary Choi Spectral Optimization Exchange Transport
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]

def information (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix A A ℂ) :=
  let T := column (cfc Real.sqrt X)
  entropy (Φ X) - entropy (amplify Φ A (T*Tᴴ))

def optimum (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :=
  sSup (information Φ '' states A)

theorem purifies {X : Matrix A A ℂ} (hx : X.PosSemidef) (ht : X.trace=1) :
    let W := column (cfc Real.sqrt X) * (column (cfc Real.sqrt X))ᴴ
    W.PosSemidef ∧ W.trace=1 ∧ ∀ i j, (∑ a,W (i,a) (j,a))=X i j := by
  intro W
  obtain ⟨hp,hs⟩ := Polar.root_props hx
  have he : cfc Real.sqrt X*(cfc Real.sqrt X)ᴴ=X := by rw [hp.1.eq,hs]
  have hh (i j) : (∑ a,W (i,a) (j,a))=X i j := by
    refine Eq.trans ?_ (congrArg (fun M => M i j) he)
    simp [W,column,Matrix.mul_apply]
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose _,?_,hh⟩
  rw [Matrix.trace,Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,hh]
  exact ht

theorem evaluate (K : E → Matrix B A ℂ) {X : Matrix A A ℂ} (hx : X.PosSemidef) :
    information (recvL K) X = coherent K X := by
  obtain ⟨hp,hs⟩ := Polar.root_props hx
  dsimp only [information]
  rw [amplified,exchange_entropy,hp.1.eq,hs]
  rfl

theorem identify (K : E → Matrix B A ℂ) :
    optimum (recvL K) = Q₁ K := by
  unfold optimum Q₁
  exact congrArg sSup (Set.EqOn.image_eq fun _ h => evaluate K h.1)

theorem attained [Nonempty A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hc : (choi Φ).PosSemidef) (ht : ∀ X,(Φ X).trace=X.trace) :
    IsGreatest (information Φ '' states A) (optimum Φ) := by
  obtain ⟨K,rfl⟩ := represent hc
  rw [identify]
  have he : information (recvL K) '' states A = coherent K '' states A :=
    Set.EqOn.image_eq fun _ h => evaluate K h.1
  rw [he]
  exact maximizing (trace_preserving ht)

end UnitaryCapacity.PurifiedInfo
