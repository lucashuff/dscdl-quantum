module

public import UnitaryCapacity.PrivateComparison
public import UnitaryCapacity.SingleTensor
public import UnitaryCapacity.Regroup

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A single negative coherent-information input as a witness for
a strict one-use private-information gain at a faithful reference. -/
namespace UnitaryCapacity.SinglePrivate
open Operators Channel Stationary Spectral Ensemble UnitaryCapacity.Complement Regularized
open scoped ComplexOrder

variable {A E : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype E] [DecidableEq E] [Nonempty E] {K : E → Matrix A A ℂ}

theorem gap (h : ∑ e,(K e)ᴴ*K e=1)
    {θ ξ : Matrix A A ℂ} (hθ : θ.PosDef) (hs : θ.trace=1)
    (hx : ξ.PosSemidef) (ht : ξ.trace=1) (hv : coherent K ξ < 0) :
    coherent K θ < privateRate K ∧
    ∃ (p : Option A → ℝ) (ρ : Option A → Matrix A A ℂ),
      (∀ i,0 ≤ p i) ∧ (∑ i,p i)=1 ∧ (∀ i,(ρ i).PosSemidef) ∧
      (∀ i,(ρ i).trace=1) ∧ avg ρ p=θ ∧ coherent K θ < information K p ρ := by
  refine ⟨?_,advantage hθ hs hx ht hv⟩
  let one (X : Matrix A A ℂ) :=
    tensor (S := Fin 1) (A := fun _ => A) (B := fun _ => A) (fun _ => X)
  have he (X : Matrix A A ℂ) (hp : X.PosSemidef) (hn : X.trace=1) :
      coherent (block K 1) (one X)=coherent K X := by
    have hh := SingleTensor.coherent_product (S := Fin 1) (A := fun _ => A)
      (E := fun _ => E) (K := fun _ => K) (X := fun _ => X)
      (fun _ => h) (fun _ => hp) (fun _ => hn)
    simpa [one,block] using hh
  have hg := PrivateComparison.gap h (n := 1) (by decide) (θ := one θ) (ξ := one ξ)
    (Regroup.positive (fun _ => hθ))
    (by unfold one;rw [tensor_trace];simp [hs])
    (tensor_psd (fun _ => hx)) (by unfold one;rw [tensor_trace];simp [ht])
    ((he ξ hx ht).trans_lt hv)
  simpa only [he θ hθ.posSemidef hs,Nat.cast_one,div_one] using hg

end UnitaryCapacity.SinglePrivate

