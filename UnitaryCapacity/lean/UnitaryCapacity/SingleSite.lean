module

public import UnitaryCapacity.LocalProducts
public import UnitaryCapacity.SingleTensor

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Recovering the original site, including uniqueness, and all
tensor powers from the finite comparison. -/
namespace UnitaryCapacity.SingleSite
open Operators Channel Context Expect Site Stationary Spectral Products Transport
open Additivity
open scoped ComplexOrder
attribute [local instance] Witness.finF Witness.decF

variable {A E : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype E] [DecidableEq E] {K : E → Matrix A A ℂ} {h : ℝ}

def lift (ρ : Matrix A A ℂ) :=
  tensor (S := Fin 1) (A := fun _ => A) (B := fun _ => A) (fun _ => ρ)

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem lift_eq {X Y : Matrix A A ℂ} (he : lift X=lift Y) : X=Y := by
  ext i j
  have hh := congrArg (fun M => M (fun _ => i) (fun _ => j)) he
  simpa [lift,tensor] using hh

theorem strict (W : Witness K h) {ρ : Matrix A A ℂ} (hp : ρ.PosSemidef)
    (ht : ρ.trace=1) (hne : ρ ≠ W.θ) : coherent K ρ < h := by
  have hm := (LocalProducts.optimal (S := Fin 1) (A := fun _ => A)
    (E := fun _ => E) (K := fun _ => K) (h := fun _ => h) (fun _ => W)).2.2.2
  have hl : (lift ρ).PosSemidef := tensor_psd (fun _ => hp)
  have ht' : (lift ρ).trace=1 := by rw [lift,tensor_trace];simp [ht]
  have H := hm (lift ρ) hl ht' (fun he => hne (lift_eq he))
  have hc := SingleTensor.coherent_product (S := Fin 1) (A := fun _ => A)
    (E := fun _ => E) (K := fun _ => K) (X := fun _ => ρ) (fun _ => W.tpK)
    (fun _ => hp) (fun _ => ht)
  unfold lift at H
  rw [hc] at H
  simpa using H

theorem optimized (W : Witness K h) :
    Q₁ K=h ∧ coherent K W.θ=h ∧
    ∀ ρ : Matrix A A ℂ,ρ.PosSemidef → ρ.trace=1 → coherent K ρ=h → ρ=W.θ := by
  have he : coherent K W.θ=h :=
    (aligned W.left W.right W.aligned W.faithful.posSemidef).trans W.at_ref
  refine ⟨Eq.trans (Transport.value W.faithful.posSemidef W.normalized ?_) he,he,?_⟩
  · intro ρ hp ht
    by_cases hh : ρ=W.θ
    · rw [hh]
    exact (strict W hp ht hh).le.trans_eq he.symm
  · intro ρ hp ht hh
    by_contra hne
    exact (strict W hp ht hne).ne hh

theorem powers (W : Witness K h) (n : ℕ) :
    Q₁ (power K n)=n*h ∧
    (∀ ρ : Matrix (Fin n → A) (Fin n → A) ℂ,ρ.PosSemidef → ρ.trace=1 →
      coherent (power K n) ρ ≤ n*h) ∧
    ∃! ρ : Matrix (Fin n → A) (Fin n → A) ℂ,ρ.PosSemidef ∧ ρ.trace=1 ∧
      coherent (power K n) ρ=Q₁ (power K n) := by
  have he := LocalProducts.optimized (S := Fin n) (A := fun _ => A)
    (E := fun _ => E) (K := fun _ => K) (h := fun _ => h) (fun _ => W)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact he

end UnitaryCapacity.SingleSite

