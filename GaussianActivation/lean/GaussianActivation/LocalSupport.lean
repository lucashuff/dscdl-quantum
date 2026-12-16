module

public import GaussianActivation.StateSimulator

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Boson.PositiveKernel
variable {X : System}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Commutes (U : Regular X H) (Q : H →L[ℂ] H) : Prop :=
  ∀ x a, Q (U.W x a) = U.W x (Q a)

/-- Projection onto the unused part of the sender's cyclic space.
The last clause is uniqueness of all compressed matrix elements
from the mixed Weyl coefficients. -/
structure Support (U : Regular X H) (v : H) where
  unused : H →L[ℂ] H
  local_op : Commutes U unused
  zero : unused v = 0
  square : ∀ a, ⟪a,unused a⟫_ℂ = ⟪unused a,unused a⟫_ℂ
  kept : ∀ w, unused (w - unused w) = 0
  unique : ∀ (P Q : H →L[ℂ] H), Commutes U P → Commutes U Q →
    (∀ x, ⟪v,U.W x (P v)⟫_ℂ = ⟪v,U.W x (Q v)⟫_ℂ) →
    ∀ a b, unused a = 0 → unused b = 0 → ⟪a,P b⟫_ℂ = ⟪a,Q b⟫_ℂ

variable [CompleteSpace H] {U : Regular X H} {v : H} {f : X.V → ℂ}

theorem Purifies.support (h : Purifies U v f) (hx : Law X) : Nonempty (Support U v) := by
  have hf : Normal X (fun _ _ : Unit => f) := (h.state hx).1
  let : Fact (PositiveKernel (gram X f)) := ⟨hf.positiveKernel⟩
  obtain ⟨S,hs⟩ := hf.translation hx
  obtain ⟨T,ht,hw⟩ := h.embed hx S hs
  have hr (i : Unit) (x : X.V) : T (ray (gram X f) (i,x)) = U.W x v := by
    cases i
    rw [← hs () x,hw,ht]
  refine ⟨outside T,?_,?_,fun a => outside_inner T a a,?_,?_⟩
  · intro x a
    rw [outside_apply,outside_apply,adjoint_intertwine T hx hw,hw,map_sub]
  · rw [← ht,outside_apply,retract_apply,sub_self]
  · intro w
    rw [outside_apply T w,sub_sub_cancel,outside_apply,retract_apply,sub_self]
  intro P Q hp hq he a b ha hb
  have hk (y z : X.V) : ⟪U.W y v,P (U.W z v)⟫_ℂ = ⟪U.W y v,Q (U.W z v)⟫_ℂ := by
    rw [hp,hq,U.pairing hx,U.pairing hx,he]
  have hx' (y : X.V) (w : Hilbert (gram X f)) :
      ⟪U.W y v,P (T w)⟫_ℂ = ⟪U.W y v,Q (T w)⟫_ℂ := by
    refine by_rays (p := fun u => ⟪U.W y v,P (T u)⟫_ℂ = ⟪U.W y v,Q (T u)⟫_ℂ)
      (isClosed_eq (continuous_const.inner (P.continuous.comp T.continuous))
        (continuous_const.inner (Q.continuous.comp T.continuous))) (by simp) ?_ ?_ ?_ w
    · intro r s hr' hs'
      rw [map_add,map_add,map_add,inner_add_right,inner_add_right,hr',hs']
    · intro c r hr'
      rw [map_smul,map_smul,map_smul,inner_smul_right,inner_smul_right,hr']
    rintro ⟨i,z⟩
    rw [hr,hk]
  have ht' (u : H) (hu : outside T u = 0) : T (retract T u) = u :=
    (sub_eq_zero.mp hu).symm
  have hv (w : Hilbert (gram X f)) : ⟪T w,P b⟫_ℂ = ⟪T w,Q b⟫_ℂ := by
    refine by_rays (p := fun u => ⟪T u,P b⟫_ℂ = ⟪T u,Q b⟫_ℂ)
      (isClosed_eq (T.continuous.inner continuous_const) (T.continuous.inner continuous_const))
      (by simp) ?_ ?_ ?_ w
    · intro r s hr' hs'
      rw [map_add,inner_add_left,inner_add_left,hr',hs']
    · intro c r hr'
      rw [map_smul,inner_smul_left,inner_smul_left,hr']
    rintro ⟨i,y⟩
    rw [hr,← ht' b hb,hx']
  rw [← ht' a ha,hv]

end GaussianActivation.OneWay
end
