module

public import GaussianActivation.StatePowers

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Boson.PositiveKernel
variable {X Z : System}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A unit vector in a representation of the whole physical system.
No minimality assumption is imposed on the multiplicity space. -/
structure Purifies (R : Regular X H) (v : H) (f : X.V → ℂ) : Prop where
  unit : ‖v‖ = 1
  coeff : ∀ x, ⟪v,R.W x v⟫_ℂ = f x

theorem State.purifies {f : X.V → ℂ} (h : State X f) (hx : Law X) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (R : Regular X H) (v : H), Purifies R v f := by
  obtain ⟨H,_,_,_,R,v,he⟩ := Normal.represent h.1 hx
  refine ⟨H,inferInstance,inferInstance,inferInstance,R,v (),?_,he () ()⟩
  have h0 := he () () 0
  rw [R.zero] at h0
  exact ip_norm (h0.trans h.2)

variable {R : Regular X H} {v : H} {f : X.V → ℂ}

omit [CompleteSpace H] in
theorem Purifies.state (h : Purifies R v f) (hx : Law X) : State X f := by
  constructor
  · have hn := R.normal hx (fun _ : Unit => v)
    simpa only [h.coeff,PositiveState] using hn
  rw [← h.coeff,R.zero,ip_square,h.unit]
  norm_num

abbrev gram (X : System) (f : X.V → ℂ) :=
  characteristicKernel X (fun _ _ : Unit => f)

variable [Fact (PositiveKernel (gram X f))]

/-- Embed the cyclic representation in the given purification. The same
construction applies to any purification of the joint extension. -/
theorem Purifies.embed (h : Purifies R v f) (hx : Law X)
    (S : Regular X (Hilbert (gram X f)))
    (hs : ∀ i y, S.W y (ray (gram X f) (i,0)) = ray (gram X f) (i,y)) :
    ∃ T : Hilbert (gram X f) →ₗᵢ[ℂ] H,
      T (ray (gram X f) ((),0)) = v ∧ ∀ x w, T (S.W x w) = R.W x (T w) := by
  have he (a b : Unit × X.V) : ⟪R.W a.2 v,R.W b.2 v⟫_ℂ = gram X f a b := by
    rw [R.pairing hx,h.coeff]
    rfl
  obtain ⟨T,hT⟩ := PositiveKernel.isometry (g := gram X f) (fun a => R.W a.2 v) he
  refine ⟨T,(hT ((),0)).trans (R.zero _),?_⟩
  intro x
  refine by_rays (p := fun w => T (S.W x w) = R.W x (T w))
    (isClosed_eq (T.continuous.comp (S.W x).continuous)
      ((R.W x).continuous.comp T.continuous)) (by simp) ?_ ?_ ?_
  · intro a b ha hb
    rw [map_add,map_add,map_add,map_add,ha,hb]
  · intro c a ha
    rw [map_smul,map_smul,map_smul,map_smul,ha]
  rintro ⟨i,y⟩
  rw [← hs i y,S.mul,map_smul,hs,hs,hT,hT,R.mul]

/-- Projection onto the unused part of a purification. -/
def outside (T : H →ₗᵢ[ℂ] K) : K →L[ℂ] K :=
  ContinuousLinearMap.id ℂ K - T.toContinuousLinearMap.comp (retract T)

lemma outside_apply (T : H →ₗᵢ[ℂ] K) (w : K) : outside T w = w - T (retract T w) := rfl

lemma outside_inner (T : H →ₗᵢ[ℂ] K) (a b : K) :
    ⟪a,outside T b⟫_ℂ = ⟪outside T a,outside T b⟫_ℂ := by
  conv_rhs => rw [outside_apply,inner_sub_left,← inner_retract,outside_apply,map_sub,retract_apply,
    sub_self,inner_zero_right,sub_zero]
  rfl

end GaussianActivation.OneWay
end
