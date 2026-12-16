module

public import GaussianActivation.Marginals

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open ContinuousLinearMap
open scoped InnerProductSpace

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {Y Z : System}

/-- A channel in the Heisenberg picture taking values in the commutant
of the receiver. In a tensor realization it acts on the environment alone. -/
structure Simulator (R : Regular Y H) (Z : System) where
  obs : Z.V → H →L[ℂ] H
  unital : ∀ v, obs 0 v = v
  cp : ∀ {L : Type} (v : L → H), Normal Z (fun i j z => ⟪v i,obs z (v j)⟫_ℂ)
  commutes : ∀ y z v, obs z (R.W y v) = R.W y (obs z v)

lemma ip_ext {a b : H} (he : ∀ x : H, ⟪x,a⟫_ℂ = ⟪x,b⟫_ℂ) : a = b := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right,he,sub_self]

variable [CompleteSpace H] [CompleteSpace K] (T : H →ₗᵢ[ℂ] K)

abbrev retract := adjoint T.toContinuousLinearMap

lemma inner_retract (v : H) (w : K) : ⟪v,retract T w⟫_ℂ = ⟪T v,w⟫_ℂ :=
  adjoint_inner_right _ _ _

lemma retract_apply (v : H) : retract T (T v) = v := by
  apply ip_ext
  intro w
  rw [inner_retract,T.inner_map_map]

lemma adjoint_intertwine {R : Regular Y H} {S : Regular Y K} (hy : Law Y)
    (ht : ∀ y v, T (R.W y v) = S.W y (T v)) (y : Y.V) (v : K) :
    retract T (S.W y v) = R.W y (retract T v) := by
  apply ip_ext
  intro w
  have h (a : H) :
      ⟪R.W y a,retract T (S.W y v)⟫_ℂ = ⟪R.W y a,R.W y (retract T v)⟫_ℂ := by
    rw [inner_retract,ht,LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,inner_retract]
  simpa only [R.inverse hy] using h (R.W (-y) w)

def compressTwin {R : Regular Y H} (W : Regular (Y.prod Z) K)
    (hy : Law Y) (hz : Law Z) (ht : ∀ y v, T (R.W y v) = W.left.W y (T v)) :
    Simulator R Z where
  obs z := (retract T).comp ((W.right.W z).toContinuousLinearMap.comp T.toContinuousLinearMap)
  unital v := by
    change retract T (W.right.W 0 (T v)) = _
    rw [W.right.zero,retract_apply]
  cp {L} v := by
    change Normal Z (fun i j z => ⟪v i,retract T (W.right.W z (T (v j)))⟫_ℂ)
    simp_rw [inner_retract]
    exact W.right.normal hz (fun i => T (v i))
  commutes y z v := by
    change retract T (W.right.W z (T (R.W y v))) = R.W y (retract T (W.right.W z (T v)))
    rw [ht,W.commute hy hz,adjoint_intertwine T hy ht]

theorem compressTwin_eval {R : Regular Y H} (W : Regular (Y.prod Z) K)
    (hy : Law Y) (hz : Law Z) (ht : ∀ y v, T (R.W y v) = W.left.W y (T v)) (u v : H) (z : Z.V) :
    ⟪u,(compressTwin T W hy hz ht).obs z v⟫_ℂ = ⟪T u,W.right.W z (T v)⟫_ℂ :=
  inner_retract T u (W.right.W z (T v))

end GaussianActivation.Boson
end
