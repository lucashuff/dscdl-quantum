module

public import GaussianActivation.SameCode

@[expose] public section
noncomputable section

namespace GaussianActivation.Short
open Module LinearMap

variable {V : Type} [AddCommGroup V] [Module ℝ V] {H : Cross V}

def Symmetric (H : Cross V) : Prop := ∀ u v, H u v = H v u
def Nonnegative (H : Cross V) : Prop := ∀ u, 0 ≤ H u u

lemma null (hs : Symmetric H) (hp : Nonnegative H) {u : V} (h : H u u = 0)
    (x : V) : H x u = 0 := by
  by_contra hn
  let t := (H x x + 1)/(2*H x u)
  have he : 2*t*(H x u) = H x x+1 := by unfold t; field_simp
  have hh := hp (x-t • u)
  simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,h,hs u x] at hh
  linarith only [he,hh]

/-- Short a real semidefinite form along an arbitrary subspace. No
positive-definite regularization is used, even on its kernel. -/
lemma short [FiniteDimensional ℝ V] (hs : Symmetric H) (hp : Nonnegative H)
    (K : Submodule ℝ V) :
    ∃ P : V →ₗ[ℝ] V, (∀ x, x-P x ∈ K) ∧ ∀ x y, y ∈ K → H (P x) y = 0 := by
  let T : V →ₗ[ℝ] Module.Dual ℝ K := K.dualRestrict.comp H
  let L := T.comp K.subtype
  have htl : range T ≤ range L := by
    rintro _ ⟨x,rfl⟩
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := range L),
      LinearMap.dualCoannihilator_range_eq_ker_flip,Submodule.mem_dualAnnihilator]
    intro u hu
    apply null hs hp
    have he := congrArg (fun g : K →ₗ[ℝ] ℝ => g u) (LinearMap.mem_ker.mp hu)
    exact he
  let b := Module.finBasis ℝ V
  have hc (i : Fin (finrank ℝ V)) : ∃ a, L a = T (b i) := htl (mem_range_self T (b i))
  choose a ha' using hc
  let A := b.constr ℝ a
  have ha : L.comp A = T := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply]
    simpa [A] using ha' i
  refine ⟨LinearMap.id - K.subtype.comp A,fun x => ?_,?_⟩
  · simp
  intro x y hy
  have hxy := congrArg (fun M : V →ₗ[ℝ] Module.Dual ℝ K => M x ⟨y,hy⟩) ha
  change H (x-(A x : V)) y = 0
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  exact hxy.symm

end GaussianActivation.Short
end
