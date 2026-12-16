module

public import GaussianActivation.Kinematics

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Matrix
open scoped ComplexOrder
variable {X Y Z T : System}

def orient (X : System) (t : Bool) (x : X.V) := if t then -x else x

/-- A second, commuting output in either the original or opposite CCR.
Negation in the opposite system makes the induced finite marginal
the transpose with respect to the same phase convention. -/
def Twin (N : Wire X Y) (t : Bool) : Prop :=
  ∃ J : Wire X (Y.prod (Y.twist t)), J.Valid ∧
    (∀ y : Y.V, J.gain (y,0) = N.gain y ∧ J.amp (y,0) = N.amp y) ∧
    (∀ y : Y.V, J.gain (0,y) = N.gain (orient Y t y) ∧ J.amp (0,y) = N.amp (orient Y t y))

def shuffle (Y T : System) (t : Bool) :
    ((Y.prod T).prod ((Y.prod T).twist t)).V →
      ((Y.prod (Y.twist t)).prod (T.prod (T.twist t))).V :=
  fun u => ((u.1.1,u.2.1),(u.1.2,u.2.2))

theorem shuffle_phase (Y T : System) (t : Bool)
    (x y : ((Y.prod T).prod ((Y.prod T).twist t)).V) :
    ((Y.prod T).prod ((Y.prod T).twist t)).phase x y =
    ((Y.prod (Y.twist t)).prod (T.prod (T.twist t))).phase (shuffle Y T t x) (shuffle Y T t y) := by
  cases t <;> exact mul_mul_mul_comm _ _ _ _

theorem Twin.prod {N : Wire X Y} {M : Wire Z T} {t : Bool} (hn : Twin N t) (hm : Twin M t) :
    Twin (N.prod M) t := by
  obtain ⟨J,hj,jl,jr⟩ := hn
  obtain ⟨K,hk,kl,kr⟩ := hm
  have hv := hj.prod hk
  obtain ⟨P,hP,hPp⟩ := hv.factor
  let R := shuffle Y T t
  have hc : Continuous R := by
    exact (continuous_fst.fst.prodMk continuous_snd.fst).prodMk
      (continuous_fst.snd.prodMk continuous_snd.snd)
  refine ⟨⟨(J.prod K).gain ∘ R,(J.prod K).amp ∘ R⟩,
    ⟨fun u v => hv.diff (R u) (R v),hv.gain_ct.comp hc,hv.amp_ct.comp hc,hv.tp,
      fun u v => P (R u) (R v),?_,fun y => hPp (R ∘ y)⟩,?_,?_⟩
  · intro u v
    rw [shuffle_phase]
    exact hP (R u) (R v)
  · intro u
    exact ⟨Prod.ext (jl u.1).1 (kl u.2).1,congrArg₂ (· * ·) (jl u.1).2 (kl u.2).2⟩
  · intro u
    cases t <;> exact ⟨Prod.ext (jr u.1).1 (kr u.2).1,congrArg₂ (· * ·) (jr u.1).2 (kr u.2).2⟩

end GaussianActivation.Boson
end
