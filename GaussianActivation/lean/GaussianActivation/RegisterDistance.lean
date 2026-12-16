module

public import GaussianActivation.RegisterModels

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory
variable {T : Type} [MeasurableSpace T] {d : ℕ}

variable {X Y : System}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {R : Regular (X.prod Y) H} {v : H} {f : (X.prod Y).V → ℂ}
    {g : ((X.prod Y).prod Y.opp).V → ℂ} {D : Type} [Fintype D]


namespace Register
variable (A : Register R.left v d T)

lemma zero : A.expect 0 = 0 := by
  have h0 : Commutes R.left 0 := fun _ _ => by simp
  have he : fixed d T (0 : H →L[ℂ] H) = 0 := by
    funext i t w
    simp [fixed]
  rw [← he,A.unchanged _ h0]
  simp

lemma normalized (hv : ‖v‖ = 1) :
    A.expect (fun _ _ w => ‖w‖ ^ 2) = 1 := by
  let I := ContinuousLinearMap.id ℂ H
  have he : (fun (_ : Fin d) (_ : T) (w : H) => ‖w‖ ^ 2) = fixed d T I := by
    funext i t w
    simp only [fixed,I,ContinuousLinearMap.id_apply,ip_square,Complex.ofReal_re]
  rw [he,A.unchanged _ (fun _ _ => rfl)]
  simp [I,hv]

include A in
theorem alphabet (hv : ‖v‖ = 1) : 0 < d := by
  by_contra! hd
  have he : (fun (_ : Fin d) (_ : T) (w : H) => ‖w‖ ^ 2) = 0 := by
    funext i
    exact False.elim (by have := i.isLt; omega)
  have hh := A.normalized hv
  rw [he,A.zero] at hh
  exact zero_ne_one hh

theorem distance_nonneg (hv : ‖v‖ = 1) : 0 ≤ A.distance := by
  have he : (Test.none R d T).actual = 0 := by
    funext i t w
    simp [Test.actual,Test.none,Effect.eval,Effect.none]
  have hh : (Test.none R d T).marginal = 0 := by
    funext i t w
    simp [Test.marginal,Test.none,Effect.eval,Effect.none]
  have h := A.advantage_le hv (Test.none R d T)
  rwa [advantage,he,hh,A.zero,zero_div,sub_zero] at h

/-- The worst possible distance for an actual marginal is attained
by full disclosure, including a deterministic sender key. -/
theorem distance_upper (hv : ‖v‖ = 1) : A.distance ≤ 1 - 1 / (d : ℝ) := by
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast A.alphabet hv
  apply (A.distance_le_iff hv _).mpr
  intro P
  have hh : A.expect P.actual ≤ A.expect P.marginal :=
    A.mono P.actual_obs P.marginal_obs fun i t w =>
      Finset.single_le_sum (f := fun j => (P.ask j t).eval w)
        (fun j _ => ((P.ask j t).bounds w).1) (Finset.mem_univ i)
  have ha := A.le_unit hv P.actual_obs fun i t w => ((P.ask i t).bounds w).2
  have hd' : 0 < (d : ℝ) := lt_of_lt_of_le zero_lt_one hd
  unfold advantage
  field_simp
  nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr ha)]

theorem one_symbol (hv : ‖v‖ = 1) (hd : d = 1) : A.distance = 0 := by
  refine le_antisymm ((A.distance_upper hv).trans ?_) (A.distance_nonneg hv)
  simp [hd]

theorem disclosed (hv : ‖v‖ = 1) (P : Guess R d T) (hp : A.expect P.event.actual = 1) :
    A.distance = 1 - 1 / (d : ℝ) := by
  have he := A.guess_bound hv P
  rw [hp] at he
  exact le_antisymm (A.distance_upper hv) (by linarith only [he])

end Register

end GaussianActivation.OneWay
end
