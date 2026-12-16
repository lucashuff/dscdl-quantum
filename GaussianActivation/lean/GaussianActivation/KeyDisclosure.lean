module

public import GaussianActivation.StateExamples

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {X Y : System} {d : ℕ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Uniform local randomization with the whole result made public.
Its unconditional state is exactly the same on all constant tests. -/
def announced (U : Regular X H) (v : H) (hd : 0 < d) : Register U v d (Fin d) where
  expect F := (∑ i, F i i v) / (d : ℝ)
  positive _ h := div_nonneg (Finset.sum_nonneg fun i _ => h i i v) (by positivity)
  sub _ _ := by simp only [Pi.sub_apply,Finset.sum_sub_distrib,sub_div]
  scale _ c := by simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_div_assoc]
  unchanged Q _ := by
    simp only [fixed,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hh : (d : ℝ) ≠ 0 := by positivity
    field_simp

theorem announced_distance (R : Regular (X.prod Y) H) {v : H} (hv : ‖v‖ = 1)
    (hd : 0 < d) : (announced R.left v hd).distance = 1 - 1 / (d : ℝ) := by
  apply Register.public_key _ hv id
  · intro i
    exact measurableSet_singleton i
  have hh : (d : ℝ) ≠ 0 := by positivity
  simp [announced,hv,hh]

end GaussianActivation.OneWay
end
