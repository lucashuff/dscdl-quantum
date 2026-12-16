module

public import GaussianActivation.RegisterBound

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Filter
open scoped Topology
variable {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T] {μ : Measure Ω}

variable {X Y : System}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {R : Regular (X.prod Y) H} {v : H} {f : (X.prod Y).V → ℂ}
    {g : ((X.prod Y).prod Y.opp).V → ℂ} {D : Type} [Fintype D]

variable {d : ℕ}

namespace Source

variable [IsProbabilityMeasure μ] (A : Source R v d μ T)

lemma integrable_observable {F : Field d T H} (hf : Observable R.left F) :
    Integrable (fun ω => F (A.key ω) (A.publicValue ω) (A.w ω)) μ := by
  obtain ⟨c,_,hb⟩ := hf.bound
  have hm : Measurable (fun ω => F (A.key ω) (A.publicValue ω) (A.w ω)) := by
    refine measurable_eval (fun ω => F (A.key ω) (A.publicValue ω)) ?_
      (fun _ => hf.continuous _ _) A.regular
    intro w
    exact measurable_choice Finset.univ A.key (fun _ => Finset.mem_univ _) A.key_event
      (fun i ω => F i (A.publicValue ω) w)
      (fun i => (hf.weak i w).comp A.public_measurable)
  refine (integrable_const c).mono' hm.aestronglyMeasurable ?_
  filter_upwards [A.normalized] with ω hω
  simpa only [Real.norm_eq_abs,hω,one_pow,mul_one] using hb (A.key ω) (A.publicValue ω) (A.w ω)

/-- Integration of any no-signalling ensemble is a register in the
observable formulation, preserving the full variational distance. -/
def register : Register R.left v d T where
  expect F := ∫ ω, F (A.key ω) (A.publicValue ω) (A.w ω) ∂μ
  positive _ h := integral_nonneg fun _ => h _ _ _
  sub hf hg := integral_sub (A.integrable_observable hf) (A.integrable_observable hg)
  scale {F} _ c := integral_const_mul c (fun ω => F (A.key ω) (A.publicValue ω) (A.w ω))
  unchanged := A.unchanged

theorem register_success (B : Receiver Y (Fin d) T) : A.register.success B = A.success B := rfl
theorem register_distance : A.register.distance = A.distance := rfl

end Source

namespace Branches
variable [Fintype T] (A : Branches R v d T)

/-- Finite subnormalized outcome vectors require no reference measure. -/
def register : Register R.left v d T where
  expect F := ∑ i, ∑ t, F i t (A.w i t)
  positive _ h := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _ _ _
  sub _ _ := by simp only [Pi.sub_apply,Finset.sum_sub_distrib]
  scale _ c := by simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  unchanged Q hq := by
    simpa only [Complex.re_sum,fixed] using congrArg Complex.re (A.unchanged Q hq)

theorem register_success (B : Receiver Y (Fin d) T) :
    A.register.success B = A.success B.read := rfl

theorem register_secret (hv : ‖v‖ = 1) {δ : ℝ} (hs : A.secret δ) :
    A.register.distance ≤ δ := by
  refine (A.register.distance_le_iff hv δ).mpr fun P => ?_
  have he := hs P.ask
  change (∑ i, ∑ t, (P.ask i t).eval (A.w i t)) - A.ideal P.ask ≤ _
  linarith only [he]

end Branches

end GaussianActivation.OneWay
end
