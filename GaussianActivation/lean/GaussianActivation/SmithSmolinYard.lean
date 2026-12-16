module

public import GaussianActivation.SSYMatrix

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open Fixed
open scoped InnerProductSpace ENNReal

abbrev twoModes := modes axes

lemma phase_axis_zero : SSY.phaseShift (axes 0) = -axes 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [SSY.shift₀,SSY.shift₁,axes,EuclideanSpace.basisFun_apply]

lemma phase_axis_one : SSY.phaseShift (axes 1) = axes 1 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [SSY.shift₀,SSY.shift₁,axes,EuclideanSpace.basisFun_apply]

lemma phase_scale (x : Modes) (t : ℝ) : SSY.phaseShift (t • x) = t • SSY.phaseShift x :=
  map_smul (SSY.phaseShift.restrictScalars ℝ) t x

/-- A π phase shifter on the first input mode in physical axes. -/
def phasePi : Reflection twoModes where
  turn := SSY.phaseShift
  invol := SSY.involutive
  cont := SSY.phaseShift.continuous_of_finiteDimensional
  diff := map_sub _
  phase x y := by
    change Modes at x y
    change Complex.exp (skew (Form.vacuum Modes) (SSY.phaseShift x) (SSY.phaseShift y)) =
      Complex.exp (skew (Form.vacuum Modes) x y)
    rw [skew_im,skew_im]
    exact congrArg (fun z : ℂ => Complex.exp (z.im * Complex.I)) (SSY.unitary x y)
  axes i := by
    change Fin 2 ⊕ Fin 2 at i
    cases i with
    | inl i =>
      fin_cases i
      · right
        intro t
        change SSY.phaseShift (t • axes 0) = (-t) • axes 0
        rw [phase_scale,phase_axis_zero,smul_neg,neg_smul]
      · left
        intro t
        change SSY.phaseShift (t • axes 1) = t • axes 1
        rw [phase_scale,phase_axis_one]
    | inr i =>
      fin_cases i
      · right
        intro t
        change SSY.phaseShift (t • (Complex.I • axes 0)) = (-t) • (Complex.I • axes 0)
        rw [phase_scale,map_smul,phase_axis_zero,smul_neg,smul_neg,neg_smul]
      · left
        intro t
        change SSY.phaseShift (t • (Complex.I • axes 1)) = t • (Complex.I • axes 1)
        rw [phase_scale,map_smul,phase_axis_one]

theorem phasePi_photon (f : Modes → ℂ) (t : ℝ) :
    photon twoModes (fun x => f (SSY.phaseShift x)) t = photon twoModes f t :=
  phasePi.photon_eq f t

/-- The operational wire defined by Eq. (1), with no hidden input phase. -/
def smithSmolinYard := channel SSY.channel axes axes

theorem smithSmolinYard_valid : smithSmolinYard.Valid := valid _ _ _ SSY.cp

theorem smithSmolinYard_zero : ZeroRates smithSmolinYard :=
  gaussian_zero _ _ _ SSY.cp SSY.ppt

theorem smithSmolinYard_phase : Related smithSmolinYard (Hκ 1) := by
  refine ⟨phasePi,fun y => (SSY.gain_phase y).symm,?_⟩
  funext y
  change Modes at y
  have ha := action SSY.channel axes axes (fun _ => 1) y
  have hb := action (Strength.H 1) axes axes (fun _ => 1) y
  change smithSmolinYard.amp y * 1 = _ at ha
  change (Hκ 1).amp y * 1 = _ at hb
  rw [SSY.noise,mul_one,mul_one] at ha
  rw [mul_one,mul_one] at hb
  exact hb.trans ha.symm

theorem smithSmolinYard_equation (f : Modes → ℂ) :
    smithSmolinYard.act f = (Hκ 1).act (fun x => f (SSY.phaseShift x)) := by
  funext y
  change Modes at y
  refine (action SSY.channel axes axes f y).trans (Eq.trans ?_
    (action (Strength.H 1) axes axes (fun x => f (SSY.phaseShift x)) y).symm)
  rw [SSY.noise,SSY.gain_phase]
  rfl

theorem smithSmolinYard_same_budget (E : ℝ) :
    Q smithSmolinYard E = Q (Hκ 1) E ∧ P smithSmolinYard E = P (Hκ 1) E :=
  smithSmolinYard_phase.same_budget E

/-- Arbitrary joint codes can absorb the input phase in either direction. -/
theorem same_budget_product {X Y : System} (N : Wire X Y) (E : ℝ) :
    Q (N.prod smithSmolinYard) E = Q (N.prod (Hκ 1)) E ∧
    P (N.prod smithSmolinYard) E = P (N.prod (Hκ 1)) E :=
  ((Related.refl N).prod smithSmolinYard_phase).same_budget E

theorem universal_smith_smolin_yard {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (N : Gaussian A B) (h : N.CP)
    {E : ℝ} (he : 0 < E) :
    (0 < Q ((process N).prod smithSmolinYard) E ↔ ¬N.PPT) ∧
    (0 < P ((process N).prod smithSmolinYard) E ↔ ¬N.PPT) := by
  obtain ⟨hq,hp⟩ := same_budget_product (process N) E
  rw [hq,hp]
  exact universal_all_kappa N one_pos h he

end GaussianActivation.Boson
end
