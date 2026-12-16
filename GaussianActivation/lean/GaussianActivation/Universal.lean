module

public import GaussianActivation.Density

@[expose] public section
noncomputable section
namespace GaussianActivation

theorem Fixed.zero_ent (E : ℝ) : ¬EntPositive Fixed.alphabet E :=
  ent_zero (ppt_holds Fixed.all_ppt)

namespace Gaussian
open scoped InnerProductSpace
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] (N : Gaussian A B)

abbrev withHelper := parallel N.alphabet Fixed.alphabet

/-- A single finite strict variance witness inside a finite tensor power of
the fixed product. All alphabet parameters are chosen by the construction. -/
theorem witness (h : N.CP) (h' : ¬N.PPT) :
    ∃ (D : Device) (x w : D.In) (O : D.Obs), Uses N.withHelper D ∧ D.Strict x w O := by
  obtain ⟨D,P,a,hd,ha,hg⟩ := reach_terminal (N.seed h h' Fixed.alphabet)
  exact terminal_test P hd ha hg Fock.approximation

theorem activate (h : N.CP) (h' : ¬N.PPT) {E : ℝ} (he : 0 < E) :
    Positive N.withHelper E := by
  obtain ⟨D,x,w,O,hd,hs⟩ := N.witness h h'
  exact strict_positive hd hs he

theorem obstruction (h : N.PPT) : ¬Unrestricted N.withHelper :=
  ppt_zero (ppt_parallel (N.ppt_all h) Fixed.all_ppt)

theorem obstruction_ent (h : N.PPT) (E : ℝ) : ¬EntPositive N.withHelper E :=
  ent_zero (ppt_holds (ppt_parallel (N.ppt_all h) Fixed.all_ppt))

/-- All Gaussian data, with the same physical two-mode helper at κ = 1/2.
A positive rate is required for every positive energy budget separately. -/
theorem universal (h : N.CP) {E : ℝ} (he : 0 < E) : Positive N.withHelper E ↔ ¬N.PPT :=
  ⟨fun hp ht => N.obstruction ht hp.unrestricted,fun ht => N.activate h ht he⟩

theorem universal_ent (h : N.CP) {E : ℝ} (he : 0 < E) : EntPositive N.withHelper E ↔ ¬N.PPT :=
  ⟨fun hp ht => N.obstruction_ent ht E hp,fun ht => (N.activate h ht he).ent⟩

theorem universal_free (h : N.CP) : Unrestricted N.withHelper ↔ ¬N.PPT :=
  ⟨fun hp ht => N.obstruction ht hp,fun ht => (N.activate h ht one_pos).unrestricted⟩

/-- Matrix-test formulation in an arbitrary finite number of modes. -/
theorem finite_modes {a b : ℕ} (T : Gaussian (Ket (Fin a)) (Ket (Fin b))) (hcp : T.CP)
    {E : ℝ} (he : 0 < E) :
    EntPositive (parallel T.alphabet Fixed.alphabet) E ↔
      ∃ x y, (T.Y x x).re + (T.Y y y).re <
        2*(-(⟪x,y⟫_ℂ).im - (⟪T.M x,T.M y⟫_ℂ).im) := by
  rw [T.universal_ent hcp he,T.ppt_iff]
  push Not
  rfl

end Gaussian
end GaussianActivation
end
