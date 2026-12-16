module

public import GaussianActivation.Characteristics

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open scoped ENNReal

def axes : OrthonormalBasis (Fin 2) ℂ Fixed.Modes := EuclideanSpace.basisFun _ _

/-- The same helper wire throughout, in its unsqueezed physical axes. -/
def helper := channel Fixed.H axes axes

theorem helper_valid : helper.Valid := valid _ _ _ Fixed.cp

theorem helper_twin : Twin helper true := transpose_twin _ _ _ Fixed.cp Fixed.ppt

variable {A B I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]

abbrev process [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (N : Gaussian A B) :=
  channel N (stdOrthonormalBasis ℂ A) (stdOrthonormalBasis ℂ B)

def ZeroRates {X Y : System} (N : Wire X Y) : Prop :=
  (Obstructed N (@QuantumCode) ∧ ∀ E, Q N E = 0) ∧
  (Obstructed N (@PrivateCode) ∧ ∀ E, P N E = 0)

theorem helper_zero : ZeroRates helper := helper_twin.zero helper_valid

theorem gaussian_zero (N : Gaussian A B) (e : I → A) (u : J → B) (h : N.CP) (hp : N.PPT) :
    ZeroRates (channel N e u) := (transpose_twin N e u h hp).zero (valid N e u h)

theorem fixed_zero (N : Gaussian A B) (e : I → A) (u : J → B) (h : N.CP) (hp : N.PPT) :
    ZeroRates ((channel N e u).prod helper) :=
  ((transpose_twin N e u h hp).prod helper_twin).zero ((valid N e u h).prod helper_valid)

theorem strip_zero {τ y : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) : ZeroRates (process (phase τ y)) :=
  (coupled _ _ _ (Phase.broadcast ht hy)).zero (valid _ _ _ (Phase.valid ht hy))

theorem upper_zero {τ y : ℝ} (ht : 1 ≤ τ) (hu : 1+τ ≤ y) :
    ZeroRates ((process (phase τ y)).prod helper) :=
  fixed_zero _ _ _ (Phase.valid ht (by linarith)) ((Phase.ppt_iff (zero_le_one.trans ht)).mpr hu)

end GaussianActivation.Boson
end
