module

public import GaussianActivationFull.GaussianInputs

@[expose] public section
noncomputable section

namespace GaussianActivation.GaussianInputs
open Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {I J K R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype R]
  (a : I → A) (b : J → B) (e : K → E) (f : R → F) {M : Gaussian E F}

lemma channel_amp (x : B) :
    (channel N a b).amp x = Complex.exp (-N.Y x x / 2 + (N.d x:ℂ) * Complex.I) := by
  simpa only [Wire.act,mul_one] using action N a b (fun _ => 1) x

lemma product_amp (x : PairSpace B F) :
    ((channel N a b).prod (channel M e f)).amp (x.ofLp.1,x.ofLp.2) =
      Complex.exp (-(box N M).Y x x / 2 + ((box N M).d x:ℂ) * Complex.I) := by
  change (channel N a b).amp x.ofLp.1 * (channel M e f).amp x.ofLp.2 = _
  rw [channel_amp,channel_amp,← Complex.exp_add]
  change _ = Complex.exp (-(N.Y x.ofLp.1 x.ofLp.1 + M.Y x.ofLp.2 x.ofLp.2) / 2 +
    ((N.d x.ofLp.1 + M.d x.ofLp.2 : ℝ):ℂ) * Complex.I)
  rw [Complex.ofReal_add]
  congr 1
  ring

theorem box_action {L : Channel ((standard a).prod (standard e)).Space
    ((standard b).prod (standard f)).Space} :
    Acts ((standard a).prod (standard e)) ((standard b).prod (standard f)) (box N M) L ↔
      IsAction ((standard a).prod (standard e)) ((standard b).prod (standard f))
        ((channel N a b).prod (channel M e f)) L.T := by
  constructor
  · intro h ρ
    funext x
    obtain ⟨u,v⟩ := x
    exact (h ρ (pair u v)).trans (congrArg (· * _) (product_amp (N := N) (M := M) a b e f
      (pair u v)).symm)
  intro h ρ x
  rw [h,Chart.prod_test]
  exact congrArg (· * _) (product_amp (N := N) (M := M) a b e f x)

end GaussianActivation.GaussianInputs

namespace GaussianActivation.Williamson
open Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open InnerProductSpace

variable {X Y S T : System}
    (C : Chart X A) (D : Chart Y B) (U : Chart S E) (G : Chart T F)

def energy (a : Axes C) (W : Cross A) (d : A →ₗ[ℝ] ℝ) :=
  ∑ i, (W (a.axis i) (a.axis i) + d (a.axis i)^2 - 1) / 4

lemma axis_photons {ρ : Trace C.Space} {W : Cross A} {d : A →ₗ[ℝ] ℝ}
    (h : HasGaussian C W d ρ) (a : Axes C) :
    HasEnergy X (C.symbol ρ) (energy C a W d : ℂ) := by
  have he (i : X.Axis) : (fun t => C.symbol ρ (X.line i t)) =
      gaussianLine 1 ((d (a.axis i):ℂ)*Complex.I) (W (a.axis i) (a.axis i)) := by
    funext t
    rw [a.coord,h.2,gaussianLine,one_mul,characteristic]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul,Axes.axis]
    congr 1
    ring
  have hz : C.symbol ρ 0 = 1 := (C.symbol_zero _).trans h.1.2
  have hh := energy_gaussian (X := X) (f := C.symbol ρ) hz he
  convert hh using 1
  rw [energy,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_pow,
    Complex.ofReal_one,mul_pow,Complex.I_sq]
  norm_num

theorem gaussian_energy {ρ : Trace C.Space}
    {W : Cross A} {d : A →ₗ[ℝ] ℝ} (h : HasGaussian C W d ρ) (a : Axes C) :
    C.Mean ρ (energy C a W d) :=
  ((C.photon_criterion a h.1.1 _).mp (axis_photons C h a)).1


end GaussianActivation.Williamson

end
