module

public import GaussianActivationFull.GaussianInformation

@[expose] public section
noncomputable section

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

lemma HasGaussian.uncertainty [FiniteDimensional ℝ A] {ρ : Trace C.Space} {W : Cross A} {d : A →ₗ[ℝ] ℝ}
    (hs : Short.Symmetric W) (h : HasGaussian C W d ρ) : Covers W (omega A) := by
  let H := withReal hs (Form.vacuum A)
  have hp : H.Positive := by
    apply OneWay.uncertainty (X := X) (f := C.symbol ρ) H d
      ((state_iff C _).mpr ⟨ρ,h.1,rfl⟩).1 C.test
    · intro x y
      rw [← map_sub,h.2]
      simp only [OneWay.characteristic,characteristic,H,withReal_diag]
    intro x y
    rw [C.test_phase,skew_im,skew_im]
    simp only [H,withReal_im]
  refine ⟨hs,fun x y => ?_⟩
  have hh := hp x y
  simp only [H,withReal_im,withReal_re] at hh
  exact hh


end GaussianActivation.Williamson

namespace GaussianActivation.GaussianInputs
open Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

def cost (Y J : Cross B) (t : ℝ) (x y : B) := Y x x + Y y y - 2*t*J x y

def pull (N : Gaussian A B) := (omega A).compl₁₂ N.M N.M
def defect (N : Gaussian A B) := omega B - pull N

lemma pull_val (N : Gaussian A B) (x y : B) :
    pull N x y = omega A (N.M x) (N.M y) := rfl

lemma defect_val (N : Gaussian A B) (x y : B) :
    defect N x y = omega B x y - omega A (N.M x) (N.M y) := rfl

lemma pull_alt (N : Gaussian A B) : Alternating (pull N) :=
  fun _ _ => (omega_canonical A).alt _ _

lemma defect_alt (N : Gaussian A B) : Alternating (defect N) := by
  intro x y
  rw [defect_val,defect_val,(omega_canonical B).alt x y,(omega_canonical A).alt]
  ring

lemma cp_cover (h : N.CP) : Covers N.Y.reLin (defect N) :=
  ⟨N.Y.re_comm,N.cp_iff.mp h⟩

lemma ppt_cover (h : N.PPT) :
    Covers N.Y.reLin (omega B + pull N) := by
  refine ⟨N.Y.re_comm,fun x y => ?_⟩
  have hh := N.ppt_iff.mp h y x
  change 2 * (-omega B y x - pull N y x) ≤ N.Y.reLin y y + N.Y.reLin x x at hh
  rw [(omega_canonical B).alt y x,pull_alt N y x] at hh
  rw [LinearMap.add_apply,LinearMap.add_apply]
  linarith

lemma ppt_noise (h : N.CP) (hp : N.PPT) : Covers N.Y.reLin (omega B) := by
  refine ⟨N.Y.re_comm,fun x y => ?_⟩
  have a := (cp_cover h).2 x y
  have b := (ppt_cover hp).2 x y
  simp only [defect,LinearMap.sub_apply,LinearMap.add_apply] at a b
  linarith

/-- The real quadratic form of the two simultaneous Schur tests. -/
def SkewTest (N : Gaussian A B) :=
  ∀ t ∈ interval, ∀ a : ℝ, 0 ≤ a → a^2 = 1 - t^2 → ∀ x y z w,
    2*a*pull N z x ≤ cost N.Y.reLin (omega B) t x y +
      cost N.Y.reLin (defect N) (-t) z w

structure Good (N : Gaussian A B) : Prop where
  cp : N.CP
  definite : Definite N.Y.reLin
  skew : SkewTest N

end GaussianActivation.GaussianInputs

namespace GaussianActivation.GaussianInputs
open Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

lemma ppt_skew (h : N.CP) (hp : N.PPT) : SkewTest N := by
  intro t _ a _ ha x y z w
  let Y := N.Y.reLin
  have h₁ := (cp_cover h).2 x (t • y + a • z)
  have h₂ := (ppt_cover hp).2 x (t • y - a • z)
  have h₃ := (cp_cover h).2 w (t • z)
  have hy := mul_nonneg (sq_nonneg a) (cov_nonneg (defect_alt N) (cp_cover h) y)
  simp only [defect,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,pull_alt N x z,(omega_canonical B).alt w z,
    pull_alt N w z] at h₁ h₂ h₃
  simp only [cost,defect,LinearMap.sub_apply]
  linarith only [h₁,h₂,h₃,hy,congrArg (· * Y y y) ha,congrArg (· * Y z z) ha]

lemma good_ppt (h : N.CP) (hp : N.PPT) : Good N :=
  ⟨h,definite_of_covers (omega_canonical B) (ppt_noise h hp),ppt_skew h hp⟩

end GaussianActivation.GaussianInputs

end
