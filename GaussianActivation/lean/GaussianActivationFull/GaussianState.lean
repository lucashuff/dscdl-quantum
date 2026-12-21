module

public import GaussianActivationFull.Symplectic

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem pure_entropy (x : H) (hx : ⟪x,x⟫_ℂ = 1) : HasEntropy (pure x x) 0 := by
  classical
  have hs : Orthonormal ℂ ((↑) : ({x} : Set H) → H) := by
    rw [orthonormal_iff_ite]
    rintro ⟨y,hy⟩ ⟨z,hz⟩
    obtain rfl : y = x := hy
    obtain rfl : z = y := hz
    simpa using hx
  obtain ⟨I,b,hi,hb⟩ := hs.exists_hilbertBasis_extension
  let i : I := ⟨x,hi (Set.mem_singleton x)⟩
  have he : b i = x := by rw [hb]
  let p := fun j : I => if i = j then (1:ℝ) else 0
  refine ⟨⟨⟨Unit,incl () x,?_⟩,(pure_tr x x).trans hx⟩,I,b,p,?_,?_⟩
  · rfl
  · intro j
    apply ext_inner_left ℂ
    intro z
    rw [matrix_element,pure_eval,rankOne_apply,inner_smul_right,inner_smul_right,← he,
      orthonormal_iff_ite.mp b.orthonormal]
    by_cases hn : i = j <;> simp [p,hn]
  simp [p,apply_ite Real.negMulLog]

end GaussianActivation.Oscillator

namespace GaussianActivation.Williamson
open Short Module Boson Oscillator InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    {X Y : System} (C : Chart X A) (D : Chart Y B)

variable (F : A ≃ₗ[ℝ] B) (hF : ∀ x y, omega B (F x) (F y) = omega A x y)
    (d : A →ₗ[ℝ] ℝ)

def change : Chart.Relabel X Y where
  gain := ((C.test.symm.trans F.toAddEquiv).trans D.test).toAddMonoidHom
  cont := D.cont.comp (F.toLinearMap.continuous_of_finiteDimensional.comp C.inv)
  onto := ((C.test.symm.trans F.toAddEquiv).trans D.test).surjective
  phase x y := by
    obtain ⟨x,rfl⟩ := C.test.surjective x
    obtain ⟨y,rfl⟩ := C.test.surjective y
    change Y.phase (D.test (F (C.test.symm (C.test x)))) (D.test (F (C.test.symm (C.test y)))) = _
    rw [C.test.symm_apply_apply,C.test.symm_apply_apply,C.ccr,D.ccr]
    exact congrArg (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)) (hF _ _)
  shift := d.toAddMonoidHom.comp C.test.symm.toAddMonoidHom
  smooth := d.continuous_of_finiteDimensional.comp C.inv

omit [FiniteDimensional ℝ B] in
lemma change_gain (x : A) :
    (change C D F hF d).gain (C.test x) = D.test (F x) := by
  change D.test (F (C.test.symm (C.test x))) = _
  rw [C.test.symm_apply_apply]

omit [FiniteDimensional ℝ B] in
lemma change_shift (x : A) :
    (change C D F hF d).offset (C.test x) = Complex.exp ((d x:ℂ) * Complex.I) := by
  change Complex.exp ((d (C.test.symm (C.test x)):ℂ) * Complex.I) = _
  rw [C.test.symm_apply_apply]

end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module Boson Oscillator InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    {X Y : System} (C : Chart X A) (D : Chart Y B)

def characteristic {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Cross V) (d : V →ₗ[ℝ] ℝ) (x : V) :=
  Complex.exp (-(W x x : ℂ)/2 + (d x:ℂ) * Complex.I)

def HasGaussian (W : Cross A) (d : A →ₗ[ℝ] ℝ) (ρ : Trace C.Space) :=
  State ρ ∧ ∀ x, C.symbol ρ (C.test x) = characteristic W d x

theorem gaussian_exists {W : Cross A} (h : Covers W (omega A)) (d : A →ₗ[ℝ] ℝ) :
    ∃! ρ : Trace C.Space, HasGaussian C W d ρ := by
  let G := withReal h.1 (Form.vacuum A)
  have hg : G.Positive := withReal_positive h
  have hp (x y : X.V) : X.phase x y = Complex.exp (skew G (C.test.symm x) (C.test.symm y)) := by
    obtain ⟨x,rfl⟩ := C.test.surjective x
    obtain ⟨y,rfl⟩ := C.test.surjective y
    rw [C.test.symm_apply_apply,C.test.symm_apply_apply,C.test_phase,skew_im,skew_im]
    unfold G
    rw [withReal_im]
  have hx := OneWay.gaussian_state X C.test.symm G d C.inv (map_sub _) hp hg
  obtain ⟨ρ,hs,he⟩ := (state_iff C _).mp hx
  have hf (x) : C.symbol ρ (C.test x) = characteristic W d x := by
    rw [he]
    simp only [OneWay.characteristic,C.test.symm_apply_apply,G,withReal_diag,characteristic]
  refine ⟨ρ,⟨hs,hf⟩,fun σ hσ => C.injective ?_⟩
  funext x
  obtain ⟨x,rfl⟩ := C.test.surjective x
  rw [hf,hσ.2]

theorem entropy_move (F : A ≃ₗ[ℝ] B) (hF : ∀ x y, omega B (F x) (F y) = omega A x y)
    (d : A →ₗ[ℝ] ℝ) {s : ℝ} {σ : Trace D.Space} (hs : HasEntropy σ s) :
    ∃ ρ : Trace C.Space, HasEntropy ρ s ∧ ∀ x, C.symbol ρ (C.test x) =
      Complex.exp ((d x:ℂ)*Complex.I) * D.symbol σ (D.test (F x)) := by
  obtain ⟨U,hU⟩ := C.implement D (change C D F hF d)
  refine ⟨_,hs.unitary U.symm,fun x => ?_⟩
  rw [C.implemented_symbol D _ hU,change_gain,change_shift]

lemma thermal_state (A : Chart X ℂ) {ν : ℝ} (hν : 1 ≤ ν) :
    ∃ ρ, HasEntropy ρ (Thermal.entropy ν) ∧
      ∀ x, A.symbol ρ (A.test x) = Thermal.exponent ν x := by
  have h : Covers (ν • metric ℂ) (omega ℂ) := by
    refine ⟨fun x y => congrArg (ν * ·) ((metric_definite ℂ).sym x y),fun x y => ?_⟩
    exact ((vacuum_cover ℂ).2 x y).trans
      (add_le_add (le_mul_of_one_le_left ((metric_definite _).nonneg x) hν)
        (le_mul_of_one_le_left ((metric_definite _).nonneg y) hν))
  obtain ⟨ρ,⟨hs,hρ⟩,_⟩ := gaussian_exists A h 0
  have hh (x) : A.symbol ρ (A.test x) = Thermal.exponent ν x := by
    rw [hρ]
    simp only [characteristic,LinearMap.smul_apply,smul_eq_mul,metric_self,Complex.ofReal_mul,
      Complex.ofReal_pow,LinearMap.zero_apply,Complex.ofReal_zero,zero_mul,add_zero,
      Thermal.exponent,neg_mul]
  exact ⟨ρ,Thermal.thermal_entropy A hν ρ hs hh,hh⟩

end GaussianActivation.Williamson

end
