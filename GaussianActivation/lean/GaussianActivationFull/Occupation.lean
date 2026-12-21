module

public import GaussianActivationFull.EntanglementBreaking

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator.Chart
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology FourierTransform

attribute [local instance] InnerProductSpace.complexToReal

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    {X : System} (C : Chart X A)

variable [MeasurableSpace A] [BorelSpace A]

omit [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] in
lemma translate_diag (x t : A) (ρ : Trace C.Space) :
    C.translateSymbol (C.test x) (C.test x) ρ t =
      phase (-x) t * phase (-x) t * C.symbol ρ (C.test t) := by
  rw [translateSymbol,add_sub_cancel_right,C.law.right,X.diag,mul_one,← map_neg,C.ccr,mul_assoc]

lemma diagonal_formula (x : A) (ρ : Trace C.Space) :
    ⟪C.ket (C.test x),operator ρ (C.ket (C.test x))⟫_ℂ =
      (mass A)⁻¹ * ∫ t : A, gaussian t *
        (phase (-x) t * phase (-x) t * C.symbol ρ (C.test t)) := by
  rw [matrix_element,coherent_unit]
  simp_rw [translate_diag]

omit [MeasurableSpace A] [BorelSpace A] in
theorem tomography (ρ σ : Trace C.Space)
    (h : ∀ x, ⟪C.ket (C.test x),operator ρ (C.ket (C.test x))⟫_ℂ =
      ⟪C.ket (C.test x),operator σ (C.ket (C.test x))⟫_ℂ) : ρ = σ := by
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let F (t : A) := gaussian t * C.symbol (ρ-σ) (C.test t)
  have hf : Continuous F := by
    obtain ⟨I,u,v,he⟩ := expansion (ρ-σ)
    unfold F
    rw [he]
    simp_rw [C.symbol_dyad]
    exact (show Continuous (gaussian (A := A)) by unfold gaussian; fun_prop).mul
      (continuous_const.inner (((lifts I C.weyl).cont v).comp C.cont))
  have hi : Integrable F := by
    refine (gaussian_integrable.norm.mul_const (traceNorm (ρ-σ))).mono'
      hf.aestronglyMeasurable (.of_forall fun t => ?_)
    unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (abs_eval (ρ-σ)
      (B := (C.weyl.W (C.test t)).toContinuousLinearMap) (fun x =>
        (C.weyl.W (C.test t)).norm_map x |>.le)) (norm_nonneg _)
  have he : 𝓕 F = 0 := by
    funext w
    let z := Real.pi • Complex.I • w
    have hh := C.diagonal_formula (-z) (ρ-σ)
    rw [map_sub,_root_.sub_apply,inner_sub_right,h,sub_self,neg_neg] at hh
    rw [Real.fourier_eq']
    refine Eq.trans ?_ ((mul_eq_zero.mp hh.symm).resolve_left (inv_ne_zero (mass_ne_zero A)))
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    dsimp only [F,z]
    rw [phase_fourier,smul_eq_mul]
    ring
  have hz := hf.fourierInv_fourier_eq hi (by rw [he]; exact integrable_zero _ _ _)
  rw [he] at hz
  apply sub_eq_zero.mp
  apply C.injective
  rw [map_zero]
  funext x
  obtain ⟨t,rfl⟩ := C.test.surjective x
  have hh := congrFun hz t
  rw [Real.fourierInv_eq] at hh
  simp only [Pi.zero_apply,smul_zero,integral_zero,F] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (Complex.exp_ne_zero _)

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Thermal
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {X : System} (C : Chart X ℂ)

def exponent (ν : ℝ) (x : ℂ) := Complex.exp (-(ν : ℂ) * (‖x‖ : ℂ)^2 / 2)

def scale (ν : ℝ) := (ν+1)/2

lemma scale_ge {ν : ℝ} (h : 1 ≤ ν) : 1 ≤ scale ν := by unfold scale; linarith

lemma scale_pos {ν : ℝ} (h : 1 ≤ ν) : 0 < scale ν := zero_lt_one.trans_le (scale_ge h)

lemma diag_weight (ν : ℝ) (x t : ℂ) :
    gaussian t * (phase (-x) t * phase (-x) t * exponent ν t) =
    Complex.exp (-(scale ν:ℂ) * (‖t‖:ℂ)^2 + (-2 * Complex.I) * (⟪Complex.I • x,t⟫_ℝ:ℂ)) := by
  rw [gaussian,phase,exponent,quarter,inner_neg_left,Complex.neg_im,← Complex.exp_add,
    ← Complex.exp_add,← Complex.exp_add]
  unfold scale
  congr 1
  push_cast
  ring

lemma thermal_diag {ν : ℝ} (h : 1 ≤ ν) (ρ : Trace C.Space)
    (hρ : ∀ x, C.symbol ρ (C.test x) = exponent ν x) (x : ℂ) :
    ⟪C.ket (C.test x),operator ρ (C.ket (C.test x))⟫_ℂ =
      (scale ν:ℂ)⁻¹ * Complex.exp (-((‖x‖:ℂ)^2)/(scale ν:ℂ)) := by
  rw [C.diagonal_formula]
  simp_rw [hρ,diag_weight]
  have hs : 0 < (scale ν:ℂ).re := scale_pos h
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hs, mass, norm_smul,Complex.norm_I,one_mul]
  have hd : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  rw [hd]
  norm_num only [Nat.cast_ofNat,div_self (by norm_num : (2:ℂ) ≠ 0),Complex.cpow_one]
  rw [← mul_assoc,div_eq_mul_inv,inv_mul_cancel_left₀
    (by exact_mod_cast Real.pi_ne_zero : (Real.pi:ℂ) ≠ 0)]
  congr 2
  rw [mul_pow,Complex.I_sq]
  ring

end GaussianActivation.Oscillator.Thermal

namespace GaussianActivation.Oscillator.Thermal
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {X : System} (C : Chart X ℂ)

open GaussianActivation.Oscillator.Fock

def ray (n : ℕ) : Sector ℂ n := (Real.sqrt n.factorial : ℂ) • power (1 : ℂ) n

lemma ray_one (n : ℕ) : ⟪ray n,ray n⟫_ℂ = 1 := by
  have ht : (n.factorial : ℂ) ≠ 0 := by positivity
  rw [ray,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity),power_inner,ip_one (norm_one (α := ℂ)),one_pow,
    Complex.ofReal_natCast,mul_one_div,div_self ht]

def occupation (n : ℕ) : C.Space := C.fock.symm (lp.single 2 n (ray n))

lemma orthogonal : Orthonormal ℂ (occupation C) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [occupation,occupation,LinearIsometryEquiv.inner_map_map,lp.inner_single_left]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,lp.single_apply_self,ray_one]
  · rw [ite_eq_right h,lp.single_apply,Pi.single_eq_of_ne h,inner_zero_right]

lemma spans : (Submodule.span ℂ (Set.range (occupation C)))ᗮ = ⊥ := by
  refine eq_bot_iff.mpr fun u hu => ?_
  change u = 0
  apply C.fock.injective
  rw [map_zero]
  apply lp.ext
  funext n
  have h := (Submodule.mem_orthogonal _ u).mp hu (occupation C n)
    (Submodule.subset_span (Set.mem_range_self _))
  rw [← C.fock.inner_map_map,occupation,LinearIsometryEquiv.apply_symm_apply,
    lp.inner_single_left,ray,inner_smul_left,Complex.conj_ofReal] at h
  have he := (mul_eq_zero.mp h).resolve_left (by positivity)
  apply ext_power
  intro x
  rw [lp.coeFn_zero,Pi.zero_apply,inner_zero_right]
  have hx : power x n = x^n • power (1:ℂ) n := by
    simpa only [smul_eq_mul,mul_one] using power_scale (1:ℂ) x n
  rw [hx,inner_smul_left,he,mul_zero]

def numbers := HilbertBasis.mkOfOrthogonalEqBot (orthogonal C) (spans C)

lemma number_eq (n : ℕ) : numbers C n = occupation C n := by
  rw [numbers,HilbertBasis.coe_mkOfOrthogonalEqBot]

end GaussianActivation.Oscillator.Thermal

namespace GaussianActivation.Oscillator.Thermal
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {X : System} (C : Chart X ℂ)

open GaussianActivation.Oscillator.Fock

lemma sector_pair (n : ℕ) (u v : Sector ℂ n) :
    ⟪u,ray n⟫_ℂ * ⟪ray n,v⟫_ℂ = ⟪u,v⟫_ℂ := by
  have he : ⟪ray n,v⟫_ℂ • ray n = v := by
    apply ext_power
    intro x
    have hx : power x n = x^n • power (1:ℂ) n := by
      simpa only [smul_eq_mul,mul_one] using power_scale (1:ℂ) x n
    have hy : power x n = (x^n/(Real.sqrt n.factorial:ℂ)) • ray n := by
      rw [hx,ray,div_eq_mul_inv,mul_smul,inv_smul_smul₀ (by positivity : (Real.sqrt n.factorial:ℂ) ≠ 0)]
    rw [hy,inner_smul_left,inner_smul_left,inner_smul_right,ray_one,mul_one]
  rw [mul_comm,← inner_smul_right,he]

lemma poisson (x : ℂ) (n : ℕ) :
    ⟪C.ket (C.test x),numbers C n⟫_ℂ * ⟪numbers C n,C.ket (C.test x)⟫_ℂ =
      Complex.exp (-((‖x‖:ℂ)^2)) * (((‖x‖:ℂ)^2)^n / n.factorial) := by
  rw [number_eq,occupation,← C.fock.inner_map_map (C.ket _),
      ← C.fock.inner_map_map (C.fock.symm _),LinearIsometryEquiv.apply_symm_apply,C.fock_ket,
      inner_smul_left,inner_smul_right,gaussian_conj,lp.inner_single_right,lp.inner_single_left,
      coherent_apply,mul_mul_mul_comm,sector_pair,power_inner,ip_square,Complex.ofReal_pow,
      gaussian,← Complex.exp_add]
  congr 2
  ring

end GaussianActivation.Oscillator.Thermal

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def Diagonal (ρ : Trace H) (b : HilbertBasis I ℂ H) (p : I → ℝ) :=
  ∀ i, operator ρ (b i) = (p i : ℂ) • b i

def column (b : HilbertBasis I ℂ H) (p : I → ℝ) (h : ∀ i, 0 ≤ p i) (hs : Summable p) :
    Tensor I H := ⟨fun i => (Real.sqrt (p i) : ℂ) • b i,Tensor.mem (by
  simp only [norm_smul,b.orthonormal.norm_eq_one,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (h _)]
  exact hs)⟩

lemma diagonal_operator (b : HilbertBasis I ℂ H) (p : I → ℝ)
    (h : ∀ i, 0 ≤ p i) (hs : Summable p) :
    Diagonal (dyad (column b p h hs) (column b p h hs)) b p := by
  classical
  intro i
  apply ext_inner_left ℂ
  intro x
  rw [← (dyad_elements _ _ _ _).tsum_eq,tsum_eq_single i]
  · rw [mul_comm]
    change ⟪x,(Real.sqrt (p i):ℂ) • b i⟫_ℂ * ⟪(Real.sqrt (p i):ℂ) • b i,b i⟫_ℂ = _
    rw [inner_smul_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      ip_one (b.orthonormal.norm_eq_one i),mul_one,mul_right_comm,← Complex.ofReal_mul,
      Real.mul_self_sqrt (h i)]
  intro j hj
  rw [mul_comm]
  change ⟪x,(Real.sqrt (p j):ℂ) • b j⟫_ℂ * ⟪(Real.sqrt (p j):ℂ) • b j,b i⟫_ℂ = _
  rw [inner_smul_left,b.orthonormal.inner_eq_zero hj,mul_zero,mul_zero]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {ρ : Trace H} {b : HilbertBasis I ℂ H} {p : I → ℝ}

lemma Diagonal.pairing (h : Diagonal ρ b p) (x y : H) :
    HasSum (fun i => (p i : ℂ) * (⟪x,b i⟫_ℂ * ⟪b i,y⟫_ℂ)) ⟪x,operator ρ y⟫_ℂ := by
  unfold Diagonal at h
  have hs := b.hasSum_inner_mul_inner ((operator ρ).adjoint x) y
  simpa only [ContinuousLinearMap.adjoint_inner_left,h,inner_smul_right,mul_assoc] using hs

lemma Diagonal.mass (h : Diagonal ρ b p) : HasSum (fun i => (p i:ℂ)) (tr ρ) := by
  unfold Diagonal at h
  have hs := basis_trace b ρ 1
  change HasSum (fun i => ⟪b i,operator ρ (b i)⟫_ℂ) (tr ρ) at hs
  simpa only [h,inner_smul_right,ip_one (b.orthonormal.norm_eq_one _),mul_one] using hs

lemma Diagonal.probability (h : Diagonal ρ b p) (hρ : State ρ) :
    HasSum p 1 := by
  have hs := h.mass.mapL Complex.reCLM
  simpa only [hρ.2,Complex.reCLM_apply,Complex.ofReal_re,Complex.one_re] using hs

lemma Diagonal.nonneg (h : Diagonal ρ b p) (hρ : Positive ρ) (i : I) : 0 ≤ p i := by
  obtain ⟨J,v,rfl⟩ := hρ
  have hs := (positive_iff _).mp (operator_positive v) (b i)
  rw [h,inner_smul_right,ip_one (b.orthonormal.norm_eq_one _),mul_one] at hs
  exact_mod_cast hs

lemma Diagonal.le_one (h : Diagonal ρ b p) (hρ : State ρ) (i : I) : p i ≤ 1 :=
  ((h.probability hρ).summable.le_tsum i (fun j _ => h.nonneg hρ.1 j)).trans_eq
    (h.probability hρ).tsum_eq

end GaussianActivation.Oscillator

end
