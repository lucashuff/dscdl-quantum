module

public import GaussianActivation
public import Mathlib.Analysis.Fourier.Inversion

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson MeasureTheory
open scoped InnerProductSpace ComplexConjugate FourierTransform

attribute [local instance] InnerProductSpace.complexToReal

variable {A H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def gaussian (x : A) := Complex.exp (-((‖x‖:ℂ)^2) / 2)
def phase (x y : A) := Complex.exp ((⟪x,y⟫_ℂ).im * Complex.I)

lemma phase_std {I : Type} [Fintype I] (e : I → A) (x y : A) :
    (modes e).phase x y = phase x y := by
  change Complex.exp (skew (Form.vacuum A) x y) = _
  rw [skew_im]
  rfl

omit [InnerProductSpace ℂ A] in
@[simp] lemma gaussian_zero : gaussian (0 : A) = 1 := by simp [gaussian]
omit [InnerProductSpace ℂ A] in
@[simp] lemma gaussian_conj (x : A) : conj (gaussian x) = gaussian x := by
  simp [gaussian,← Complex.exp_conj,Complex.conj_ofNat]
@[simp] lemma phase_norm (x y : A) : ‖phase x y‖ = 1 := by
  simp [phase,Complex.norm_exp]

lemma quarter (v x : A) : ⟪Complex.I • v,x⟫_ℝ = (⟪v,x⟫_ℂ).im := by
  change (⟪Complex.I • v,x⟫_ℂ).re = _
  simp [inner_smul_left]

variable [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]

theorem gaussian_integrable : Integrable (gaussian (A := A)) := by
  convert GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < ((1/2 : ℂ)).re by norm_num) 0 (0:A) using 1
  funext x
  simp only [gaussian,zero_mul,add_zero]
  congr 1
  ring

def mass (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] :=
  (Real.pi : ℂ) ^ ((Module.finrank ℝ A : ℂ)/2)

theorem window (v : A) :
    ∫ x : A, Complex.exp (-((‖x‖:ℂ)^2)) * phase x v =
      mass A * Complex.exp (-((‖v‖:ℂ)^2)/4) := by
  have he (x : A) : phase x v =
      Complex.exp (-Complex.I * (⟪Complex.I • v,x⟫_ℝ : ℂ)) := by
    rw [phase,quarter,← inner_conj_symm (𝕜 := ℂ) v x,Complex.conj_im,Complex.ofReal_neg]
    congr 1
    ring
  simp_rw [he,← Complex.exp_add,← neg_one_mul ((‖_‖:ℂ)^2)]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (show 0 < (1:ℂ).re by simp)]
  simp [mass,norm_smul]

def kernel (t x y : A) := gaussian x * gaussian y * phase y t * phase x (t+y)

omit [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] in
lemma complete (t z l : A) :
    let x := l + (1/2:ℝ) • (t-z)
    kernel t x (z+(x-t)) = (Complex.exp (-((‖l‖:ℂ)^2)) * phase l (t+z)) *
      Complex.exp (-((‖t-z‖:ℂ)^2)/4) := by
  dsimp only
  let x := l + (1/2:ℝ) • (t-z)
  have he : z+(x-t) = l - (1/2:ℝ) • (t-z) := by unfold x; module
  have hr : ‖x‖^2 + ‖z+(x-t)‖^2 = 2*‖l‖^2 + ‖t-z‖^2/2 := by
    rw [he]
    unfold x
    rw [norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  have hi : (⟪z+(x-t),t⟫_ℂ).im + (⟪x,t+(z+(x-t))⟫_ℂ).im = (⟪l,t+z⟫_ℂ).im := by
    have hi (a : A) : (⟪a,a⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) a
    rw [show t+(z+(x-t)) = x+z by abel,inner_add_right,Complex.add_im,hi]
    have h (a b : A) : (⟪a,b⟫_ℂ).im = -(⟪b,a⟫_ℂ).im := by
      rw [← inner_conj_symm (𝕜 := ℂ) b a,Complex.conj_im,neg_neg]
    unfold x
    simp only [inner_add_left,inner_sub_left,inner_add_right,hi,
      inner_smul_left_eq_smul,Complex.real_smul,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,h z t]
    ring
  change kernel t x _ = _
  simp only [kernel,gaussian,phase,← Complex.exp_add]
  congr 1
  have a := congrArg Complex.ofReal hr
  have b := congrArg Complex.ofReal hi
  push_cast at a b
  linear_combination (-1/2:ℂ) * a + Complex.I * b

lemma kernel_int (t z : A) :
    (∫ x, kernel t x (z+(x-t))) = mass A * (gaussian t * gaussian z) := by
  rw [← integral_add_right_eq_self _ ((1/2:ℝ) • (t-z))]
  simp_rw [complete]
  rw [integral_mul_const,window,mul_assoc]
  congr 1
  unfold gaussian
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  have he : ‖t+z‖^2 + ‖t-z‖^2 = 2*‖t‖^2 + 2*‖z‖^2 := by
    rw [norm_add_sq_real,norm_sub_sq_real]; ring
  have a := congrArg Complex.ofReal he
  push_cast at a
  linear_combination (-1/4:ℂ) * a

theorem translate_swap (F : A → A → ℂ)
    (h : Continuous (Function.uncurry F))
    (hi : Integrable (Function.uncurry F) (volume.prod volume))
    (u : A → A) (hu : Continuous u) :
    (∫ x, ∫ y, F x y) = ∫ z, ∫ x, F x (z+u x) := by
  have hh : (∫ x, ∫ y, F x y) = ∫ x, ∫ z, F x (z + u x) := by
    congr 1
    funext x
    exact (integral_add_right_eq_self (F x) (u x)).symm
  rw [hh]
  apply integral_integral_swap
  have hm : Continuous (fun p : A × A => F p.1 (p.2 + u p.1)) :=
    h.comp (continuous_fst.prodMk (continuous_snd.add (hu.comp continuous_fst)))
  obtain ⟨h1,h2⟩ := (integrable_prod_iff h.aestronglyMeasurable).mp hi
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [h1] with x hx
    exact hx.comp_add_right (u x)
  · convert h2 using 1
    funext x
    exact integral_add_right_eq_self (fun y => ‖F x y‖) (u x)

theorem sandwich (t : A) (f : A → ℂ) (hc : Continuous f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    (∫ x, ∫ y, kernel t x y * f (t+y-x)) =
      mass A * (gaussian t * ∫ z, gaussian z * f z) := by
  obtain ⟨C,hC⟩ := hb
  let F (x y : A) := kernel t x y * f (t+y-x)
  have h : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F kernel gaussian phase
    fun_prop
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hg : Integrable (gaussian (A := A)) := gaussian_integrable
    refine ((hg.norm.mul_prod hg.norm).mul_const C).mono' h.aestronglyMeasurable
      (.of_forall fun p => ?_)
    change ‖kernel t p.1 p.2 * f _‖ ≤ _
    simp only [kernel,norm_mul,phase_norm,mul_one]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  rw [translate_swap F h hi (fun x => x-t) (by fun_prop)]
  have he (x z : A) : t+(z+(x-t))-x=z := by abel
  simp only [F,he,integral_mul_const,kernel_int,mul_assoc]
  rw [integral_const_mul,integral_const_mul]

lemma mass_conj (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] :
    conj (mass A) = mass A := by
  have h : mass A = ((Real.pi ^ ((Module.finrank ℝ A : ℝ)/2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow Real.pi_pos.le]
    simp [mass]
  rw [h,Complex.conj_ofReal]

lemma mass_ne_zero (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] :
    mass A ≠ 0 := by
  exact Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson MeasureTheory
open scoped InnerProductSpace ComplexConjugate FourierTransform

attribute [local instance] InnerProductSpace.complexToReal

/-- Additive symplectic coordinates. The energy axes are accounted for separately. -/
structure Chart (X : System) (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] where
  test : A ≃+ X.V
  cont : Continuous test
  inv : Continuous test.symm
  law : Law X
  ccr : ∀ x y, X.phase (test x) (test y) = phase x y

variable {A H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {X : System}

def standard {I : Type} [Fintype I] (e : I → A) : Chart (modes e) A :=
  ⟨AddEquiv.refl A,continuous_id,continuous_id,modes_law e,phase_std e⟩

namespace Chart
variable (C : Chart X A) (U : Regular X H)
variable [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]

def project (v : H) : H :=
  (mass A)⁻¹ • ∫ x, gaussian x • U.W (C.test x) v

theorem integrable (v : H) :
    Integrable fun x => gaussian x • U.W (C.test x) v := by
  refine ((gaussian_integrable (A := A)).norm.mul_const ‖v‖).mono'
    ((show Continuous (gaussian (A := A)) by unfold gaussian; fun_prop).smul
      ((U.cont v).comp C.cont)).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [norm_smul,LinearIsometry.norm_map]

variable [CompleteSpace H]

theorem pairing (u v : H) :
    ⟪u,C.project U v⟫_ℂ =
      (mass A)⁻¹ * ∫ x, gaussian x * ⟪u,U.W (C.test x) v⟫_ℂ := by
  rw [project,inner_smul_right,← integral_inner (C.integrable U v)]
  simp only [inner_smul_right]

lemma integral_first {g : A → H} (hg : Integrable g) (v : H) :
    (∫ x, ⟪g x,v⟫_ℂ) = ⟪∫ x, g x,v⟫_ℂ := by
  simp_rw [← inner_conj_symm (𝕜 := ℂ) (g _) v]
  rw [integral_conj,integral_inner hg,inner_conj_symm]

theorem compression (u v : H) (t : A) :
    ⟪C.project U u,U.W (C.test t) (C.project U v)⟫_ℂ =
      gaussian t * ⟪u,C.project U v⟫_ℂ := by
  let f (z : A) := ⟪u,U.W (C.test z) v⟫_ℂ
  have hs : (∫ x, ∫ y, kernel t x y * f (t+y-x)) =
      mass A * (gaussian t * ∫ z, gaussian z * f z) :=
    sandwich t f (continuous_const.inner ((U.cont v).comp C.cont))
      ⟨‖u‖ * ‖v‖,fun x => by simpa using norm_inner_le_norm (𝕜 := ℂ) u (U.W (C.test x) v)⟩
  rw [C.pairing U u v,project,project,map_smul,inner_smul_left,inner_smul_right,
    map_inv₀,mass_conj]
  have hi := (U.W (C.test t)).toContinuousLinearMap.integral_comp_comm (C.integrable U v) |>.symm
  change U.W (C.test t) _ = ∫ x, U.W (C.test t) _ at hi
  rw [hi,← integral_first (C.integrable U u)]
  have hj : Integrable (fun y => U.W (C.test t) (gaussian y • U.W (C.test y) v)) :=
    (U.W (C.test t)).toContinuousLinearMap.integrable_comp (C.integrable U v)
  have he (x : A) :
      ⟪gaussian x • U.W (C.test x) u,
        ∫ y, U.W (C.test t) (gaussian y • U.W (C.test y) v)⟫_ℂ =
      ∫ y, kernel t x y * f (t+y-x) := by
    rw [← integral_inner hj]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    dsimp only
    rw [map_smul,U.mul,inner_smul_left,inner_smul_right,inner_smul_right,
      ← map_add,U.pairing C.law,C.ccr,C.ccr,gaussian_conj,← map_sub]
    unfold kernel f
    ring
  simp_rw [he]
  rw [hs]
  change _ = gaussian t * ((mass A)⁻¹ * ∫ z, gaussian z * f z)
  field_simp [mass_ne_zero]

theorem projection (u v : H) :
    ⟪C.project U u,C.project U v⟫_ℂ = ⟪u,C.project U v⟫_ℂ := by
  simpa only [map_zero,U.zero,gaussian_zero,one_mul] using C.compression U u v 0

theorem vacuum_pair (u v : H) (t : A) :
    ⟪C.project U u,U.W (C.test t) (C.project U v)⟫_ℂ =
      gaussian t * ⟪C.project U u,C.project U v⟫_ℂ := by
  rw [C.compression,C.projection]

omit [CompleteSpace H] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] in
lemma boosted (u v : H) (x y : A) :
    ⟪U.W (C.test y) u,U.W (C.test x) (U.W (C.test y) v)⟫_ℂ =
      phase y x * phase y x * ⟪u,U.W (C.test x) v⟫_ℂ := by
  rw [U.mul,inner_smul_right,U.pairing C.law,C.law.right, X.diag,
    C.ccr,mul_one,add_sub_cancel_right,mul_assoc]

omit [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] in
lemma phase_fourier (x w : A) :
    phase (Real.pi • Complex.I • w) x * phase (Real.pi • Complex.I • w) x =
      Complex.exp ((↑(-2 * Real.pi * ⟪x,w⟫_ℝ) * Complex.I)) := by
  rw [phase,← Complex.exp_add,real_inner_comm]
  change _ = Complex.exp ((↑(-2 * Real.pi * (⟪w,x⟫_ℂ).re) * Complex.I))
  simp only [inner_smul_left_eq_smul,inner_smul_left,Complex.real_smul,
    Complex.conj_I,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.neg_re,
    Complex.neg_im,Complex.I_re,Complex.I_im]
  congr 1
  push_cast
  ring


/-- Totality requires continuity of the representation. For a vector
orthogonal to every translate, the Fourier transform of its vacuum-weighted
characteristic vanishes on all frequencies. Inversion at zero then suffices. -/
theorem total (u : H)
    (h : ∀ y v, ⟪u,U.W (C.test y) (C.project U v)⟫_ℂ = 0) : u = 0 := by
  let F (x : A) := gaussian x * ⟪u,U.W (C.test x) u⟫_ℂ
  have hf : Continuous F := (show Continuous (gaussian (A := A)) by unfold gaussian; fun_prop).mul
    (continuous_const.inner ((U.cont u).comp C.cont))
  have hi : Integrable F := by
    refine ((gaussian_integrable (A := A)).norm.mul_const (‖u‖ * ‖u‖)).mono'
      hf.aestronglyMeasurable (.of_forall fun x => ?_)
    unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa using norm_inner_le_norm (𝕜 := ℂ) u (U.W (C.test x) u)) (norm_nonneg _)
  have he : 𝓕 F = 0 := by
    funext w
    let y := Real.pi • Complex.I • w
    have hh := h (-y) (U.W (C.test y) u)
    rw [map_neg,← (U.W (C.test y)).inner_map_map, U.inverse C.law,C.pairing] at hh
    have hh' := (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (mass_ne_zero A))
    rw [Real.fourier_eq']
    refine Eq.trans ?_ hh'
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    dsimp only [F]
    rw [C.boosted,phase_fourier,smul_eq_mul]
    ring
  have hh := hf.fourierInv_fourier_eq hi (by rw [he]; exact integrable_zero _ _ _)
  rw [he] at hh
  have hh' := congrFun hh 0
  rw [Real.fourierInv_eq] at hh'
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simpa only [F,Pi.zero_apply,gaussian_zero,one_mul,map_zero,U.zero,smul_zero,integral_zero] using hh'.symm


def ground : Submodule ℂ H where
  carrier := {v | ∀ u, ⟪C.project U u,v⟫_ℂ = ⟪u,v⟫_ℂ}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy u
    rw [inner_add_right,inner_add_right,hx u,hy u]
  smul_mem' := by
    intro c x hx u
    rw [inner_smul_right,inner_smul_right,hx u]

omit [CompleteSpace H] in
theorem ground_closed : IsClosed (C.ground U : Set H) := by
  change IsClosed {v : H | ∀ u, ⟪C.project U u,v⟫_ℂ = ⟪u,v⟫_ℂ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)

instance : CompleteSpace (C.ground U) := (C.ground_closed U).completeSpace_coe

theorem symmetric (u v : H) :
    ⟪C.project U u,v⟫_ℂ = ⟪u,C.project U v⟫_ℂ := by
  rw [← C.projection,← inner_conj_symm (𝕜 := ℂ) (C.project U u) (C.project U v),
    C.projection,inner_conj_symm]

theorem fixed {v : H} (hv : v ∈ C.ground U) : C.project U v = v := by
  apply ext_inner_left ℂ
  intro w
  rw [← C.symmetric]
  exact hv w

theorem projected_mem (v : H) : C.project U v ∈ C.ground U :=
  fun u => C.projection U u v

theorem ground_gram {u v : H} (hu : u ∈ C.ground U) (hv : v ∈ C.ground U) (a b : A) :
    ⟪U.W (C.test a) u,U.W (C.test b) v⟫_ℂ =
      phase a b * gaussian (b-a) * ⟪u,v⟫_ℂ := by
  rw [U.pairing C.law,C.ccr,← map_sub,mul_assoc]
  have h := C.vacuum_pair U u v (b-a)
  rw [C.fixed U hu,C.fixed U hv] at h
  rw [h]

end Chart
end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Chart
open Boson PositiveKernel
open scoped InnerProductSpace ComplexConjugate

variable {A H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {X : System}
    (C : Chart X A)

def vac : Family X Unit := fun _ _ x => gaussian (C.test.symm x)

lemma vacuum_normal : Normal X C.vac := by
  constructor
  · intro i j
    exact (show Continuous (gaussian (A := A)) by unfold gaussian; fun_prop).comp C.inv
  intro I _ a x
  let e : Unit → A := fun _ => 0
  have h := (coherentIn_normal e e).pos a (fun i => C.test.symm (x i))
  convert h using 1
  ext i j
  have hp (u v : X.V) : X.phase u v = phase (C.test.symm u) (C.test.symm v) := by
    rw [← C.ccr,C.test.apply_symm_apply,C.test.apply_symm_apply]
  change X.phase _ _ * gaussian _ =
    (modes e).phase (C.test.symm _) (C.test.symm _) * coherentIn (0:A) 0 _
  have hv (v : A) : coherentIn (0:A) 0 v = gaussian v := by
    simp only [coherentIn,coh_self,one_mul,moment,Form.zero_left,Form.zero_right,sub_zero,zero_sub]
    change Complex.exp (- (⟪v,v⟫_ℂ / 2)) = gaussian v
    rw [ip_square,gaussian,neg_div,Complex.ofReal_pow]
  rw [hp,phase_std,map_sub]
  exact congrArg (_ * ·) (hv _).symm

abbrev gram := characteristicKernel X C.vac

instance positive : Fact (PositiveKernel C.gram) := ⟨C.vacuum_normal.positiveKernel⟩

/-- Irreducible oscillator constructed as the completed coherent span. -/
abbrev Space := Hilbert C.gram

def ket (x : X.V) : C.Space := ray C.gram ((),x)

theorem ket_inner (x y : X.V) :
    ⟪C.ket x,C.ket y⟫_ℂ = X.phase x y * gaussian (C.test.symm (y-x)) :=
  ray_ip (g := C.gram) ((),x) ((),y)

@[simp] theorem ket_self (x : X.V) : ⟪C.ket x,C.ket x⟫_ℂ = 1 := by
  rw [C.ket_inner,sub_self,map_zero,gaussian_zero,X.diag,mul_one]

theorem by_kets {p : C.Space → Prop} (hp : IsClosed {x | p x}) (hz : p 0)
    (ha : ∀ x y, p x → p y → p (x+y)) (hm : ∀ c : ℂ, ∀ x, p x → p (c • x))
    (hr : ∀ x, p (C.ket x)) : ∀ x, p x :=
  by_rays hp hz ha hm (fun a => hr a.2)

def weyl : Regular X C.Space :=
  (C.vacuum_normal.translation C.law).choose

@[simp] theorem generate (x : X.V) : C.weyl.W x (C.ket 0) = C.ket x :=
  (C.vacuum_normal.translation C.law).choose_spec () x

theorem weyl_ket (x y : X.V) :
    C.weyl.W x (C.ket y) = X.phase y x • C.ket (x+y) := by
  rw [← C.generate y,C.weyl.mul,C.generate]

theorem vac_eval (x : X.V) :
    ⟪C.ket 0,C.weyl.W x (C.ket 0)⟫_ℂ = gaussian (C.test.symm x) := by
  rw [C.generate,C.ket_inner,C.law.left_zero,sub_zero,one_mul]

theorem ext_kets {v w : C.Space} (h : ∀ x, ⟪C.ket x,v⟫_ℂ = ⟪C.ket x,w⟫_ℂ) : v = w := by
  apply ext_inner_left ℂ
  refine C.by_kets (p := fun u => ⟪u,v⟫_ℂ = ⟪u,w⟫_ℂ)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    (by simp) ?_ ?_ h
  · intro x y hx hy
    rw [inner_add_left,inner_add_left,hx,hy]
  · intro c x hx
    rw [inner_smul_left,inner_smul_left,hx]

theorem eq_on_kets (S T : C.Space →L[ℂ] H)
    (h : ∀ x, S (C.ket x) = T (C.ket x)) : S = T := by
  apply ContinuousLinearMap.ext
  refine C.by_kets (p := fun u => S u = T u)
    (isClosed_eq S.continuous T.continuous) (by simp) ?_ ?_ h
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
  · intro c x hx
    rw [map_smul,map_smul,hx]

variable [CompleteSpace H] (U : Regular X H)

/-- Every unit vector with the vacuum characteristic generates one
isometric copy of the standard oscillator. -/
theorem copy {v : H} (hv : ∀ x, ⟪v,U.W x v⟫_ℂ = gaussian (C.test.symm x)) :
    ∃ T : C.Space →ₗᵢ[ℂ] H, (∀ x, T (C.ket x) = U.W x v) ∧
      ∀ x w, T (C.weyl.W x w) = U.W x (T w) := by
  obtain ⟨T,hT⟩ := PositiveKernel.isometry (g := C.gram)
    (fun a : Unit × X.V => U.W a.2 v) (fun a b => by rw [U.pairing C.law,hv]; rfl)
  have he (x : X.V) : T (C.ket x) = U.W x v := hT ((),x)
  refine ⟨T,he,fun x => ?_⟩
  refine C.by_kets (p := fun w => T (C.weyl.W x w) = U.W x (T w))
    (isClosed_eq (T.continuous.comp (C.weyl.W x).continuous)
      ((U.W x).continuous.comp T.continuous)) (by simp) ?_ ?_ ?_
  · intro a b ha hb
    rw [map_add,map_add,map_add,map_add,ha,hb]
  · intro c a ha
    rw [map_smul,map_smul,map_smul,map_smul,ha]
  · intro y
    rw [C.weyl_ket,map_smul,he,he,U.mul]

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Chart
open Boson MeasureTheory
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] InnerProductSpace.complexToReal

variable {A H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {X : System}
    (C : Chart X A) (U : Regular X H)

/- Orthogonality on the coherent sets gives orthogonality of their
closed linear spans. -/
omit [CompleteSpace H] in
lemma separate (S T : C.Space →ₗᵢ[ℂ] H)
    (h : ∀ x y, ⟪S (C.ket x),T (C.ket y)⟫_ℂ = 0) (u v : C.Space) :
    ⟪S u,T v⟫_ℂ = 0 := by
  have h₁ (x : X.V) : ∀ w, ⟪S (C.ket x),T w⟫_ℂ = 0 := by
    refine C.by_kets (p := fun w => ⟪S (C.ket x),T w⟫_ℂ = 0)
      (isClosed_eq (continuous_const.inner T.continuous) continuous_const) (by simp) ?_ ?_ (h x)
    · intro a b ha hb
      rw [map_add,inner_add_right,ha,hb,add_zero]
    · intro c a ha
      rw [map_smul,inner_smul_right,ha,mul_zero]
  refine C.by_kets (p := fun w => ⟪S w,T v⟫_ℂ = 0)
    (isClosed_eq (S.continuous.inner continuous_const) continuous_const) (by simp) ?_ ?_
      (fun x => h₁ x v) u
  · intro a b ha hb
    rw [map_add,inner_add_left,ha,hb,add_zero]
  · intro c a ha
    rw [map_smul,inner_smul_left,ha,mul_zero]

variable [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]

theorem ground_unit {v : H} (hv : v ∈ C.ground U) (hn : ‖v‖ = 1) (y : X.V) :
    ⟪v,U.W y v⟫_ℂ = gaussian (C.test.symm y) := by
  have h := C.ground_gram U hv hv 0 (C.test.symm y)
  rw [map_zero,U.zero,C.test.apply_symm_apply,sub_zero,ip_one hn,mul_one] at h
  simpa [phase] using h

theorem ground_total {I : Type} (b : HilbertBasis I ℂ (C.ground U))
    (u : H) (h : ∀ i y, ⟪u,U.W y (b i)⟫_ℂ = 0) : u = 0 := by
  refine C.total U u (fun y v => ?_)
  let z : C.ground U := ⟨C.project U v,C.projected_mem U v⟩
  let L := (innerSL ℂ u).comp ((U.W (C.test y)).toContinuousLinearMap.comp
    (C.ground U).subtypeL)
  have he (i : I) : L (b i) = 0 := h i _
  have hh := L.hasSum (b.hasSum_repr z)
  simp only [map_smul,he,smul_zero] at hh
  exact hh.unique hasSum_zero

theorem sum_copies {I : Type} (b : HilbertBasis I ℂ (C.ground U)) :
    ∃ T : I → C.Space →ₗᵢ[ℂ] H, IsHilbertSum ℂ (fun _ : I => C.Space) T ∧
      ∀ i x w, T i (C.weyl.W x w) = U.W x (T i w) := by
  choose T hT hw using fun i => C.copy U
    (C.ground_unit U (b i).property (b.orthonormal.norm_eq_one i))
  refine ⟨T,IsHilbertSum.mk ?_ ?_,hw⟩
  · intro i j hij
    apply C.separate
    intro x y
    rw [hT,hT]
    have h := C.ground_gram U (b i).property (b j).property (C.test.symm x) (C.test.symm y)
    have hi : ⟪(b i : H),(b j : H)⟫_ℂ = 0 := b.orthonormal.inner_eq_zero hij
    rwa [C.test.apply_symm_apply,C.test.apply_symm_apply,hi,mul_zero] at h
  rw [top_le_iff,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro u hu
  refine C.ground_total U b u (fun i y => ?_)
  exact (Submodule.mem_orthogonal' _ u).mp hu _ (Submodule.mem_iSup_of_mem i
    (show U.W y (b i) ∈ LinearMap.range (T i).toLinearMap from ⟨C.ket y,hT i y⟩))

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator
open Boson
open scoped InnerProductSpace ComplexConjugate

abbrev Tensor (I F : Type) [NormedAddCommGroup F] := lp (fun _ : I => F) 2

variable {A H F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {X : System}

omit [CompleteSpace F] [CompleteSpace H] in
lemma transfer_inner {I : Type} [DecidableEq I] (T : H ≃ₗᵢ[ℂ] Tensor I F)
    (v : H) (u : F) (i : I) :
    ⟪u,T v i⟫_ℂ = ⟪T.symm (lp.single 2 i u),v⟫_ℂ := by
  rw [← T.inner_map_map,T.apply_symm_apply,lp.inner_single_left]

omit [CompleteSpace F] in
lemma weyl_adjoint (U : Regular X F) (h : Law X) (x : X.V) (u v : F) :
    ⟪u,U.W x v⟫_ℂ = ⟪U.W (-x) u,v⟫_ℂ := by
  rw [← (U.W x).inner_map_map (U.W (-x) u),U.inverse h]

/-- Stone–von Neumann with multiplicity for finite-mode CCR. No
separability or cyclic vector is assumed for the given representation. -/
theorem stone_von_neumann [FiniteDimensional ℝ A] (C : Chart X A) (U : Regular X H) :
    ∃ (I : Type) (T : H ≃ₗᵢ[ℂ] Tensor I C.Space),
      ∀ x v i, T (U.W x v) i = C.weyl.W x (T v i) := by
  classical
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  obtain ⟨S,b,_⟩ := exists_hilbertBasis ℂ (C.ground U)
  obtain ⟨T,hT,hw⟩ := C.sum_copies U b
  refine ⟨S,hT.linearIsometryEquiv,fun x v i => ?_⟩
  apply ext_inner_left ℂ
  intro w
  rw [transfer_inner,hT.linearIsometryEquiv_symm_apply_single,weyl_adjoint U C.law,
    weyl_adjoint C.weyl C.law,transfer_inner,hT.linearIsometryEquiv_symm_apply_single,hw]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Chart
open Boson MeasureTheory
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] InnerProductSpace.complexToReal

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℝ A] {X : System} (C : Chart X A)

section
variable [MeasurableSpace A] [BorelSpace A]

lemma vacuum_overlap :
    ⟪C.ket 0,C.project C.weyl (C.ket 0)⟫_ℂ = 1 := by
  rw [C.pairing]
  have hh (x : A) :
      gaussian x * ⟪C.ket 0,C.weyl.W (C.test x) (C.ket 0)⟫_ℂ =
        Complex.exp (-((‖x‖:ℂ)^2)) * phase x 0 := by
    rw [C.vac_eval,C.test.symm_apply_apply,gaussian,← Complex.exp_add]
    simp only [phase,inner_zero_right,Complex.zero_im,Complex.ofReal_zero,zero_mul,
      Complex.exp_zero,mul_one]
    congr 1
    ring
  simp_rw [hh]
  rw [window]
  simp [inv_mul_cancel₀ (mass_ne_zero A)]

lemma vacuum_fixed : C.project C.weyl (C.ket 0) = C.ket 0 := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,C.projection,C.symmetric,
    C.vacuum_overlap,C.ket_self]
  ring

theorem vacuum_rank_one (v : C.Space) :
    C.project C.weyl v = ⟪C.ket 0,v⟫_ℂ • C.ket 0 := by
  apply C.ext_kets
  intro x
  rw [inner_smul_right,C.ket_inner,C.law.right_zero,one_mul,zero_sub,
    ← C.generate x]
  have hn := weyl_adjoint C.weyl C.law (-x) (C.ket 0) (C.project C.weyl v)
  rw [neg_neg] at hn
  rw [← hn]
  have hh := C.compression C.weyl (C.ket 0) v (C.test.symm (-x))
  rw [C.test.apply_symm_apply,C.vacuum_fixed,← C.symmetric,C.vacuum_fixed] at hh
  rw [hh,mul_comm]

end

theorem scalar_commutant (D : C.Space →L[ℂ] C.Space)
    (h : ∀ x v, D (C.weyl.W x v) = C.weyl.W x (D v)) :
    ∀ v, D v = ⟪C.ket 0,D (C.ket 0)⟫_ℂ • v := by
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  have hp (v : C.Space) : D (C.project C.weyl v) = C.project C.weyl (D v) := by
    rw [project,project,map_smul,← D.integral_comp_comm (C.integrable C.weyl v)]
    simp_rw [map_smul,h]
  have h0 := hp (C.ket 0)
  rw [C.vacuum_fixed,C.vacuum_rank_one] at h0
  let c := ⟪C.ket 0,D (C.ket 0)⟫_ℂ
  have he : D = c • (1 : C.Space →L[ℂ] C.Space) := by
    apply C.eq_on_kets
    intro x
    change D (C.ket x) = c • C.ket x
    rw [← C.generate x,h,h0,map_smul]
  exact fun v => DFunLike.congr_fun he v

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator
open Boson
open scoped InnerProductSpace ComplexConjugate

variable {I J F G : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

abbrev Op (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

namespace Tensor

omit [InnerProductSpace ℂ F] in
theorem ext {u v : Tensor I F} (h : ∀ i, u i = v i) : u = v :=
  lp.ext (funext h)

theorem mapped (T : F →L[ℂ] G) (v : Tensor I F) :
    Memℓp (fun i : I => T (v i)) 2 := by
  apply ((lp.memℓp v).const_smul ‖T‖).mono'
  intro i
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  exact T.le_opNorm _

def amplify (I : Type) (T : F →L[ℂ] G) : Tensor I F →L[ℂ] Tensor I G :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨_,mapped T v⟩
      map_add' := fun x y => ext (fun i => map_add T (x i) (y i))
      map_smul' := fun c x => ext (fun i => map_smul T c (x i)) } ‖T‖ (fun v => by
    rw [← Real.norm_of_nonneg (norm_nonneg T),← norm_smul]
    apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    intro i
    change ‖T (v i)‖ ≤ ‖‖T‖ • v i‖
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    exact T.le_opNorm _)

@[simp] lemma apply_amp (T : F →L[ℂ] G) (v : Tensor I F) (i : I) :
    amplify I T v i = T (v i) := rfl

lemma single [DecidableEq I] (T : F →L[ℂ] G) (i : I) (v : F) :
    amplify I T (lp.single 2 i v) = lp.single 2 i (T v) := by
  apply ext
  intro j
  by_cases h : j = i
  · subst j; simp [apply_amp,lp.single_apply]
  · simp [apply_amp,lp.single_apply,h]

def incl [DecidableEq I] (i : I) : F →L[ℂ] Tensor I F :=
  lp.singleContinuousLinearMap ℂ (fun _ : I => F) 2 i

def coord (i : I) : Tensor I F →L[ℂ] F := lp.evalCLM ℂ (fun _ : I => F) 2 i

lemma coord_apply (v : Tensor I F) (i : I) : coord i v = v i := rfl

lemma incl_apply [DecidableEq I] (i : I) (v : F) :
    incl i v = (lp.single 2 i v : Tensor I F) := rfl

theorem inner_sum (T : F →L[ℂ] G) (u : Tensor I G) (v : Tensor I F) :
    HasSum (fun i => ⟪u i,T (v i)⟫_ℂ) ⟪u,amplify I T v⟫_ℂ :=
  lp.hasSum_inner u (amplify I T v)

theorem norm_sum (v : Tensor I F) : HasSum (fun i => ‖v i‖^2) (‖v‖^2) := by
  have h := (lp.hasSum_inner (𝕜 := ℂ) v v).mapL Complex.reCLM
  simpa only [ip_square,Complex.reCLM_apply,Complex.ofReal_re] using h


variable {X : System}

/-- The ancillary identity tensor factor is indexed by an arbitrary
orthonormal basis. The output component is the original Weyl action. -/
def lifts (I : Type) (U : Regular X F) : Regular X (Tensor I F) where
  W x := (amplify I (U.W x).toContinuousLinearMap).toLinearMap.isometryOfInner
    (fun a b => by
      rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
      exact tsum_congr fun i => (U.W x).inner_map_map (a i) (b i))
  zero v := ext fun i => U.zero (v i)
  mul x y v := ext fun i => U.mul x y (v i)
  cont v := by
    apply Schmidt.continuous_of_kernel
    simp only [lp.inner_eq_tsum]
    exact continuous_tsum (f := fun i (p : X.V × X.V) =>
        ⟪U.W p.1 (v i),U.W p.2 (v i)⟫_ℂ) (fun i => ((U.cont (v i)).comp continuous_fst).inner
        ((U.cont (v i)).comp continuous_snd))
      (norm_sum v).summable (fun i p => by
        simpa only [LinearIsometry.norm_map,pow_two] using
          norm_inner_le_norm (𝕜 := ℂ) (U.W p.1 (v i)) (U.W p.2 (v i)))

@[simp] lemma lifts_apply (U : Regular X F) (v : Tensor I F) (x : X.V) (i : I) :
    (lifts I U).W x v i = U.W x (v i) := rfl

theorem ext_single [DecidableEq I] {S T : Tensor I F →L[ℂ] G}
    (h : ∀ (i : I) (v : F), S (incl i v) = T (incl i v)) : S = T :=
  lp.ext_continuousLinearMap (by norm_num : (2:ENNReal) ≠ ⊤)
    fun i => ContinuousLinearMap.ext (h i)

theorem one (I : Type) : amplify I (1 : Op F) = 1 := by
  exact ContinuousLinearMap.ext fun _ => ext fun _ => rfl

theorem add (I : Type) (S T : F →L[ℂ] G) :
    amplify I (S+T) = amplify I S + amplify I T :=
  ContinuousLinearMap.ext fun _ => ext fun _ => rfl

theorem scale (I : Type) (c : ℂ) (T : F →L[ℂ] G) :
    amplify I (c • T) = c • amplify I T :=
  ContinuousLinearMap.ext fun _ => ext fun _ => rfl

theorem comp {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (I : Type) (S : G →L[ℂ] K) (T : F →L[ℂ] G) :
    amplify I (S.comp T) = (amplify I S).comp (amplify I T) :=
  ContinuousLinearMap.ext fun _ => ext fun _ => rfl

end Tensor
end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexConjugate

variable {A H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {X : System} {I J : Type}

variable [FiniteDimensional ℝ A] (C : Chart X A)

/-- An intertwiner of amplifications is scalar on the oscillator
in each matrix entry of the ancillary indices. -/
theorem commutant_blocks [DecidableEq I]
    (D : Tensor I C.Space →L[ℂ] Tensor J C.Space)
    (h : ∀ x v, D ((lifts I C.weyl).W x v) = (lifts J C.weyl).W x (D v))
    (i : I) (j : J) (v : C.Space) :
    D (incl i v) j = ⟪C.ket 0,D (incl i (C.ket 0)) j⟫_ℂ • v := by
  let B : Op C.Space := (coord j).comp (D.comp (incl i))
  have hb (x : X.V) (w : C.Space) : B (C.weyl.W x w) = C.weyl.W x (B w) := by
    have hh : (lifts I C.weyl).W x (incl i w) = incl i (C.weyl.W x w) :=
      Tensor.single (C.weyl.W x).toContinuousLinearMap i w
    change D (incl i (C.weyl.W x w)) j = _
    rw [← hh,h]
    rfl
  exact C.scalar_commutant B hb v

theorem commutant (D : Tensor I C.Space →L[ℂ] Tensor J C.Space)
    (h : ∀ x v, D ((lifts I C.weyl).W x v) = (lifts J C.weyl).W x (D v))
    (B : Op C.Space) (v : Tensor I C.Space) :
    D (amplify I B v) = amplify J B (D v) := by
  classical
  have he : D.comp (amplify I B) = (amplify J B).comp D := by
    apply ext_single
    intro i w
    apply Tensor.ext
    intro j
    have hh : amplify I B (incl i w) = incl i (B w) := Tensor.single _ _ _
    change D (amplify I B (incl i w)) j = B (D (incl i w) j)
    rw [hh,commutant_blocks C D h,commutant_blocks C D h i j w,map_smul]
  exact DFunLike.congr_fun he v

namespace Orbit

variable (U : Regular X H) (v : H)

def annihilator : Submodule ℂ H where
  carrier := {u | ∀ x, ⟪u,U.W x v⟫_ℂ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    rw [inner_add_left,ha x,hb x,add_zero]
  smul_mem' := by
    intro c a ha x
    rw [inner_smul_left,ha x,mul_zero]

lemma closed : IsClosed (annihilator U v : Set H) := by
  change IsClosed {u | ∀ x, ⟪u,U.W x v⟫_ℂ = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq (continuous_id.inner continuous_const) continuous_const

lemma stable (h : Law X) {u : H} (hu : u ∈ annihilator U v) (x : X.V) :
    U.W x u ∈ annihilator U v := by
  intro y
  rw [U.pairing h,hu _,mul_zero]

variable [CompleteSpace H]

instance complete : CompleteSpace (annihilator U v) := (closed U v).completeSpace_coe

lemma intertwines (h : Law X) (x : X.V) (w : H) :
    (annihilator U v).starProjection (U.W x w) =
      U.W x ((annihilator U v).starProjection w) := by
  let K := annihilator U v
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (stable U v h (Submodule.starProjection_apply_mem _ _) x) ?_
  rw [← map_sub,Submodule.mem_orthogonal]
  intro y hy
  rw [weyl_adjoint U h]
  exact (Submodule.mem_orthogonal _ _).mp (K.sub_starProjection_mem_orthogonal w)
    _ (stable U v h hy (-x))

end Orbit


/-- The irreducible Weyl family separates normal functionals. We use the
projection on the orthogonal complement of an amplified Weyl orbit,
avoiding any implicit use of von Neumann's bicommutant theorem. -/
theorem separates (u v : Tensor I C.Space)
    (h : ∀ x, ⟪u,(lifts I C.weyl).W x v⟫_ℂ = 0) (B : Op C.Space) :
    ⟪u,amplify I B v⟫_ℂ = 0 := by
  let U := lifts I C.weyl
  let K := Orbit.annihilator U v
  have hu : K.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr h
  have hv : K.starProjection v = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff K).mpr
    intro w hw
    simpa only [U.zero] using (show ⟪w,U.W 0 v⟫_ℂ = 0 from hw 0)
  have he := commutant C K.starProjection (Orbit.intertwines U v C.law) B v
  rw [← hu,K.inner_starProjection_left_eq_right,he,hv,map_zero,inner_zero_right]

end GaussianActivation.Oscillator

end
