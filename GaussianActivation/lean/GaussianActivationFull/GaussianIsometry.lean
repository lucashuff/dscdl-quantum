module

public import GaussianActivationFull.GaussianDilation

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

lemma extend_tests (V : C.Space →ₗᵢ[ℂ] D.Space) (y : Y.V) (a : ℂ) (x : X.V)
    (h : ∀ u v, D.symbol (push V.toContinuousLinearMap (pure u v)) y =
      a * C.symbol (pure u v) x) (ρ : Trace C.Space) :
    D.symbol (push V.toContinuousLinearMap ρ) y = a * C.symbol ρ x := by
  let L := V.toContinuousLinearMap
  let B := (D.weyl.W y).toContinuousLinearMap
  let A := (C.weyl.W x).toContinuousLinearMap
  have he : L.adjoint.comp (B.comp L) = a • A := by
    ext v
    apply ext_inner_left ℂ
    intro u
    have hh : (push L (pure u v)).val B = a * (pure u v).val A := h u v
    rw [push_eval,pure_eval,pure_eval] at hh
    rw [smul_apply,inner_smul_right]
    exact hh
  change (push L ρ).val B = a * ρ.val A
  rw [push_eval,he,map_smul,smul_eq_mul]

def withVac {I : Type} (b : HilbertBasis I ℂ C.Space) : C.Space →ₗᵢ[ℂ] (C.prod U).Space :=
  (C.tensor U b).symm.toLinearIsometry.comp
    ((embedVac I (U.ket_self 0)).comp b.repr.toLinearIsometry)

lemma withVac_apply {I : Type} (b : HilbertBasis I ℂ C.Space) (x : C.Space) :
    withVac C U b x = C.vector U b x (U.ket 0) := rfl


end GaussianActivation.Williamson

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

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

include U in
theorem vacuum_isometry (R : B ≃ₗ[ℝ] PairSpace A E) (hr : ∀ x y, omega _ (R x) (R y) = omega B x y)
    (d : B →ₗ[ℝ] ℝ) :
    ∃ V : C.Space →ₗᵢ[ℂ] D.Space, ∀ ρ x,
      D.symbol (push V.toContinuousLinearMap ρ) (D.test x) =
      Complex.exp ((d x:ℂ)*Complex.I) * gaussian (R x).ofLp.2 *
      C.symbol ρ (C.test (R x).ofLp.1) := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ C.Space
  obtain ⟨H,hH⟩ := D.implement (C.prod U) (change D (C.prod U) R hr d)
  let V := H.symm.toLinearIsometry.comp (withVac C U b)
  refine ⟨V,fun ρ x => extend_tests C D V _ _ _ (fun u v => ?_) ρ⟩
  have hm := D.implemented_symbol (C.prod U) _ hH (C.product U (pure u v) U.vacuum) (D.test x)
  rw [change_gain,change_shift,Chart.prod_test,Chart.product_symbol] at hm
  change _ = _ * (C.symbol _ (C.test (R x).ofLp.1) *
    U.symbol U.vacuum (U.test (R x).ofLp.2)) at hm
  rw [vacuum_characteristic] at hm
  rw [Chart.vacuum,C.product_pure U b,push_pure] at hm
  rw [push_pure]
  exact hm.trans (by ring)


end GaussianActivation.Williamson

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

variable {N : Gaussian A B} (P : Dilation N E F)
    {L : Channel C.Space D.Space} {W : Cross A} {d : A →ₗ[ℝ] ℝ} {ρ : Trace C.Space}

def Acts (N : Gaussian A B) (L : Channel C.Space D.Space) :=
  ∀ ρ x, D.symbol (L.T ρ) (D.test x) =
    Complex.exp (-N.Y x x / 2 + (N.d x:ℂ) * Complex.I) * C.symbol ρ (C.test (N.M x))

lemma acts_iff {I J : Type} [Fintype I] [Fintype J] (e : I → A) (u : J → B)
    {L : Channel (standard e).Space (standard u).Space} :
    Acts (standard e) (standard u) N L ↔
      IsAction (standard e) (standard u) (channel N e u) L.T := by
  constructor
  · intro h σ
    funext x
    exact (h σ x).trans (action N e u _ x).symm
  intro h σ x
  exact (congrFun (h σ) x).trans (action N e u _ x)

lemma acts_exists [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] {I J : Type}
    [Fintype I] [Fintype J] (e : I → A) (u : J → B) (h : N.CP) :
    ∃! L, Acts (standard e) (standard u) N L := by
  simp_rw [acts_iff]
  exact channel_exists _ _ (valid N e u h)

lemma Dilation.gain_noise (x : B) :
    Complex.exp ((N.d x:ℂ) * Complex.I) * gaussian (P.Z x) =
      Complex.exp (-N.Y x x / 2 + (N.d x:ℂ) * Complex.I) := by
  rw [gaussian,← Complex.exp_add,add_comm]
  have he : ((‖P.Z x‖:ℂ)^2) = N.Y x x := by
    rw [← Complex.ofReal_pow,← metric_self,P.real]
    exact N.Y.real_self x
  rw [he]

lemma Dilation.gaussian_output (hl : Acts C D N L) (h : HasGaussian C W d ρ) :
    HasGaussian D (P.receiver W) (N.d + d.comp N.M) (L.T ρ) := by
  refine ⟨?_,fun x => ?_⟩
  · exact ⟨L.positive h.1.1,(L.tp _).trans h.1.2⟩
  rw [hl,h.2,characteristic,characteristic,← Complex.exp_add,Dilation.receiver,output_apply,P.real,
    LinearMap.add_apply,LinearMap.comp_apply,Complex.ofReal_add,Complex.ofReal_add]
  have he : (N.Y.reLin x x:ℂ) = N.Y x x := N.Y.real_self x
  rw [he]
  congr 1
  ring


end GaussianActivation.Williamson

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

variable {N : Gaussian A B} (P : Dilation N E F)
    {L : Channel C.Space D.Space} {W : Cross A} {d : A →ₗ[ℝ] ℝ} {ρ : Trace C.Space}

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

include U in
theorem Dilation.two_symbols (hl : Acts C D N L) :
    ∃ V : C.Space →ₗᵢ[ℂ] (G.prod D).Space,
      (∀ τ y, D.symbol (L.T τ) y =
        (G.prod D).symbol (push V.toContinuousLinearMap τ) (0,y)) ∧
      ∀ ρ x, (G.prod D).symbol (push V.toContinuousLinearMap ρ) (G.test x,0) =
        gaussian (P.extra x) * C.symbol ρ (C.test (P.input x)) := by
  obtain ⟨V,hv⟩ := vacuum_isometry C (G.prod D) U P.R P.symp (N.d.comp (right F B))
  refine ⟨V,fun τ y => ?_,fun ρ x => ?_⟩
  · obtain ⟨y,rfl⟩ := D.test.surjective y
    have hh := hv τ (pair 0 y)
    rw [Chart.prod_test,P.gain] at hh
    change (G.prod D).symbol _ (G.test 0,D.test y) =
      Complex.exp ((N.d y:ℂ)*Complex.I) * gaussian (P.Z y) * C.symbol τ (C.test (N.M y)) at hh
    rw [map_zero,P.gain_noise] at hh
    exact (hl τ y).trans hh.symm
  have hh := hv ρ (pair x 0)
  rw [Chart.prod_test,P.test] at hh
  change (G.prod D).symbol _ (G.test x,D.test 0) =
    Complex.exp ((N.d 0:ℂ)*Complex.I) * gaussian (P.extra x) *
      C.symbol ρ (C.test (P.input x)) at hh
  simpa only [map_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] using hh

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma Dilation.extra_symbol (h : HasGaussian C W d ρ) (x : F) :
    characteristic (P.environment W) (d.comp P.input) x =
      gaussian (P.extra x) * C.symbol ρ (C.test (P.input x)) := by
  rw [h.2,characteristic,characteristic,Dilation.environment,output_apply,metric_self,
    LinearMap.comp_apply,Complex.ofReal_add,Complex.ofReal_pow,gaussian,← Complex.exp_add]
  congr 1
  ring


end GaussianActivation.Williamson

end
