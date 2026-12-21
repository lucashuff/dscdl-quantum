module

public import GaussianActivationFull.Separable

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable [DecidableEq I]

def sample (i j : I) (A : Op K) : Trace (Tensor I K) →L[ℂ] ℂ :=
  atOp ((incl i).comp (A.comp (coord j)))

omit [CompleteSpace K] in
lemma sample_dyad (i j : I) (A : Op K) (y : Tensor J (Tensor I K)) :
    sample i j A (dyad y y) = (dyad (cut y i) (cut y j)).val A := by
  change ⟪y,amplify J ((incl i).comp (A.comp (coord j))) y⟫_ℂ =
    ⟪cut y i,amplify J A (cut y j)⟫_ℂ
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [apply_amp,ContinuousLinearMap.comp_apply,incl_apply,lp.inner_single_right]
  rfl

omit [CompleteSpace K] in
lemma sample_product (i j : I) (A : Op K) (a : Tensor I ℂ) (x : K) :
    sample i j A (pure (place I x a) (place I x a)) =
    (pure (conj (a j) • x) (conj (a i) • x)).val A := by
  rw [sample,atOp_apply,pure_eval,pure_eval,ContinuousLinearMap.comp_apply,incl_apply,
    lp.inner_single_right,ContinuousLinearMap.comp_apply,coord_apply,place_apply,place_apply,
    map_smul,map_smul,inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,
    Complex.conj_conj,mul_left_comm]

variable {Y : System} {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℝ A] (D : Chart Y A)

/-- Transposing the finite reference of a separable operator preserves positivity. -/
theorem separable_swap (y : Tensor J (Tensor I D.Space)) (h : Separable (dyad y y)) :
    PositiveBlock (fun i j => dyad (cut y j) (cut y i)) := by
  apply (symbols_iff D _).mp
  constructor
  · intro i j
    exact (D.normal (show PositiveBlock (fun i j => dyad (cut y i) (cut y j)) from
      ⟨J,cut y,fun _ _ => rfl⟩)).cont j i
  intro L _ a z
  let F (ρ : Trace (Tensor I D.Space)) : Matrix L L ℂ :=
    Matrix.of fun i j => Y.phase (z i) (z j) *
      sample (a j) (a i) (D.weyl.W (z j-z i)).toContinuousLinearMap ρ
  have hc : Continuous F :=
    continuous_matrix fun i j => continuous_const.mul (sample _ _ _).continuous
  have hcv : Convex ℝ {τ | (F τ).PosSemidef} := by
    intro x hx w hw t u ht hu _
    have he : F (t • x + u • w) = t • F x + u • F w := by
      ext i j
      simp only [F,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,map_add,
        ← Complex.coe_smul,map_smul,mul_add,mul_smul_comm]
    change (F (t • x + u • w)).PosSemidef
    rw [he]
    exact (Matrix.PosSemidef.smul hx ht).add (Matrix.PosSemidef.smul hw hu)
  have hp : (F (dyad y y)).PosSemidef := by
    refine closure_minimal (convexHull_min ?_ hcv) (Matrix.posSemidef_is_closed.preimage hc) h
    rintro _ ⟨b,x,rfl⟩
    let v (i : I) := conj (b i) • x
    have hn := D.normal (show PositiveBlock (fun i j => pure (v i) (v j)) from
      ⟨Unit,fun i => incl () (v i),fun _ _ => rfl⟩)
    change (F _).PosSemidef
    unfold F
    simp_rw [sample_product]
    exact hn.pos a z
  unfold F at hp
  simp_rw [sample_dyad] at hp
  exact hp

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Short InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology
attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (e : I → A) (u : J → B)

theorem breaking_ppt {T : Channel (standard e).Space (standard u).Space}
    (h : IsAction (standard e) (standard u) (channel N e u) T.T)
    (hc : N.CP) (ht : EntanglementBreaking T) : N.PPT := by
  classical
  obtain ⟨K,b,_⟩ := exists_hilbertBasis ℂ (standard u).Space
  apply (ppt_iff_physical N e u b h).mpr
  intro L _ ρ hρ
  apply (trans_block b (fun i j => T.T (ρ i j))).mpr
  obtain ⟨P,v,hv⟩ := hρ
  obtain ⟨Q,y,hy,_⟩ := action_linked _ _ (valid N e u hc) h (Tensor.pack v)
  have he (i j : L) : T.T (ρ i j) = dyad (Tensor.cut y i) (Tensor.cut y j) := by
    simpa only [Tensor.cut_pack,← hv] using hy i j
  simp_rw [he]
  exact separable_swap _ y (ht _ _ hy)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Short InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology
attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (e : I → A) (u : J → B)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def symmetricForm {R : Cross V} (h : Short.Symmetric R) : Form V where
  val x y := R x y
  herm x y := by rw [Complex.conj_ofReal,h x y]
  add x y z := by rw [map_add,LinearMap.add_apply,Complex.ofReal_add]
  smul r x y := by rw [map_smul,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul]

def withReal {R : Cross V} (h : Short.Symmetric R) (F : Form V) :=
  (symmetricForm h).plus F.oddPart

lemma withReal_re {R : Cross V} (h : Short.Symmetric R) (F : Form V) (x y : V) :
    (withReal h F x y).re = R x y := by
  simp [withReal,Form.plus_apply,Form.odd_apply,symmetricForm]

lemma withReal_im {R : Cross V} (h : Short.Symmetric R) (F : Form V) (x y : V) :
    (withReal h F x y).im = (F x y).im := by
  simp [withReal,Form.plus_apply,Form.odd_apply,symmetricForm]

lemma withReal_diag {R : Cross V} (h : Short.Symmetric R) (F : Form V) (x : V) :
    withReal h F x x = R x x := by
  rw [← (withReal h F).real_self,withReal_re]

lemma withReal_positive {R : Cross V} {F : Form V} (h : Covers R F.imLin) :
    (withReal h.1 F).Positive := by
  intro x y
  rw [withReal_re,withReal_re,withReal_im]
  exact h.2 x y

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Short InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology
attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (e : I → A) (u : J → B)

open Spectral
variable {L : Type}

def measured {S : Cross B} (h : Covers S N.V.imLin) :=
  make (V := B) e (flat B) (@id B) N.M (N.V.plus (withReal h.1 N.V).flip) 0

omit [FiniteDimensional ℝ A] in
theorem measured_valid {S : Cross B} (h : Covers S N.V.imLin) :
    (measured N e h).Valid := by
  apply make_valid (V := B) e (flat B) (@id B) N.M _ _ continuous_id (fun _ _ => rfl)
  · intro x y
    change (1:ℂ) = Complex.exp (skew (N.V.plus (withReal h.1 N.V).flip) (x : B) (y : B))
    erw [skew_im,Form.plus_apply,Form.flip_apply,Complex.add_im,withReal_im,
      N.V.im_swap x y,add_neg_cancel,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
  · intro x y
    simpa only [Gaussian.V,Form.minus_apply,Form.plus_apply,add_sub_cancel_left] using
      (withReal_positive h).flip x y

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
theorem measured_action {S : Cross B} (h : Covers S N.V.imLin) (f : A → ℂ) (y : B) :
    (measured N e h).act f y = Complex.exp (-(S y y:ℂ)/2) * f (N.M y) := by
  change Complex.exp ((N.V y y - (N.V y y + withReal h.1 N.V y y))/2 +
    ((0 : B →ₗ[ℝ] ℝ) y:ℂ) * Complex.I) * _ = _
  rw [withReal_diag,LinearMap.zero_apply,Complex.ofReal_zero,zero_mul,add_zero,sub_add_cancel_left]
  rfl

omit [FiniteDimensional ℝ A] in
lemma prepared {R : Cross B} (h : Covers R N.C.imLin) :
    ∃ σ : Trace (standard u).Space, State σ ∧ ∀ y : B,
      (standard u).symbol σ y = Complex.exp (-(R y y:ℂ)/2 + (N.d y:ℂ) * Complex.I) := by
  have hp : ∀ x y : (modes u).V,
      (modes u).phase x y = Complex.exp (skew (withReal h.1 N.C) x y) := by
    intro x y
    erw [phase_eq N u x y,skew_im,skew_im,withReal_im]
  have ht := OneWay.gaussian_state (modes u) (@id B) (withReal h.1 N.C) N.d
    continuous_id (fun _ _ => rfl) hp (withReal_positive h)
  obtain ⟨σ,hσ,he⟩ := (state_iff (standard u) _).mp ht
  refine ⟨σ,hσ,fun y => ?_⟩
  rw [he]
  simp only [id_eq,OneWay.characteristic,withReal_diag]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
theorem split_action {R S : Cross B} (hs : Covers S N.V.imLin)
    (he : N.Y.reLin = R+S)
    {σ : Trace (standard u).Space} (hσ : ∀ y : B, (standard u).symbol σ y =
      Complex.exp (-(R y y:ℂ)/2 + (N.d y:ℂ) * Complex.I)) (f : A → ℂ) (y : B) :
    (channel N e u).act f y = (standard u).symbol σ y * (measured N e hs).act f y := by
  have hh : N.Y y y = (R y y : ℂ) + (S y y : ℂ) := by
    rw [← N.Y.real_self,← Complex.ofReal_add]
    exact congrArg Complex.ofReal (congrArg (fun X : Cross B => X y y) he)
  rw [action,hσ,measured_action,← mul_assoc,← Complex.exp_add,hh]
  congr 2
  ring

end GaussianActivation.Oscillator

end
