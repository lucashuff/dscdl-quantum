module

public import GaussianActivationFull.Differential

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

variable {W : Cross A} {d : A →ₗ[ℝ] ℝ}

lemma char_along (W : Cross A) (d : A →ₗ[ℝ] ℝ) (x : A) (s : ℝ) :
    along (characteristic W d) x s =
      Complex.exp (-((s:ℂ)^2*(W x x:ℂ))/2 + (s:ℂ)*((d x:ℂ)*Complex.I)) := by
  simp only [along,characteristic,map_smul,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  congr 1; ring

lemma split_pair (hs : Short.Symmetric W) (d : A →ₗ[ℝ] ℝ) (x y : A) (p : ℝ × ℝ) :
    atPair (characteristic W d) x y p = apart (characteristic W d) x y p *
        Complex.exp ((p.1:ℂ)*p.2*(W x y:ℂ)) := by
  simp only [atPair,apart,along,characteristic,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,map_neg,LinearMap.neg_apply,hs y x,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_sub,← Complex.exp_add]
  congr 1
  ring

theorem gaussian_differential (hs : Short.Symmetric W) (d : A →ₗ[ℝ] ℝ) :
    Differential (characteristic W d) W d := by
  have hz : characteristic W d 0 = 1 := by simp [characteristic]
  have h (u : A) : HasDerivAt (along (characteristic W d) u) ((d u:ℂ)*Complex.I) 0 := by
    have hu := hasDerivAt_id' ((0:ℝ):ℂ)
    have hh := (((((hu.pow 2).neg.mul_const (W u u:ℂ)).div_const 2).add
      (hu.mul_const ((d u:ℂ)*Complex.I))).cexp).comp_ofReal
    norm_num at hh
    exact hh.congr_of_eventuallyEq (Eventually.of_forall (char_along W d u))
  refine ⟨hz,h,fun x y => ?_⟩
  have hc (u : A) : Tendsto (along (characteristic W d) u) (𝓝 0) (𝓝 1) := by
    have he : along (characteristic W d) u 0 = 1 := by rw [along,zero_smul,hz]
    rw [← he]
    exact (h u).continuousAt
  have ht := (((hc (-x)).comp nearby_left).mul ((hc y).comp nearby_right)).mul
    (exp_limit (W x y))
  rw [one_mul,one_mul] at ht
  refine ht.congr (fun p => ?_)
  simp only [covDiff,split_pair hs,apart,Function.comp_apply,div_eq_mul_inv]
  ring

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

def coeff (v : H) (a : A) := ⟪v,U.W (C.test a) v⟫_ℂ

lemma continuous_coeff (v : H) : Continuous (coeff C U v) :=
  continuous_const.inner ((U.cont v).comp C.cont)

lemma inner_pair (v : H) (y : A) (p : ℝ × ℝ) :
    ⟪orbit C U x v p.1,orbit C U y v p.2⟫_ℂ =
      Complex.exp ((p.1:ℂ)*p.2*((omega A x y:ℂ)*Complex.I)) * atPair (coeff C U v) x y p := by
  rw [orbit,orbit,U.pairing C.law,C.ccr,← map_sub]
  unfold atPair coeff phase
  congr 2
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,omega_eq]
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,Complex.ofReal_mul]
  ring

def adjustment (f : A → ℂ) (x y : A) (p : ℝ × ℝ) :=
  (Complex.exp ((p.1:ℂ)*p.2*((omega A x y:ℂ)*Complex.I))-1)/((p.1:ℂ)*p.2) * atPair f x y p +
  ((along f (-x) p.1 - 1) / p.1) * ((along f y p.2 - 1) / p.2)

lemma step_expansion (v : H) (hn : ⟪v,v⟫_ℂ = 1) (y : A) (p : ℝ × ℝ) :
    ⟪step C U x v p.1,step C U y v p.2⟫_ℂ =
      covDiff (coeff C U v) x y p + adjustment (coeff C U v) x y p := by
  have he := adjoint_orbit C U x v v (-p.1)
  rw [neg_neg] at he
  rw [step_inner,inner_pair C U x v y p,← he,hn]
  simp only [covDiff,adjustment,apart,along,coeff,orbit,smul_neg,neg_smul,div_eq_mul_inv,mul_inv]
  ring

variable {f : A → ℂ} {d : A →ₗ[ℝ] ℝ}

lemma correction (hf : ContinuousAt f 0) (hz : f 0 = 1)
    (hd : ∀ u : A, HasDerivAt (along f u) ((d u:ℂ)*Complex.I) 0) (x y : A) :
    Tendsto (adjustment f x y) grid
      (𝓝 (((omega A x y : ℂ)*Complex.I) + (d x:ℂ)*d y)) := by
  have hu (u : A) := slope_limit (hd u) (show along f u 0 = 1 by rw [along,zero_smul,hz])
  have h := ((exp_limit ((omega A x y:ℂ)*Complex.I)).mul (pair_limit f x y hf hz)).add
    (((hu (-x)).comp tendsto_fst).mul ((hu y).comp tendsto_snd))
  rw [mul_one,map_neg,Complex.ofReal_neg,
    show (-((d x:ℂ))*Complex.I)*((d y:ℂ)*Complex.I) = (d x:ℂ)*d y by
      linear_combination (norm := ring) -((d x:ℂ)*d y)*Complex.I_sq] at h
  exact h

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

variable {C U x} {y : A} {v w a b : H}

lemma Field.cross_limit (h : Field C U x v a) (k : Field C U y w b) :
    Tendsto (fun p : ℝ × ℝ => ⟪step C U x v p.1,step C U y w p.2⟫_ℂ) grid (𝓝 ⟪a,b⟫_ℂ) := by
  have ht := (((field_iff _ _ _ _ _).mp h).comp tendsto_fst).inner (𝕜 := ℂ)
    (((field_iff _ _ _ _ _).mp k).comp tendsto_snd)
  rwa [inner_smul_left,inner_smul_right,Complex.conj_I,← mul_assoc,neg_mul,Complex.I_mul_I,
    neg_neg,one_mul] at ht

lemma neg_near : Tendsto (fun t : ℝ => -t) near near := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [neg_zero,id_eq,near] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({0}ᶜ : Set ℝ)) (tendsto_id (x:=𝓝 (0:ℝ))).neg)
  filter_upwards [self_mem_nhdsWithin] with t ht using neg_ne_zero.mpr ht

lemma reversed_grid : Tendsto (fun p : ℝ × ℝ => (-p.2,-p.1)) grid grid :=
  (neg_near.comp tendsto_snd).prodMk (neg_near.comp tendsto_fst)

lemma commutator_difference (C : Chart X A) (U : Regular X H) (x y : A) (v : H) (p : ℝ × ℝ)
    (hn : ⟪v,v⟫_ℂ = 1) :
    ⟪step C U x v p.1,step C U y v p.2⟫_ℂ -
    ⟪step C U y v (-p.2),step C U x v (-p.1)⟫_ℂ =
      ((Complex.exp ((p.1:ℂ)*p.2*((omega A x y:ℂ)*Complex.I))-1) / ((p.1:ℂ)*p.2) -
       (Complex.exp ((p.1:ℂ)*p.2*(-(omega A x y:ℂ)*Complex.I))-1) / ((p.1:ℂ)*p.2)) *
        atPair (coeff C U v) x y p := by
  have hs : omega A y x = -omega A x y := by
    rw [omega_eq,omega_eq,← inner_conj_symm (𝕜:=ℂ) x y,Complex.conj_im,neg_neg]
  rw [step_expansion C U x v hn y p,step_expansion C U y v hn x (-p.2,-p.1)]
  have he : atPair (coeff C U v) y x (-p.2,-p.1) = atPair (coeff C U v) x y p := by
    simp [atPair,sub_eq_add_neg,add_comm]
  simp only [covDiff,adjustment,he,apart,along,neg_neg,neg_smul,smul_neg,hs,Complex.ofReal_neg,
    neg_mul_neg,mul_comm (p.2:ℂ) (p.1:ℂ),div_neg]
  ring

/-- Form CCR on the common first-order domain. -/
theorem weak_ccr (hx : Field C U x v a) (hy : Field C U y v b) (hn : ⟪v,v⟫_ℂ = 1) :
    ⟪a,b⟫_ℂ - ⟪b,a⟫_ℂ = 2*(omega A x y:ℂ)*Complex.I := by
  have hz : coeff C U v 0 = 1 := by rw [coeff,map_zero,U.zero,hn]
  have h := (hx.cross_limit hy).sub ((hy.cross_limit hx).comp reversed_grid)
  have k := ((exp_limit ((omega A x y:ℂ)*Complex.I)).sub
    (exp_limit (-(omega A x y:ℂ)*Complex.I))).mul
    (pair_limit (coeff C U v) x y (continuous_coeff C U v).continuousAt hz)
  rw [mul_one,show (omega A x y:ℂ)*Complex.I - -(omega A x y:ℂ)*Complex.I =
    2*(omega A x y:ℂ)*Complex.I by ring] at k
  exact tendsto_nhds_unique_of_eventuallyEq h k
    (Eventually.of_forall fun p => commutator_difference C U x y v p hn)

end GaussianActivation.Oscillator.Quadrature

end
