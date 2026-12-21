module

public import GaussianActivationFull.WeakCCR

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

/-- Means and symmetrized, centered second moments. Only the first-order
operator domains are needed for this quadratic form convention. -/
def VectorMoments (v : H) (W : Cross A) (d : A →ₗ[ℝ] ℝ) : Prop :=
  ⟪v,v⟫_ℂ = 1 ∧ ∃ r : A → H, (∀ x, Field C U x v (r x)) ∧
    (∀ x, ⟪v,r x⟫_ℂ = (d x:ℂ)) ∧
    ∀ x y, (⟪r x,r y⟫_ℂ).re - d x * d y = W x y

variable {C U x} {y : A} {v a b : H} {W : Cross A} {d : A →ₗ[ℝ] ℝ}

lemma Field.first (h : Field C U x v a) :
    HasDerivAt (along (coeff C U v) x) (⟪v,a⟫_ℂ*Complex.I) 0 := by
  have k := (hasDerivAt_const (0:ℝ) v).inner ℂ h
  rw [inner_zero_left,add_zero,inner_smul_right,mul_comm] at k
  exact k

lemma Field.moment_pair (hx : Field C U x v a) (hy : Field C U y v b) (hn : ⟪v,v⟫_ℂ = 1)
    (hxy : (⟪a,b⟫_ℂ).re - d x * d y = W x y) :
    ⟪a,b⟫_ℂ = (W x y:ℂ) + (((omega A x y:ℂ)*Complex.I) + (d x:ℂ)*d y) := by
  have k := congrArg Complex.im (weak_ccr hx hy hn)
  rw [Complex.sub_im,← inner_conj_symm (𝕜 := ℂ) b a,Complex.conj_im] at k
  apply Complex.ext <;> simp [Complex.mul_im,Complex.mul_re] at k ⊢ <;> linarith

lemma VectorMoments.diff (h : VectorMoments C U v W d) :
    Differential (coeff C U v) W d := by
  obtain ⟨hn,r,hr,he,hc⟩ := h
  have hz : coeff C U v 0 = 1 := by rw [coeff,map_zero,U.zero,hn]
  have ht (x : A) : HasDerivAt (along (coeff C U v) x) ((d x:ℂ)*Complex.I) 0 := by
    rw [← he]
    exact (hr x).first
  refine ⟨hz,ht,fun x y => ?_⟩
  have hs := ((hr x).cross_limit (hr y)).sub
    (correction (continuous_coeff C U v).continuousAt hz ht x y)
  rw [(hr x).moment_pair (hr y) hn (hc x y),add_sub_cancel_right] at hs
  exact hs.congr fun p => by rw [step_expansion C U x v hn y p,add_sub_cancel_right]

lemma Differential.moments [CompleteSpace H] (h : Differential (coeff C U v) W d) :
    VectorMoments C U v W d := by
  have hn := h.zero
  rw [coeff,map_zero,U.zero] at hn
  have ht (x y : A) : Tendsto (fun p : ℝ × ℝ => ⟪step C U x v p.1,step C U y v p.2⟫_ℂ)
      grid (𝓝 ((W x y:ℂ) + (((omega A x y:ℂ)*Complex.I) + (d x:ℂ)*d y))) :=
    ((h.mixed x y).add (correction (continuous_coeff C U v).continuousAt h.zero h.first x y)).congr
       fun p => (step_expansion C U x v hn y p).symm
  choose r hr using fun x => of_inner_limit C U x v _ (ht x x)
  refine ⟨hn,r,hr,fun x => ?_,fun x y => ?_⟩
  · exact mul_right_cancel₀ Complex.I_ne_zero ((hr x).first.unique (h.first x))
  rw [tendsto_nhds_unique ((hr x).cross_limit (hr y)) (ht x y)]
  simp [Complex.mul_re]

theorem differential_iff [CompleteSpace H] (C : Chart X A) (U : Regular X H) (v : H)
    (W : Cross A) (d : A →ₗ[ℝ] ℝ) :
    Differential (coeff C U v) W d ↔ VectorMoments C U v W d :=
  ⟨fun h => h.moments,fun h => h.diff⟩

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

def Moments (ρ : Trace C.Space) (W : Cross A) (d : A →ₗ[ℝ] ℝ) : Prop :=
  State ρ ∧ ∀ {J : Type} (v : Tensor J C.Space), dyad v v = ρ →
    VectorMoments C (lifts J C.weyl) v W d

def read (ρ : Trace C.Space) (x : A) := C.symbol ρ (C.test x)

lemma read_continuous (ρ : Trace C.Space) : Continuous (read C ρ) := by
  obtain ⟨J,v,w,rfl⟩ := expansion ρ
  exact continuous_const.inner (((lifts J C.weyl).cont w).comp C.cont)

theorem moments_iff (ρ : Trace C.Space) (W : Cross A) (d : A →ₗ[ℝ] ℝ) :
    Moments C ρ W d ↔ State ρ ∧ Differential (read C ρ) W d := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    obtain ⟨J,v,hv⟩ := h.1
    have hh := (k v hv.symm).diff
    rw [hv]
    exact hh
  rintro ⟨h,k⟩
  refine ⟨h,fun {J} v hv => ?_⟩
  rw [← hv] at k
  exact (differential_iff C (lifts J C.weyl) v W d).mp k

theorem moments_unique {ρ : Trace C.Space} {W V : Cross A} {d r : A →ₗ[ℝ] ℝ}
    (h : Moments C ρ W d) (k : Moments C ρ V r) : W = V ∧ d = r := by
  have hp := ((moments_iff _ _ _ _).mp h).2
  have hq := ((moments_iff _ _ _ _).mp k).2
  exact ⟨LinearMap.ext fun x => LinearMap.ext fun y =>
    Complex.ofReal_injective (tendsto_nhds_unique (hp.mixed x y) (hq.mixed x y)),
    LinearMap.ext fun x => Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero
      ((hp.first x).unique (hq.first x)))⟩

theorem gaussian_moments {ρ : Trace C.Space} {W : Cross A} {d : A →ₗ[ℝ] ℝ}
    (hs : Short.Symmetric W) (h : HasGaussian C W d ρ) : Moments C ρ W d := by
  rw [moments_iff,show read C ρ = characteristic W d from funext h.2]
  exact ⟨h.1,gaussian_differential hs d⟩

variable (D : Chart Y B) {N : Gaussian A B}

theorem covariance_action [FiniteDimensional ℝ B] {L : Channel C.Space D.Space}
    (hl : Acts C D N L) {ρ : Trace C.Space} {W : Cross A} {d : A →ₗ[ℝ] ℝ}
    (h : Moments C ρ W d) :
    Moments D (L.T ρ) (W.compl₁₂ N.M N.M + N.Y.reLin) (d.comp N.M + N.d) := by
  rw [moments_iff] at h ⊢
  refine ⟨⟨L.positive h.1.1,(L.tp _).trans h.1.2⟩,?_⟩
  have hf : Short.Symmetric N.Y.reLin := fun x y => by
    change (N.Y x y).re = (N.Y y x).re
    rw [← N.Y.herm,Complex.conj_re]
  have he : read D (L.T ρ) = fun x => characteristic N.Y.reLin N.d x * read C ρ (N.M x) := by
    funext x
    rw [read,hl,characteristic,show (N.Y.reLin x x:ℂ) = N.Y x x from N.Y.real_self x]
    rfl
  rw [he,add_comm (W.compl₁₂ _ _),add_comm (d.comp _)]
  exact (gaussian_differential hf N.d).mul (h.2.pull N.M)
    ((read_continuous C ρ).comp N.M.continuous_of_finiteDimensional).continuousAt

end GaussianActivation.Oscillator.Quadrature

end
