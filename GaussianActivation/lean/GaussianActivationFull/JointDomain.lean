module

public import GaussianActivationFull.StrongCCR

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

variable {C U x} {y : A} {v a b : H}

lemma Field.direction_zero (C : Chart X A) (U : Regular X H) (v : H) : Field C U 0 v 0 := by
  unfold Field orbit
  simp only [smul_zero,map_zero,U.zero]
  exact hasDerivAt_const _ _

lemma Field.scale_direction (h : Field C U x v a) (s : ℝ) : Field C U (s • x) v (s • a) := by
  have hh := HasDerivAt.scomp_of_eq 0 h ((hasDerivAt_id' (0:ℝ)).mul_const s) (by simp)
  rw [one_mul,smul_comm s Complex.I] at hh
  exact hh.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    rw [Function.comp_apply,orbit,orbit,smul_smul])

lemma varying {u : ℝ → H} (hu : Tendsto u near (𝓝 b))
    (C : Chart X A) (U : Regular X H) (x : A) :
    Tendsto (fun t => U.W (C.test (t • x)) (u t)) near (𝓝 b) := by
  have hh := ((continuous_orbit C U x b).tendsto 0).mono_left
    (show near ≤ 𝓝 0 from nhdsWithin_le_nhds)
  rw [zero_time] at hh
  refine hh.congr_dist (by
    simpa only [orbit,LinearIsometry.dist_map,dist_self] using
      (tendsto_const_nhds (x:=b)).dist hu)

lemma direction_group (C : Chart X A) (U : Regular X H) (x y : A) (v : H) (t : ℝ) :
    orbit C U (x+y) v t =
      Complex.exp ((t:ℂ)^2 * ((omega A x y:ℂ)*Complex.I)) •
        U.W (C.test (t • x)) (orbit C U y v t) := by
  rw [orbit,orbit,U.mul,smul_add,map_add,smul_smul,C.ccr,phase,← Complex.exp_add,← omega_eq,
    map_smul (omega A),LinearMap.smul_apply,map_smul (omega A y),smul_eq_mul,smul_eq_mul,
    show omega A y x = -omega A x y by
      rw [omega_eq,omega_eq,← inner_conj_symm (𝕜:=ℂ) x y,Complex.conj_im,neg_neg],
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_neg,
    show (t:ℂ)^2 * ((omega A x y:ℂ)*Complex.I) +
      ((t:ℂ)*(t * -(omega A x y:ℂ)))*Complex.I = 0 by ring,Complex.exp_zero,one_smul]

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

variable {C U x} {y : A} {v a b : H}

lemma Field.add_direction (h : Field C U x v a) (k : Field C U y v b) :
    Field C U (x+y) v (a+b) := by
  let F := fun t : ℝ => U.W (C.test (t • x)) (orbit C U y v t)
  have hf : F 0 = v := by simp only [F,zero_time,zero_smul,map_zero,U.zero]
  have ht : HasDerivAt F (Complex.I • (a+b)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero,hf,smul_add]
    refine (((field_iff _ _ _ _ _).mp h).add
      (varying ((field_iff _ _ _ _ _).mp k) C U x)).congr fun t => ?_
    simp only [step,zero_add,F,← Complex.coe_smul,map_smul,map_sub,orbit,← smul_add]
    congr 1
    abel
  let z := (omega A x y:ℂ)*Complex.I
  have he : HasDerivAt (fun t : ℝ => Complex.exp ((t:ℂ)^2 * z)) 0 0 := by
    simpa using ((((hasDerivAt_id' ((0:ℝ):ℂ)).pow 2).mul_const z).cexp).comp_ofReal
  have hh := he.smul ht
  simp only [Complex.ofReal_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,
    Complex.exp_zero,one_smul,zero_smul,add_zero] at hh
  exact hh.congr_of_eventuallyEq (Eventually.of_forall fun t => direction_group C U x y v t)

def directions (C : Chart X A) (U : Regular X H) (v : H) : Submodule ℝ A where
  carrier := {x | ∃ w, Field C U x v w}
  zero_mem' := ⟨_,Field.direction_zero C U v⟩
  add_mem' := by
    rintro x y ⟨a,h⟩ ⟨b,k⟩
    exact ⟨_,h.add_direction k⟩
  smul_mem' := by
    rintro c x ⟨a,h⟩
    exact ⟨_,h.scale_direction c⟩

lemma directions_full (e : Axes C) (h : ∀ i, e.axis i ∈ directions C U v) (x : A) :
    x ∈ directions C U v := by
  rw [← e.basis.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  have ha : e.basis i ∈ directions C U v := by
    simpa only [Axes.axis,e.labels.apply_symm_apply,axesOf,Sum.elim_inl] using
      h (e.labels.symm (.inl i))
  have hb : Complex.I • e.basis i ∈ directions C U v := by
    simpa only [Axes.axis,e.labels.apply_symm_apply,axesOf,Sum.elim_inr] using
      h (e.labels.symm (.inr i))
  let z := e.basis.repr x i
  have hk : z • e.basis i = z.re • e.basis i + z.im • Complex.I • e.basis i := by
    rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]
  rw [hk]
  exact (directions C U v).add_mem ((directions C U v).smul_mem _ ha)
    ((directions C U v).smul_mem _ hb)

theorem full_action (e : Axes C) (h : ∀ i, e.axis i ∈ directions C U v) :
    ∃ R : A →ₗ[ℝ] H, ∀ x, Field C U x v (R x) := by
  choose R hR using (show ∀ x, ∃ w, Field C U x v w from directions_full e h)
  exact ⟨{ toFun := R
           map_add' := fun x y => (hR _).unique ((hR x).add_direction (hR y))
           map_smul' := fun c x => (hR _).unique ((hR x).scale_direction c) },hR⟩

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

variable {C U} {v : H}

lemma joint_moments (e : Axes C) (h : ∀ i, e.axis i ∈ directions C U v)
    (hn : ⟪v,v⟫_ℂ = 1) : ∃ W d, VectorMoments C U v W d := by
  obtain ⟨R,hr⟩ := full_action e h
  let d := ((metric H) v).comp R
  let W := (metric H).compl₁₂ R R - (LinearMap.mul ℝ ℝ).compl₁₂ d d
  refine ⟨W,d,hn,R,hr,fun x => ?_,fun x y => rfl⟩
  have he := (hr x).symmetric (hr x)
  have hi := congrArg Complex.im he
  rw [← inner_conj_symm (𝕜 := ℂ) (R x) v,Complex.conj_im] at hi
  apply Complex.ext
  · rw [Complex.ofReal_re]; rfl
  rw [Complex.ofReal_im]; linarith

lemma field_variance {W : Cross A} {d : A →ₗ[ℝ] ℝ} (h : VectorMoments C U v W d)
    {x : A} {a : H} (hx : Field C U x v a) :
    ‖a‖^2 = W x x + d x ^ 2 := by
  obtain ⟨_,r,hr,_,hs⟩ := h
  rw [hx.unique (hr x),← hs,ip_square,Complex.ofReal_re,pow_two (d x)]
  ring

lemma variance_order {W : Cross A} {d : A →ₗ[ℝ] ℝ} (h : VectorMoments C U v W d) :
    Short.Symmetric W := by
  obtain ⟨_,r,_,_,hs⟩ := h
  intro x y
  rw [← hs,← hs,← inner_conj_symm (𝕜:=ℂ) (r x) (r y),Complex.conj_re,mul_comm (d x)]

theorem physical_uncertainty {W : Cross A} {d : A →ₗ[ℝ] ℝ}
    (h : VectorMoments C U v W d) : Short.Covers W (omega A) := by
  refine ⟨variance_order h,fun x y => ?_⟩
  obtain ⟨hn,r,hr,he,hc⟩ := h
  let z (x : A) := r x - (d x:ℂ) • v
  have hz (x y : A) : ⟪z x,z y⟫_ℂ = (W x y:ℂ) + (omega A x y:ℂ)*Complex.I := by
    unfold z
    rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_sub_right,inner_smul_right,
      inner_smul_right,Complex.conj_ofReal,hn,he,← inner_conj_symm (𝕜:=ℂ) (r x) v,he,
      Complex.conj_ofReal,(hr x).moment_pair (hr y) hn (hc x y)]
    ring
  have hu := sq_nonneg ‖z x + Complex.I • z y‖
  have hp : (⟪z x + Complex.I • z y,z x + Complex.I • z y⟫_ℂ).re ≥ 0 := by
    rw [ip_square,Complex.ofReal_re]; exact hu
  have ha : omega A y x = -omega A x y := by
    rw [omega_eq,omega_eq,← inner_conj_symm (𝕜:=ℂ) x y,Complex.conj_im,neg_neg]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_I,
    hz,ha,Complex.ofReal_neg] at hp
  simp [Complex.mul_re,Complex.mul_im] at hp
  linarith

end GaussianActivation.Oscillator.Quadrature

end
