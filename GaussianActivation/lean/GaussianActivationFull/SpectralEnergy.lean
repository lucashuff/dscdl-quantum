module

public import GaussianActivationFull.SpectralReadout

@[expose] public section
noncomputable section

namespace GaussianActivation.Truncation
open Boson Oscillator Oscillator.Tensor InnerProductSpace Filter Real
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {ρ : Trace H} {a : HilbertBasis I ℂ H} {p : I → ℝ} {z : ℝ}

def portion (a : HilbertBasis I ℂ H) (p : I → ℝ) (u : Finset I) : Trace H :=
  ∑ i : u, (p i:ℂ) • Oscillator.pure (a i) (a i)

lemma portion_pair (a : HilbertBasis I ℂ H) (p : I → ℝ) (u : Finset I) (x y : H) :
    ⟪x,operator (portion a p u) y⟫_ℂ =
      ∑ i ∈ u, (p i:ℂ) * (⟪x,a i⟫_ℂ * ⟪a i,y⟫_ℂ) := by
  rw [portion,map_sum,_root_.sum_apply,_root_.inner_sum,
    ← Finset.sum_coe_sort u (fun i => (p i:ℂ) * (⟪x,a i⟫_ℂ * ⟪a i,y⟫_ℂ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,_root_.smul_apply,inner_smul_right,matrix_element,pure_eval,
    rankOne_apply,inner_smul_right]

lemma portion_remainder (hρ : State ρ) (h : Diagonal ρ a p) (u : Finset I) :
    Oscillator.Positive (ρ - portion a p u) := by
  apply (positive_operator _).mpr
  apply (positive_iff _).mpr
  intro x
  rw [map_sub,_root_.sub_apply,inner_sub_right,sub_nonneg,portion_pair]
  refine ((h.pairing x x).summable.sum_le_tsum u ?_).trans_eq (h.pairing x x).tsum_eq
  intro i _
  have hp := h.nonneg hρ.1 i
  rw [← inner_conj_symm (𝕜 := ℂ) x (a i),Complex.conj_mul']
  positivity

lemma columns (hρ : State ρ) (h : Diagonal ρ a p) :
    let v := Oscillator.column a p (h.nonneg hρ.1) (h.probability hρ).summable
    ρ = Oscillator.dyad v v := by
  dsimp only
  have hd := diagonal_operator a p (h.nonneg hρ.1) (h.probability hρ).summable
  apply operator_injective
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  exact (h.pairing x y).unique (hd.pairing x y)

lemma diagonal_cost (h : Diagonal ρ a p) (D : Op H) :
    HasSum (fun i => p i * (⟪a i,D (a i)⟫_ℂ).re) (ρ.val D).re := by
  have hh := Complex.hasSum_re (basis_trace a ρ D)
  unfold Diagonal at h
  simpa only [h,map_smul,inner_smul_right,Complex.re_ofReal_mul] using hh

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Boson Oscillator Oscillator.Tensor InnerProductSpace Filter Real
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {X : System} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (C : Chart X F) (ax : Axes C)

def bounded (v : C.Space) := ∃ r : ℝ, ∀ᶠ t in 𝓝[>] 0, C.cost v t ≤ r

include ax in
lemma eigen_bounded {ρ : Trace C.Space} {a : HilbertBasis I ℂ C.Space} {p : I → ℝ} {z : ℝ}
    (hρ : State ρ) (h : Diagonal ρ a p) (hm : C.Mean ρ z) {i : I} (hi : 0 < p i) :
    bounded C (a i) := by
  have ht := (C.spectral_mean ax hρ.1 z).mpr hm
  let r := (1 + (Fintype.card X.Axis:ℝ)) * (Oscillator.tr ρ).re + 4*z
  refine ⟨(r+1) / p i,?_⟩
  filter_upwards [ht.eventually (ge_mem_nhds (lt_add_one r))] with t h'
  apply (le_div_iff₀ hi).mpr
  rw [mul_comm]
  have he : HasSum (fun j => p j * C.cost (a j) t) (C.mixedCost ρ t) :=
    diagonal_cost h (C.form t)
  exact ((he.summable.le_tsum i fun j _ =>
    mul_nonneg (h.nonneg hρ.1 j) (C.cost_nonneg _ _)).trans_eq he.tsum_eq).trans h'

lemma bounded_add {x y : C.Space} (hx : bounded C x) (hy : bounded C y) :
    bounded C (x+y) := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  refine ⟨2*(r+s),?_⟩
  filter_upwards [hr,hs] with t hu hv
  have hn := C.cost_nonneg (x-y) t
  unfold Chart.cost at hn hu hv ⊢
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    Complex.add_re,Complex.sub_re] at hn ⊢
  linarith only [hn,hu,hv]

lemma bounded_scale {x : C.Space} (hx : bounded C x) (c : ℂ) :
    bounded C (c • x) := by
  obtain ⟨r,hr⟩ := hx
  refine ⟨‖c‖^2*r,?_⟩
  filter_upwards [hr] with t ht
  unfold Chart.cost at ht ⊢
  rw [map_smul,inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

include ax in
lemma diagonal_limit {x : C.Space} (hx : bounded C x) :
    ∃ z, Tendsto (fun t => ⟪x,C.form t x⟫_ℂ) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨_,h⟩ := hx
  have he := (Complex.continuous_ofReal.tendsto _).comp
    (C.limit_of_sum ax (C.sum_of_bounded ax x h.frequently).hasSum)
  refine ⟨_,he.congr (fun t => ?_)⟩
  exact Complex.ext rfl (Complex.nonneg_iff.mp
    ((positive_iff _).mp (C.form_positive t) x)).2

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Boson Oscillator Oscillator.Tensor InnerProductSpace Filter Real
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {X : System} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (C : Chart X F) (ax : Axes C)

include ax in
lemma cross_limit {x y : C.Space} (hx : bounded C x) (hy : bounded C y) :
    ∃ z, Tendsto (fun t => ⟪x,C.form t y⟫_ℂ) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨_,h1⟩ := diagonal_limit C ax hx
  obtain ⟨_,h2⟩ := diagonal_limit C ax hy
  obtain ⟨_,h3⟩ := diagonal_limit C ax (bounded_add C hx hy)
  obtain ⟨_,h4⟩ := diagonal_limit C ax (bounded_add C hx (bounded_scale C hy Complex.I))
  have he := (((h3.sub h1).sub h2).sub (((h4.sub h1).sub h2).const_mul Complex.I)).div_const 2
  refine ⟨_,he.congr (fun t => ?_)⟩
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
  ring

include ax in
lemma cross_energy {x y : C.Space} (hx : bounded C x) (hy : bounded C y) :
    ∃ z, HasEnergy X (C.symbol (Oscillator.pure x y)) z := by
  obtain ⟨_,hl⟩ := cross_limit C ax hx hy
  let D := Oscillator.pure x y
  let u := (1+(Fintype.card X.Axis:ℂ))*Oscillator.tr D
  refine ⟨_,((hl.sub_const u).div_const 4).congr fun t => ?_⟩
  have h := C.photon_trace ax D t
  rw [pure_eval] at h
  rw [h]
  unfold u
  ring

end GaussianActivation.Truncation

end
