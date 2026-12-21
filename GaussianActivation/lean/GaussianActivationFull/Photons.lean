module

public import GaussianActivationFull.Fock

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Filter
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma weak_closed (v : ℝ → H) (w : H) {M : ℝ}
    (h : ∀ᶠ t in 𝓝[>] 0, ‖v t‖ ≤ M) :
    IsClosed {x : H | Tendsto (fun t => ⟪x,v t⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪x,w⟫_ℂ)} := by
  refine isClosed_of_closure_subset (fun x hx => ?_)
  have hm : 0 ≤ M := (norm_nonneg _).trans h.exists.choose_spec
  let r := M + ‖w‖ + 1
  have hr : 0 < r := by unfold r; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/3/r) (by positivity)
  have hb (z : H) (hz : ‖z‖ ≤ r) : dist ⟪x,z⟫_ℂ ⟪y,z⟫_ℂ < ε/3 := by
    rw [dist_eq_norm,← inner_sub_left]
    rw [dist_eq_norm,lt_div_iff₀ hr] at hxy
    exact (norm_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt hxy)
  filter_upwards [h,Metric.tendsto_nhds.mp hy (ε/3) (by positivity)] with t ht ha
  have h₁ := dist_triangle ⟪x,v t⟫_ℂ ⟪y,v t⟫_ℂ ⟪x,w⟫_ℂ
  have h₂ := dist_triangle ⟪y,v t⟫_ℂ ⟪y,w⟫_ℂ ⟪x,w⟫_ℂ
  rw [dist_comm ⟪y,w⟫_ℂ ⟪x,w⟫_ℂ] at h₂
  linarith only [h₁,h₂,ha,hb w (by unfold r; linarith),hb (v t) (by unfold r; linarith [norm_nonneg w])]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Chart
open Boson Filter GaussianActivation.Oscillator.Fock
open scoped InnerProductSpace ComplexConjugate Topology

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {X : System}
    (C : Chart X A) (a : Axes C)

def target (x : A) : C.Space :=
  C.fock.symm (gaussian x • shifted (Fintype.card X.Axis) x)

lemma target_inner (x y : A) :
    ⟪C.ket (C.test x),C.target y⟫_ℂ =
      (1 + (Fintype.card X.Axis:ℂ)) * coh x y + 4 * photons x y := by
  rw [← C.fock.inner_map_map,C.fock_ket,target,C.fock.apply_symm_apply,
    inner_smul_left,inner_smul_right,gaussian_conj,shift_inner,photons,← fock_gram,
    inner_smul_left,inner_smul_right,gaussian_conj,coherent_inner]
  ring

include a

theorem coherent_limit (x y : A) :
    Tendsto (fun t => ⟪C.ket (C.test x),C.form t (C.ket (C.test y))⟫_ℂ)
      (𝓝[>] 0) (𝓝 ⟪C.ket (C.test x),C.target y⟫_ℂ) := by
  have he := a.ket_energy x y
  unfold HasEnergy at he
  simp only [C.photon_pair a,C.target_inner,C.ket_overlap]
  exact tendsto_const_nhds.add (he.const_mul 4)

lemma coherent_uniform (x : A) (t : ℝ) :
    ‖C.form t (C.ket (C.test x))‖ ≤ 1 + 2*C.cost (C.ket (C.test x)) t := by
  let v := C.ket (C.test x)
  have hv : ‖v‖ = 1 := ip_norm (C.ket_self _)
  change ‖C.form t v‖ ≤ 1 + 2*C.cost v t
  rw [form,_root_.add_apply,_root_.sum_apply,C.cost_eval]
  refine (norm_add_le _ _).trans ?_
  change ‖v‖ + _ ≤ _
  have hh := (norm_sum_le (s := Finset.univ) (fun i => C.difference i t v)).trans
    (Finset.sum_le_sum (fun i _ => C.coherent_bound a i t x))
  rw [← Finset.mul_sum] at hh
  change _ ≤ 2 * (∑ i, ‖C.jump i t v‖^2 / t^2) at hh
  rw [hv]
  linarith only [hh]

/-- The weak limit of the shifted quadratic differences on each coherent ket,
tested on every vector. The test vector has no moment assumption. -/
theorem weak_ket (x : A) (v : C.Space) :
    Tendsto (fun t => ⟪v,C.form t (C.ket (C.test x))⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪v,C.target x⟫_ℂ) := by
  let w := C.ket (C.test x)
  let r := (⟪w,C.target x⟫_ℂ).re
  have hl : Tendsto (C.cost w) (𝓝[>] 0) (𝓝 r) :=
    Complex.continuous_re.continuousAt.tendsto.comp (C.coherent_limit a x x)
  have hb : ∀ᶠ t in 𝓝[>] 0, ‖C.form t w‖ ≤ 1 + 2*r := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (C.coherent_uniform a x t).trans
      (by gcongr; exact C.cost_le_limit a w hl ht)
  revert v
  refine C.by_kets (p := fun v => Tendsto (fun t => ⟪v,C.form t w⟫_ℂ)
    (𝓝[>] 0) (𝓝 ⟪v,C.target x⟫_ℂ)) (weak_closed _ _ hb) ?_ ?_ ?_ ?_
  · simp only [inner_zero_left]; exact tendsto_const_nhds
  · intro u v hu hv
    simp only [inner_add_left]
    exact hu.add hv
  · intro c v hv
    simp only [inner_smul_left]
    exact hv.const_mul _
  · intro z
    obtain ⟨y,rfl⟩ := C.test.surjective z
    exact C.coherent_limit a y x

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Fock
open Boson Filter
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

theorem dense_total {F : A → SumSpace A} (h : total F) :
    Dense (Submodule.span ℂ (Set.range F) : Set (SumSpace A)) := by
  let K := Submodule.span ℂ (Set.range F)
  have he : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    apply (Submodule.mem_bot ℂ).mpr
    exact h _ fun x => (Submodule.mem_orthogonal' K v).mp hv _
      (Submodule.subset_span (Set.mem_range_self x))
  have ht : K.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,he,Submodule.bot_orthogonal_eq_top]
  intro v
  change v ∈ K.topologicalClosure
  rw [ht]
  trivial

end GaussianActivation.Oscillator.Fock

namespace GaussianActivation.Oscillator.Chart
open Boson Filter GaussianActivation.Oscillator.Fock
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {X : System}
    (C : Chart X A) (a : Axes C)

abbrev offset (X : System) := Fintype.card X.Axis

def root (w : SumSpace A) := C.fock.symm (smooth (offset X) w)

def weak (v w : C.Space) :=
  ∀ u, Tendsto (fun t => ⟪u,C.form t v⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪u,w⟫_ℂ)

lemma weak_add {v w u z : C.Space} (h : C.weak v w) (k : C.weak u z) :
    C.weak (v+u) (w+z) := by
  intro x
  simp only [map_add,inner_add_right]
  exact (h x).add (k x)

lemma weak_scale {v w : C.Space} (h : C.weak v w) (c : ℂ) :
    C.weak (c • v) (c • w) := by
  intro x
  simp only [map_smul,inner_smul_right]
  exact (h x).const_mul _

def core : Submodule ℂ (SumSpace A) where
  carrier := {w | C.weak (C.root (smooth (offset X) w)) (C.fock.symm w)}
  zero_mem' := by
    intro u
    simp only [root,map_zero,inner_zero_right]
    exact tendsto_const_nhds
  add_mem' := by
    intro u w hu hw
    simp only [Set.mem_ofPred_eq,root,map_add] at *
    exact C.weak_add hu hw
  smul_mem' := by
    intro c u hu
    simp only [Set.mem_ofPred_eq,root,map_smul] at *
    exact C.weak_scale hu c

include a

lemma shifted_mem (x : A) : shifted (offset X) x ∈ C.core := by
  change C.weak (C.fock.symm (smooth _ (smooth _ (shifted (offset X) x)))) _
  rw [smooth_shift]
  have h : C.weak (C.ket (C.test x)) (C.target x) := C.weak_ket a x
  have he := C.weak_scale h (gaussian x)⁻¹
  have hz : gaussian x ≠ 0 := Complex.exp_ne_zero _
  have hk : C.ket (C.test x) = gaussian x • C.fock.symm (coherent x) := by
    rw [← map_smul,← C.fock_ket,C.fock.symm_apply_apply]
  rw [hk,target,map_smul,inv_smul_smul₀ hz,inv_smul_smul₀ hz] at he
  exact he

lemma dense_core : Dense (C.core : Set (SumSpace A)) :=
  (dense_total (shifted_total (offset X))).mono
    (show Submodule.span ℂ (Set.range (shifted (offset X))) ≤ C.core from
      Submodule.span_le.mpr (Set.range_subset_iff.mpr (C.shifted_mem a)))

lemma dense_root :
    Dense ((C.core.map (smooth (offset X)).toLinearMap) : Set (SumSpace A)) := by
  refine (dense_total (A := A) (half_total (offset X))).mono ?_
  change Submodule.span ℂ _ ≤ _
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact ⟨_,C.shifted_mem a x,rfl⟩

lemma root_upper (w : SumSpace A) {t : ℝ} (ht : 0 < t) :
    C.cost (C.root w) t ≤ ‖w‖^2 := by
  have hcl : IsClosed {v | C.cost (C.root v) t ≤ ‖v‖^2} := by
    unfold cost root
    exact isClosed_le (Complex.continuous_re.comp
      ((C.fock.symm.continuous.comp (smooth _).continuous).inner
        ((C.form t).continuous.comp (C.fock.symm.continuous.comp (smooth _).continuous))))
      (continuous_norm.pow 2)
  refine closure_minimal ?_ hcl (C.dense_root a w)
  rintro _ ⟨u,hu,rfl⟩
  change C.cost (C.root (smooth (offset X) u)) t ≤ ‖smooth (offset X) u‖^2
  have hw : C.weak (C.root (smooth (offset X) u)) (C.fock.symm u) := hu
  apply C.cost_le_limit a _ _ ht
  have he := (hw (C.root (smooth (offset X) u)))
  have hq : ⟪C.root (smooth (offset X) u),C.fock.symm u⟫_ℂ =
      (↑(‖smooth (offset X) u‖^2) : ℂ) := by
    unfold root
    rw [C.fock.symm.inner_map_map,← smooth_pair,ip_square]
  rw [hq] at he
  exact (Complex.continuous_re.tendsto _).comp he

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Chart
open Boson Filter GaussianActivation.Oscillator.Fock
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {X : System}
    (C : Chart X A) (a : Axes C)

lemma trial (v u : C.Space) (t : ℝ) :
    2*(⟪v,C.form t u⟫_ℂ).re - C.cost u t ≤ C.cost v t := by
  have h := (C.form_positive t).re_inner_nonneg_right (v-u)
  have he : (⟪u,C.form t v⟫_ℂ).re = (⟪v,C.form t u⟫_ℂ).re := by
    rw [← (C.form_positive t).inner_left_eq_inner_right,
      ← inner_conj_symm (𝕜 := ℂ) (C.form t u) v,Complex.conj_re]
  change 0 ≤ (⟪v-u,C.form t (v-u)⟫_ℂ).re at h
  simp only [map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,he] at h
  unfold cost
  linarith only [h]

include a in
lemma root_lower (v : C.Space) (r : ℝ)
    (hr : ∃ᶠ t in 𝓝[>] 0, C.cost v t ≤ r) (w : SumSpace A) :
    2 * (⟪C.fock v,w⟫_ℂ).re - ‖smooth (offset X) w‖^2 ≤ r := by
  have hcl : IsClosed {w : SumSpace A |
      2 * (⟪C.fock v,w⟫_ℂ).re - ‖smooth (offset X) w‖^2 ≤ r} := by
    exact isClosed_le ((continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.inner continuous_id))).sub
      ((smooth _).continuous.norm.pow 2)) continuous_const
  refine closure_minimal ?_ hcl (C.dense_core a w)
  intro y hy
  let z := C.root (smooth (offset X) y)
  have hw : C.weak z (C.fock.symm y) := hy
  have he : ⟪z,C.fock.symm y⟫_ℂ = (↑(‖smooth (offset X) y‖^2) : ℂ) := by
    unfold z root
    rw [C.fock.symm.inner_map_map,← smooth_pair,ip_square]
  have hv := hw v
  have hz := hw z
  rw [he] at hz
  rw [← C.fock.inner_map_map v (C.fock.symm y),C.fock.apply_symm_apply] at hv
  have ht := (((Complex.continuous_re.tendsto _).comp hv).const_mul 2).sub
    ((Complex.continuous_re.tendsto _).comp hz)
  change 2 * (⟪C.fock v,y⟫_ℂ).re - ‖smooth (offset X) y‖^2 ≤ r
  exact le_of_tendsto_of_frequently ht (hr.mono fun t h => (C.trial v z t).trans h)

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Fock
open Boson
open scoped InnerProductSpace ComplexConjugate

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

def massAt (m : ℕ) (v : SumSpace A) (n : ℕ) : ℝ := weight m n * ‖v n‖^2

lemma mass_nonneg (m : ℕ) (v : SumSpace A) (n : ℕ) : 0 ≤ massAt m v n :=
  mul_nonneg (weight_pos _ _).le (sq_nonneg _)

def cutoff (m : ℕ) (v : SumSpace A) (s : Finset ℕ) : SumSpace A :=
  ∑ n ∈ s, lp.single 2 n ((weight m n : ℂ) • v n)

lemma cutoff_apply (m : ℕ) (v : SumSpace A) (s : Finset ℕ) (n : ℕ) :
    cutoff m v s n = if n ∈ s then (weight m n : ℂ) • v n else 0 := by
  unfold cutoff
  rw [lp.coeFn_sum,Finset.sum_apply]
  by_cases h : n ∈ s
  · rw [ite_eq_left h,Finset.sum_eq_single_of_mem n h,lp.single_apply_self]
    exact fun i _ hi => by simp [lp.single_apply,Ne.symm hi]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero (fun i hi => by
      have hn : n ≠ i := fun e => h (e.symm ▸ hi)
      simp [lp.single_apply,hn])

lemma cutoff_pair (m : ℕ) (v : SumSpace A) (s : Finset ℕ) :
    ⟪v,cutoff m v s⟫_ℂ = ((∑ n ∈ s, massAt m v n : ℝ) : ℂ) := by
  unfold cutoff
  rw [inner_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [lp.inner_single_right,inner_smul_right,ip_square,massAt,Complex.ofReal_mul]

lemma cutoff_norm (m : ℕ) (v : SumSpace A) (s : Finset ℕ) :
    ‖smooth m (cutoff m v s)‖^2 = ∑ n ∈ s, massAt m v n := by
  apply Complex.ofReal_injective
  rw [← ip_square,← smooth_pair,← cutoff_pair,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp only [smooth_apply,cutoff_apply]
  split
  · simp only [smul_smul,← mul_assoc,← Complex.ofReal_mul,damp_mul,Complex.ofReal_one,one_smul]
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  · simp

end GaussianActivation.Oscillator.Fock

namespace GaussianActivation.Oscillator.Fock
open Boson Filter
open scoped InnerProductSpace ComplexConjugate Topology

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

lemma smooth_range (m : ℕ) (v : SumSpace A) {r : ℝ} (h : HasSum (massAt m v) r) :
    ∃ w : SumSpace A, smooth m w = v ∧ ‖w‖^2 = r := by
  let f := fun n => ((Real.sqrt (weight m n) : ℝ) : ℂ) • v n
  have he (n) : ‖f n‖^2 = massAt m v n := by
    unfold f
    rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (weight_pos _ _).le,massAt]
  have hs : HasSum (fun n => ‖f n‖^2) r := by simp_rw [he]; exact h
  let w : SumSpace A := ⟨f,memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs.summable)⟩
  refine ⟨w,?_,(sector_sum w).unique hs⟩
  apply lp.ext
  funext n
  have hn : ((Real.sqrt (weight m n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos _ _)).ne'
  change (damp m n : ℂ) • f n = v n
  unfold f damp
  rw [Complex.ofReal_inv,inv_smul_smul₀ hn]

end GaussianActivation.Oscillator.Fock

namespace GaussianActivation.Oscillator.Chart
open Boson Filter GaussianActivation.Oscillator.Fock
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {X : System}
    (C : Chart X A) (a : Axes C)

def spectralMass (v : C.Space) := massAt (offset X) (C.fock v)

include a

lemma mass_lower (v : C.Space) {r : ℝ} (hr : ∃ᶠ t in 𝓝[>] 0, C.cost v t ≤ r)
    (s : Finset ℕ) : ∑ n ∈ s, C.spectralMass v n ≤ r := by
  have he := C.root_lower a v r hr (cutoff (offset X) (C.fock v) s)
  rw [cutoff_pair,cutoff_norm,Complex.ofReal_re] at he
  unfold spectralMass
  linarith only [he]

lemma cost_upper {v : C.Space} {r : ℝ} (h : HasSum (C.spectralMass v) r)
    {t : ℝ} (ht : 0 < t) : C.cost v t ≤ r := by
  obtain ⟨w,hw,hr⟩ := smooth_range (offset X) (C.fock v) h
  have he : C.root w = v := by rw [root,hw,C.fock.symm_apply_apply]
  rw [← he,← hr]
  exact C.root_upper a w ht

theorem limit_of_sum {v : C.Space} {r : ℝ} (h : HasSum (C.spectralMass v) r) :
    Tendsto (C.cost v) (𝓝[>] 0) (𝓝 r) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    by_contra hn
    have he : ∃ᶠ t in 𝓝[>] 0, C.cost v t ≤ c := by
      simpa only [Filter.Frequently,not_le] using hn
    exact hc.not_ge (le_of_tendsto' h (C.mass_lower a v he))
  · intro c hc
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (C.cost_upper a h ht).trans_lt hc

theorem sum_of_bounded (v : C.Space) {r : ℝ} (hr : ∃ᶠ t in 𝓝[>] 0, C.cost v t ≤ r) :
    Summable (C.spectralMass v) :=
  summable_of_sum_le (mass_nonneg _ _) (C.mass_lower a v hr)

/-- No bounded-energy assumption. If the spectral first moment diverges,
the quadrature sums diverge to positive infinity. -/
theorem spectral_limit (v : C.Space) (r : ℝ) :
    Tendsto (C.cost v) (𝓝[>] 0) (𝓝 r) ↔ HasSum (C.spectralMass v) r := by
  refine ⟨fun h => ?_,C.limit_of_sum a⟩
  obtain ⟨q,hq⟩ := C.sum_of_bounded a v
    ((h.eventually (ge_mem_nhds (lt_add_one r))).frequently)
  rwa [tendsto_nhds_unique h (C.limit_of_sum a hq)]

theorem infinite_mean (v : C.Space) (h : ¬Summable (C.spectralMass v)) :
    Tendsto (C.cost v) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro r
  by_contra hn
  exact h (C.sum_of_bounded a v (r := r) ((show ∃ᶠ t in 𝓝[>] 0, C.cost v t < r by
    simpa only [Filter.Frequently,not_lt] using hn).mono fun _ ht => ht.le))

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator
open Filter
open scoped Topology

variable {I : Type}

lemma monotone_series_limit {f : I → ℝ → ℝ} {g : ℝ → ℝ} {r : I → ℝ}
    (hs : ∀ t, HasSum (fun i => f i t) (g t))
    (hf : ∀ i t, 0 ≤ f i t)
    (hr : ∀ i, Tendsto (f i) (𝓝[>] 0) (𝓝 (r i)))
    (hb : ∀ i t, 0 < t → f i t ≤ r i) (z : ℝ) :
    Tendsto g (𝓝[>] 0) (𝓝 z) ↔ HasSum r z := by
  have he (s : Finset I) : Tendsto (fun t => ∑ i ∈ s, f i t) (𝓝[>] 0) (𝓝 (∑ i ∈ s, r i)) :=
    tendsto_finsetSum _ (fun i _ => hr i)
  have hu (s : Finset I) (t : ℝ) : ∑ i ∈ s, f i t ≤ g t := by
    rw [← (hs t).tsum_eq]
    exact (hs t).summable.sum_le_tsum s (fun i _ => hf i t)
  have hl {b : ℝ} (h : ∃ᶠ t in 𝓝[>] 0, g t ≤ b) (s : Finset I) :
      ∑ i ∈ s, r i ≤ b :=
    le_of_tendsto_of_frequently (he s) (h.mono fun t ht => (hu s t).trans ht)

  have hlim {x : ℝ} (h : HasSum r x) : Tendsto g (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      by_contra hn
      have hx : ∃ᶠ t in 𝓝[>] 0, g t ≤ c := by simpa only [Filter.Frequently,not_le] using hn
      exact hc.not_ge (le_of_tendsto' h (hl hx))
    · intro c hc
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (hasSum_le (fun i => hb i t ht) (hs t) h).trans_lt hc
  refine ⟨fun h => ?_,hlim⟩
  have hsum := summable_of_sum_le (f := r)
    (fun i => ge_of_tendsto' (hr i) (hf i))
    (hl (h.eventually (ge_mem_nhds (lt_add_one z))).frequently)
  rw [tendsto_nhds_unique h (hlim hsum.hasSum)]
  exact hsum.hasSum

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Chart
open Boson Filter Tensor GaussianActivation.Oscillator.Fock
open scoped InnerProductSpace ComplexOrder ComplexConjugate Topology

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {X : System}
    (C : Chart X A) {I : Type}

/-- Spectral projection of total photon number for occupation n. -/
def level (n : ℕ) : Op C.Space :=
  C.fock.symm.toLinearIsometry.toContinuousLinearMap.comp
   ((spectral (fun k => if k = n then 1 else 0) (by intro k; split <;> simp)).comp
    C.fock.toLinearIsometry.toContinuousLinearMap)

lemma level_eval (n : ℕ) (v : C.Space) (k : ℕ) :
    C.fock (C.level n v) k = if k = n then C.fock v k else 0 := by
  let h : ∀ k : ℕ, |(if k = n then 1 else 0 : ℝ)| ≤ 1 := by intro k; split <;> simp
  change C.fock (C.fock.symm (spectral _ h (C.fock v))) k = _
  rw [C.fock.apply_symm_apply,spectral_applies _ h]
  by_cases e : k = n <;> simp [e]

lemma level_pair (n : ℕ) (v w : C.Space) :
    ⟪v,C.level n w⟫_ℂ = ⟪C.fock v n,C.fock w n⟫_ℂ := by
  rw [← C.fock.inner_map_map v (C.level n w),lp.inner_eq_tsum]
  simp only [level_eval]
  rw [tsum_eq_single n]
  · simp
  · intro m hm
    simp [hm]

/-- The spectral measure in a positive trace-class state, without normalizing. -/
def weightAt (ρ : Trace C.Space) (n : ℕ) := (ρ.val (C.level n)).re

def Mean (ρ : Trace C.Space) (z : ℝ) : Prop :=
  HasSum (fun n : ℕ => (n:ℝ) * C.weightAt ρ n) z

lemma weightAt_sum (v : Tensor I C.Space) (n : ℕ) :
    HasSum (fun i => ‖C.fock (v i) n‖^2) (C.weightAt (dyad v v) n) := by
  have he := (Tensor.inner_sum (C.level n) v v).mapL Complex.reCLM
  simp only [C.level_pair,ip_square,Complex.reCLM_apply,Complex.ofReal_re] at he
  exact he

lemma mass_sum {ρ : Trace C.Space} (hρ : Positive ρ) :
    HasSum (C.weightAt ρ) (tr ρ).re := by
  obtain ⟨I,v,rfl⟩ := hρ
  rw [tr_dyad,ip_square,Complex.ofReal_re]
  refine swap_sums (f := fun i n => ‖C.fock (v i) n‖^2) ?_
    (fun i => ?_) (C.weightAt_sum v) (norm_sum v)
  · change Summable (fun p : I × ℕ => ‖C.fock (v p.1) p.2‖^2)
    rw [summable_prod_of_nonneg (fun p => sq_nonneg _)]
    refine ⟨fun i => (sector_sum (C.fock (v i))).summable,?_⟩
    simp only [(sector_sum _).tsum_eq,C.fock.norm_map]
    exact (norm_sum v).summable
  · simpa only [C.fock.norm_map] using sector_sum (C.fock (v i))

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator
open Filter
open scoped Topology

variable {I J : Type}

lemma nonnegative_fubini (f : I → J → ℝ) (a : I → ℝ) (z : ℝ)
    (hn : ∀ i j, 0 ≤ f i j) (h : ∀ i, HasSum (f i) (a i)) :
    HasSum a z ↔ ∃ b, (∀ j, HasSum (fun i => f i j) (b j)) ∧ HasSum b z := by
  have summ {ι κ : Type} (g : ι → κ → ℝ) (v : ι → ℝ)
      (hp : ∀ i j, 0 ≤ g i j) (hh : ∀ i, HasSum (g i) (v i)) (hv : HasSum v z) :
      Summable (Function.uncurry g) := by
    apply (summable_prod_of_nonneg (f := Function.uncurry g) (fun p => hp _ _)).mpr
    exact ⟨fun i => (hh i).summable,by
      change Summable (fun i => ∑' j, g i j)
      simp_rw [(hh _).tsum_eq]
      exact hv.summable⟩
  constructor
  · intro ha
    have ht := summ _ _ hn h ha
    exact ⟨_,fun j => (ht.prod_symm.prod_factor j).hasSum,
      swap_sums ht h (fun j => (ht.prod_symm.prod_factor j).hasSum) ha⟩
  · rintro ⟨b,hb,hz⟩
    exact swap_sums (f := fun j i => f i j) (summ _ _ (fun j i => hn i j) hb hz) hb h hz

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Chart
open Boson Filter Tensor GaussianActivation.Oscillator.Fock
open scoped InnerProductSpace ComplexOrder ComplexConjugate Topology

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {X : System}
    (C : Chart X A) (a : Axes C) {I : Type}

def mixedCost (ρ : Trace C.Space) (t : ℝ) := (ρ.val (C.form t)).re

lemma mixedCost_sum (v : Tensor I C.Space) (t : ℝ) :
    HasSum (fun i => C.cost (v i) t) (C.mixedCost (dyad v v) t) :=
  (Tensor.inner_sum (C.form t) v v).mapL Complex.reCLM

lemma cost_nonneg (v : C.Space) (t : ℝ) : 0 ≤ C.cost v t :=
  (C.form_positive t).re_inner_nonneg_right v

lemma mixed_columns (v : Tensor I C.Space) (z : ℝ) :
    HasSum (fun n => weight (offset X) n * C.weightAt (dyad v v) n) z ↔
      ∃ b, (∀ i, HasSum (C.spectralMass (v i)) (b i)) ∧ HasSum b z := by
  exact nonnegative_fubini (fun n i => C.spectralMass (v i) n) _ _
    (fun _ _ => mass_nonneg _ _ _) (fun n => (C.weightAt_sum v n).mul_left _)

include a in
theorem mixed_limit (ρ : Trace C.Space) (hρ : Positive ρ) (z : ℝ) :
    Tendsto (C.mixedCost ρ) (𝓝[>] 0) (𝓝 z) ↔
      HasSum (fun n => weight (offset X) n * C.weightAt ρ n) z := by
  obtain ⟨I,v,rfl⟩ := hρ
  rw [C.mixed_columns]
  let g := C.mixedCost (dyad v v)
  have he (b : I → ℝ) (h : ∀ i, HasSum (C.spectralMass (v i)) (b i)) :
      Tendsto g (𝓝[>] 0) (𝓝 z) ↔ HasSum b z :=
    monotone_series_limit (f := fun i => C.cost (v i)) (C.mixedCost_sum v)
      (fun _ => C.cost_nonneg _) (fun i => C.limit_of_sum a (h i))
      (fun i _ ht => C.cost_upper a (h i) ht) z
  constructor
  · intro h
    have hh (i : I) : ∀ᶠ t in 𝓝[>] 0, C.cost (v i) t ≤ z+1 := by
      filter_upwards [h.eventually (ge_mem_nhds (lt_add_one z))] with t ht
      have hs := C.mixedCost_sum v t
      exact ((hs.summable.le_tsum i (fun j _ => C.cost_nonneg _ _)).trans_eq hs.tsum_eq).trans ht
    choose b hb using fun i => C.sum_of_bounded a (v i) (hh i).frequently
    exact ⟨b,hb,(he b hb).mp h⟩
  · rintro ⟨b,hb,hs⟩
    exact (he b hb).mpr hs

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Chart
open Boson Filter Tensor GaussianActivation.Oscillator.Fock
open scoped InnerProductSpace ComplexOrder ComplexConjugate Topology

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {X : System}
    (C : Chart X A) (a : Axes C)

include a in
lemma photon_trace (ρ : Trace C.Space) (t : ℝ) :
    ρ.val (C.form t) = (1+(Fintype.card X.Axis : ℂ)) * tr ρ +
        4*photon X (C.symbol ρ) t := by
  have hd (i) : C.difference i t = ((t:ℂ)^2)⁻¹ •
      ((1 : Op C.Space) + 1 - (C.weyl.W (X.line i t)).toContinuousLinearMap -
        (C.weyl.W (X.line i (-t))).toContinuousLinearMap) :=
    ContinuousLinearMap.ext (C.laplacian a i t)
  have he (i : X.Axis) :
      4*(((2 * C.symbol ρ 0 - C.symbol ρ (X.line i t) - C.symbol ρ (X.line i (-t))) /
        (t:ℂ)^2 - C.symbol ρ 0)/4) = ρ.val (C.difference i t) - tr ρ := by
    rw [hd,map_smul,map_sub,map_sub,map_add,C.symbol_zero,smul_eq_mul]
    change 4*(((2*tr ρ - C.symbol ρ _ - C.symbol ρ _)/(t:ℂ)^2 - tr ρ)/4) =
      _ * (tr ρ + tr ρ - C.symbol ρ (X.line i t) - C.symbol ρ (X.line i (-t))) - _
    ring
  rw [form,map_add,map_sum,photon,Finset.mul_sum]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold tr
  ring

lemma weighted_iff {ρ : Trace C.Space} (hρ : Positive ρ) (z : ℝ) :
    HasSum (fun n => weight (offset X) n * C.weightAt ρ n)
        ((1+(Fintype.card X.Axis:ℝ))*(tr ρ).re + 4*z) ↔ C.Mean ρ z := by
  let q : ℝ := 1+(Fintype.card X.Axis:ℝ)
  have ht := (C.mass_sum hρ).mul_left q
  constructor
  · intro h
    unfold Mean
    convert (h.sub ht).div_const 4 using 1
    · funext n
      unfold weight offset q
      ring
    · unfold q
      ring
  · intro h
    convert ht.add (h.mul_left 4) using 1
    funext n
    unfold weight offset q
    ring

include a in
lemma spectral_mean {ρ : Trace C.Space} (hρ : Positive ρ) (z : ℝ) :
    Tendsto (C.mixedCost ρ) (𝓝[>] 0)
        (𝓝 ((1+(Fintype.card X.Axis:ℝ))*(tr ρ).re + 4*z)) ↔ C.Mean ρ z := by
  rw [C.mixed_limit a _ hρ,C.weighted_iff hρ]

omit a in
lemma real_eval {ρ : Trace C.Space} (hρ : Positive ρ) {B : Op C.Space} (hB : B.IsPositive) :
    ((ρ.val B).re : ℂ) = ρ.val B := by
  obtain ⟨I,v,rfl⟩ := hρ
  have he := Complex.nonneg_iff.mp ((amplify_positive I hB).inner_nonneg_right v)
  exact Complex.ext rfl he.2

include a in
theorem photon_criterion {ρ : Trace C.Space} (hρ : Positive ρ) (z : ℂ) :
    HasEnergy X (C.symbol ρ) z ↔ C.Mean ρ z.re ∧ z.im = 0 := by
  let q := (1+(Fintype.card X.Axis:ℝ))*(tr ρ).re
  have hq : (q:ℂ) = (1+(Fintype.card X.Axis:ℂ))*tr ρ := by
    unfold q
    rw [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast]
    exact congrArg (_ * ·) (C.real_eval hρ ContinuousLinearMap.isPositive_one)
  have he (t : ℝ) :
      (C.mixedCost ρ t : ℂ) = (q:ℂ) + 4*photon X (C.symbol ρ) t := by
    rw [mixedCost,C.real_eval hρ (C.form_positive _),C.photon_trace a,hq]
  have hs (r : ℝ) (h : C.Mean ρ r) : HasEnergy X (C.symbol ρ) (r:ℂ) := by
    have hh : Tendsto (fun t => (C.mixedCost ρ t : ℂ)) (𝓝[>] 0)
        (𝓝 ((q+4*r : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((C.spectral_mean a hρ r).mpr h)
    have ht := (hh.sub_const (q:ℂ)).div_const 4
    rw [show ((((q+4*r : ℝ) : ℂ) - q)/4) = (r:ℂ) by push_cast; ring] at ht
    apply ht.congr
    intro t
    rw [he]
    ring
  constructor
  · intro h
    unfold HasEnergy at h
    have hh : Tendsto (fun t => (C.mixedCost ρ t : ℂ)) (𝓝[>] 0) (𝓝 ((q:ℂ)+4*z)) := by
      simp_rw [he]
      exact tendsto_const_nhds.add (h.const_mul _)
    have ha := (Complex.continuous_re.tendsto _).comp hh
    have hr : ((q:ℂ)+4*z).re = q+4*z.re := by simp [Complex.mul_re]
    rw [hr] at ha
    have hm := (C.spectral_mean a hρ z.re).mp ha
    exact ⟨hm,congrArg Complex.im (HasEnergy.unique h (hs _ hm))⟩
  · rintro ⟨hm,hi⟩
    exact (show (z.re:ℂ) = z from Complex.ext rfl hi.symm) ▸ hs _ hm

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator
open Boson Filter Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate Topology

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {X : System}
    (C : Chart X A) (a : Axes C)

lemma Positive.zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Positive (0 : Trace H) := ⟨Unit,0,(dyad_zero _).symm⟩

lemma Positive.add {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ σ : Trace H} (h : Positive ρ) (k : Positive σ) : Positive (ρ+σ) := by
  obtain ⟨I,u,rfl⟩ := h
  obtain ⟨J,v,rfl⟩ := k
  exact ⟨I ⊕ J,cat u v,Subtype.ext (pair_cat u u v v).symm⟩

lemma Positive.sum {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : I → Trace H) (h : ∀ i, Positive (ρ i)) (s : Finset I) :
    Positive (∑ i ∈ s, ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Positive.zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

def numberBudget (d : ℕ) (c : Option ℝ) (ρ : Fin d → Trace C.Space) : Prop :=
  match c with
  | none => True
  | some b => ∃ z : ℝ, C.Mean (∑ i, ρ i) z ∧ z ≤ d*b

include a in
lemma budget_iff {d : ℕ} (c : Option ℝ) (ρ : Fin d → Trace C.Space)
    (h : ∀ i, Positive (ρ i)) :
    symbolBudget C d c ρ ↔ numberBudget C d c ρ := by
  cases c with
  | none => rfl
  | some b =>
    have he : (fun x => ∑ i, C.symbol (ρ i) x) = C.symbol (∑ i, ρ i) := by
      rw [map_sum]
      funext x
      rw [Finset.sum_apply]
    rw [symbolBudget,Budget,Within,he,numberBudget]
    have hp := Positive.sum ρ h Finset.univ
    constructor
    · rintro ⟨z,hz,hb⟩
      exact ⟨z.re,((C.photon_criterion a hp z).mp hz).1,hb⟩
    · rintro ⟨z,hz,hb⟩
      exact ⟨z,(C.photon_criterion a hp _).mpr ⟨hz,rfl⟩,hb⟩

variable {Y : System} {B I J : Type}
    [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (D : Chart Y B)
    {N : Wire X Y} {T : Channel C.Space D.Space}
    {V : C.Space →ₗᵢ[ℂ] Tensor I D.Space}

include a

theorem quantum_physical (ht : IsAction C D N T.T) (d : ℕ) (c : Option ℝ) (ε : ℝ) :
    QuantumCode N d c ε ↔ Quantum T d (numberBudget C d c) ε := by
  rw [quantum_iff C D ht,Quantum,Quantum]
  apply exists_congr
  intro E
  apply exists_congr
  intro R
  obtain ⟨I,v,hv⟩ := encoder_units E
  exact and_congr_left' (budget_iff C a _ _ (fun i => ⟨I,v i,hv i i⟩))

theorem private_physical (b : HilbertBasis J ℂ D.Space) (hv : N.Valid)
    (hV : IsAction C D N (marginal V).T)
    {d : ℕ} (hd : 0 < d) (c : Option ℝ) (ε : ℝ) :
    PrivateCode N d c ε ↔ Private b V d (numberBudget C d c) ε := by
  rw [private_iff C D b hv hV hd,Private,Private]
  apply exists_congr
  intro ρ
  apply exists_congr
  intro R
  apply and_congr_right
  intro h
  exact and_congr_left' (budget_iff C a _ _ (fun i => (h i).1))

end GaussianActivation.Oscillator

end
