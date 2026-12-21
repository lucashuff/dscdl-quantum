module

public import GaussianActivationFull.Distance

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator.Fock
open Boson Boson.PositiveKernel Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

def kernel (n : ℕ) (x y : A) := ⟪x,y⟫_ℂ ^ n / n.factorial

instance positive (n : ℕ) : Fact (PositiveKernel (kernel (A := A) n)) := by
  constructor
  intro I _ a
  have h := (Form.vacuum_positive A).gram a
  convert (psd_pow h n).smul (show 0 ≤ (n.factorial : ℂ)⁻¹ by positivity) using 1
  ext i j
  simp only [Matrix.of_apply,Matrix.smul_apply,kernel,smul_eq_mul,div_eq_mul_inv]
  rw [mul_comm]
  rfl

abbrev Sector (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] (n : ℕ) :=
  Hilbert (kernel (A := A) n)

abbrev SumSpace (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] :=
  lp (Sector A) 2

def power (x : A) (n : ℕ) : Sector A n := ray (kernel n) x

lemma power_inner (x y : A) (n : ℕ) :
    ⟪power x n,power y n⟫_ℂ = ⟪x,y⟫_ℂ^n / n.factorial :=
  ray_ip (g := kernel n) x y

lemma ext_power (n : ℕ) (u v : Sector A n) (he : ∀ x, ⟪power x n,u⟫_ℂ = ⟪power x n,v⟫_ℂ) :
    u = v := ray_ext u v he

lemma power_scale (x : A) (c : ℂ) (n : ℕ) :
    power (c • x) n = c^n • power x n := by
  apply ext_power
  intro y
  rw [power_inner,inner_smul_right,inner_smul_right,power_inner,mul_pow,mul_div_assoc]

lemma power_sum (x : A) : Summable (fun n => ‖power x n‖^2) := by
  have h : HasSum (fun n => ⟪power x n,power x n⟫_ℂ) (Complex.exp ⟪x,x⟫_ℂ) := by
    simp_rw [power_inner]
    exact exp_sum _
  simpa only [ip_square,Complex.reCLM_apply,Complex.ofReal_re] using
    (h.mapL Complex.reCLM).summable

def coherent (x : A) : SumSpace A :=
  ⟨power x,memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using power_sum x)⟩

lemma coherent_apply (x : A) (n : ℕ) : coherent x n = power x n := rfl

lemma coherent_inner (x y : A) : ⟪coherent x,coherent y⟫_ℂ = Complex.exp ⟪x,y⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  simp_rw [coherent_apply,power_inner]
  exact (exp_sum _).tsum_eq

end GaussianActivation.Oscillator.Fock

namespace GaussianActivation.Oscillator.Fock
open Boson Boson.PositiveKernel Filter
open scoped InnerProductSpace ComplexConjugate Topology

lemma coefficients_unique (c : ℕ → ℂ) (hc : ∀ t : ℝ, 0 < t →
    HasSum (fun n => (t:ℂ)^n * c n) 0) : ∀ n, c n = 0 := by
  have hs : Summable c := by simpa using (hc 1 zero_lt_one).summable
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hb : Summable (fun i => ‖c (i+(n+1))‖) :=
      (hs.norm.comp_injective (i := fun i : ℕ => i + (n+1)) (fun i j h => Nat.add_right_cancel h))
    obtain ⟨r,hr⟩ := hb
    apply norm_le_zero_iff.mp
    have ht : Tendsto (fun t : ℝ => t*r) (𝓝[>] 0) (𝓝 0) :=
      by simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).mul_const r)
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with t (ht : 0 < t) (ht' : t < 1)
    have ht0 : (t:ℂ)^n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne')
    have he := ((hasSum_nat_add_iff' (n+1)).mpr (hc t ht)).div_const ((t:ℂ)^n)
    have hz : (∑ i ∈ Finset.range n, (t : ℂ)^i * c i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi),mul_zero]
    rw [Finset.sum_range_succ,hz,zero_add,zero_sub,neg_div,mul_div_cancel_left₀ _ ht0] at he
    rw [← norm_neg]
    apply he.norm_le_of_bounded (hr.mul_left t)
    intro i
    rw [show i+(n+1) = i+1+n by omega,pow_add,mul_right_comm,mul_div_cancel_right₀ _ ht0,
      norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
    rw [show i+1+n = i+(n+1) by omega,pow_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht.le
      (pow_le_one₀ ht.le ht'.le)) (norm_nonneg _)

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

def total (F : A → SumSpace A) := ∀ v, (∀ x, ⟪v,F x⟫_ℂ = 0) → v = 0

lemma total_of_scale (F : A → SumSpace A) (c : ℕ → ℂ) (hc : ∀ n, c n ≠ 0)
    (he : ∀ x n, F x n = c n • power x n) : total F := by
  intro v hv
  apply lp.ext
  funext n
  apply ext_power
  intro x
  have h (m : ℕ) : ⟪v m,F x m⟫_ℂ = 0 := by
    apply coefficients_unique (fun i => ⟪v i,F x i⟫_ℂ) _ m
    intro t ht
    have ha := lp.hasSum_inner (𝕜 := ℂ) v (F ((t:ℂ) • x))
    rw [hv] at ha
    convert ha using 1
    funext i
    rw [he,he,power_scale,inner_smul_right,inner_smul_right,inner_smul_right,mul_left_comm]
  have h' := h n
  rw [he,inner_smul_right] at h'
  change _ = ⟪power x n,(0 : Sector A n)⟫_ℂ
  rw [inner_zero_right]
  exact ip_flip ((mul_eq_zero.mp h').resolve_left (hc n))

lemma coherent_total : total (coherent (A := A)) :=
  total_of_scale coherent (fun _ => 1) (fun _ => one_ne_zero) fun _ _ => (one_smul _ _).symm

end GaussianActivation.Oscillator.Fock

namespace GaussianActivation.Oscillator.Chart
open Boson Boson.PositiveKernel GaussianActivation.Oscillator.Fock
open scoped InnerProductSpace ComplexConjugate

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {X : System}
    (C : Chart X A)

lemma gaussian_ip (x : A) : gaussian x = Complex.exp (-(Form.vacuum A) x x / 2) := by
  change _ = Complex.exp (-⟪x,x⟫_ℂ / 2)
  rw [gaussian,ip_square,Complex.ofReal_pow]

lemma test_phase (x y : A) : X.phase (C.test x) (C.test y) =
    Complex.exp (skew (Form.vacuum A) x y) := by
  rw [C.ccr,skew_im]; rfl

lemma ket_overlap (x y : A) : ⟪C.ket (C.test x),C.ket (C.test y)⟫_ℂ = coh x y := by
  rw [C.ket_inner,← map_sub,C.test.symm_apply_apply,gaussian_ip,C.test_phase,
    coh,Form.corr,← Complex.exp_add]
  congr 1
  simp only [skew,Form.delta,Form.sub,Form.sub_right]
  ring

lemma ket_characteristic (x y z : A) :
    ⟪C.ket (C.test x),C.weyl.W (C.test z) (C.ket (C.test y))⟫_ℂ = coherentIn x y z := by
  rw [C.weyl_ket,← map_add,inner_smul_right,C.ket_overlap,C.test_phase]
  simp only [coherentIn,coh,Form.corr,Form.delta,moment,Form.add,Form.add_right,skew,← Complex.exp_add]
  congr 1
  ring

lemma fock_gram (x y : A) :
    ⟪gaussian x • coherent x,gaussian y • coherent y⟫_ℂ = coh x y := by
  rw [inner_smul_left,inner_smul_right,gaussian_conj,coherent_inner,gaussian_ip,gaussian_ip,
    coh,Form.corr,Form.delta,← Complex.exp_add,← Complex.exp_add]
  change Complex.exp (_ + (_ + (Form.vacuum A) x y)) = _
  congr 1
  ring

theorem fock_exists :
    ∃ T : C.Space ≃ₗᵢ[ℂ] SumSpace A,
      ∀ x : A, T (C.ket (C.test x)) = gaussian x • coherent x := by
  obtain ⟨T,hT⟩ := PositiveKernel.isometry (g := C.gram)
    (fun a : Unit × X.V => gaussian (C.test.symm a.2) • coherent (C.test.symm a.2)) (by
      intro a b
      rw [fock_gram,← C.ket_overlap,C.test.apply_symm_apply,C.test.apply_symm_apply]
      exact ray_ip _ _)
  have ht (x : A) : T (C.ket (C.test x)) = gaussian x • coherent x := by
    simpa only [ket,C.test.symm_apply_apply] using hT ((),C.test x)
  let K := LinearMap.range T.toLinearMap
  have hc : IsClosed (K : Set (SumSpace A)) := T.isometry.isClosedEmbedding.isClosed_range
  let : CompleteSpace K := hc.completeSpace_coe
  have hu : Function.Surjective T := by
    intro w
    have he : w - K.starProjection w = 0 := by
      apply coherent_total
      intro x
      have hh := (Submodule.mem_orthogonal' K _).mp (K.sub_starProjection_mem_orthogonal w)
        (T (C.ket (C.test x))) ⟨C.ket (C.test x),rfl⟩
      rw [ht,inner_smul_right] at hh
      exact (mul_eq_zero.mp hh).resolve_left (Complex.exp_ne_zero _)
    rw [sub_eq_zero.mp he]
    exact K.starProjection_apply_mem w
  exact ⟨LinearIsometryEquiv.ofSurjective T hu,ht⟩

def fock := C.fock_exists.choose

lemma fock_ket (x : A) : C.fock (C.ket (C.test x)) = gaussian x • coherent x :=
  C.fock_exists.choose_spec x

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Fock
open Boson
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

/-- Graph of the possibly unbounded spectral multiplier. -/
def Applies (a : ℕ → ℝ) (v w : SumSpace A) : Prop := ∀ n, w n = (a n : ℂ) • v n

lemma Applies.unique {a : ℕ → ℝ} {u v w : SumSpace A}
    (h : Applies a u v) (k : Applies a u w) : v = w :=
  lp.ext (funext fun n => (h n).trans (k n).symm)

lemma Applies.add {a : ℕ → ℝ} {u v w z : SumSpace A}
    (h : Applies a u v) (k : Applies a w z) : Applies a (u+w) (v+z) := by
  intro n
  change v n + z n = (a n : ℂ) • (u n + w n)
  rw [h n,k n,smul_add]

lemma Applies.smul {a : ℕ → ℝ} {u v : SumSpace A}
    (h : Applies a u v) (c : ℂ) : Applies a (c • u) (c • v) := by
  intro n
  change c • v n = (a n : ℂ) • c • u n
  rw [h n,smul_comm]

lemma Applies.symm {a : ℕ → ℝ} {u v w z : SumSpace A}
    (h : Applies a u v) (k : Applies a w z) : ⟪u,z⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [k n,h n,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

lemma single_applies (a : ℕ → ℝ) (n : ℕ) (x : Sector A n) :
    Applies a (lp.single 2 n x) (lp.single 2 n ((a n : ℂ) • x)) := by
  intro m
  by_cases h : m = n
  · subst m; simp
  · simp [lp.single_apply,h]

/-- Self-adjointness including the domain. The adjoint relation against
all graph pairs, even just the single-sector core, recovers the graph. -/
theorem graph_selfadjoint (a : ℕ → ℝ) (v w : SumSpace A) :
    Applies a v w ↔ ∀ x y, Applies a x y → ⟪x,w⟫_ℂ = ⟪y,v⟫_ℂ := by
  refine ⟨fun hv _ _ h => h.symm hv,fun h n => ?_⟩
  apply ext_inner_left ℂ
  intro u
  have he := h _ _ (single_applies a n u)
  rw [lp.inner_single_left,lp.inner_single_left,inner_smul_left,Complex.conj_ofReal] at he
  rw [he,inner_smul_right]

lemma graph_mem {a : ℕ → ℝ} {v w : SumSpace A} (h : Applies a v w) :
    Summable (fun n => (a n)^2 * ‖v n‖^2) := by
  have he := Memℓp.summable (by norm_num : 0 < (2:ENNReal).toReal) (lp.memℓp w)
  have hn (n : ℕ) : ‖w n‖^2 = a n ^ 2 * ‖v n‖^2 := by
    rw [h n,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,hn] using he

theorem graph_domain (a : ℕ → ℝ) (v : SumSpace A) :
    (∃ w, Applies a v w) ↔ Summable (fun n => (a n)^2 * ‖v n‖^2) := by
  refine ⟨fun ⟨_,h⟩ => graph_mem h,fun h => ?_⟩
  refine ⟨⟨fun n => (a n : ℂ) • v n,memℓp_gen ?_⟩,fun _ => rfl⟩
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs] using h

def numberGraph (u v : SumSpace A) : Prop := Applies (fun n => n) u v

lemma sector_sum (v : SumSpace A) : HasSum (fun n => ‖v n‖^2) (‖v‖^2) := by
  have h := (lp.hasSum_inner (𝕜 := ℂ) v v).mapL Complex.reCLM
  simpa only [ip_square,Complex.reCLM_apply,Complex.ofReal_re] using h

def spectral (a : ℕ → ℝ) (h : ∀ n, |a n| ≤ 1) : Op (SumSpace A) :=
  let F : SumSpace A →ₗ[ℂ] SumSpace A := {
    toFun := fun v => ⟨fun n => (a n : ℂ) • v n,(lp.memℓp v).mono' (fun n => by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (h n))⟩
    map_add' := fun _ _ => lp.ext (funext fun _ => smul_add _ _ _)
    map_smul' := fun c v => lp.ext (funext fun n => smul_comm (a n : ℂ) c (v n)) }
  F.mkContinuous 1 (fun v => by
    rw [one_mul]
    apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    intro n
    change ‖(a n : ℂ) • v n‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (h n))

lemma spectral_applies (a : ℕ → ℝ) (h : ∀ n, |a n| ≤ 1) (v : SumSpace A) :
    Applies a v (spectral a h v) := fun _ => rfl

end GaussianActivation.Oscillator.Fock

namespace GaussianActivation.Oscillator.Fock
open Boson
open scoped InnerProductSpace ComplexConjugate

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

def weight (m n : ℕ) : ℝ := 1 + m + 4*n

lemma weight_one (m n : ℕ) : 1 ≤ weight m n := by unfold weight; linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]

lemma weight_pos (m n : ℕ) : 0 < weight m n := zero_lt_one.trans_le (weight_one _ _)

lemma weight_le (m n : ℕ) : weight m n ≤ (m+5)*(2:ℝ)^n := by
  have he : (n:ℝ) < (2:ℝ)^n := by exact_mod_cast Nat.lt_two_pow_self
  have ht : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  unfold weight
  nlinarith [Nat.cast_nonneg (α:=ℝ) m]

def shifted (m : ℕ) (x : A) : SumSpace A :=
  ⟨fun n => (weight m n : ℂ) • power x n, by
    apply ((lp.memℓp (coherent ((2:ℂ) • x))).const_smul ((m:ℝ)+5)).mono'
    intro n
    rw [Pi.smul_apply,norm_smul,norm_smul,coherent_apply,power_scale,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _ _),Real.norm_of_nonneg
        (by positivity : (0:ℝ) ≤ m+5),norm_pow,Complex.norm_ofNat,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_le _ _) (norm_nonneg _)⟩

lemma shift_apply (m : ℕ) (x : A) (n : ℕ) :
    shifted m x n = (weight m n : ℂ) • power x n := rfl

theorem shifted_total (m : ℕ) : total (shifted (A := A) m) :=
  total_of_scale _ _ (fun n => Complex.ofReal_ne_zero.mpr (weight_pos m n).ne') (shift_apply m)

lemma n_exp_sum (z : ℂ) :
    HasSum (fun n : ℕ => (n:ℂ) * (z^n / n.factorial)) (z*Complex.exp z) := by
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
  convert (exp_sum z).mul_left z using 1
  funext n
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  have hn : ((↑(n+1:ℕ)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  field_simp

lemma shift_inner (m : ℕ) (x y : A) :
    ⟪coherent x,shifted m y⟫_ℂ =
      (1 + (m:ℂ) + 4*⟪x,y⟫_ℂ) * Complex.exp ⟪x,y⟫_ℂ := by
  let z := ⟪x,y⟫_ℂ
  have h := ((exp_sum z).mul_left (1+(m:ℂ))).add ((n_exp_sum z).mul_left 4)
  rw [lp.inner_eq_tsum]
  apply HasSum.tsum_eq
  convert h using 1
  · funext n
    rw [coherent_apply,shift_apply,inner_smul_right,power_inner,weight]
    unfold z
    push_cast
    ring
  · unfold z
    ring

def damp (m n : ℕ) : ℝ := (Real.sqrt (weight m n))⁻¹

lemma damp_pos (m n : ℕ) : 0 < damp m n := inv_pos.mpr (Real.sqrt_pos.mpr (weight_pos _ _))

lemma damp_le (m n : ℕ) : |damp m n| ≤ 1 := by
  rw [abs_of_pos (damp_pos _ _)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (weight_one _ _))

lemma damp_mul (m n : ℕ) : (damp m n * damp m n) * weight m n = 1 := by
  unfold damp
  rw [← pow_two,inv_pow,Real.sq_sqrt (weight_pos _ _).le,inv_mul_cancel₀ (weight_pos _ _).ne']

def smooth (m : ℕ) : Op (SumSpace A) := spectral (damp m) (damp_le m)

lemma smooth_apply (m : ℕ) (v : SumSpace A) (n : ℕ) :
    smooth m v n = (damp m n : ℂ) • v n := rfl

lemma smooth_pair (m : ℕ) (u v : SumSpace A) :
    ⟪u,smooth m v⟫_ℂ = ⟪smooth m u,v⟫_ℂ :=
  (spectral_applies _ (damp_le m) u).symm (spectral_applies _ (damp_le m) v)

lemma smooth_shift (m : ℕ) (x : A) :
    smooth m (smooth m (shifted m x)) = coherent x := by
  apply lp.ext
  funext n
  simp only [smooth_apply,shift_apply,coherent_apply,smul_smul,← mul_assoc,
    ← Complex.ofReal_mul,damp_mul,Complex.ofReal_one,one_smul]

lemma half_total (m : ℕ) : total (fun x : A => smooth m (shifted m x)) := by
  intro v hv
  have h : smooth m v = 0 := shifted_total m _ (fun x => by rw [← smooth_pair,hv])
  apply lp.ext
  funext n
  have he : smooth m v n = 0 := congrArg (fun w : SumSpace A => w n) h
  rw [smooth_apply] at he
  exact (smul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (damp_pos _ _).ne')

end GaussianActivation.Oscillator.Fock

namespace GaussianActivation.Oscillator
open Boson
open scoped InnerProductSpace ComplexConjugate

variable {A I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {X : System}

def axesOf (e : I → A) : I ⊕ I → A := Sum.elim e (fun i => Complex.I • e i)

/-- Physical quadrature axes, up to reordering, in the same CCR chart. -/
structure Axes (C : Chart X A) where
  modes : Type
  [fin : Fintype modes]
  basis : OrthonormalBasis modes ℂ A
  labels : X.Axis ≃ (modes ⊕ modes)
  coord : ∀ i t, X.line i t = C.test (t • axesOf basis (labels i))

attribute [instance] Axes.fin

def ordinary [Fintype I] (e : OrthonormalBasis I ℂ A) : Axes (standard e) where
  modes := I
  basis := e
  labels := Equiv.refl _
  coord i t := by cases i <;> rfl

namespace Axes

variable {C : Chart X A} (a : Axes C)

def axis (i : X.Axis) : A := axesOf a.basis (a.labels i)

lemma unit (i : X.Axis) : ‖a.axis i‖ = 1 := by
  unfold axis axesOf
  cases a.labels i <;> simp [a.basis.orthonormal.norm_eq_one,norm_smul]

lemma photon_reindex (f : X.V → ℂ) (t : ℝ) :
    photon X f t = photon (Boson.modes a.basis) (f ∘ C.test) t := by
  unfold photon
  apply Fintype.sum_equiv a.labels
  intro i
  rw [a.coord,a.coord]
  change _ = ((2*f (C.test 0) - f (C.test ((Boson.modes a.basis).line (a.labels i) t)) -
    f (C.test ((Boson.modes a.basis).line (a.labels i) (-t)))) / (t:ℂ)^2 - f (C.test 0))/4
  rw [map_zero]
  cases a.labels i <;> rfl

include a in
theorem energy_iff (f : X.V → ℂ) (z : ℂ) :
    HasEnergy X f z ↔ HasEnergy (Boson.modes a.basis) (f ∘ C.test) z := by
  unfold HasEnergy
  rw [funext (a.photon_reindex f)]

include a in
lemma ket_energy (x y : A) :
    HasEnergy X (fun z => ⟪C.ket (C.test x),C.weyl.W z (C.ket (C.test y))⟫_ℂ)
      (photons x y) := by
  rw [a.energy_iff]
  exact Eq.mpr (congrArg (fun f : A → ℂ => HasEnergy (Boson.modes a.basis) f (photons x y))
    (funext (C.ket_characteristic x y))) (coherentIn_energy a.basis x y)

end Axes

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Chart
open Boson Filter
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {X : System}
    (C : Chart X A)

/-- Difference along a single phase-space line. -/
def jump (i : X.Axis) (t : ℝ) : Op C.Space :=
  (C.weyl.W (X.line i t)).toContinuousLinearMap - 1

def difference (i : X.Axis) (t : ℝ) : Op C.Space :=
  ((t:ℂ)^2)⁻¹ • ((C.jump i t).adjoint.comp (C.jump i t))

/-- Shifted sum of quadrature differences. The extra identity keeps the
spectral inverse bounded even for zero modes. -/
def form (t : ℝ) : Op C.Space := 1 + ∑ i, C.difference i t

lemma jump_eval (i : X.Axis) (t : ℝ) (v : C.Space) :
    C.jump i t v = C.weyl.W (X.line i t) v - v := rfl

lemma difference_pair (u v : C.Space) (i : X.Axis) (t : ℝ) :
    ⟪u,C.difference i t v⟫_ℂ = ⟪C.jump i t u,C.jump i t v⟫_ℂ / (t:ℂ)^2 := by
  rw [difference,_root_.smul_apply,inner_smul_right,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,div_eq_inv_mul]

lemma form_pair (u v : C.Space) (t : ℝ) :
    ⟪u,C.form t v⟫_ℂ = ⟪u,v⟫_ℂ + ∑ i, ⟪C.jump i t u,C.jump i t v⟫_ℂ / (t:ℂ)^2 := by
  rw [form,_root_.add_apply,inner_add_right,_root_.sum_apply,inner_sum]
  simp only [difference_pair]
  rfl

lemma form_eval (v : C.Space) (t : ℝ) :
    ⟪v,C.form t v⟫_ℂ = ((‖v‖^2 + ∑ i, ‖C.jump i t v‖^2/t^2 : ℝ) : ℂ) := by
  rw [form_pair]
  simp_rw [ip_square]
  push_cast
  rfl

lemma form_positive (t : ℝ) : (C.form t).IsPositive := by
  apply (positive_iff _).mpr
  intro v
  rw [form_eval]
  exact ⟨show 0 ≤ ‖v‖^2 + ∑ i, ‖C.jump i t v‖^2/t^2 by positivity,rfl⟩

def cost (v : C.Space) (t : ℝ) := (⟪v,C.form t v⟫_ℂ).re

lemma cost_eval (v : C.Space) (t : ℝ) :
    C.cost v t = ‖v‖^2 + ∑ i, ‖C.jump i t v‖^2/t^2 := by
  rw [cost,form_eval,Complex.ofReal_re]

variable (a : Axes C)
include a

lemma line_neg (i : X.Axis) (t : ℝ) : X.line i (-t) = -X.line i t := by
  rw [a.coord,a.coord,neg_smul,map_neg]

lemma jump_inner (i : X.Axis) (t : ℝ) (u v : C.Space) :
    ⟪C.jump i t u,C.jump i t v⟫_ℂ =
      2 * ⟪u,v⟫_ℂ - ⟪u,C.weyl.W (X.line i t) v⟫_ℂ - ⟪u,C.weyl.W (X.line i (-t)) v⟫_ℂ := by
  rw [jump_eval,jump_eval,inner_sub_left,inner_sub_right,inner_sub_right,
    LinearIsometry.inner_map_map,C.line_neg a,weyl_adjoint C.weyl C.law (-X.line i t),neg_neg]
  ring

lemma photon_pair (u v : C.Space) (t : ℝ) :
    ⟪u,C.form t v⟫_ℂ =
      (1+(Fintype.card X.Axis:ℂ))*⟪u,v⟫_ℂ +
        4 * photon X (fun x => ⟪u,C.weyl.W x v⟫_ℂ) t := by
  rw [C.form_pair]
  simp only [photon,C.weyl.zero,Finset.mul_sum]
  have he (i : X.Axis) :
      4*(( (2 * ⟪u,v⟫_ℂ - ⟪u,C.weyl.W (X.line i t) v⟫_ℂ -
        ⟪u,C.weyl.W (X.line i (-t)) v⟫_ℂ) / (t:ℂ)^2 - ⟪u,v⟫_ℂ)/4) =
      ⟪C.jump i t u,C.jump i t v⟫_ℂ / (t:ℂ)^2 - ⟪u,v⟫_ℂ := by
    rw [C.jump_inner a]
    ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Chart
open Boson Filter
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {X : System}
    (C : Chart X A) (a : Axes C)

include a

lemma group (i : X.Axis) (t s : ℝ) (v : C.Space) :
    C.weyl.W (X.line i t) (C.weyl.W (X.line i s) v) = C.weyl.W (X.line i (t+s)) v := by
  have hp : X.phase (X.line i s) (X.line i t) = 1 := by
    rw [a.coord,a.coord,C.test_phase,skew,Form.smul,Form.smul_right,Form.smul,Form.smul_right,
      mul_left_comm (s:ℂ),sub_self,zero_div,Complex.exp_zero]
  rw [C.weyl.mul,hp,one_smul,a.coord,a.coord,a.coord,add_smul,map_add]

lemma jump_n (i : X.Axis) (v : C.Space) (t : ℝ) (n : ℕ) :
    ‖C.jump i (n*t) v‖ ≤ n * ‖C.jump i t v‖ := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,C.jump_eval,a.coord,zero_smul,map_zero,C.weyl.zero,
      sub_self,norm_zero,le_refl]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,C.jump_eval,← C.group a]
    let z := C.weyl.W (X.line i (n*t))
    have he : z (C.weyl.W (X.line i t) v) - v =
        C.jump i (n*t) v + z (C.jump i t v) := by
      unfold z
      rw [jump_eval,jump_eval,map_sub]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add ih (z.norm_map _).le)

lemma subdivision (v : C.Space) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    C.cost v t ≤ C.cost v (t/n) := by
  rw [cost_eval,cost_eval]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  have h := C.jump_n a i v (t/n) n
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at h
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)).trans
  rw [mul_pow,div_pow,div_div_eq_mul_div,mul_comm]

lemma cost_le_limit (v : C.Space) {r : ℝ} (h : Tendsto (C.cost v) (𝓝[>] 0) (𝓝 r))
    {t : ℝ} (ht : 0 < t) : C.cost v t ≤ r := by
  have he : Tendsto (fun n : ℕ => t/n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_pos ht (Nat.cast_pos.mpr hn)
  exact ge_of_tendsto (h.comp he) ((eventually_gt_atTop (0:ℕ)).mono fun n hn =>
    C.subdivision a v t hn)

lemma jump_star (i : X.Axis) (t : ℝ) (v : C.Space) :
    (C.jump i t).adjoint v = C.jump i (-t) v := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,jump_eval,jump_eval,
    inner_sub_left,inner_sub_right,C.line_neg a,weyl_adjoint C.weyl C.law (-X.line i t),neg_neg]

lemma laplacian (i : X.Axis) (t : ℝ) (v : C.Space) :
    C.difference i t v = ((t:ℂ)^2)⁻¹ •
      (v + v - C.weyl.W (X.line i t) v - C.weyl.W (X.line i (-t)) v) := by
  rw [difference,_root_.smul_apply,ContinuousLinearMap.comp_apply,C.jump_star a,
    jump_eval,jump_eval,map_sub,C.group a,neg_add_cancel,a.coord,zero_smul,map_zero,C.weyl.zero]
  congr 1
  abel

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Chart
open Boson
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {X : System}
    (C : Chart X A) (a : Axes C)

lemma double_ket (x z : A) :
    let f := coherentIn x x z
    coherentIn x x (z+z) = f^2 * (f * conj f) := by
  simp only [coherentIn,coh_self,one_mul,moment,Form.add,Form.add_right,
    ← Complex.exp_conj,map_sub,map_div₀,map_ofNat,Form.herm,pow_two,← Complex.exp_add]
  congr 1
  ring

lemma double_estimate (z : ℂ) (h : ‖z‖ ≤ 1) :
    6 - 8*z.re + 2*(z^2 * (z * conj z)).re ≤ 3*(2-2*z.re)^2 := by
  have hh : z.re^2+z.im^2 ≤ 1 := by
    rw [pow_two,pow_two,← Complex.normSq_apply,← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) h
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_nonneg (1-(z.re*z.re+z.im*z.im)-2*(1-z.re)),
    mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg (1-z.re))]

include a

lemma double_on_line (i : X.Axis) (t : ℝ) (x : A) :
    let v := C.ket (C.test x)
    let f := ⟪v,C.weyl.W (X.line i t) v⟫_ℂ
    ⟪v,C.weyl.W (X.line i (t+t)) v⟫_ℂ = f^2 * (f * conj f) := by
  dsimp only
  rw [a.coord,a.coord,add_smul,C.ket_characteristic,C.ket_characteristic]
  exact double_ket _ _

lemma variance (i : X.Axis) (t : ℝ) (v : C.Space) (hv : ‖v‖ = 1) :
    ‖C.jump i t v‖^2 = 2 - 2*(⟪v,C.weyl.W (X.line i t) v⟫_ℂ).re := by
  have he := congrArg Complex.re (C.jump_inner a i t v v)
  rw [ip_square,Complex.ofReal_re,ip_one hv,C.line_neg a,weyl_adjoint C.weyl C.law (-X.line i t),
    neg_neg,← inner_conj_symm (𝕜 := ℂ) (C.weyl.W _ v) v,Complex.sub_re,Complex.sub_re,
    Complex.conj_re,mul_one,Complex.re_ofNat] at he
  rw [he]
  ring

lemma second_difference_norm (i : X.Axis) (t : ℝ) (v : C.Space) :
    ‖v + v - C.weyl.W (X.line i t) v - C.weyl.W (X.line i (-t)) v‖^2 =
      4*‖C.jump i t v‖^2 - ‖C.jump i (t+t) v‖^2 := by
  let u := C.jump i t v
  let w := C.jump i (-t) v
  have hm : ‖w‖ = ‖u‖ := by
    rw [← (C.weyl.W (X.line i t)).norm_map w]
    unfold u w
    rw [jump_eval,jump_eval,map_sub,C.group a,add_neg_cancel,a.coord i 0,zero_smul,
      map_zero,C.weyl.zero,norm_sub_rev]
  have hp : ‖u-w‖ = ‖C.jump i (t+t) v‖ := by
    rw [← (C.weyl.W (X.line i t)).norm_map (u-w)]
    unfold u w
    rw [jump_eval,jump_eval,jump_eval,sub_sub_sub_cancel_right,map_sub,C.group a,C.group a,
      add_neg_cancel,a.coord i 0,zero_smul,map_zero,C.weyl.zero]
  have he : v + v - C.weyl.W (X.line i t) v - C.weyl.W (X.line i (-t)) v = -(u+w) := by
    unfold u w
    rw [jump_eval,jump_eval]
    abel
  rw [he,norm_neg,← hp]
  change ‖u+w‖^2 = 4*‖u‖^2 - ‖u-w‖^2
  rw [norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),hm]
  ring

theorem coherent_bound (i : X.Axis) (t : ℝ) (x : A) :
    let v := C.ket (C.test x)
    ‖C.difference i t v‖ ≤ 2 * (‖C.jump i t v‖^2 / t^2) := by
  intro v
  have hv : ‖v‖ = 1 := ip_norm (C.ket_self _)
  have h1 : ‖⟪v,C.weyl.W (X.line i t) v⟫_ℂ‖ ≤ 1 := by
    apply (norm_inner_le_norm _ _).trans
    rw [LinearIsometry.norm_map,hv,one_mul]
  have hh := double_estimate _ h1
  rw [← C.double_on_line a i t x] at hh
  have hb : ‖v + v - C.weyl.W (X.line i t) v - C.weyl.W (X.line i (-t)) v‖ ≤
      2 * ‖C.jump i t v‖^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [C.second_difference_norm a,C.variance a i t v hv,C.variance a i (t+t) v hv]
    dsimp only [v] at *
    nlinarith [sq_nonneg (2-2*(⟪C.ket (C.test x),C.weyl.W (X.line i t) (C.ket (C.test x))⟫_ℂ).re)]
  rw [C.laplacian a,norm_smul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← div_eq_inv_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb (sq_nonneg _)

end GaussianActivation.Oscillator.Chart

end
