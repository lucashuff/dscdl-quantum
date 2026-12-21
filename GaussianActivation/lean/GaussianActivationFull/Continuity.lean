module

public import GaussianActivationFull.Capacity

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator.Chart
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    {X : System} (C : Chart X A)

variable [MeasurableSpace A] [BorelSpace A]

lemma lift_project {I : Type} (v : Tensor I C.Space) (i : I) :
    C.project (lifts I C.weyl) v i = C.project C.weyl (v i) := by
  change coord i (C.project (lifts I C.weyl) v) = _
  erw [project,map_smul,← (coord i).integral_comp_comm (C.integrable (lifts I C.weyl) v)]
  simp_rw [map_smul]
  rfl

def translateSymbol (x y : X.V) (ρ : Trace C.Space) (z : A) : ℂ :=
  X.phase (-y) (C.test z) * (X.phase (-x) (C.test z + -y) * C.symbol ρ (C.test z + -y - -x))

omit [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] in
lemma translate_dyad {I : Type} (x y : X.V) (u v : Tensor I C.Space) (z : A) :
    C.translateSymbol x y (dyad u v) z =
      ⟪(lifts I C.weyl).W (-x) u,
        (lifts I C.weyl).W (C.test z) ((lifts I C.weyl).W (-y) v)⟫_ℂ := by
  rw [Regular.mul,inner_smul_right,Regular.pairing _ C.law]
  rfl

/-- Matrix units of arbitrary coherent vectors with a Gaussian integrable
weight, valid on the full trace class. -/
lemma coherent_unit (x y : X.V) (ρ : Trace C.Space) :
    ρ.val (rankOne ℂ (C.ket x) (C.ket y)) =
    (mass A)⁻¹ * ∫ z : A, gaussian z * C.translateSymbol x y ρ z := by
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  simp_rw [translate_dyad]
  rw [← C.pairing]
  let U := lifts I C.weyl
  let R := rankOne ℂ (C.ket x) (C.ket y)
  have he : C.project U (U.W (-y) v) = U.W (-x) (amplify I R v) := by
    apply Tensor.ext
    intro i
    rw [lift_project,vacuum_rank_one]
    change ⟪C.ket 0,C.weyl.W (-y) (v i)⟫_ℂ • C.ket 0 =
      C.weyl.W (-x) (R (v i))
    rw [weyl_adjoint _ C.law,neg_neg,C.generate]
    unfold R
    have ht := C.weyl.inverse C.law (-x) (C.ket 0)
    rw [neg_neg,C.generate] at ht
    rw [rankOne_apply,map_smul,ht]
  rw [he,LinearIsometry.inner_map_map]
  rfl

lemma limit_coherent (x y : X.V) (ρ : ℝ → Trace C.Space)
    (hp : ∀ t, Positive (ρ t)) (ht : ∀ t, tr (ρ t) = tr (ρ 0))
    (h : ∀ x, Tendsto (fun t => C.symbol (ρ t) x) (𝓝[>] 0) (𝓝 (C.symbol (ρ 0) x))) :
    Tendsto (fun t => (ρ t).val (rankOne ℂ (C.ket x) (C.ket y))) (𝓝[>] 0)
      (𝓝 ((ρ 0).val (rankOne ℂ (C.ket x) (C.ket y)))) := by
  have hm (t : ℝ) : Continuous (C.translateSymbol x y (ρ t)) := by
    obtain ⟨I,u,v,he⟩ := expansion (ρ t)
    rw [he]
    simp_rw [funext (C.translate_dyad x y u v)]
    exact continuous_const.inner (((lifts I C.weyl).cont _).comp C.cont)
  have hb (t : ℝ) (z : A) : ‖C.translateSymbol x y (ρ t) z‖ ≤ (tr (ρ 0)).re := by
    rw [← ht t]
    obtain ⟨I,u,he⟩ := hp t
    rw [he,C.translate_dyad,tr_dyad,ip_square,Complex.ofReal_re]
    refine (norm_inner_le_norm _ _).trans ?_
    simp [pow_two]
  simp_rw [C.coherent_unit]
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (fun z : A => ‖gaussian z‖ * (tr (ρ 0)).re)
  · exact Eventually.of_forall fun t =>
      ((show Continuous (gaussian (A := A)) by unfold gaussian; fun_prop).mul (hm t)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => .of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb t z) (norm_nonneg _)
  · exact gaussian_integrable.norm.mul_const _
  · exact .of_forall fun z => (((h _).const_mul _).const_mul _).const_mul _

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma norm_of_pairing {v : H} {r : ℝ} (hr : 0 ≤ r) (h : ∀ u, ‖⟪u,v⟫_ℂ‖ ≤ ‖u‖ * r) :
    ‖v‖ ≤ r := by
  by_cases hv : v = 0
  · rwa [hv,norm_zero]
  have hh := h v
  rw [ip_square,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),pow_two] at hh
  exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr hv)

lemma ampl_bound {I : Type} (B : Op H) (v : Tensor I H) :
    ‖amplify I B v‖ ≤ ‖B‖ * ‖v‖ := by
  rw [← Real.norm_of_nonneg (norm_nonneg B),← norm_smul]
  apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
  intro i
  change ‖B (v i)‖ ≤ ‖‖B‖ • v i‖
  rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  exact B.le_opNorm _

lemma Positive.nn {ρ : Trace H} (h : Positive ρ) : 0 ≤ (tr ρ).re := by
  rw [← h.traceNorm_eq]
  exact traceNorm_nonneg _

lemma Positive.eval_le {ρ : Trace H} (h : Positive ρ) (B : Op H) :
    ‖ρ.val B‖ ≤ ‖B‖ * (tr ρ).re := by
  obtain ⟨I,u,rfl⟩ := h
  change ‖⟪u,amplify I B u⟫_ℂ‖ ≤ _
  rw [tr_dyad,ip_square,Complex.ofReal_re,pow_two,mul_left_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (ampl_bound B u) (norm_nonneg _))

variable [CompleteSpace H]

lemma Positive.bound {ρ : Trace H} (h : Positive ρ) (v : H) :
    ‖operator ρ v‖ ≤ ‖v‖ * (tr ρ).re := by
  apply norm_of_pairing (mul_nonneg (norm_nonneg _) h.nn)
  intro u
  rw [matrix_element,← mul_assoc,mul_comm ‖u‖,← norm_rankOne (𝕜 := ℂ)]
  exact h.eval_le _

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Chart
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    {X : System} (C : Chart X A)

lemma weak_limit (ρ : ℝ → Trace C.Space)
    (hp : ∀ t, Positive (ρ t)) (ht : ∀ t, tr (ρ t) = tr (ρ 0))
    (h : ∀ x, Tendsto (fun t => C.symbol (ρ t) x) (𝓝[>] 0) (𝓝 (C.symbol (ρ 0) x)))
    (u v : C.Space) :
    Tendsto (fun t => ⟪u,operator (ρ t) v⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪u,operator (ρ 0) v⟫_ℂ) := by
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let L (x y : C.Space) :=
    Tendsto (fun t => ⟪x,operator (ρ t) y⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪x,operator (ρ 0) y⟫_ℂ)
  have hall (y : C.Space) (H : ∀ x, L (C.ket x) y) : ∀ x, L x y := by
    have hb (t : ℝ) : ‖operator (ρ t) y‖ ≤ ‖y‖ * (tr (ρ 0)).re := by
      rw [← ht t]
      exact (hp t).bound y
    refine C.by_kets (p := fun x => L x y)
      (weak_closed _ _ (Eventually.of_forall hb)) ?_ ?_ ?_ H
    · simp [L]
    · intro a b ha hb
      unfold L
      simp only [inner_add_left]
      exact Tendsto.add ha hb
    · intro c a ha
      unfold L
      simp only [inner_smul_left]
      exact Tendsto.const_mul _ ha
  have he (x y : C.Space) (t : ℝ) :
      ⟪x,operator (ρ t) y⟫_ℂ = conj ⟪y,operator (ρ t) x⟫_ℂ := by
    obtain ⟨I,w,hw⟩ := hp t
    rw [hw,inner_conj_symm]
    exact ((operator_positive w).isSymmetric _ _).symm
  apply hall
  intro x
  unfold L
  simp_rw [he (C.ket x) v]
  suffices hh : L v (C.ket x) from
    (show Continuous (conj : ℂ → ℂ) from continuous_star).continuousAt.tendsto.comp hh
  apply hall
  intro y
  unfold L
  simp_rw [matrix_element]
  exact C.limit_coherent x y ρ hp ht h

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem DyadBound.represent {S : Trace H →ₗ[ℂ] ℂ} (h : DyadBound S) :
    ∃ B : Op H, Contractive B ∧ ∀ ρ : Trace H, S ρ = ρ.val B := by
  let j : H →L[ℂ] Tensor Unit H := incl ()
  let F (v : H) := (toDual ℂ H).symm ((h.left (j v)).comp j)
  have he (u v : H) : ⟪u,F v⟫_ℂ = S (dyad (j u) (j v)) := by
    have hh : ⟪F v,u⟫_ℂ = conj (S (dyad (j u) (j v))) := toDual_symm_apply
    rw [← inner_conj_symm (𝕜 := ℂ) u (F v),hh,Complex.conj_conj]
  have hn (v : H) : ‖j v‖ = ‖v‖ := by
    change ‖(lp.single 2 () v : Tensor Unit H)‖ = ‖v‖
    exact lp.norm_single (by norm_num) _ _
  have hb (v : H) : ‖F v‖ ≤ ‖v‖ := by
    apply norm_of_pairing (norm_nonneg _)
    intro u
    rw [he,← hn u,← hn v]
    exact h _ _
  let L : H →ₗ[ℂ] H := {
    toFun := F
    map_add' := fun x y => ext_inner_left ℂ (fun u => by
      rw [inner_add_right,he,he,he,map_add,dyad_add,map_add])
    map_smul' := fun c x => ext_inner_left ℂ (fun u => by
      rw [he,inner_smul_right,he,map_smul,dyad_scale,map_smul]; rfl) }
  let B := L.mkContinuous 1 (fun v => (hb v).trans (one_mul _).symm.le)
  have hB : Contractive B := hb
  let T : Trace H →ₗ[ℂ] ℂ := {
    toFun := fun ρ => ρ.val B
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hT : DyadBound T := fun u v => dyad_bound u v hB
  have hh : S = T := by
    apply trace_determination h hT
    intro u v
    change _ = (pure u v).val B
    rw [pure_eval]
    change _ = ⟪u,F v⟫_ℂ
    rw [he]
    simp [j,incl_dyad]
  exact ⟨B,hB,fun ρ => DFunLike.congr_fun hh ρ⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis J ℂ H) (s : Finset J)

def cutoff : Op H := ∑ i ∈ s, rankOne ℂ (b i) (b i)

def rest : Op H := 1 - cutoff b s

omit [CompleteSpace H] in
lemma rest_orthogonal {i : J} (hi : i ∈ s) (w : H) :
    ⟪b i,rest b s w⟫_ℂ = 0 := by
  classical
  change ⟪b i,w - cutoff b s w⟫_ℂ = 0
  rw [inner_sub_right,cutoff,_root_.sum_apply,_root_.inner_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [rankOne_apply,inner_smul_right,ip_one (b.orthonormal.norm_eq_one i),mul_one,sub_self]
  intro j _ hn
  rw [rankOne_apply,inner_smul_right,b.orthonormal.inner_eq_zero (Ne.symm hn),mul_zero]

omit [CompleteSpace H] in
lemma rest_inner (v w : H) : ⟪rest b s v,rest b s w⟫_ℂ = ⟪v,rest b s w⟫_ℂ := by
  change ⟪v - cutoff b s v,rest b s w⟫_ℂ = _
  rw [inner_sub_left,sub_eq_self,cutoff,_root_.sum_apply,sum_inner]
  exact Finset.sum_eq_zero fun i hi => by
    rw [rankOne_apply,inner_smul_left,rest_orthogonal b s hi,mul_zero]

omit [CompleteSpace H] in
lemma rest_mass {I : Type} (u : Tensor I H) :
    ((dyad u u).val (rest b s)).re = ‖amplify I (rest b s) u‖^2 := by
  have hh : (dyad u u).val (rest b s) =
      ⟪amplify I (rest b s) u,amplify I (rest b s) u⟫_ℂ := by
    change ⟪u,amplify I (rest b s) u⟫_ℂ = _
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    exact tsum_congr fun i => (rest_inner b s (u i) (u i)).symm
  rw [hh,ip_square,Complex.ofReal_re]

lemma partial_trace_eval (ρ : Trace H) (B : Op H) :
    ρ.val ((cutoff b s).comp B) =
    ∑ i ∈ s, ⟪b i,B (operator ρ (b i))⟫_ℂ := by
  have he : (cutoff b s).comp B = ∑ i ∈ s, (rankOne ℂ (b i) (b i)).comp B := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [cutoff,_root_.sum_apply,ContinuousLinearMap.comp_apply]
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← B.adjoint_inner_left,matrix_element,rankOne_comp]

lemma tail_sum (ρ : Trace H) :
    Tendsto (fun s : Finset J => (ρ.val (rest b s)).re) atTop (𝓝 0) := by
  have he (s : Finset J) :
      ρ.val (rest b s) = ρ.val 1 - ∑ i ∈ s, ⟪b i,(1 : Op H) (operator ρ (b i))⟫_ℂ := by
    rw [rest,map_sub,← partial_trace_eval]
    rfl
  simp_rw [he]
  have h : Tendsto (fun s : Finset J =>
      ρ.val 1 - ∑ i ∈ s, ⟪b i,(1 : Op H) (operator ρ (b i))⟫_ℂ) atTop (𝓝 (ρ.val 1 - ρ.val 1)) :=
    tendsto_const_nhds.sub (basis_trace b ρ 1)
  rw [sub_self] at h
  exact (Complex.continuous_re.tendsto _).comp h

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis J ℂ H) (s : Finset J)

lemma rest_symm (u v : H) : ⟪rest b s u,v⟫_ℂ = ⟪u,rest b s v⟫_ℂ := by
  rw [← rest_inner,← inner_conj_symm (𝕜 := ℂ) (rest b s u) v,← rest_inner b s v,inner_conj_symm]

lemma rest_bound {ρ : Trace H} (h : Positive ρ) {B : Op H} (hb : Contractive B) :
    dist (ρ.val B) (ρ.val ((cutoff b s).comp B)) ≤
      Real.sqrt (ρ.val (rest b s)).re * Real.sqrt (tr ρ).re := by
  obtain ⟨I,u,rfl⟩ := h
  have he : B - (cutoff b s).comp B = (rest b s).comp B := rfl
  rw [dist_eq_norm,← map_sub,he,rest_mass,tr_dyad,ip_square,Complex.ofReal_re,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  have hh : (dyad u u).val ((rest b s).comp B) =
      ⟪amplify I (rest b s) u,amplify I B u⟫_ℂ := by
    change ⟪u,amplify I ((rest b s).comp B) u⟫_ℂ = _
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    exact tsum_congr fun i => (rest_symm b s (u i) (B (u i))).symm
  rw [hh]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (amp_contract hb u) (norm_nonneg _))

variable [CompleteSpace H]

theorem tight_limit (ρ : ℝ → Trace H)
    (hp : ∀ t, Positive (ρ t)) (ht : ∀ t, tr (ρ t) = tr (ρ 0))
    (h : ∀ x y, Tendsto (fun t => ⟪x,operator (ρ t) y⟫_ℂ)
      (𝓝[>] 0) (𝓝 ⟪x,operator (ρ 0) y⟫_ℂ)) {B : Op H} (hb : Contractive B) :
    Tendsto (fun t => (ρ t).val B) (𝓝[>] 0) (𝓝 ((ρ 0).val B)) := by
  obtain ⟨I,e,_⟩ := exists_hilbertBasis ℂ H
  have hs (s : Finset I) (D : Op H) :
      Tendsto (fun t => (ρ t).val ((cutoff e s).comp D)) (𝓝[>] 0)
        (𝓝 ((ρ 0).val ((cutoff e s).comp D))) := by
    simp_rw [partial_trace_eval,← D.adjoint_inner_left]
    exact tendsto_finsetSum _ fun i _ => h _ _
  let tail (s : Finset I) (t : ℝ) :=
    Real.sqrt ((ρ t).val (rest e s)).re * Real.sqrt (tr (ρ 0)).re
  have hl : Tendsto (fun s => tail s 0) atTop (𝓝 0) := by
    have hh := ((tail_sum e (ρ 0)).sqrt).mul_const (Real.sqrt (tr (ρ 0)).re)
    rwa [Real.sqrt_zero,zero_mul] at hh
  have ht' (s : Finset I) : Tendsto (tail s) (𝓝[>] 0) (𝓝 (tail s 0)) := by
    have he (t) : (ρ t).val (rest e s) = tr (ρ 0) - (ρ t).val ((cutoff e s).comp (1 : Op H)) := by
      rw [rest,map_sub,← ht t]
      rfl
    unfold tail
    simp_rw [he]
    exact ((Complex.continuous_re.tendsto _).comp
      (tendsto_const_nhds.sub (hs s 1))).sqrt.mul_const _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s,hs0⟩ := (hl.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  filter_upwards [(ht' s).eventually (gt_mem_nhds hs0),
    Metric.tendsto_nhds.mp (hs s B) (ε/3) (by positivity)] with t h₁ h₂
  let u t := (ρ t).val ((cutoff e s).comp B)
  have hh (a) : dist ((ρ a).val B) (u a) ≤ tail s a := by
    unfold tail
    rw [← ht a]
    exact rest_bound _ _ (hp a) hb
  have hh₁ : dist (u t) ((ρ 0).val B) < ε/3 + ε/3 :=
    (dist_triangle _ (u 0) _).trans_lt (add_lt_add h₂
      (by rw [dist_comm]; exact (hh _).trans_lt hs0))
  exact (dist_triangle _ (u t) _).trans_lt ((add_lt_add ((hh t).trans_lt h₁) hh₁).trans_eq
    (by ring))

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem from_positive (S : Submodule ℂ (Trace H)) (h : ∀ ρ, Positive ρ → ρ ∈ S)
    (ρ : Trace H) : ρ ∈ S := by
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  have hp (a : Tensor I H) := h _ (show Positive (dyad a a) from ⟨I,a,rfl⟩)
  have hs (a : Tensor I H) : dyad u a + dyad a u ∈ S := by
    have he := S.sub_mem (S.sub_mem (hp (u+a)) (hp u)) (hp a)
    rw [dyad_add,dyad_add_left,dyad_add_left] at he
    convert he using 1
    abel
  have hi := hs (Complex.I • v)
  rw [dyad_scale,dyad_scale_left,Complex.conj_I] at hi
  have hu := S.smul_mem (-Complex.I) hi
  rw [smul_add,smul_smul,smul_smul,neg_mul,neg_mul_neg,Complex.I_mul_I,neg_neg,
    one_smul,neg_smul,one_smul] at hu
  have hh := S.smul_mem (2:ℂ)⁻¹ (S.add_mem (hs v) hu)
  rw [show dyad u v + dyad v u + (dyad u v + -dyad v u) = (2:ℂ) • dyad u v by
    rw [two_smul]; abel,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at hh
  exact hh

def converging (T : ℝ → Trace H →ₗ[ℂ] ℂ) : Submodule ℂ (Trace H) where
  carrier := {ρ | Tendsto (fun t => T t ρ) (𝓝[>] 0) (𝓝 (T 0 ρ))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq,map_add]
    exact Tendsto.add ha hb
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq,map_smul,smul_eq_mul]
    exact Tendsto.const_mul c ha

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Chart
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    {X : System} (C : Chart X A)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem normal_limit (T : ℝ → Channel H C.Space)
    (h : ∀ ρ x, Tendsto (fun t => C.symbol ((T t).T ρ) x) (𝓝[>] 0)
        (𝓝 (C.symbol ((T 0).T ρ) x)))
    (S : Trace C.Space →ₗ[ℂ] ℂ) (hb : DyadBound S) (ρ : Trace H) :
    Tendsto (fun t => S ((T t).T ρ)) (𝓝[>] 0) (𝓝 (S ((T 0).T ρ))) := by
  apply from_positive (converging (fun t => S.comp (T t).T)) _ ρ
  intro σ hs
  obtain ⟨B,hB,hS⟩ := hb.represent
  have hp (t : ℝ) := (T t).positive hs
  have ht (t : ℝ) : tr ((T t).T σ) = tr ((T 0).T σ) := ((T t).tp σ).trans ((T 0).tp σ).symm
  change Tendsto (fun t => S ((T t).T σ)) (𝓝[>] 0) (𝓝 (S ((T 0).T σ)))
  simp_rw [hS]
  exact tight_limit (fun t => (T t).T σ) hp ht (C.weak_limit _ hp ht (h σ)) hB

theorem finite_limit (T : ℝ → Channel H C.Space)
    (h : ∀ ρ x, Tendsto (fun t => C.symbol ((T t).T ρ) x) (𝓝[>] 0)
        (𝓝 (C.symbol ((T 0).T ρ) x)))
    {L : Type} [Fintype L] (R : Readout C.Space L) (ρ : Trace H) (i j : L) :
    Tendsto (fun t => R.D ((T t).T ρ) i j) (𝓝[>] 0) (𝓝 (R.D ((T 0).T ρ) i j)) := by
  let S : Trace C.Space →ₗ[ℂ] ℂ := {
    toFun := fun σ => R.D σ i j
    map_add' := fun _ _ => by rw [map_add]; rfl
    map_smul' := fun _ _ => by rw [map_smul]; rfl }
  exact C.normal_limit T h S (fun u v => R.bound u v j i) ρ

end GaussianActivation.Oscillator.Chart

end
