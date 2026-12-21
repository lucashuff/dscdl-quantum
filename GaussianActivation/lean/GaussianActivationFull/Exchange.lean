module

public import GaussianActivationFull.Implementation

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {ρ : Trace H} {b : HilbertBasis I ℂ H} {p : I → ℝ} {s t : ℝ}

variable (a : HilbertBasis I ℂ H) (c : HilbertBasis J ℂ K)

def Tensor.reverse (v : Tensor I K) : Tensor J H :=
  amplify J a.repr.symm.toLinearIsometry.toContinuousLinearMap (rotate c I v)

omit [CompleteSpace H] [CompleteSpace K] in
lemma reverse_coord (v : Tensor I K) (i : I) (j : J) :
    ⟪a i,Tensor.reverse a c v j⟫_ℂ = ⟪c j,v i⟫_ℂ := by
  rw [← a.repr_apply_apply]
  change a.repr (a.repr.symm (rotate c I v j)) i = _
  rw [a.repr.apply_symm_apply,rotate_apply]

omit [CompleteSpace K] in
lemma reverse_gram (v : Tensor I K) (i k : I) :
    ⟪a k,operator (dyad (Tensor.reverse a c v) (Tensor.reverse a c v)) (a i)⟫_ℂ =
      ⟪v i,v k⟫_ℂ := by
  rw [← (dyad_elements _ _ _ _).tsum_eq,← (c.hasSum_inner_mul_inner (v i) (v k)).tsum_eq]
  apply tsum_congr
  intro j
  rw [reverse_coord,← inner_conj_symm (𝕜 := ℂ) (Tensor.reverse a c v j) (a i),reverse_coord,
    inner_conj_symm]

omit [CompleteSpace K] in
lemma reverse_pair (v w : Tensor I K) (P : Op H) :
    ⟪v,Tensor.act c (compress a.repr.symm.toLinearIsometry P) w⟫_ℂ =
      (dyad (Tensor.reverse a c v) (Tensor.reverse a c w)).val P := by
  rw [act_inner]
  change _ = ⟪Tensor.reverse a c v,amplify J P (Tensor.reverse a c w)⟫_ℂ
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun j => compress_inner _ _ _ _

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {ρ : Trace H} {b : HilbertBasis I ℂ H} {p : I → ℝ} {s t : ℝ}

variable {σ : Trace K} {c : HilbertBasis J ℂ K} {q : J → ℝ} (v : Tensor I K)

omit [CompleteSpace H] in
lemma gram_eigen (hp : ∀ i k, ⟪v i,v k⟫_ℂ = (p i:ℂ) * ⟪b k,b i⟫_ℂ) (i : I) :
    operator (dyad v v) (v i) = (p i:ℂ) • v i := by
  classical
  apply ext_inner_left ℂ
  intro x
  rw [← (dyad_elements _ _ _ _).tsum_eq,tsum_eq_single i]
  · rw [hp,ip_one (b.orthonormal.norm_eq_one _),mul_one,inner_smul_right]
  intro j hj
  rw [hp,b.orthonormal.inner_eq_zero (Ne.symm hj),mul_zero,zero_mul]

theorem schmidt_entropy (hb : Diagonal ρ b p) (hc : Diagonal σ c q)
    (hρ : State ρ) (h1 : ρ = dyad (Tensor.reverse b c v) (Tensor.reverse b c v))
    (h2 : σ = dyad v v) (hs : HasSum (fun i => Real.negMulLog (p i)) s)
    (ht : HasSum (fun j => Real.negMulLog (q j)) t) : s = t := by
  have hg (i k : I) : ⟪v i,v k⟫_ℂ = (p i:ℂ) * ⟪b k,b i⟫_ℂ := by
    rw [← reverse_gram b c,← h1,hb i,inner_smul_right]
  have ha (i : I) : ‖v i‖^2 = p i := by
    have hh := hg i i
    rw [ip_square,ip_one (b.orthonormal.norm_eq_one _),mul_one,Complex.ofReal_inj] at hh
    exact hh
  apply HasSum.unique _ ht
  refine entropy_transfer (f := fun i j => ‖⟪c j,v i⟫_ℂ‖^2) (hb.le_one hρ)
    (fun _ _ => sq_nonneg _) (fun i => by rw [← ha i]; exact parseval c _) ?_ ?_ hs
  · intro j
    have hh := dyad_elements v v (c j) (c j)
    rw [← h2,hc j,inner_smul_right,ip_one (c.orthonormal.norm_eq_one _),mul_one] at hh
    have he (i : I) : ⟪v i,c j⟫_ℂ * ⟪c j,v i⟫_ℂ = ((‖⟪c j,v i⟫_ℂ‖^2 : ℝ):ℂ) := by
      rw [← inner_conj_symm (𝕜 := ℂ) (v i) (c j),mul_comm,Complex.mul_conj',Complex.ofReal_pow]
    simp_rw [he] at hh
    exact hh.mapL Complex.reCLM
  intro i j hn
  have hh := (operator_positive v).isSymmetric (c j) (v i)
  have he := hc j
  rw [h2] at he
  erw [he,gram_eigen v hg i,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hh
  exact Complex.ofReal_injective (mul_right_cancel₀
    (show ⟪c j,v i⟫_ℂ ≠ 0 by intro hz; simp [hz] at hn) hh.symm)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Chart
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate TraceTopology

variable {X Y : System} {A B I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    (b : HilbertBasis I ℂ C.Space) (c : HilbertBasis J ℂ D.Space)

lemma left_weyl (x : X.V) :
    ((C.prod D).weyl.W (x,0)).toContinuousLinearMap =
    C.factorA D b c (C.weyl.W x).toContinuousLinearMap := by
  rw [← C.joint_weyl D b c]
  apply C.by_vectors D b
  intro v w
  rw [joint_vector,factorA_vector]
  exact congrArg _ (D.weyl.zero w)

lemma right_weyl (y : Y.V) :
    ((C.prod D).weyl.W (0,y)).toContinuousLinearMap =
    C.factorB D b (D.weyl.W y).toContinuousLinearMap := by
  apply C.by_vectors D b
  intro v w
  rw [factorB_vector]
  have ht := C.tensor_weyl D b 0 y v w
  rw [C.weyl.zero] at ht
  exact ht

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

theorem pure_outputs {ρ : Trace C.Space} {σ : Trace D.Space} {s t : ℝ}
    (v : (C.prod D).Space)
    (ha : ∀ x, C.symbol ρ x = (C.prod D).symbol (pure v v) (x,0))
    (hb : ∀ y, D.symbol σ y = (C.prod D).symbol (pure v v) (0,y))
    (hs : HasEntropy ρ s) (ht : HasEntropy σ t) : s = t := by
  obtain ⟨hρ,I,b,p,hp,hps⟩ := hs
  obtain ⟨_,J,c,q,hq,hqs⟩ := ht
  refine schmidt_entropy (C.tensor D b v) hp hq hρ ?_ ?_ hps hqs
  · apply C.injective
    funext x
    rw [ha]
    change (pure v v).val ((C.prod D).weyl.W (x,0)).toContinuousLinearMap = _
    rw [pure_eval,C.left_weyl D b c,factorA,compress_inner,reverse_pair]
    rfl
  apply D.injective
  funext y
  rw [hb]
  change (pure v v).val ((C.prod D).weyl.W (0,y)).toContinuousLinearMap = _
  rw [pure_eval,C.right_weyl D b,factorB,compress_inner]
  rfl

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {ρ : Trace H} {b : HilbertBasis I ℂ H} {p : I → ℝ} {s t : ℝ}

lemma adjoint_left_inverse (U : H →ₗᵢ[ℂ] K) (x : H) :
    U.toContinuousLinearMap.adjoint (U x) = x := by
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact U.inner_map_map y x

theorem match_gram (u : I → H) (v : I → K)
    (h : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪v i,v j⟫_ℂ) :
    ∃ U : H →L[ℂ] K, (∀ i, U (u i) = v i) ∧ (∀ i, U.adjoint (v i) = u i) := by
  let g (i j : I) := ⟪u i,u j⟫_ℂ
  have hp : (1 : Op H).IsPositive := (positive_iff _).mpr fun x => by
    change 0 ≤ ⟪x,x⟫_ℂ
    rw [ip_square]
    positivity
  let : Fact (PositiveKernel g) := ⟨fun a => positive_kernel hp (u ∘ a)⟩
  obtain ⟨L,hL⟩ := PositiveKernel.isometry (g := g) u (fun i j => rfl)
  obtain ⟨R,hR⟩ := PositiveKernel.isometry (g := g) v (fun i j => (h i j).symm)
  refine ⟨R.toContinuousLinearMap.comp L.toContinuousLinearMap.adjoint,fun i => ?_,fun i => ?_⟩
  · rw [ContinuousLinearMap.comp_apply,← hL i,adjoint_left_inverse]
    exact hR i
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply,← hR i,adjoint_left_inverse]
  exact hL i

lemma dyad_map (u : Tensor I H) (v : Tensor I K) (U : H →L[ℂ] K)
    (ha : ∀ i, U (u i) = v i) (hb : ∀ i, U.adjoint (v i) = u i) (x : H) :
    operator (dyad v v) (U x) = U (operator (dyad u u) x) := by
  apply ext_inner_left ℂ
  intro y
  rw [← U.adjoint_inner_left,← (dyad_elements _ _ _ _).tsum_eq,
    ← (dyad_elements _ _ _ _).tsum_eq]
  apply tsum_congr
  intro i
  rw [← U.adjoint_inner_left,hb,U.adjoint_inner_left,ha]

lemma dyad_range (u : Tensor I H) (U : H →L[ℂ] K)
    (h : ∀ i, U.adjoint (U (u i)) = u i) (x : H) :
    U.adjoint (U (operator (dyad u u) x)) = operator (dyad u u) x := by
  apply ext_inner_left ℂ
  intro y
  rw [U.adjoint_inner_right,← U.adjoint_inner_left,
    ← (dyad_elements _ _ _ _).tsum_eq,← (dyad_elements _ _ _ _).tsum_eq]
  apply tsum_congr
  intro i
  rw [U.adjoint_inner_left,← U.adjoint_inner_right,h]

end GaussianActivation.Oscillator

end
