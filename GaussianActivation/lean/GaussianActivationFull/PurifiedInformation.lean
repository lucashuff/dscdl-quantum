module

public import GaussianActivationFull.ExchangeEntropy

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Tensor InnerProductSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ρ : Trace H} {s t : ℝ}

section
variable {b : HilbertBasis I ℂ H} {p : I → ℝ} {σ : Trace K}
    {c : HilbertBasis J ℂ K} {q : J → ℝ} (v : Tensor I K)

theorem schmidt_sum (hb : Diagonal ρ b p) (hc : Diagonal σ c q)
    (hρ : State ρ) (h1 : ρ = dyad (Tensor.reverse b c v) (Tensor.reverse b c v))
    (h2 : σ = dyad v v) (hs : HasSum (fun i => Real.negMulLog (p i)) s)
    : HasSum (fun j => Real.negMulLog (q j)) s := by
  have hg (i k : I) : ⟪v i,v k⟫_ℂ = (p i:ℂ) * ⟪b k,b i⟫_ℂ := by
    rw [← reverse_gram b c,← h1,hb i,inner_smul_right]
  have ha (i : I) : ‖v i‖^2 = p i := by
    have hh := hg i i
    rw [ip_square,ip_one (b.orthonormal.norm_eq_one _),mul_one,Complex.ofReal_inj] at hh
    exact hh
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


end

theorem column_entropy (a : HilbertBasis I ℂ H) (v : Tensor I K)
    (he : ∀ i k, ⟪a k,operator ρ (a i)⟫_ℂ = ⟪v i,v k⟫_ℂ)
    (hρ : State ρ) (hs : HasEntropy (dyad v v) s) : HasEntropy ρ s := by
  obtain ⟨hσ,J,c,q,hq,ht⟩ := hs
  obtain ⟨L,b,p,hp⟩ := admits_diagonal hρ.1
  let w := Tensor.reverse a c v
  refine ⟨hρ,L,b,p,hp,schmidt_sum w hq hp hσ ?_ ?_ ht⟩
  · exact basis_determines c fun i k =>
      (transpose_gram a c v i k).trans (reverse_gram c b w i k).symm
  exact basis_determines a fun i k => (he i k).trans (reverse_gram a c v i k).symm

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Tensor InnerProductSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ρ : Trace H} {s t : ℝ}

variable {L : Type}

def Channel.withReference (T : Channel H K) (I : Type) : Channel (Tensor I H) (Tensor I K) where
  T := (T.toOperation.extension I).T
  cp := (T.toOperation.extension I).cp
  tp ρ := (T.toOperation.extension_trace ρ).trans ((T.tp _).trans ((partialTrace I H).tp ρ))

lemma slice_pure (v : Tensor I H) (i j : I) :
    slice (pure v v) i j = pure (v i) (v j) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  rw [slice_eval,pure_eval,pure_eval,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

lemma reference_gram [DecidableEq I] (T : Channel H K) (u : Tensor I H)
    (b : HilbertBasis J ℂ K) (V : H →ₗᵢ[ℂ] Tensor L K) (hv : (marginal V).T = T.T)
    (i k : I × J) :
    ⟪double I b k,operator ((T.withReference I).T (pure u u)) (double I b i)⟫_ℂ =
      ⟪exchangeColumns b V u i,exchangeColumns b V u k⟫_ℂ := by
  obtain ⟨l,j⟩ := i
  obtain ⟨m,r⟩ := k
  rw [double_apply,double_apply,slice_blocks,exchange_gram,hv,matrix_element]
  rw [show slice ((T.withReference I).T (pure u u)) l m = T.T (slice (pure u u) l m)
      from T.toOperation.extension_lifts I _ _ _,slice_pure]

lemma entropy_iff_columns (a : HilbertBasis I ℂ H) (v : Tensor I K)
    (he : ∀ i k, ⟪a k,operator ρ (a i)⟫_ℂ = ⟪v i,v k⟫_ℂ)
    (hρ : State ρ) (hσ : State (dyad v v)) :
    HasEntropy ρ s ↔ HasEntropy (dyad v v) s := by
  refine ⟨fun h => ?_,column_entropy a v he hρ⟩
  obtain ⟨J,c,_⟩ := exists_hilbertBasis ℂ K
  apply column_entropy c (Tensor.reverse a c v) (transpose_gram a c v) hσ
  rwa [← show ρ = dyad (Tensor.reverse a c v) (Tensor.reverse a c v) from
    basis_determines a fun i k => (he i k).trans (reverse_gram a c v i k).symm]

theorem reference_entropy (T : Channel H K) (u : Tensor I H) (h : ‖u‖ = 1)
    (b : HilbertBasis J ℂ K) (V : H →ₗᵢ[ℂ] Tensor L K) (hv : (marginal V).T = T.T) :
    HasEntropy ((T.withReference I).T (pure u u)) s ↔
      HasEntropy ((complement b V).T (dyad u u)) s := by
  classical
  have hp : Positive (pure u u) := ⟨Unit,incl () u,rfl⟩
  have hn : Positive (dyad u u) := ⟨I,u,rfl⟩
  have hr : State ((T.withReference I).T (pure u u)) :=
    ⟨(T.withReference I).positive hp,by rw [Channel.tp,pure_tr,ip_one h]⟩
  have ht : State ((complement b V).T (dyad u u)) :=
    ⟨(complement b V).positive hn,by rw [Channel.tp,tr_dyad,ip_one h]⟩
  rw [complement_columns] at ht ⊢
  exact entropy_iff_columns _ _ (reference_gram T u b V hv) hr ht

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Tensor InnerProductSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ρ : Trace H} {s t : ℝ}

/-- Coherent information as the entropy of the output minus the entropy
of that output jointly with any purifying reference. -/
theorem information_iff_reference (T : Channel H K) (u : Tensor I H) (hu : ‖u‖ = 1)
    (h : reduce (pure u u) = ρ) : Information T ρ s ↔
      ∃ r t, HasEntropy (T.T ρ) r ∧ HasEntropy ((T.withReference I).T (pure u u)) t ∧
        s = r - t := by
  rw [reduce_pure] at h
  subst ρ
  constructor
  · rintro ⟨_,L,J,b,V,r,t,hv,hr,ht,he⟩
    exact ⟨r,t,hr,(reference_entropy T u hu b V hv).mpr ht,he⟩
  rintro ⟨r,t,hr,ht,he⟩
  obtain ⟨L,V,hv⟩ := T.stinespring
  obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ K
  have hw := congrArg Channel.T hv.symm
  exact ⟨⟨⟨I,u,rfl⟩,by rw [tr_dyad,ip_one hu]⟩,L,J,b,V,r,t,hw,hr,
    (reference_entropy T u hu b V hw).mp ht,he⟩

omit [CompleteSpace H] in
theorem reference_exists (h : State ρ) :
    ∃ (I : Type) (u : Tensor I H), ‖u‖ = 1 ∧ reduce (pure u u) = ρ := by
  obtain ⟨⟨I,u,rfl⟩,hn⟩ := h
  rw [tr_dyad,ip_square,← Complex.ofReal_one,Complex.ofReal_inj] at hn
  exact ⟨I,u,by nlinarith [norm_nonneg u],reduce_pure _ _⟩

end GaussianActivation.Oscillator

end
