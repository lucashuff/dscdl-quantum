module

public import GaussianActivationFull.CompactSpectrum

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Tensor InnerProductSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ρ : Trace H} {s t : ℝ}

theorem admits_diagonal (h : Positive ρ) :
    ∃ (I : Type) (b : HilbertBasis I ℂ H) (p : I → ℝ), Diagonal ρ b p := by
  obtain ⟨I,u,rfl⟩ := h
  exact spectral_basis _ (operator_compact _) (operator_positive _)

theorem transfer_gram_entropy {L : Type} (u : Tensor L H) (v : Tensor L K)
    (h : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪v i,v j⟫_ℂ)
    (hs : HasEntropy (dyad u u) s) (hσ : State (dyad v v)) : HasEntropy (dyad v v) s := by
  obtain ⟨U,ha,hb⟩ := match_gram u v h
  obtain ⟨hρ,I,b,p,hp,hi⟩ := hs
  obtain ⟨J,c,q,hq⟩ := admits_diagonal hσ.1
  refine ⟨hσ,J,c,q,hq,?_⟩
  have he (i : I) (j : J) (hn : ⟪c j,U (b i)⟫_ℂ ≠ 0) : p i = q j := by
    have hg := (operator_positive v).isSymmetric (c j) (U (b i))
    erw [hq j,dyad_map u v U ha hb,hp i,map_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal] at hg
    exact Complex.ofReal_injective (mul_right_cancel₀ hn hg.symm)
  refine entropy_transfer (f := fun i j => p i * ‖⟪c j,U (b i)⟫_ℂ‖^2) (hp.le_one hρ)
    (fun i j => mul_nonneg (hp.nonneg hρ.1 i) (sq_nonneg _))
    (mass_through U c hp (dyad_range u U (fun i => by rw [ha,hb]))) ?_ ?_ hi
  · intro j
    have hh := mass_through U.adjoint b hq
      (dyad_range v U.adjoint (fun i => by rw [hb,ContinuousLinearMap.adjoint_adjoint,ha])) j
    convert hh using 1
    funext i
    rw [U.adjoint_inner_right,norm_inner_symm (𝕜 := ℂ) (U (b i)) (c j)]
    by_cases hn : ⟪c j,U (b i)⟫_ℂ = 0
    · simp [hn]
    rw [he _ _ hn]
  intro i j hn
  exact he i j (by intro hz; simp [hz] at hn)


theorem exchange_entropy {L M : Type} (b : HilbertBasis J ℂ K) (c : HilbertBasis M ℂ K)
    (V : H →ₗᵢ[ℂ] Tensor I K) (W : H →ₗᵢ[ℂ] Tensor L K)
    (he : (marginal V).T = (marginal W).T) (hρ : State ρ)
    (hs : HasEntropy ((complement b V).T ρ) s) :
    HasEntropy ((complement c W).T ρ) s := by
  have ht : State ((complement c W).T ρ) :=
    ⟨(complement c W).positive hρ.1,((complement c W).tp ρ).trans hρ.2⟩
  obtain ⟨P,u,rfl⟩ := hρ.1
  rw [complement_columns] at hs
  rw [complement_basis c W b,complement_columns] at ht ⊢
  apply transfer_gram_entropy _ _ _ hs ht
  rintro ⟨m,i⟩ ⟨n,j⟩
  rw [exchange_gram,exchange_gram,he]


theorem Information.every_environment {L : Channel H K} (h : Information L ρ s)
    (b : HilbertBasis J ℂ K) (V : H →ₗᵢ[ℂ] Tensor I K) (hv : (marginal V).T = L.T) :
    ∃ r t, HasEntropy (L.T ρ) r ∧ HasEntropy ((complement b V).T ρ) t ∧ s = r-t := by
  obtain ⟨hρ,_,_,c,W,r,t,hw,ha,hb,he⟩ := h
  exact ⟨r,t,ha,exchange_entropy c b W V (hw.trans hv.symm) hρ hb,he⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Tensor InnerProductSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ρ : Trace H} {s t : ℝ}

lemma basis_determines (b : HilbertBasis I ℂ H) {σ : Trace H}
    (h : ∀ i k, ⟪b k,operator ρ (b i)⟫_ℂ = ⟪b k,operator σ (b i)⟫_ℂ) : ρ = σ := by
  apply operator_injective
  have he (i : I) : operator ρ (b i) = operator σ (b i) := by
    apply b.repr.injective
    apply Tensor.ext
    intro k
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,h]
  apply ContinuousLinearMap.ext
  intro x
  have hh := ((b.hasSum_repr x).mapL (operator ρ))
  simp only [map_smul,he] at hh
  exact hh.unique (by simpa only [map_smul] using
    ((b.hasSum_repr x).mapL (operator σ)))

omit [CompleteSpace H] in
lemma transpose_gram (a : HilbertBasis I ℂ H) (c : HilbertBasis J ℂ K) (v : Tensor I K) (j k : J) :
    ⟪c k,operator (dyad v v) (c j)⟫_ℂ =
      ⟪Tensor.reverse a c v j,Tensor.reverse a c v k⟫_ℂ := by
  rw [← (dyad_elements _ _ _ _).tsum_eq,← (a.hasSum_inner_mul_inner _ _).tsum_eq]
  apply tsum_congr
  intro i
  rw [reverse_coord,← inner_conj_symm (𝕜 := ℂ) (Tensor.reverse a c v j) (a i),reverse_coord,
    inner_conj_symm]

end GaussianActivation.Oscillator

end
