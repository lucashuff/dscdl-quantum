module

public import GaussianActivationFull.Exchange

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {ρ : Trace H} {b : HilbertBasis I ℂ H} {p : I → ℝ} {s t : ℝ}

lemma mass_through (U : H →L[ℂ] K) (c : HilbertBasis J ℂ K) (h : Diagonal ρ b p)
    (hu : ∀ x, U.adjoint (U (operator ρ x)) = operator ρ x) (i : I) :
    HasSum (fun j => p i * ‖⟪c j,U (b i)⟫_ℂ‖^2) (p i) := by
  have hh := hu (b i)
  rw [h i,map_smul,map_smul] at hh
  by_cases hp : p i = 0
  · simp [hp]
  have he := smul_right_injective _ (show (p i:ℂ) ≠ 0 by exact_mod_cast hp) hh
  have hs : ‖U (b i)‖^2 = 1 := by
    apply Complex.ofReal_injective
    rw [← ip_square,← U.adjoint_inner_right,he,ip_one (b.orthonormal.norm_eq_one _),
      Complex.ofReal_one]
  simpa only [hs,mul_one] using (parseval c (U (b i))).mul_left (p i)

theorem same_gram_entropy {L : Type} (u : Tensor L H) (v : Tensor L K)
    (h : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪v i,v j⟫_ℂ)
    (hs : HasEntropy (dyad u u) s) (ht : HasEntropy (dyad v v) t) : s = t := by
  obtain ⟨U,ha,hb⟩ := match_gram u v h
  obtain ⟨hρ,I,b,p,hp,hi⟩ := hs
  obtain ⟨_,J,c,q,hq,hj⟩ := ht
  have he (i : I) (j : J) (hn : ⟪c j,U (b i)⟫_ℂ ≠ 0) : p i = q j := by
    have hg := (operator_positive v).isSymmetric (c j) (U (b i))
    erw [hq j,dyad_map u v U ha hb,hp i,map_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal] at hg
    exact Complex.ofReal_injective (mul_right_cancel₀ hn hg.symm)
  apply HasSum.unique _ hj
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

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {ρ : Trace H} {b : HilbertBasis I ℂ H} {p : I → ℝ} {s t : ℝ}

variable {L M : Type} (b : HilbertBasis J ℂ K) (V : H →ₗᵢ[ℂ] Tensor I K)

lemma complement_basis (c : HilbertBasis M ℂ K) (ρ : Trace H) :
    (complement b V).T ρ = (complement c V).T ρ := by
  classical
  apply Subtype.ext
  apply LinearMap.ext
  intro P
  rw [complement_eval,complement_eval]
  have he : Tensor.act b P = Tensor.act c P := by
    apply ext_single
    intro i x
    exact Tensor.ext fun j => (act_incl b _ x i j).trans (act_incl c _ x i j).symm
  rw [he]

def exchangeColumns (u : Tensor L H) :=
  flat (amplify L ((rotate b I).toLinearIsometry.comp V).toContinuousLinearMap u)

omit [CompleteSpace K] in
lemma complement_columns (u : Tensor L H) :
    (complement b V).T (dyad u u) = dyad (exchangeColumns b V u) (exchangeColumns b V u) := by
  let S := (rotate b I).toLinearIsometry.comp V
  change reduce (push S.toContinuousLinearMap (dyad u u)) = _
  rw [push_dyad,reduce_dyad]
  rfl

lemma exchange_gram (u : Tensor L H) (l m : L) (i j : J) :
    ⟪exchangeColumns b V u (l,i),exchangeColumns b V u (m,j)⟫_ℂ =
      ((marginal V).T (pure (u l) (u m))).val (rankOne ℂ (b i) (b j)) := by
  rw [marginal_eval,pure_eval,compress_inner]
  change ⟪rotate b I (V (u l)) i,rotate b I (V (u m)) j⟫_ℂ = _
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [rotate_apply,rotate_apply,RCLike.inner_apply,apply_amp,rankOne_apply,inner_smul_right,
    inner_conj_symm]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {ρ : Trace H} {b : HilbertBasis I ℂ H} {p : I → ℝ} {s t : ℝ}

/-- The two actual output states of one Stinespring isometry have finite
von Neumann entropy. The value is measured in nats. -/
def Information (T : Channel H K) (ρ : Trace H) (s : ℝ) : Prop :=
  State ρ ∧ ∃ (I J : Type) (b : HilbertBasis J ℂ K) (V : H →ₗᵢ[ℂ] Tensor I K)
    (r t : ℝ), (marginal V).T = T.T ∧ HasEntropy (T.T ρ) r ∧
    HasEntropy ((complement b V).T ρ) t ∧ s = r-t

theorem exchange_unique {L M : Type} (b : HilbertBasis J ℂ K) (c : HilbertBasis M ℂ K)
    (V : H →ₗᵢ[ℂ] Tensor I K) (W : H →ₗᵢ[ℂ] Tensor L K)
    (he : (marginal V).T = (marginal W).T) (hρ : Positive ρ)
    (hs : HasEntropy ((complement b V).T ρ) s)
    (ht : HasEntropy ((complement c W).T ρ) t) : s = t := by
  obtain ⟨P,u,rfl⟩ := hρ
  rw [complement_columns] at hs
  rw [complement_basis c W b,complement_columns] at ht
  apply same_gram_entropy _ _ _ hs ht
  rintro ⟨m,i⟩ ⟨n,j⟩
  rw [exchange_gram,exchange_gram,he]

theorem Information.unique {T : Channel H K} (hs : Information T ρ s)
    (ht : Information T ρ t) : s = t := by
  obtain ⟨hρ,I,J,b,V,x,y,hv,hx,hy,rfl⟩ := hs
  obtain ⟨_,L,M,c,W,z,w,hw,hz,hu,rfl⟩ := ht
  rw [hx.unique hz,exchange_unique b c V W (hv.trans hw.symm) hρ.1 hy hu]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Chart
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate TraceTopology

variable {X Y : System} {A B I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    (b : HilbertBasis I ℂ C.Space) (c : HilbertBasis J ℂ D.Space)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H →ₗᵢ[ℂ] (C.prod D).Space)

def stinespringMap := (C.tensor D b).toLinearIsometry.comp V

lemma receiver_symbol (ρ : Trace H) (y : Y.V) :
    D.symbol ((marginal (C.stinespringMap D b V)).T ρ) y =
      (C.prod D).symbol (push V.toContinuousLinearMap ρ) (0,y) := by
  change ((marginal _).T ρ).val (D.weyl.W y).toContinuousLinearMap =
    (push _ ρ).val ((C.prod D).weyl.W (0,y)).toContinuousLinearMap
  rw [marginal_eval,push_eval,C.right_weyl D b,factorB]
  congr 1
  ext z
  apply ext_inner_left ℂ
  intro w
  rw [compress_inner,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply,compress_inner]
  rfl

lemma environment_symbol (ρ : Trace H) (x : X.V) :
    C.symbol (push b.repr.symm.toLinearIsometry.toContinuousLinearMap
      ((complement c (C.stinespringMap D b V)).T ρ)) x =
      (C.prod D).symbol (push V.toContinuousLinearMap ρ) (x,0) := by
  change (push _ ((complement _ _).T ρ)).val (C.weyl.W x).toContinuousLinearMap =
    (push _ ρ).val ((C.prod D).weyl.W (x,0)).toContinuousLinearMap
  rw [push_eval,complement_eval,push_eval,C.left_weyl D b c,factorA]
  congr 1
  ext y
  apply ext_inner_left ℂ
  intro z
  rw [compress_inner,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply,compress_inner]
  rfl

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Chart
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate TraceTopology

variable {X Y : System} {A B I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    (b : HilbertBasis I ℂ C.Space) (c : HilbertBasis J ℂ D.Space)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma undo (U : H ≃ₗᵢ[ℂ] C.Space) (ρ : Trace H) :
    push U.symm.toLinearIsometry.toContinuousLinearMap
      (push U.toLinearIsometry.toContinuousLinearMap ρ) = ρ := by
  obtain ⟨J,v,w,rfl⟩ := expansion ρ
  rw [push_dyad,push_dyad]
  exact congrArg₂ (dyad (I := J))
    (Tensor.ext fun j => U.symm_apply_apply (v j))
    (Tensor.ext fun j => U.symm_apply_apply (w j))

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

theorem joint_information (V : H →ₗᵢ[ℂ] (C.prod D).Space)
    {T : Channel H D.Space} {ρ : Trace H} {σ : Trace C.Space} {s t : ℝ}
    (hρ : State ρ) (hs : HasEntropy (T.T ρ) s) (ht : HasEntropy σ t)
    (hy : ∀ τ y, D.symbol (T.T τ) y =
      (C.prod D).symbol (push V.toContinuousLinearMap τ) (0,y))
    (hx : ∀ x, C.symbol σ x =
      (C.prod D).symbol (push V.toContinuousLinearMap ρ) (x,0)) :
    Information T ρ (s-t) := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ C.Space
  obtain ⟨J,c,_⟩ := exists_hilbertBasis ℂ D.Space
  let W := C.stinespringMap D b V
  refine ⟨hρ,I,J,c,W,s,t,?_,hs,?_,rfl⟩
  · apply LinearMap.ext
    intro τ
    apply D.injective
    funext y
    exact (C.receiver_symbol D b V τ y).trans (hy τ y).symm
  have he : σ = push b.repr.symm.toLinearIsometry.toContinuousLinearMap
      ((complement c W).T ρ) := by
    apply C.injective
    funext x
    exact (hx x).trans (C.environment_symbol D b c V ρ x).symm
  have hh := ht.unitary b.repr
  rw [he] at hh
  rw [← C.undo b.repr.symm ((complement c W).T ρ)]
  exact hh

end GaussianActivation.Oscillator.Chart

end
