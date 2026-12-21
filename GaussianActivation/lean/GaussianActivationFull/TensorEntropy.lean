module

public import GaussianActivationFull.Entropy

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

namespace Tensor
variable (I) [DecidableEq I] (c : HilbertBasis J ℂ K)

omit [CompleteSpace K] in
lemma double_orthogonal :
    Orthonormal ℂ (fun p : I × J => incl p.1 (c p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [incl_apply,lp.inner_single_left]
  by_cases hi : i = k
  · subst k
    rw [lp.single_apply_self,orthonormal_iff_ite.mp c.orthonormal]
    simp
  simp [lp.single_apply,hi]

omit [CompleteSpace K] in
lemma double_total :
    (Submodule.span ℂ (Set.range (fun p : I × J => incl p.1 (c p.2))))ᗮ = ⊥ := by
  refine eq_bot_iff.mpr fun u hu => ?_
  change u = 0
  apply Tensor.ext
  intro i
  apply c.repr.injective
  change c.repr (u i) = c.repr 0
  rw [map_zero]
  apply Tensor.ext
  intro j
  have h := (Submodule.mem_orthogonal _ u).mp hu (incl i (c j))
    (Submodule.subset_span ⟨(i,j),rfl⟩)
  rw [incl_apply,lp.inner_single_left] at h
  rw [HilbertBasis.repr_apply_apply]
  exact h

def double := HilbertBasis.mkOfOrthogonalEqBot (double_orthogonal I c) (double_total I c)

lemma double_apply (i : I) (j : J) : double I c (i,j) = incl i (c j) := by
  rw [double,HilbertBasis.coe_mkOfOrthogonalEqBot]

end Tensor

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {ρ : Trace H} {b : HilbertBasis I ℂ H} {p : I → ℝ} {s t : ℝ}

def transport (b : HilbertBasis I ℂ H) (U : H ≃ₗᵢ[ℂ] K) : HilbertBasis I ℂ K :=
  HilbertBasis.ofRepr (U.symm.trans b.repr)

omit [CompleteSpace H] [CompleteSpace K] in
lemma transport_apply (b : HilbertBasis I ℂ H) (U : H ≃ₗᵢ[ℂ] K) (i : I) :
    transport b U i = U (b i) := by
  classical
  apply (transport b U).repr.injective
  rw [HilbertBasis.repr_self]
  change _ = b.repr (U.symm (U (b i)))
  rw [U.symm_apply_apply,b.repr_self]

lemma Diagonal.unitary (h : Diagonal ρ b p) (U : H ≃ₗᵢ[ℂ] K) :
    Diagonal (push U.toContinuousLinearEquiv.toContinuousLinearMap ρ) (transport b U) p := by
  intro i
  rw [transport_apply]
  apply ext_inner_left ℂ
  intro x
  obtain ⟨x,rfl⟩ := U.surjective x
  obtain ⟨J,v,w,rfl⟩ := expansion ρ
  rw [push_dyad,← (dyad_elements _ _ _ _).tsum_eq,inner_smul_right,U.inner_map_map,
    ← inner_smul_right,← h i,← (dyad_elements _ _ _ _).tsum_eq]
  apply tsum_congr
  intro j
  exact congrArg₂ (· * ·) (U.inner_map_map (v j) _) (U.inner_map_map _ (w j))

theorem HasEntropy.unitary (h : HasEntropy ρ s) (U : H ≃ₗᵢ[ℂ] K) :
    HasEntropy (push U.toContinuousLinearEquiv.toContinuousLinearMap ρ) s := by
  obtain ⟨hρ,I,b,p,hb,hp⟩ := h
  exact ⟨⟨(isometric U.toLinearIsometry).positive hρ.1,((isometric U.toLinearIsometry).tp _).trans hρ.2⟩,
    I,_,p,hb.unitary U,hp⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Chart
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate TraceTopology

variable {X Y : System} {A B I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    (b : HilbertBasis I ℂ C.Space) (c : HilbertBasis J ℂ D.Space)

variable [DecidableEq I]

def jointBasis : HilbertBasis (I × J) ℂ (C.prod D).Space :=
  transport (double I c) (C.tensor D b).symm

lemma jointBasis_apply (i : I) (j : J) :
    C.jointBasis D b c (i,j) = C.vector D b (b i) (c j) := by
  rw [jointBasis,transport_apply,double_apply,vector,b.repr_self]
  exact congrArg _ (place_single (c j) i).symm

lemma jointBasis_expectation (i : I) (j : J) (x : X.V) (y : Y.V) :
    ⟪C.jointBasis D b c (i,j),(C.prod D).weyl.W (x,y) (C.jointBasis D b c (i,j))⟫_ℂ =
      ⟪b i,C.weyl.W x (b i)⟫_ℂ * ⟪c j,D.weyl.W y (c j)⟫_ℂ := by
  rw [jointBasis_apply]
  exact (congrArg (inner ℂ _) (C.tensor_weyl D b x y (b i) (c j))).trans
    (C.vector_inner D b _ _ _ _)

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Chart
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate TraceTopology

variable {X Y : System} {A B I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    (b : HilbertBasis I ℂ C.Space) (c : HilbertBasis J ℂ D.Space)

variable [DecidableEq I] {ρ : Trace C.Space} {σ : Trace D.Space} {p : I → ℝ} {q : J → ℝ}

omit [DecidableEq I] in
lemma symbol_sum (h : Diagonal ρ b p) (x : X.V) :
    HasSum (fun i => (p i:ℂ) * ⟪b i,C.weyl.W x (b i)⟫_ℂ) (C.symbol ρ x) := by
  have ht := basis_trace b ρ (C.weyl.W x).toContinuousLinearMap
  unfold Diagonal at h
  simp only [h,map_smul,inner_smul_right] at ht
  exact ht

theorem pairing_product {τ : Trace (C.prod D).Space}
    (h : Diagonal ρ b p) (k : Diagonal σ c q)
    (hτ : Diagonal τ (C.jointBasis D b c) (fun z => p z.1 * q z.2))
    (x : X.V) (y : Y.V) : (C.prod D).symbol τ (x,y) = C.symbol ρ x * D.symbol σ y := by
  let f (i : I) := (p i:ℂ) * ⟪b i,C.weyl.W x (b i)⟫_ℂ
  let g (j : J) := (q j:ℂ) * ⟪c j,D.weyl.W y (c j)⟫_ℂ
  have ht : HasSum (fun z : I × J => f z.1 * g z.2) ((C.prod D).symbol τ (x,y)) := by
    convert (C.prod D).symbol_sum (C.jointBasis D b c) hτ (x,y) using 1
    funext z
    obtain ⟨i,j⟩ := z
    simp only [f,g,C.jointBasis_expectation,Complex.ofReal_mul]
    ring
  exact (ht.prod_fiberwise (fun i => (D.symbol_sum c k y).mul_left (f i))).unique
    ((C.symbol_sum b h x).mul_right _)

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

set_option maxHeartbeats 750000 in
theorem product_spectrum (hp : State ρ) (hq : State σ)
    (h : Diagonal ρ b p) (k : Diagonal σ c q) :
    Diagonal (C.product D ρ σ) (C.jointBasis D b c) (fun z => p z.1 * q z.2) := by
  have hi : ∀ i, HasSum (fun j => p i*q j) (p i) := fun i => by
    simpa only [mul_one] using (k.probability hq).mul_left (p i)
  have hn (i j) := mul_nonneg (h.nonneg hp.1 i) (k.nonneg hq.1 j)
  have ht := hasSum_joint hn hi (h.probability hp)
  obtain ⟨τ,hτ⟩ : ∃ τ, Diagonal τ (C.jointBasis D b c) (fun z => p z.1 * q z.2) :=
    ⟨_,diagonal_operator (C.jointBasis D b c) (fun z => p z.1 * q z.2)
      (fun z => hn z.1 z.2) ht.summable⟩
  have he : C.product D ρ σ = τ := by
    apply (C.prod D).injective
    rw [C.product_symbol]
    funext z
    obtain ⟨x,y⟩ := z
    exact (C.pairing_product D b c h k hτ x y).symm
  rwa [he]

omit [DecidableEq I] in
lemma product_state (hp : State ρ) (hq : State σ) : State (C.product D ρ σ) := by
  apply ((state_iff (C.prod D) ((C.prod D).symbol (C.product D ρ σ))).mp ?_).elim
  · rintro τ ⟨ht,he⟩
    rwa [← (C.prod D).injective he]
  have hu := (state_iff C (C.symbol ρ)).mpr ⟨ρ,hp,rfl⟩
  have hv := (state_iff D (D.symbol σ)).mpr ⟨σ,hq,rfl⟩
  rw [C.product_symbol]
  refine ⟨(hu.1.tensor hv.1).restrict (fun _ => ((),())),?_⟩
  change C.symbol ρ 0 * D.symbol σ 0 = 1
  rw [hu.2,hv.2,one_mul]

omit [DecidableEq I] in
theorem product_entropy {s t : ℝ} (h : HasEntropy ρ s) (k : HasEntropy σ t) :
    HasEntropy (C.product D ρ σ) (s+t) := by
  classical
  obtain ⟨hp,I,b,p,hb,hi⟩ := h
  obtain ⟨hq,J,c,q,hc,hj⟩ := k
  exact ⟨C.product_state D hp hq,I × J,_,_,C.product_spectrum D b c hp hq hb hc,
    entropy_add (hb.nonneg hp.1) (hc.nonneg hq.1)
      (hb.probability hp) (hc.probability hq) hi hj⟩

end GaussianActivation.Oscillator.Chart

end
