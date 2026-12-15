module

public import UnitaryCapacity.Capacity
public import UnitaryCapacity.TraceNorm
public import UnitaryCapacity.Regroup
public import UnitaryCapacity.Choi

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Semantic bridges for the two external conventions. In the
distance hypothesis the one-dimensional ancilla already supplies
the unamplified estimate. -/
namespace UnitaryCapacity.Primal
open Operators Spectral Channel Stationary Choi Distance TraceNorm Exchange
open Coding Additivity Operational Transport
open scoped ComplexOrder Matrix.Norms.L2Operator
open Filter Topology

variable {A B E F : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    [DecidableEq A] [DecidableEq B]

theorem norm_invariant (a : A ≃ B) (X : Matrix B B ℂ) :
    traceNorm (X.submatrix a a)=traceNorm X := by
  obtain ⟨hY,he⟩ := Polar.root_props (Matrix.posSemidef_conjTranspose_mul_self X)
  have h := Blocks.root_unique (hY.submatrix a)
  rw [Matrix.submatrix_mul_equiv,he] at h
  rw [traceNorm,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,h,Regroup.tr,traceNorm]

omit [DecidableEq A] in
theorem trivial_register (K : E → Matrix A A ℂ) (U X : Matrix A A ℂ) :
    let a := (Equiv.prodPUnit A : A × Unit ≃ A)
    let V := U ⊗ₖ (1 : Matrix Unit Unit ℂ)
    recv (amp K Unit) (X.submatrix a a)-V*X.submatrix a a*Vᴴ =
      (recv K X-U*X*Uᴴ).submatrix a a := by
  classical
  intro a V
  have hu : V=U.submatrix a a := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp [V,Matrix.kroneckerMap_apply,a]
  have he : recv (amp K Unit) (X.submatrix a a)=(recv K X).submatrix a a := by
    ext i j
    rw [amplified_entry]
    rfl
  rw [he,hu,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_sub]
  rfl

theorem distance {K : E → Matrix A A ℂ} {U : Matrix A A ℂ} {δ : ℝ} (hδ : 0 ≤ δ) :
    diamondAtMost K U δ ↔
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ),
      let W := U ⊗ₖ (1 : Matrix R R ℂ)
      traceNorm (amplify (recvL K) R X-W*X*Wᴴ) ≤ 2*δ*traceNorm X := by
  rw [diamond K U hδ]
  simp only [amplified]
  refine ⟨fun h => h.2,fun h => ⟨fun X => ?_,h⟩⟩
  let a := (Equiv.prodPUnit A : A × Unit ≃ A)
  have he := h Unit (X.submatrix a a)
  rw [trivial_register,norm_invariant,norm_invariant] at he
  exact he

omit [DecidableEq A] in
theorem map_overlap {M G : Type} [Fintype M] [DecidableEq M] [Nonempty M] [Fintype G]
    (K : E → Matrix A A ℂ) (C : F → Matrix A M ℂ) (D : G → Matrix M A ℂ) :
    (bell M*amplify ((recvL D).comp ((recvL K).comp (recvL C))) M (bell M)).trace.re=
      fidelity K C D := by
  have he : (recvL D).comp ((recvL K).comp (recvL C))=recvL (composite K C D) := by
    apply LinearMap.ext
    intro X
    exact (composite_recv K C D X).symm
  rw [he,amplified,fidelity_overlap]

theorem feasible_iff {K : E → Matrix A A ℂ} {k : ℕ} (hk : 0 < k) (u : ℝ) :
    feasible K k u ↔
    ∃ (C : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix A A ℂ)
      (D : Matrix A A ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ),
      (choi C).PosSemidef ∧ (∀ X,(C X).trace=X.trace) ∧
      (choi D).PosSemidef ∧ (∀ X,(D X).trace=X.trace) ∧
      u ≤ (bell (Fin k)*amplify (D.comp ((recvL K).comp C)) (Fin k) (bell (Fin k))).trace.re := by
  let : NeZero k := ⟨hk.ne'⟩
  constructor
  · rintro ⟨f,g,C,D,hc,hd,hu⟩
    refine ⟨recvL C,recvL D,cp_iff.mp ?_,recv_trace hc,cp_iff.mp ?_,recv_trace hd,?_⟩
    · intro R _ _ X hx
      rw [amplified]
      exact recv_pos _ hx
    · intro R _ _ X hx
      rw [amplified]
      exact recv_pos _ hx
    · rwa [map_overlap]
  · rintro ⟨C,D,hc,ht,hd,ht',hu⟩
    obtain ⟨L,rfl⟩ := represent hc
    obtain ⟨N,rfl⟩ := represent hd
    rw [map_overlap] at hu
    exact Operational.reindex (trace_preserving ht) (trace_preserving ht') hu

theorem independent {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ}
    [DecidableEq E] [DecidableEq F] (he : recv K=recv L) :
    Q₁ K=Q₁ L ∧ capacity K=capacity L := by
  have hr : rotate 1 K=K := by funext e; simp [Distance.rotate]
  have h : recv (rotate 1 K)=recv L := by rw [hr,he]
  constructor
  · unfold Q₁
    apply congrArg sSup
    ext u
    constructor
    · rintro ⟨X,hX,rfl⟩
      exact ⟨X,hX,(coherent_eq_recv he hX.1).symm⟩
    · rintro ⟨X,hX,rfl⟩
      exact ⟨X,hX,coherent_eq_recv he hX.1⟩
  · unfold capacity
    apply congrArg sSup
    ext u
    exact achievable_aligned (by simp) (by simp) h u

/- The main channel theorem from a CP linear map, a trace preservation
equation and the induced trace-norm bound on every amplification. -/
set_option maxHeartbeats 1600000 in
theorem unitary {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ}
    {U : Matrix A A ℂ} {δ : ℝ}
    (hd : 2 ≤ Fintype.card A)
    (hcp : ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ),
      X.PosSemidef → (amplify Φ R X).PosSemidef)
    (ht : ∀ X,(Φ X).trace=X.trace)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hδ : 0 ≤ δ)
    (hb : δ ≤ 1/(10^10*(Fintype.card A:ℝ)^14))
    (hn : ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (A × R) (A × R) ℂ),
      let W := U ⊗ₖ (1 : Matrix R R ℂ)
      traceNorm (amplify Φ R X-W*X*Wᴴ) ≤ 2*δ*traceNorm X) :
    ∃ K : A × A → Matrix A A ℂ, Φ=recvL K ∧ (∑ i,(K i)ᴴ*K i=1) ∧
      capacity K=Q₁ K ∧ (∀ R : ℝ,achievable K R ↔ 0 ≤ R ∧ R ≤ Q₁ K) ∧
      (∀ n : ℕ,Q₁ (power K n)=n*Q₁ K) ∧
      ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
        ∀ k : ℕ,0 < k → (n:ℝ)*(Q₁ K+g) ≤ Real.log k →
        ∀ (C : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin n → A) (Fin n → A) ℂ)
          (D : Matrix (Fin n → A) (Fin n → A) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ),
          (choi C).PosSemidef → (∀ X,(C X).trace=X.trace) →
          (choi D).PosSemidef → (∀ X,(D X).trace=X.trace) →
          (bell (Fin k)*amplify (D.comp ((recvL (power K n)).comp C)) (Fin k)
            (bell (Fin k))).trace.re ≤ Real.exp (-((n:ℝ)*c)) := by
  obtain ⟨K,rfl,hK⟩ := kraus.mp ⟨hcp,ht⟩
  have h := (distance (K := K) (U := U) hδ).mpr hn
  obtain ⟨hQ,hR,hp,_⟩ := Capacity.unitary hd hK hu hu' hδ hb h
  refine ⟨K,rfl,hK,hQ,hR,hp,fun g hg => ?_⟩
  obtain ⟨c,hc,he⟩ := BallConverse.exponential hd hK hu hu' hδ hb h g hg
  refine ⟨c,hc,he.mono ?_⟩
  intro n hn' k hk hr C D hC htC hD htD
  exact hn' k hk hr _ ((feasible_iff hk _).mpr ⟨C,D,hC,htC,hD,htD,le_rfl⟩)

end UnitaryCapacity.Primal

