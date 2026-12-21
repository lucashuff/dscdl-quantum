module

public import GaussianActivationFull.OperatorCapacity

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)
    (a : HilbertBasis I ℂ C.Space) (b : HilbertBasis J ℂ D.Space)

theorem product_pair (ρ : Trace C.Space) (σ : Trace D.Space) (P : Op C.Space) (Q : Op D.Space) :
    (C.product D ρ σ).val (C.joint D a b P Q) = ρ.val P * σ.val Q := by
  have h := functional (C.product D ρ σ)
  have ha (Q) : Functional (fun P => ρ.val P * σ.val Q) :=
    ⟨σ.val Q • ρ,fun _ => mul_comm _ _⟩
  have hb (P) : Functional (fun Q => ρ.val P * σ.val Q) :=
    ⟨ρ.val P • σ,fun _ => rfl⟩
  refine Functional.eq C (Functional.sliceA C D a b h Q) (ha Q) (fun x => ?_) P
  refine Functional.eq D (Functional.sliceB C D a b h _) (hb _) (fun y => ?_) Q
  rw [C.joint_weyl]
  exact congrFun (C.product_symbol D ρ σ) (x,y)

theorem joint_eq {ρ σ : Trace (C.prod D).Space}
    (he : ∀ P Q, ρ.val (C.joint D a b P Q) = σ.val (C.joint D a b P Q)) : ρ = σ := by
  apply (C.prod D).injective
  funext ⟨x,y⟩
  have hh := he (C.weyl.W x).toContinuousLinearMap (D.weyl.W y).toContinuousLinearMap
  rw [C.joint_weyl] at hh
  exact hh

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma joint_formula (P : Op C.Space) (Q : Op D.Space) :
    C.joint D a b P Q = compress (C.tensor D a).toLinearIsometry
      ((amplify I Q).comp (Tensor.act b (compress a.repr.symm.toLinearIsometry P))) := by
  rw [C.joint_commute,Chart.factorA,Chart.factorB]
  ext v : 1
  rw [ContinuousLinearMap.comp_apply,compress_equiv,compress_equiv,compress_equiv,
    (C.tensor D a).apply_symm_apply]
  rfl

end Parallel

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Channel

variable {H K G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def comp (F : Channel K G) (S : Channel H K) : Channel H G where
  T := F.T.comp S.T
  tp ρ := (F.tp _).trans (S.tp ρ)
  cp _ h := F.cp _ (S.cp _ h)

def extension (S : Channel H K) (I : Type) : Channel (Tensor I H) (Tensor I K) where
  T := (S.toOperation.extension I).T
  cp := (S.toOperation.extension I).cp
  tp ρ := (S.toOperation.extension_trace ρ).trans
    ((S.tp _).trans ((partialTrace I H).tp ρ))

lemma reverse_compress (V : H ≃ₗᵢ[ℂ] K) (B : Op K) :
    compress V.symm.toLinearIsometry (compress V.toLinearIsometry B) = B := by
  ext x : 1
  rw [compress_equiv,compress_equiv,V.apply_symm_apply,LinearIsometryEquiv.symm_symm,
    V.apply_symm_apply]

end Channel

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

variable (C : Modes X) (D : Modes Y) (F : Modes W)

theorem right_tensor (T : Process D F) :
    ∃ R : Process (C.prod D) (C.prod F), ∀ ρ σ,
      R.T (C.chart.product D.chart ρ σ) = C.chart.product F.chart ρ (T.T σ) := by
  obtain ⟨I,a,_⟩ := exists_hilbertBasis ℂ C.chart.Space
  obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ D.chart.Space
  obtain ⟨L,c,_⟩ := exists_hilbertBasis ℂ F.chart.Space
  let A := C.chart.tensor D.chart a
  let B := C.chart.tensor F.chart a
  let R := (isometric B.symm.toLinearIsometry).comp
    ((T.extension I).comp (isometric A.toLinearIsometry))
  refine ⟨R,fun ρ σ => joint_eq C.chart F.chart a c (fun P Q => ?_)⟩
  rw [product_pair,joint_formula]
  let U := compress a.repr.symm.toLinearIsometry P
  let G := C.chart.product D.chart ρ σ
  let η := push A.toLinearIsometry.toContinuousLinearMap G
  change (push B.symm.toLinearIsometry.toContinuousLinearMap
    ((T.toOperation.extension I).T η)).val
      (compress B.toLinearIsometry ((amplify I Q).comp (Tensor.act c U))) = _
  have he (ξ : Trace (Tensor I F.chart.Space)) (P : Op (Tensor I F.chart.Space)) :
      (push B.symm.toLinearIsometry.toContinuousLinearMap ξ).val
        (compress B.toLinearIsometry P) = ξ.val P :=
    (push_eval _ _ _).trans (congrArg ξ.val (Channel.reverse_compress B P))
  rw [he,Operation.adj_eval,T.toOperation.extension_dual b c]
  change (push A.toLinearIsometry.toContinuousLinearMap G).val _ =
    ρ.val P * (T.toOperation.T σ).val Q
  rw [push_eval,Operation.adj_eval]
  have hp := product_pair C.chart D.chart a b ρ σ P (T.toOperation.adj Q)
  rw [joint_formula] at hp
  exact hp

set_option maxHeartbeats 600000 in
theorem exchange :
    ∃ R : Channel (C.chart.prod D.chart).Space (D.chart.prod C.chart).Space, ∀ ρ σ,
      R.T (C.chart.product D.chart ρ σ) = D.chart.product C.chart σ ρ := by
  let N : Wire (X.prod Y) (Y.prod X) := ⟨Prod.swap,fun _ => 1⟩
  have hv : N.Valid := by
    refine ⟨fun _ _ => rfl,continuous_swap,continuous_const,rfl,fun _ _ => 1,?_,?_⟩
    · intro x y
      change (Y.phase x.1 y.1 * X.phase x.2 y.2) * 1 = 1 * (X.phase x.2 y.2 * Y.phase x.1 y.1)
      ring
    intro L _ _
    simpa using psd_rank (fun _ : L => 1)
  obtain ⟨R,hR,_⟩ := channel_exists (C.chart.prod D.chart) (D.chart.prod C.chart) hv
  refine ⟨R,fun ρ σ => (D.chart.prod C.chart).injective ?_⟩
  refine (hR (C.chart.product D.chart ρ σ)).trans ?_
  rw [Chart.product_symbol,Chart.product_symbol]
  funext x
  change 1 * (C.chart.symbol ρ x.2 * D.chart.symbol σ x.1) = _
  exact (one_mul _).trans (mul_comm _ _)

end Parallel

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

variable (C : Modes X) (D : Modes Y) (E : Modes Z) (F : Modes W)

theorem tensor_exists (S : Process C D) (T : Process E F) :
    ∃! R, Product C D E F S T R := by
  obtain ⟨R,hR⟩ := right_tensor C E F T
  obtain ⟨R',hR'⟩ := right_tensor F C D S
  obtain ⟨A,hA⟩ := exchange C F
  obtain ⟨B,hB⟩ := exchange F D
  let J := B.comp (R'.comp (A.comp R))
  have hj : Product C D E F S T J := by
    intro ρ σ
    change B.T (R'.T (A.T (R.T _))) = _
    rw [hR,hA,hR',hB]
  exact ⟨J,hj,fun _ h => h.unique hj⟩

theorem power_exists (T : Process C D) (n : ℕ) : ∃! R, Power C D T n R := by
  induction n with
  | zero =>
    have he : Power C D T 0 emptyChannel := (show emptyChannel = emptyChannel from rfl)
    exact ⟨_,he,fun _ h => h.unique he⟩
  | succ n ih =>
    obtain ⟨R,hR,_⟩ := ih
    obtain ⟨J,hJ,_⟩ := tensor_exists (modes C n) (modes D n) C D R T
    have he : Power C D T (n+1) J := by
      change ∃ S, Power C D T n S ∧ Product (modes C n) (modes D n) C D S T J
      exact ⟨R,hR,hJ⟩
    exact ⟨_,he,fun _ h => h.unique he⟩

theorem tensor_acts {S : Process C D} {T : Process E F} {J : Process (C.prod E) (D.prod F)}
    (hn : N.Valid) (hm : M.Valid) (hS : IsAction C.chart D.chart N S.T)
    (hT : IsAction E.chart F.chart M T.T) (hJ : Product C D E F S T J) :
    IsAction (C.prod E).chart (D.prod F).chart (N.prod M) J.T := by
  obtain ⟨R,hR,_⟩ := channel_exists (C.prod E).chart (D.prod F).chart (hn.prod hm)
  rw [hJ.unique (parallel_action C D E F hS hT hR)]
  exact hR

end Parallel

end GaussianActivation.Oscillator

end
