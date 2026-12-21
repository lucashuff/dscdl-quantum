module

public import GaussianActivationFull.PartialTranspose

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {X Y : System} {A B I J L M : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)
    (a : HilbertBasis I ℂ C.Space) (b : HilbertBasis J ℂ D.Space)
    (c : HilbertBasis L ℂ D.op.Space) (m : HilbertBasis M ℂ (C.prod D).Space)

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma Chart.first_weyl (x : X.V) :
    C.factorA D a b (C.weyl.W x).toContinuousLinearMap =
      ((C.prod D).weyl.W (x,0)).toContinuousLinearMap := by
  rw [← C.joint_weyl D a b]
  apply C.by_vectors D a
  intro v w
  rw [factorA_vector,joint_vector]
  change _ = C.vector D a _ (D.weyl.W 0 w)
  rw [D.weyl.zero]

def TransposedExtension (ρ : Trace (C.prod D).Space)
    (σ : Trace ((C.prod D).prod D.op).Space) : Prop :=
  State σ ∧
    (∀ P, σ.val ((C.prod D).factorA D.op m c P) = ρ.val P) ∧
    (∀ P Q, σ.val ((C.prod D).joint D.op m c (C.factorA D a b P) (switched D b Q)) =
      ρ.val (C.joint D a b P Q))

set_option maxHeartbeats 800000 in
theorem extension_of_symbols {ρ : Trace (C.prod D).Space}
    {g : ((X.prod Y).prod Y.opp).V → ℂ}
    (h : OneWay.Extends X Y ((C.prod D).symbol ρ) g) :
    ∃ σ, TransposedExtension C D a b c m ρ σ := by
  obtain ⟨σ,hσ,he⟩ := (state_iff ((C.prod D).prod D.op) _).mp h.state
  refine ⟨σ,hσ,?_,?_⟩
  · intro P
    apply Functional.eq (C.prod D)
      (Functional.first (C.prod D) D.op m c (functional σ)) (functional ρ) _ P
    rintro ⟨x,y⟩
    erw [(C.prod D).first_weyl D.op m c (x,y)]
    exact (congrFun he ((x,y),0)).trans (h.left x y)
  intro P Q
  apply Functional.eq C
    (Functional.first C D a b
      (Functional.sliceA (C.prod D) D.op m c (functional σ) (switched D b Q)))
    (Functional.sliceA C D a b (functional ρ) Q) _ P
  intro x
  apply Functional.eq D
    (Functional.switched_test D b
      (Functional.sliceB (C.prod D) D.op m c (functional σ)
        (C.factorA D a b (C.weyl.W x).toContinuousLinearMap)))
    (Functional.sliceB C D a b (functional ρ) (C.weyl.W x).toContinuousLinearMap) _ Q
  intro y
  erw [switched_weyl D b y,C.first_weyl D a b x,
    (C.prod D).joint_weyl D.op m c (x,0) (-y),C.joint_weyl D a b x y]
  have hh := (congrFun he ((x,0),-y)).trans (h.right x (-y))
  change _ = (C.prod D).symbol ρ (x,- -y) at hh
  rw [neg_neg] at hh
  exact hh

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {A B I J L M N : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    [Fintype I] [Fintype J] (e : I → A) (u : J → B)
    (a : HilbertBasis L ℂ (standard e).Space)
    (b : HilbertBasis M ℂ (standard u).Space)
    (c : HilbertBasis N ℂ (standard u).op.Space)
    (ρ : Trace ((standard e).prod (standard u)).Space)

def GaussianState : Prop :=
  State ρ ∧ ∃ (V : Form (A × B)) (d : A × B →ₗ[ℝ] ℝ),
    ((standard e).prod (standard u)).symbol ρ = OneWay.characteristic V d

theorem gaussian_ppt (hs : GaussianState e u ρ) :
    HasPPT (standard e) (standard u) a b c ρ ↔
      OneWay.GaussianPPT e u (((standard e).prod (standard u)).symbol ρ) := by
  rw [state_ppt_iff]
  have ht : OneWay.State ((modes e).prod (modes u))
      (((standard e).prod (standard u)).symbol ρ) :=
    (state_iff _ _).mpr ⟨ρ,hs.1,rfl⟩
  exact ⟨fun h => ⟨hs.2,ht,h⟩,fun h => h.2.2⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)

def Extensible (f : (X.prod Y).V → ℂ) : Prop :=
  ∃ ρ, State ρ ∧ (C.prod D).symbol ρ = f ∧
    ∀ {I J L M : Type} (a : HilbertBasis I ℂ C.Space) (b : HilbertBasis J ℂ D.Space)
      (c : HilbertBasis L ℂ D.op.Space) (m : HilbertBasis M ℂ (C.prod D).Space),
      ∃ σ, TransposedExtension C D a b c m ρ σ

theorem extensible {f : (X.prod Y).V → ℂ} {g : ((X.prod Y).prod Y.opp).V → ℂ}
    (h : OneWay.Extends X Y f g) : Extensible C D f := by
  obtain ⟨ρ,hp,rfl⟩ := (state_iff (C.prod D) f).mp h.marginal
  exact ⟨ρ,hp,rfl,fun a b c m => extension_of_symbols C D a b c m h⟩

variable {I J L M N : Type} [Fintype I] [Fintype J] (e : I → A) (u : J → B)
    {a : HilbertBasis L ℂ (standard e).Space}
    {b : HilbertBasis M ℂ (standard u).Space}
    {c : HilbertBasis N ℂ (standard u).op.Space}
    {ρ : Trace ((standard e).prod (standard u)).Space}
    (hs : GaussianState e u ρ) (hp : HasPPT (standard e) (standard u) a b c ρ)

include hs hp in
theorem both_extensions (n : ℕ) :
    Extensible ((standard e).copies n) ((standard u).copies n)
      (OneWay.iid (modes e) (modes u) (((standard e).prod (standard u)).symbol ρ) n) ∧
    Extensible ((standard u).copies n) ((standard e).copies n)
      (OneWay.iid (modes u) (modes e) (fun p =>
        ((standard e).prod (standard u)).symbol ρ (p.2,p.1)) n) := by
  have h := (gaussian_ppt e u a b c ρ hs).mp hp
  obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩ := h.extension e u n
  exact ⟨extensible _ _ h₁,extensible _ _ h₂⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {A B I J L M N : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    [Fintype I] [Fintype J] (e : I → A) (u : J → B)
    {a : HilbertBasis L ℂ (standard e).Space}
    {b : HilbertBasis M ℂ (standard u).Space}
    {c : HilbertBasis N ℂ (standard u).op.Space}
    {ρ : Trace ((standard e).prod (standard u)).Space}
    (hs : GaussianState e u ρ) (hp : HasPPT (standard e) (standard u) a b c ρ)

include hs hp

theorem physical_finite_block (n d : ℕ) (ε δ : ℝ) :
    (Block (standard e) (standard u) (((standard e).prod (standard u)).symbol ρ) n d ε δ →
      1 - ε ≤ 1 / (d : ℝ) + δ) ∧
    (Block (standard u) (standard e)
      (fun p => ((standard e).prod (standard u)).symbol ρ (p.2,p.1)) n d ε δ →
      1 - ε ≤ 1 / (d : ℝ) + δ) := by
  have h := ((gaussian_ppt e u a b c ρ hs).mp hp).finite_block e u n d ε δ
  exact ⟨fun h₁ => h.1 (Block.attains _ _ h₁),fun h₂ => h.2 (Block.attains _ _ h₂)⟩

theorem physical_eventually_one (n d : ℕ → ℕ) (ε δ : ℕ → ℝ)
    (ha : ∀ i, Block (standard e) (standard u) (((standard e).prod (standard u)).symbol ρ)
      (n i) (d i) (ε i) (δ i) ∨ Block (standard u) (standard e)
      (fun p => ((standard e).prod (standard u)).symbol ρ (p.2,p.1)) (n i) (d i) (ε i) (δ i))
    (he : Tendsto ε atTop (𝓝 0)) (ht : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ i in atTop, d i = 1 := by
  have h := (gaussian_ppt e u a b c ρ hs).mp hp
  exact h.eventually_one e u n d ε δ (fun i =>
    (ha i).imp (Block.attains _ _) (Block.attains _ _)) he ht

/-- Proposition 2.1 for trace-class inputs and operators, including
arbitrary retained local spaces, purifications and measurable public transcripts. -/
theorem physical_one_way_zero :
    keyCapacity (standard e) (standard u) (((standard e).prod (standard u)).symbol ρ) = 0 ∧
    keyCapacity (standard u) (standard e)
      (fun p => ((standard e).prod (standard u)).symbol ρ (p.2,p.1)) = 0 := by
  have h := ((gaussian_ppt e u a b c ρ hs).mp hp).one_way_zero e u
  exact ⟨bot_unique ((capacity_le _ _ _).trans_eq h.1),bot_unique ((capacity_le _ _ _).trans_eq h.2)⟩

end GaussianActivation.Oscillator

end
