module

public import UnitaryCapacity.Optimization
public import UnitaryCapacity.Polar
public import UnitaryCapacity.Exchange

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Joint continuity through channel rank changes. The number, indexing
and values of the Kraus operators may all vary discontinuously.
Only action on the matrix units enters the continuity hypothesis. -/
namespace UnitaryCapacity.Variation
open Operators Channel Spectral Stationary Quadratic Optimization Exchange
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem maximum [CompactSpace Y] {f : X × Y → ℝ} (hf : Continuous f) {p : X → Y}
    (h : ∀ x y, f (x,y) ≤ f (x,p x))
    (hu : ∀ x y, f (x,y) = f (x,p x) → y=p x) : Continuous p := by
  let G : Set (X × Y) := ⋂ z : Y, {q | f (q.1,z) ≤ f q}
  have hc : IsClosed G := isClosed_iInter fun z =>
    isClosed_le (hf.comp (continuous_fst.prodMk continuous_const)) hf
  rw [continuous_iff_isClosed]
  intro S hS
  have he : p ⁻¹' S=Prod.fst '' (G ∩ Prod.snd ⁻¹' S) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x,p x),⟨Set.mem_iInter.mpr (fun z => h x z),hx⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨hy,hs⟩,rfl⟩
    have hm : f (x,p x) ≤ f (x,y) := Set.mem_iInter.mp hy (p x)
    change y ∈ S at hs
    rwa [Set.mem_preimage,← hu x y (le_antisymm (h x y) hm)]
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hc.inter (hS.preimage continuous_snd))

variable {A B R : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    {E : X → Type} [∀ x,Fintype (E x)]

omit [TopologicalSpace X] [Fintype B] [DecidableEq B] in
theorem expansion (K : ∀ x,E x → Matrix B A ℂ) (x : X) (M : Matrix A A ℂ) :
    recv (K x) M=∑ i,∑ j,M i j • recv (K x) (Matrix.single i j 1) := by
  change recvL (K x) M=_
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1:ℂ) by
    rw [Matrix.smul_single,smul_eq_mul,mul_one],map_smul]
  rfl

omit [Fintype B] [DecidableEq B] in
theorem receiver {K : ∀ x,E x → Matrix B A ℂ}
    (hc : ∀ i j,Continuous fun x => recv (K x) (Matrix.single i j 1))
    {ρ : X → Matrix A A ℂ} (hρ : Continuous ρ) :
    Continuous fun x => recv (K x) (ρ x) := by
  have he : (fun x => recv (K x) (ρ x)) =
      fun x => ∑ i,∑ j,ρ x i j • recv (K x) (Matrix.single i j 1) :=
    funext (fun x => expansion K x (ρ x))
  rw [he]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hρ.matrix_elem i j).smul (hc i j)

omit [Fintype B] [DecidableEq B] in
theorem amplified {K : ∀ x,E x → Matrix B A ℂ}
    (hc : ∀ i j,Continuous fun x => recv (K x) (Matrix.single i j 1))
    {Z : X → Matrix (A × R) (A × R) ℂ} (hZ : Continuous Z) :
    Continuous fun x => recv (amp (K x) R) (Z x) := by
  refine continuous_matrix fun i j => ?_
  simp_rw [amplified_entry]
  have h : Continuous fun x => Matrix.of (fun a b => Z x (a,i.2) (b,j.2)) :=
    continuous_matrix fun a b => hZ.matrix_elem _ _
  exact (receiver hc h).matrix_elem _ _

theorem root {ρ : X → Matrix A A ℂ} (hρ : Continuous ρ) (hs : ∀ x,ρ x ∈ states A) :
    Continuous fun x => cfc Real.sqrt (ρ x) := by
  have hc := continuousOn_cfc (Matrix A A ℂ) (isCompact_Icc (a := (0:ℝ)) (b := 1))
    Real.sqrt Real.continuous_sqrt.continuousOn
  refine hc.comp_continuous hρ ?_
  intro x
  refine ⟨(hs x).1.1.isSelfAdjoint,?_⟩
  rw [(hs x).1.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩
  exact ⟨(hs x).1.eigenvalues_nonneg _,eigen_small (hs x).1 (hs x).2 _⟩

omit [Fintype B] [DecidableEq B] in
theorem pair {K : ∀ x,E x → Matrix B A ℂ}
    (hc : ∀ i j,Continuous fun x => recv (K x) (Matrix.single i j 1))
    {ρ : X → Matrix A A ℂ} (hρ : Continuous ρ) (hs : ∀ x,ρ x ∈ states A) :
    Continuous fun x =>
      let T := column (cfc Real.sqrt (ρ x))
      recv (amp (K x) A) (T*Tᴴ) := by
  let T := fun x => column (cfc Real.sqrt (ρ x))
  have ht : Continuous T :=
    continuous_matrix fun i _ => (root hρ hs).matrix_elem i.1 i.2
  exact amplified hc (ht.matrix_mul ht.matrix_conjTranspose)

variable [∀ x,DecidableEq (E x)]

theorem environment {K : ∀ x,E x → Matrix B A ℂ}
    (htp : ∀ x,∑ i,(K x i)ᴴ*K x i=1)
    (hc : ∀ i j,Continuous fun x => recv (K x) (Matrix.single i j 1))
    {ρ : X → Matrix A A ℂ} (hρ : Continuous ρ) (hs : ∀ x,ρ x ∈ states A) :
    Continuous fun x => entropy (env (K x) (ρ x)) := by
  let T := fun x => cfc Real.sqrt (ρ x)
  let W := fun x => column (T x)*(column (T x))ᴴ
  have he (x) : T x*(T x)ᴴ=ρ x := by
    unfold T
    rw [(Polar.root_props (hs x).1).1.1.eq,(Polar.root_props (hs x).1).2]
  have hg (x) : recv (amp (K x) A) (W x) ∈ states (B × A) := by
    refine ⟨recv_pos _ (posSemidef_self_mul_conjTranspose _),?_⟩
    rw [recv_trace (amp_tp (htp x) A)]
    unfold W
    rw [column_trace,he,(hs x).2]
  have heq : (fun x => entropy (env (K x) (ρ x))) =
      fun x => entropy (recv (amp (K x) A) (W x)) := by
    funext x
    unfold W
    rw [exchange_entropy,he]
  rw [heq]
  exact (entropy_continuous _).comp_continuous (pair hc hρ hs) hg

theorem value {K : ∀ x,E x → Matrix B A ℂ}
    (htp : ∀ x,∑ i,(K x i)ᴴ*K x i=1)
    (hc : ∀ i j,Continuous fun x => recv (K x) (Matrix.single i j 1))
    {ρ : X → Matrix A A ℂ} (hρ : Continuous ρ) (hs : ∀ x,ρ x ∈ states A) :
    Continuous fun x => coherent (K x) (ρ x) :=
  ((entropy_continuous B).comp_continuous (receiver hc hρ)
    (fun x => ⟨recv_pos _ (hs x).1,(recv_trace (htp x) _).trans (hs x).2⟩)).sub
      (environment htp hc hρ hs)

theorem joint {K : ∀ x,E x → Matrix B A ℂ}
    (htp : ∀ x,∑ i,(K x i)ᴴ*K x i=1)
    (hc : ∀ i j,Continuous fun x => recv (K x) (Matrix.single i j 1)) :
    Continuous fun q : X × states A => coherent (K q.1) q.2.val := by
  exact value (E := fun q : X × states A => E q.1) (K := fun q => K q.1)
    (fun q => htp q.1) (fun i j => (hc i j).comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd) (fun q => q.2.property)

theorem optimizer {K : ∀ x,E x → Matrix B A ℂ}
    (htp : ∀ x,∑ i,(K x i)ᴴ*K x i=1)
    (hc : ∀ i j,Continuous fun x => recv (K x) (Matrix.single i j 1))
    {θ : X → Matrix A A ℂ} (hs : ∀ x,θ x ∈ states A)
    (hm : ∀ x ρ,ρ ∈ states A → coherent (K x) ρ ≤ coherent (K x) (θ x))
    (hu : ∀ x ρ,ρ ∈ states A → coherent (K x) ρ=coherent (K x) (θ x) → ρ=θ x) :
    Continuous θ := by
  let p : X → states A := fun x => ⟨θ x,hs x⟩
  let : CompactSpace (states A) := isCompact_iff_compactSpace.mp (compact_states A)
  have hp : Continuous p := maximum (joint htp hc)
    (fun x y => hm x y.val y.property)
    (fun x y he => Subtype.ext (hu x y.val y.property he))
  exact continuous_subtype_val.comp hp

end UnitaryCapacity.Variation

