module

public import UnitaryCapacity.TraceProduct
public import UnitaryCapacity.Minorant
public import UnitaryCapacity.LocalProducts

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A common strictness factor on the receiver side of the comparison.
The estimate on the input side pays for the actual unitary distances. -/
namespace UnitaryCapacity.Gain
open Operators Channel Context Expect Site Stationary Spectral Products Transport
open scoped ComplexOrder

attribute [local instance] Witness.finI Witness.finY Witness.finF
  Witness.decI Witness.decY Witness.decF Witness.neY

variable {S : Type} [Fintype S] [DecidableEq S] {A E : S → Type}
    [∀ s,Fintype (A s)] [∀ s,DecidableEq (A s)] [∀ s,Nonempty (A s)]
    [∀ s,Fintype (E s)] {K : Family E A} {h : S → ℝ}

theorem comparison (W : ∀ s,Witness (K s) (h s)) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hm : ∀ s y,((W s).V y-(a:ℂ) • (1 : Matrix (A s) (A s) ℂ)).PosDef)
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace=1) :
    let L := prodK (E := fun s => (W s).F) (fun s => (W s).L)
    let θ := tensor (fun s => (W s).θ)
    rel (env L ρ) (env L θ) ≤ (1-a)*rel (recv L ρ) (recv L θ) ∧
    a*rel (recv L ρ) (recv L θ) ≤ (∑ s,h s)-coherent L ρ := by
  intro L θ
  let Y := fun s => (W s).Y
  let V : Family Y A := fun s => (W s).V
  let r := prodR (E := fun s => (W s).F) (fun s => (W s).r)
  have hc := Site.comparison W hp ht
  obtain ⟨f,hf,hw,hs,_,_⟩ := hc
  have hu := Filters.total (V := V) (fun s => (W s).total)
  have hv := Filters.definite (V := V) (fun s => (W s).definite)
  have hq (y) : 0 < (recv L θ * FilterGram.measure V y).trace.re := by
    unfold L θ
    rw [recv_tensor,Filters.uniform (V := V)
      (τ := fun s => recv (W s).L (W s).θ) (fun s => (W s).uniform)]
    exact inv_pos.mpr Filters.size_pos
  have hr (i) : 0 < r i := Finset.prod_pos fun s _ => (W s).weights _
  have he : env L θ=spec r := by
    unfold L θ r
    rw [env_tensor,spec_tensor]
    exact congrArg tensor (funext fun s => (W s).diagonal)
  have hy : (recv L θ).PosDef := by
    unfold L θ
    rw [recv_tensor]
    exact Regroup.positive (fun s => (W s).receiver)
  have htp := prodK_tp (E := fun s => (W s).F) (K := fun s => (W s).L)
    (fun s => (W s).tp)
  have hw' : (∑ y,(recv L θ * FilterGram.measure V y).trace.re*(f y)⁻¹^2)=1 := by
    unfold L θ
    rw [recv_tensor]
    exact hw
  have hρ := recv_pos L hp
  have hn := (recv_trace htp ρ).trans ht
  have hd := Minorant.product (V := V) (τ := fun s => recv (W s).L (W s).θ)
    ha ha' (fun s => (W s).definite) hm (fun s => (W s).total)
    (fun s => (recv_trace (W s).tp _).trans (W s).normalized)
    (by rw [← recv_tensor];exact hy) (fun s => (W s).uniform) hρ hn
  have hb : rel (env L ρ) (env L θ) ≤ (1-a)*rel (recv L ρ) (recv L θ) := by
    rw [he]
    refine le_trans (Strip.fixed_null htp hp ht hy hr (fun y => (hv y).posSemidef)
      hu hq hf hw' hs).1 ?_
    unfold L θ
    rw [recv_tensor]
    exact hd
  have he' (s) : (env (W s).L (W s).θ).PosDef := by
    rw [(W s).diagonal]
    exact Resolution.faithful (W s).weights
  have hv' : (tangent L θ ρ).re=∑ s,h s := by
    have e := product_tangent (K := fun s => (W s).L) (E := fun s => (W s).F)
      (θ := fun s => (W s).θ) (fun s => (W s).tp) (fun s => (W s).receiver) he'
      (fun s => (W s).stationarity) ρ
    rw [ht,one_mul] at e
    rw [e,Complex.ofReal_re]
    exact Finset.sum_congr rfl fun s _ => (W s).at_ref
  refine ⟨hb,?_⟩
  rw [Stationary.coherent_eq L θ,hv']
  linarith

variable [∀ s,DecidableEq (E s)]

theorem receiver (W : ∀ s,Witness (K s) (h s)) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hm : ∀ s y,((W s).V y-(a:ℂ) • (1 : Matrix (A s) (A s) ℂ)).PosDef)
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace=1) :
    let θ := tensor (fun s => (W s).θ)
    a*(TraceNorm.traceNorm (recv (prodK K) ρ-recv (prodK K) θ)^2/4) ≤
      (∑ s,h s)-coherent (prodK K) ρ := by
  intro θ
  let L : Family (fun s => (W s).F) A := fun s => (W s).L
  let U := tensor (fun s => (W s).U)
  have hu : Uᴴ*U=1 ∧ U*Uᴴ=1 := unitary_tensor (fun s => (W s).left) (fun s => (W s).right)
  have he (X) : recv (prodK L) X=Uᴴ*recv (prodK K) X*U := by
    rw [← Distance.recv_rotate]
    unfold U L
    rw [prod_rotate,prod_recv_eq (L := fun s => (W s).L) (fun s => (W s).aligned)]
  have htr : θ.trace=1 := by unfold θ; rw [tensor_trace]; simp [fun s => (W s).normalized]
  have htp := prodK_tp (K := L) (fun s => (W s).tp)
  have hy : (recv (prodK L) θ).PosDef := by
    unfold θ
    rw [recv_tensor]
    exact Regroup.positive (fun s => (W s).receiver)
  have hb := Hellinger.trace_bound (recv_pos (prodK L) hp) hy
    ((recv_trace htp ρ).trans ht) ((recv_trace htp θ).trans htr)
  have hnorm : TraceNorm.traceNorm (recv (prodK L) ρ-recv (prodK L) θ)=
      TraceNorm.traceNorm (recv (prodK K) ρ-recv (prodK K) θ) := by
    rw [he,he,← Matrix.sub_mul,← Matrix.mul_sub]
    simpa only [conjTranspose_conjTranspose] using Reversible.invariant
      (U := Uᴴ) (by rw [conjTranspose_conjTranspose,hu.2])
      (by rw [conjTranspose_conjTranspose,hu.1]) (recv (prodK K) ρ-recv (prodK K) θ)
  have hc : coherent (prodK K) ρ=coherent (prodK L) ρ :=
    prod_aligned (U := fun s => (W s).U) (fun s => (W s).left)
      (fun s => (W s).right) (fun s => (W s).aligned) hp
  rw [← hnorm,hc]
  exact (mul_le_mul_of_nonneg_left hb ha.le).trans (comparison W ha ha' hm hp ht).2

theorem input (W : ∀ s,Witness (K s) (h s)) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hm : ∀ s y,((W s).V y-(a:ℂ) • (1 : Matrix (A s) (A s) ℂ)).PosDef)
    {U : ∀ s,Matrix (A s) (A s) ℂ} {δ : S → ℝ}
    (hu : ∀ s,(U s)ᴴ*U s=1) (hv : ∀ s,U s*(U s)ᴴ=1)
    (hδ : ∀ s,0 ≤ δ s) (hb : ∀ s,δ s ≤ 1/2)
    (hn : ∀ s,Distance.diamondAtMost (K s) (U s) (δ s))
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace=1) :
    let θ := tensor (fun s => (W s).θ)
    a/4*(∏ s : S,(1-2*δ s))^2*TraceNorm.traceNorm (ρ-θ)^2 ≤
      (∑ s,h s)-coherent (prodK K) ρ := by
  intro θ
  have he : recv (prodK K) (ρ-θ)=recv (prodK K) ρ-recv (prodK K) θ :=
    map_sub (recvL (prodK K)) ρ θ
  have hg := TraceProduct.lower hu hv hδ hb hn (ρ-θ)
  rw [he] at hg
  have hl : 0 ≤ (∏ s : S,(1-2*δ s))*TraceNorm.traceNorm (ρ-θ) :=
    mul_nonneg (Finset.prod_nonneg (fun s _ => by linarith [hb s])) (TraceNorm.nonneg _)
  apply le_trans _ (receiver W ha ha' hm hp ht)
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hg 2) ha.le
  rw [mul_pow] at h
  linarith

end UnitaryCapacity.Gain
