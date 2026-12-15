module

public import UnitaryCapacity.SiteMoments
public import UnitaryCapacity.BellRotation
public import UnitaryCapacity.UniformBound
public import UnitaryCapacity.UniformCode

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Above and below the sum of the site values by a gap per factor.
The sites, their dimensions and the spectra may all vary. -/
namespace UnitaryCapacity.UniformSites
open Operators Channel Context Expect Site Stationary Spectral Transport
open Coding Exchange Operational SiteMoments
open scoped ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Witness.finF Witness.decF Witness.finI Witness.decI
  Witness.finY Witness.decY Witness.neY

variable {S : Type} [Fintype S] [DecidableEq S] {A E : S → Type}
    [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)] [∀ i,Nonempty (A i)]
    [∀ i,Fintype (E i)] [∀ i,DecidableEq (E i)]
    {K : Family E A} {H : S → ℝ}

omit [∀ (i : S), Nonempty (A i)] [(i : S) → DecidableEq (E i)] in
theorem align (W : ∀ i,Witness (K i) (H i)) :
    recv (Distance.rotate (tensor fun i => (W i).U) (prodK K))=
      recv (prodK (E := fun i => (W i).F) (fun i => (W i).L)) := by
  rw [prod_rotate]
  exact prod_recv_eq (fun i => (W i).aligned)

set_option maxHeartbeats 2200000 in
theorem high [Nonempty S] (W : ∀ i,Witness (K i) (H i))
    {d ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (hA : ∀ i,(Fintype.card (A i):ℝ) ≤ d)
    (hf : ∀ i,(((2*d)⁻¹:ℝ):ℂ) • (1 : Matrix (A i) (A i) ℂ) ≤ (W i).θ)
    (hy : ∀ i,(((2*d)⁻¹:ℝ):ℂ) • (1 : Matrix (A i) (A i) ℂ) ≤ recv (W i).L (W i).θ)
    {M G : Type} [Fintype M] [Nonempty M] [DecidableEq M] [Fintype G]
    (hgap : (∑ i,H i)+(Fintype.card S:ℝ)*(4*ε) ≤ Real.log (Fintype.card M))
    {D : G → Matrix M (Tuple A) ℂ} (hD : ∑ j,(D j)ᴴ*D j=1)
    {X : Matrix (Tuple A × M) (Tuple A × M) ℂ} (hx : X.PosSemidef) (ht : X.trace=1) :
    (bell M*recv (amp D M) (recv (amp (prodK K) M) X)).trace.re ≤
      UniformBound.estimate d ε (Fintype.card S) := by
  have hd' : 0 < d := by linarith
  obtain ⟨hu,hu'⟩ := unitary_tensor (U := fun i => (W i).U)
    (fun i => (W i).left) (fun i => (W i).right)
  refine BellRotation.transfer hu hu' (align W) ?_ D hD hx ht
  intro D' hD' Z hZ
  obtain ⟨_,_,_,hc,hw,hcst⟩ := Site.comparison W (posSemidef_self_mul_conjTranspose Z) hZ
  exact UniformBound.branch (E := fun i => (W i).F) (K := fun i => (W i).L)
    (U := fun i => basis (W i)) (τ := fun i => recv (W i).L (W i).θ)
    (r := fun i => (W i).r) (p := fun i => p (W i)) (H := H) hd' hε
    (fun i => left (W i)) (fun i => right (W i)) (fun i => p_pos (W i))
    (fun i => (W i).weights) (fun i => surprisal (W i) hd' (hy i))
    (fun i => q_le (W i)) (fun i => recv_eq (W i))
    (Finset.sum_nonneg fun i _ => ReferenceBounds.nonnegative (W i))
    (fun i => tilt (W i) hd' hε (hA i) (hf i)) hD' hgap hZ hw hc hcst

set_option maxHeartbeats 2000000 in
omit [(i : S) → DecidableEq (E i)] in
theorem low (W : ∀ i,Witness (K i) (H i)) {d ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (hA : ∀ i,(Fintype.card (A i):ℝ) ≤ d)
    {k : ℕ} (hk : 0 < k) (hgap : Real.log k ≤ (∑ i,H i)-(Fintype.card S:ℝ)*(4*ε)) :
    feasible (prodK K) k (UniformCode.estimate d ε (Fintype.card S)) := by
  obtain ⟨hu,hu'⟩ := unitary_tensor (U := fun i => (W i).U)
    (fun i => (W i).left) (fun i => (W i).right)
  apply (feasible_aligned hu hu' (align W) hk _).mpr
  have hA' (i) : (Fintype.card (A i):ℝ) ≤ d^2 := (hA i).trans
    (by nlinarith : d ≤ d^2)
  refine UniformCode.finite (A := A) (E := fun i => (W i).F) (K := fun i => (W i).L)
    (U := fun i => basis (W i)) (θ := fun i => (W i).θ) (p := fun i => p (W i))
    (q := fun i => q (W i)) (μ := fun i => entropy (recv (W i).L (W i).θ))
    (ν := fun i => entropy (env (W i).L (W i).θ)) hd hε hA'
    (fun i => SiteMoments.rank (W i) (hA i))
    (fun i => (W i).tp) (fun i => (W i).faithful.posSemidef) (fun i => (W i).normalized)
    (fun i => left (W i)) (fun i => right (W i)) (fun i => p_pos (W i))
    (fun i => q_pos (W i)) (fun i => p_sum (W i)) (fun i => q_sum (W i))
    (fun i => recv_eq (W i)) (fun i => env_eq (W i))
    (fun i => recv_entropy (W i)) (fun i => env_entropy (W i)) hk ?_
  have h : (∑ i,H i)=∑ i,(entropy (recv (W i).L (W i).θ)-entropy (env (W i).L (W i).θ)) :=
    Finset.sum_congr rfl fun i _ => (W i).at_ref.symm
  rw [Finset.sum_sub_distrib] at h
  linarith

end UnitaryCapacity.UniformSites
