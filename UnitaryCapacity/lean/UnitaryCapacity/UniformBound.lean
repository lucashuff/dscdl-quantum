module

public import UnitaryCapacity.UniformRisk
public import UnitaryCapacity.CappedBins
public import UnitaryCapacity.Bins
public import UnitaryCapacity.Transport

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Uniform finite converse on different local memories.
This statement only uses one filter on the actual signal state. -/
namespace UnitaryCapacity.UniformBound
open Operators Channel Spectral Stationary Moments Effects UniformTail
open scoped ComplexOrder Matrix.Norms.L2Operator

def estimate (d ε n : ℝ) :=
  2*((CappedBins.count (Real.log (2*d)) ε:ℝ)*Real.exp (-(n*ε)) +
    Real.exp (-(n*(step d ε*ε/2))))

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {A E : S → Type}
    [∀ i,Fintype (A i)] [∀ i,Fintype (E i)]
    [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (E i)]

set_option maxHeartbeats 1800000 in
theorem branch {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {K : ∀ i,E i → Matrix (A i) (A i) ℂ}
    {U : ∀ i,Matrix (A i) (A i) ℂ} {τ : ∀ i,Matrix (A i) (A i) ℂ}
    {p : ∀ i,A i → ℝ} {r : ∀ i,E i → ℝ} {H : S → ℝ}
    (hu : ∀ i,(U i)ᴴ*U i=1) (hu' : ∀ i,U i*(U i)ᴴ=1)
    (hp : ∀ i b,0 < p i b) (hr : ∀ i e,0 < r i e)
    (hp' : ∀ i b,-Real.log (p i b) ≤ Real.log (2*d))
    (hq' : ∀ i e,r i e^4 ≤ 1) (hy : ∀ i,τ i=U i*diagR (p i)*(U i)ᴴ)
    (hH : 0 ≤ ∑ i,H i)
    (hc : ∀ i,effect (K i) (U i) (fun e b => Real.exp
      (step d ε*(Real.log (r i e^4)-Real.log (p i b)-H i-ε/2))) ≤ 1)
    {M G : Type} [Fintype M] [Nonempty M] [DecidableEq M] [Fintype G]
    {D : G → Matrix M (∀ i,A i) ℂ} (hD : ∑ j,(D j)ᴴ*D j=1)
    (hage : (∑ i,H i)+(Fintype.card S:ℝ)*(4*ε) ≤ Real.log (Fintype.card M))
    {Z : Matrix (∀ i,A i) M ℂ} (hZ : (Z*Zᴴ).trace=1)
    {W : Matrix (∀ i,A i) (∀ i,A i) ℂ} (hw : W.PosDef)
    (hf : hsSq (weighted (prodK K) (prodR r) (Z*Zᴴ) W) ≤ 1)
    (hcst : ∀ L : Matrix (∀ i,A i) (∀ i,A i) ℂ,L.IsHermitian → L*L=tensor τ →
      (L*W⁻¹*L*W⁻¹).trace.re ≤ 1) :
    (∑ e,∑ j,Complex.normSq (D j*prodK K e*Z).trace) ≤
      (Fintype.card M:ℝ)*estimate d ε (Fintype.card S) := by
  let q := fun i e => r i e^4
  have hq (i e) : 0 < q i e := pow_pos (hr i e) _
  have hm : 0 < (Fintype.card M:ℝ) := by positivity
  obtain ⟨l,b,c,T,hb,hc',he,hT,ha,hbad⟩ :=
    CappedBins.boundaries hq hq' hp hp' hH hε hm hage
  obtain ⟨hv,hv'⟩ := Transport.unitary_tensor hu hu'
  have hroot := Polar.spectral_sqrt hv (UniformRisk.receiver hy)
    (fun x => (Finset.prod_pos fun i _ => hp i (x i)).le)
  have hR (e) : 0 < prodR r e := Finset.prod_pos fun i _ => hr _ _
  have hR' (e) : prodR r e^4 ≤ b (l e) := by
    unfold prodR
    rw [← Finset.prod_pow]
    exact he e
  have hh := UniformRisk.exceptional (K := K) (U := U)
    (t := fun i e x => Real.log (r i e^4)-Real.log (p i x)-H i)
    (step_pos hd hε) hc (posSemidef_self_mul_conjTranspose Z) hZ (fun e => T (l e)) hbad
  have h := Bins.pure hD hv hv' hR hw hf (hcst _ hroot.1.1 hroot.2)
    hb hc' hR' hT (Real.exp_pos _).le ha hh
  simpa only [Fintype.card_fin,estimate] using h

end UnitaryCapacity.UniformBound
