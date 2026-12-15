module

public import UnitaryCapacity.BinarySite
public import UnitaryCapacity.LocalCapacity
public import UnitaryCapacity.DampingDistance
public import UnitaryCapacity.DampingAxis
public import UnitaryCapacity.Covariant

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A nonunital example arbitrarily close to a unitary.
See Giovannetti and Fazio (2005), Eq. 36 for the amplitude damping
capacity formula over the larger degradable range. -/
namespace UnitaryCapacity.DampingResult
open Operators Spectral Channel Stationary Optimization Transport
open Additivity Operational Amplitude DampingAxis DiamondResult Filter Topology
open scoped ComplexOrder

theorem optimal {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/(10^10*2^14)) :
    halfDistance (recvL (K p)) 1=p ∧
    coherent (K p) (Optimization.uniform Bit) < capacity (K p) ∧
    ∃ r : ℝ,0 < r ∧ r < 1/2 ∧
      (1-p)*term ((1-p)*r)=p*term (p*r) ∧
      capacity (K p)=Q₁ (K p) ∧ Q₁ (K p)=H ((1-p)*r)-H (p*r) ∧
      (∀ X : Sq,X.PosSemidef → X.trace=1 →
        (coherent (K p) X=Q₁ (K p) ↔ X=state r)) ∧
      (∀ n : ℕ,Q₁ (power (K p) n)=n*Q₁ (K p)) ∧
      ∀ g : ℝ,0 < g → ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
        ∀ k : ℕ,0 < k → (n:ℝ)*(Q₁ (K p)+g) ≤ Real.log k →
          ∀ u : ℝ,feasible (power (K p) n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
  have h₁ : p ≤ 1/100 := hb.trans (by norm_num)
  have hq : p < 1 := by linarith
  have ht := tp hp.le hq.le
  obtain ⟨W⟩ := BinarySite.supply (by decide : 2 ≤ Fintype.card Bit) ht
    (by simp : (1:Sq)ᴴ*1=1) (by simp) hp.le (by simpa [Bit] using hb)
    (DampingDistance.upper hp.le hq.le)
  obtain ⟨_,hv,hu⟩ := SingleSite.optimized W
  have hz : Z*W.θ*Zᴴ=W.θ := Covariant.fixed
    (by rw [sign_adj,sign_unit] : Zᴴ*Z=1) (by rw [sign_adj,sign_unit] : Zᴴ*Z=1)
    (by rw [sign_adj,sign_unit]) (phase hp.le hq.le)
    W.faithful.posSemidef W.normalized (fun X hX hn he => hu X hX hn (he.trans hv))
  obtain ⟨r,hr,hs,he⟩ := Amplitude.diagonal W.faithful W.normalized hz
  have hm : coherent (K p) (state r)=Q₁ (K p) := by rw [← he,hv]
  have hl := below hp h₁ hr hs hm
  have hc := (LocalCapacity.identify W).1
  refine ⟨DampingDistance.sharp hp.le hq.le,?_,r,hr,hl,equation hp hq hr hs hm,
    hc,hm.symm.trans (Amplitude.value hp.le hq.le r),?_,fun n => (SingleSite.powers W n).1,
    LocalCapacity.exponential W⟩
  · rw [hc]
    have hle : coherent (K p) (Optimization.uniform Bit) ≤ Q₁ (K p) :=
      (maximizing ht).2 ⟨_,uniform_mem,rfl⟩
    refine lt_of_le_of_ne hle fun h => ?_
    have hz' := (hu _ uniform_mem.1 uniform_mem.2 h).trans he
    rw [← Amplitude.half] at hz'
    have hf := congrArg (fun M : Sq => (M 1 1).re) hz'
    norm_num [state,diagR] at hf
    linarith
  intro X hX hn
  exact ⟨fun h => (hu X hX hn h).trans he,fun h => by rw [h,hm]⟩

end UnitaryCapacity.DampingResult

