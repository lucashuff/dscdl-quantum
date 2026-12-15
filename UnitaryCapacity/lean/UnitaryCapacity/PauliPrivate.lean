module

public import UnitaryCapacity.Nondegradable
public import UnitaryCapacity.SinglePrivate
public import UnitaryCapacity.Transport

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Three or four nonzero Pauli probabilities. Establish the strict
private-information gain over hashing by a finite ensemble, without
using a private coding theorem. -/
namespace UnitaryCapacity.PauliPrivate
open Operators Channel Stationary Transport Spectral PauliData Pauli
open PauliChannel PauliReference Bloch Physical Nondegradable
open scoped ComplexOrder
open Ensemble

theorem support_size {p : Weights} (h0 : 0 < p 0)
    {i j : Label} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hpi : 0 < p i) (hpj : 0 < p j) :
    Fintype.card Qubit < Fintype.card (Support p) := by
  let f : Fin 3 → Support p := ![⟨0,h0⟩,⟨i,hpi⟩,⟨j,hpj⟩]
  have h : Function.Injective f := by
    intro a b he
    have hv := congrArg Subtype.val he
    fin_cases a <;> fin_cases b <;> simp [f,hi,hj,hij,hi.symm,hj.symm,hij.symm] at hv ⊢
  exact lt_of_lt_of_le (by decide) (Fintype.card_le_of_injective f h)

theorem axis :
    vecMulVec ![(1:ℂ),0] (star ![(1:ℂ),0])=R 0+R 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [PauliChannel.theta,R,P,Exact.matrix,Exact.evalG,sig,Matrix.one_apply,
      Matrix.vecMulVec,Matrix.smul_apply,Complex.ext_iff]

theorem output {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    {i : Label} (he : 0 < eta p i) (he' : eta p i < 1) :
    (recv (L p) (R 0+R i)).PosDef := by
  have hv : recv (L p) (R 0+R i)=
      (eta p i:ℂ) • (R 0+R i)+((1-eta p i:ℝ):ℂ) • R 0 := by
    change recvL (L p) _=_
    rw [map_add]
    change recv (L p) (R 0)+recv (L p) (R i)=_
    rw [fixed_ref hp hm,← same_output,eigen hp,Complex.ofReal_sub,Complex.ofReal_one,
      sub_smul,one_smul,smul_add]
    rw [add_right_comm,add_comm ((eta p i:ℂ) • (R 0)),sub_add_cancel]
  rw [hv]
  exact Matrix.PosDef.posSemidef_add ((pure_axis i).smul (Complex.zero_le_real.mpr he.le))
    (faithful.smul (Complex.zero_lt_real.mpr (sub_pos.mpr he')))

theorem negative {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ 1/600) {i j : Label}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hpi : 0 < p i) (hpj : 0 < p j) :
    ∃ ξ : One,ξ.PosSemidef ∧ ξ.trace=1 ∧ coherent (K p) ξ < 0 := by
  have h0 : 0 < p 0 := by
    rw [Physical.four] at hm
    linarith [hb 1 (by decide),hb 2 (by decide),hb 3 (by decide)]
  have hlt : eta p 3 < 1 := by
    by_cases he : (3 : Label)=i
    · exact Nondegradable.strict hp hm (by decide) hj (he.symm ▸ hij) hpj
    exact Nondegradable.strict hp hm (by decide) hi he hpi
  have hd : (env (L p) (R 0)).PosDef := by
    rw [env_small hp]
    apply Matrix.PosDef.diagonal
    exact fun i => Complex.zero_lt_real.mpr i.property
  obtain ⟨ξ,hξ,ht,hv⟩ := RankTest.test (reduced_tp hp hm) faithful.posSemidef tr_ref hd
    (support_size h0 hi hj hij hpi hpj) (v := ![(1:ℂ),0])
    (by rw [trace_vecMulVec]; simp [dotProduct,Fin.sum_univ_succ])
    (by rw [axis];exact output hp hm (eta_pos hp hm hb 3) hlt)
  exact ⟨ξ,hξ,ht,(coherent_eq_recv (same_output p) hξ).trans_lt hv⟩

theorem advantage {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ 1/600) {i j : Label}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hpi : 0 < p i) (hpj : 0 < p j) :
    hashing p < Regularized.privateRate (K p) ∧
    ∃ (q : Option Qubit → ℝ) (ρ : Option Qubit → One),
      (∀ i,0 ≤ q i) ∧ (∑ i,q i)=1 ∧ (∀ i,(ρ i).PosSemidef) ∧
      (∀ i,(ρ i).trace=1) ∧ avg ρ q=R 0 ∧ hashing p < information (K p) q ρ := by
  obtain ⟨ξ,hx,ht,hv⟩ := negative hp hm hb hi hj hij hpi hpj
  have hh := SinglePrivate.gap (preserves hp hm) faithful tr_ref hx ht hv
  rw [coherent_eq_recv (same_output p) faithful.posSemidef,PauliReference.value hp hm] at hh
  exact hh

end UnitaryCapacity.PauliPrivate

