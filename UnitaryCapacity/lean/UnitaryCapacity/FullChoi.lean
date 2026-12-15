module

public import UnitaryCapacity.SinglePrivate
public import UnitaryCapacity.Choi
public import UnitaryCapacity.Transport

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A faithful Choi matrix forces strict single-use private advantage
at any faithful reference. The proof uses the full-size Kraus
representation only to find an input of negative coherent information. -/
namespace UnitaryCapacity.FullChoi
open Operators Channel Stationary Exchange Choi Ensemble Transport
open scoped ComplexOrder

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]

theorem faithful {K : B × A → Matrix B A ℂ} (hc : (choi (recvL K)).PosDef) :
    (env K 1).PosDef := by
  rw [← Choi.test,amplified,purification] at hc
  have h := hc.isUnit
  have hu := (isUnit_of_mul_isUnit_right h).mul (isUnit_of_mul_isUnit_left h)
  have hp := (Matrix.posSemidef_conjTranspose_mul_self _).posDef_iff_isUnit.mpr hu
  rw [exchange,Matrix.conjTranspose_one,Matrix.one_mul] at hp
  exact Matrix.PosDef.transpose_iff.mp hp

theorem reference [Nonempty A] {K : B × A → Matrix B A ℂ}
    (hc : (choi (recvL K)).PosDef) {θ : Matrix A A ℂ} (hθ : θ.PosDef) :
    (env K θ).PosDef := by
  obtain ⟨r,hr,h⟩ := Ensemble.floor hθ
  have hh := env_pos K (Matrix.le_iff.mp h)
  change (envL K _).PosSemidef at hh
  rw [map_sub,map_smul] at hh
  change (env K θ - (r:ℂ) • env K 1).PosSemidef at hh
  have hh' := Matrix.PosDef.posSemidef_add hh
    ((faithful hc).smul (Complex.zero_lt_real.mpr hr))
  rw [sub_add_cancel] at hh'
  exact hh'

omit [Fintype B] [DecidableEq B] [DecidableEq E] in
theorem basis {K : E → Matrix B A ℂ} (hc : (choi (recvL K)).PosDef) (a : A) :
    (recv K (vecMulVec (Pi.single a 1) (star (Pi.single a 1)))).PosDef := by
  have h : vecMulVec (Pi.single a (1:ℂ)) (star (Pi.single a 1))=Matrix.single a a 1 := by
    ext i j
    simp [Matrix.vecMulVec,Matrix.single,Pi.single_apply,ite_and,mul_ite]
    split_ifs <;> grind
  rw [h]
  exact hc.submatrix (e := fun i : B => (i,a)) (fun _ _ he => congrArg Prod.fst he)

theorem negative [Nonempty B] {K : E → Matrix B A ℂ}
    (hd : 2 ≤ Fintype.card A) (ht : ∑ e,(K e)ᴴ*K e=1)
    (hc : (choi (recvL K)).PosDef)
    {θ : Matrix A A ℂ} (hθ : θ.PosDef) (hs : θ.trace=1) :
    ∃ ξ : Matrix A A ℂ,ξ.PosSemidef ∧ ξ.trace=1 ∧ coherent K ξ < 0 := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  let a := Classical.choice (inferInstance : Nonempty A)
  obtain ⟨L,hL⟩ := Choi.represent hc.posSemidef
  have he : recv K=recv L := funext fun X => LinearMap.congr_fun hL X
  have ht' := Choi.trace_preserving (K := L) (fun X => by rw [← he,recv_trace ht])
  rw [hL] at hc
  have hn : Fintype.card B < Fintype.card (B × A) := by
    rw [Fintype.card_prod]
    exact lt_mul_of_one_lt_right Fintype.card_pos hd
  obtain ⟨ξ,hξ,ht'',hv⟩ := RankTest.test ht' hθ.posSemidef hs (reference hc hθ)
    hn (v := Pi.single a 1) (by simp [trace_vecMulVec,dotProduct,Pi.single_apply]) (basis hc a)
  exact ⟨ξ,hξ,ht'',(coherent_eq_recv he hξ).trans_lt hv⟩

theorem advantage [Nonempty E] {K : E → Matrix A A ℂ}
    (hd : 2 ≤ Fintype.card A) (ht : ∑ e,(K e)ᴴ*K e=1)
    (hc : (choi (recvL K)).PosDef)
    {θ : Matrix A A ℂ} (hθ : θ.PosDef) (hs : θ.trace=1) :
    coherent K θ < Regularized.privateRate K ∧
    ∃ (p : Option A → ℝ) (ρ : Option A → Matrix A A ℂ),
      (∀ i,0 ≤ p i) ∧ (∑ i,p i)=1 ∧ (∀ i,(ρ i).PosSemidef) ∧
      (∀ i,(ρ i).trace=1) ∧ avg ρ p=θ ∧ coherent K θ < information K p ρ := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ξ,hξ,hξ',hv⟩ := negative hd ht hc hθ hs
  exact SinglePrivate.gap ht hθ hs hξ hξ' hv

end UnitaryCapacity.FullChoi

