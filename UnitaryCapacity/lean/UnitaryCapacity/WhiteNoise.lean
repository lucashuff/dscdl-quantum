module

public import UnitaryCapacity.Optimization
public import UnitaryCapacity.Choi

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Random replacement by the maximally mixed state, in any
finite dimension. A Kraus-free calculation of the Choi matrix. -/
namespace UnitaryCapacity.WhiteNoise
open Channel Spectral Exchange Choi Optimization Stationary Distance
open scoped ComplexOrder

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]

theorem gram {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ} {t : ℝ}
    (h : ∀ X,Φ X=((1-t:ℝ):ℂ) • X+(t:ℂ) • (X.trace • uniform A)) :
    choi Φ=((1-t:ℝ):ℂ) • (column (1 : Matrix A A ℂ)*(column 1)ᴴ) +
      ((t / Fintype.card A:ℝ):ℂ) • 1 := by
  have ht (i j : A) : (Matrix.single i j (1:ℂ)).trace=if i=j then 1 else 0 := by
    by_cases hij : i=j
    · subst j;simp
    rw [ite_eq_right hij,Matrix.trace_single_eq_of_ne _ _ _ hij]
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [choi,of_apply,h,Matrix.add_apply,Matrix.smul_apply,ht]
  have h1 : Matrix.single k l (1:ℂ) i j=
      (column (1 : Matrix A A ℂ)*(column 1)ᴴ) (i,k) (j,l) := by
    simp [Matrix.mul_apply,column,Matrix.one_apply,Matrix.single,ite_and,mul_ite,eq_comm]
    split_ifs <;> rfl
  rw [h1]
  congr 1
  by_cases hkl : k=l
  · subst l
    simp [uniform,Matrix.one_apply,div_eq_mul_inv]
  simp [hkl]

theorem erase [Nonempty A] :
    ∃ R : A × A → Matrix A A ℂ,(∑ e,(R e)ᴴ*R e=1) ∧
        ∀ X,recv R X=X.trace • uniform A := by
  let Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
    { toFun := fun X => X.trace • uniform A
      map_add' := by intros;simp [add_smul]
      map_smul' := by intros;simp [smul_smul] }
  have hc : (choi Φ).PosSemidef := by
    rw [gram (t := 1) (fun X => by simp [Φ])]
    simp only [sub_self,Complex.ofReal_zero,zero_smul,zero_add]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity))
  have ht (X) : (Φ X).trace=X.trace := by
    change (X.trace • uniform A).trace=_
    rw [trace_smul,(uniform_mem (A := A)).2,smul_eq_mul,mul_one]
  obtain ⟨R,he,hR⟩ := Choi.kraus.mp ⟨cp_iff.mpr hc,ht⟩
  exact ⟨R,hR,fun X => (LinearMap.congr_fun he X).symm⟩

theorem faithful [Nonempty A] {K : E → Matrix A A ℂ} {t : ℝ}
    (hl : 0 < t) (hu : t ≤ 1)
    (h : ∀ X,recv K X=((1-t:ℝ):ℂ) • X+(t:ℂ) • (X.trace • uniform A)) :
    (choi (recvL K)).PosDef := by
  rw [gram (Φ := recvL K) h]
  exact Matrix.PosDef.posSemidef_add
    ((Matrix.posSemidef_self_mul_conjTranspose _).smul
      (Complex.zero_le_real.mpr (sub_nonneg.mpr hu)))
    (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by positivity)))

theorem covaries {K : E → Matrix A A ℂ} {t : ℝ}
    (h : ∀ X,recv K X=((1-t:ℝ):ℂ) • X+(t:ℂ) • (X.trace • uniform A))
    {U : Matrix A A ℂ} (hu : Uᴴ*U=1) (hv : U*Uᴴ=1) (X) :
    recv K (U*X*Uᴴ)=U*recv K X*Uᴴ := by
  rw [h,h,Matrix.trace_mul_cycle,hu,Matrix.one_mul,uniform]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,hv]

end UnitaryCapacity.WhiteNoise

