module

public import UnitaryCapacity.WhiteNoise
public import UnitaryCapacity.ChoiState

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The traceless part of the completely depolarizing channel.
Its normalized Choi matrix is the uniform state on the orthogonal
complement of the maximally entangled vector. -/
namespace UnitaryCapacity.QuditEndpoint
open Channel Spectral Exchange Choi Optimization Stationary ChoiState
open scoped ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

theorem slack {d : ℝ} (h : 2 ≤ d) : 0 < 1-1/d^2 ∧ 1-1/d^2 ≤ 1 := by
  have hd : 0 < d^2 := by nlinarith
  exact ⟨sub_pos.mpr ((div_lt_one hd).mpr (by nlinarith)),sub_le_self _ (by positivity)⟩

theorem endpoint [Nonempty A] {s : ℝ} (hs : 0 < s)
    (he : s*(1-1/(Fintype.card A:ℝ)^2)=1) :
    ∃ N : A × A → Matrix A A ℂ,(∑ e,(N e)ᴴ*N e=1) ∧
      ∀ X,recv N X=((1-s:ℝ):ℂ) • X+(s:ℂ) • (X.trace • uniform A) := by
  let d := (Fintype.card A:ℝ)
  let Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
    { toFun := fun X => ((1-s:ℝ):ℂ) • X+(s:ℂ) • (X.trace • uniform A)
      map_add' := by
        intros
        simp only [trace_add,add_smul,smul_add]
        abel
      map_smul' := by
        intro c X
        simp only [RingHom.id_apply,trace_smul,smul_eq_mul,smul_add,mul_smul]
        rw [smul_comm _ c,smul_comm _ c] }
  let P := (Fintype.card A:ℂ)⁻¹ • (column (1 : Matrix A A ℂ)*(column (1 : Matrix A A ℂ))ᴴ)
  have hp : (1-P).PosSemidef := by
    obtain ⟨h,_,h'⟩ := rank_one (A := A)
    have hh : (1-P)ᴴ*(1-P)=1-P := by
      unfold P
      rw [conjTranspose_sub,conjTranspose_one,h.1.eq,Matrix.sub_mul,
        Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h',sub_self,sub_zero]
    have hm := Matrix.posSemidef_conjTranspose_mul_self (1-P)
    rwa [hh] at hm
  have hc : (choi Φ).PosSemidef := by
    have hh : 1-s= -(s/d/d) := by
      have hr : s/d/d=s*(1/d^2) := by ring
      rw [hr]
      change s*(1-1/d^2)=1 at he
      linarith
    have hf : choi Φ=((s/d:ℝ):ℂ) • (1-P) := by
      rw [WhiteNoise.gram (Φ := Φ) (t := s) (fun _ => rfl),hh,Complex.ofReal_neg,
        Complex.ofReal_div _ d,div_eq_mul_inv,neg_smul,mul_smul,smul_sub,
        show (d:ℂ)=(Fintype.card A:ℂ) by unfold d;rw [Complex.ofReal_natCast],neg_add_eq_sub]
    rw [hf]
    exact hp.smul (Complex.zero_le_real.mpr (by unfold d;positivity))
  have ht (X) : (Φ X).trace=X.trace := by
    change (((1-s:ℝ):ℂ) • X+(s:ℂ) • (X.trace • uniform A) : Matrix A A ℂ).trace=X.trace
    rw [trace_add,trace_smul,trace_smul,trace_smul,(uniform_mem (A := A)).2]
    simp only [smul_eq_mul,mul_one,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  obtain ⟨N,hN,hN'⟩ := Choi.kraus.mp ⟨cp_iff.mpr hc,ht⟩
  exact ⟨N,hN',fun X => (LinearMap.congr_fun hN X).symm⟩

end UnitaryCapacity.QuditEndpoint

