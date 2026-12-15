module

public import UnitaryCapacity.RankTest

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Finite ensembles, Holevo differences and a faithful-state
splitting argument. Average states and probability assumptions are
shown explicitly, including at zero weights. -/
namespace UnitaryCapacity.Ensemble
open Operators Channel Spectral Stationary RankTest
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype I]

def holevo (p : I → ℝ) (X : I → Matrix A A ℂ) :=
  entropy (avg X p)-∑ i,p i*entropy (X i)

def information (K : E → Matrix B A ℂ) (p : I → ℝ) (X : I → Matrix A A ℂ) :=
  holevo p (fun i => recv K (X i))-holevo p (fun i => env K (X i))

omit [DecidableEq A] in
theorem identity (K : E → Matrix B A ℂ) (p : I → ℝ) (X : I → Matrix A A ℂ) :
    information K p X=coherent K (avg X p)-∑ i,p i*coherent K (X i) := by
  have h (K' : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
      K' (avg X p)=avg (fun i => K' (X i)) p := by simp only [avg,map_sum,map_smul]
  have hb : recv K (avg X p)=avg (fun i => recv K (X i)) p := h (recvL K)
  have he : env K (avg X p)=avg (fun i => env K (X i)) p := by
    change envL K (avg X p)=avg (fun i => envL K (X i)) p
    simp only [avg,map_sum,map_smul]
  simp only [information,holevo,coherent,hb,he,mul_sub,Finset.sum_sub_distrib]
  ring

omit [DecidableEq A] in
theorem average {p : I → ℝ} {X : I → Matrix A A ℂ}
    (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hx : ∀ i,(X i).PosSemidef) (ht : ∀ i,(X i).trace=1) :
    (avg X p).PosSemidef ∧ (avg X p).trace=1 := by
  refine ⟨avg_pos hx hp,?_⟩
  simp only [avg,trace_sum,trace_smul,ht,smul_eq_mul,mul_one,← Complex.ofReal_sum,
    hm,Complex.ofReal_one]

theorem resolution (K : E → Matrix B A ℂ) {X : Matrix A A ℂ} (hp : X.PosSemidef) :
    ∃ (p : A → ℝ) (ρ : A → Matrix A A ℂ),
      (∀ i,0 ≤ p i) ∧ (∑ i,p i)=X.trace.re ∧
      (∀ i,(ρ i).PosSemidef) ∧ (∀ i,(ρ i).trace=1) ∧
      avg ρ p=X ∧ ∀ i,coherent K (ρ i)=0 := by
  let U := hp.1.eigenvectorUnitary.val
  let v (i : A) := fun a => U a i
  have hu : Uᴴ*U=1 := left_unitary _
  refine ⟨hp.1.eigenvalues,fun i => vecMulVec (v i) (star (v i)),hp.eigenvalues_nonneg,
    (spectrum_sum hp.1).symm,fun _ => posSemidef_vecMulVec_self_star _,?_,?_,
    fun _ => RankTest.pure _ _⟩
  · intro i
    rw [Matrix.trace_vecMulVec,dotProduct_comm]
    simpa only [v,dotProduct,Pi.star_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] using congrFun (congrFun hu i) i
  refine Eq.trans ?_ (diagonalize hp.1).symm
  ext i j
  simp only [avg,v,U,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    Pi.star_apply,Matrix.mul_apply,diagR,Matrix.conjTranspose_apply,Matrix.diagonal_apply,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem floor [Nonempty A] {θ : Matrix A A ℂ} (hθ : θ.PosDef) :
    ∃ r : ℝ,0 < r ∧ (r:ℂ) • (1 : Matrix A A ℂ) ≤ θ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ hθ.1.eigenvalues Finset.univ_nonempty
  let r := hθ.1.eigenvalues i
  have hd : (diagR (fun j => hθ.1.eigenvalues j-r)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j => Complex.zero_le_real.mpr
      (sub_nonneg.mpr (hi j (mem_univ _)))
  refine ⟨r,hθ.eigenvalues_pos i,?_⟩
  rw [Matrix.le_iff,scalar_form r _ (right_unitary hθ.1.eigenvectorUnitary)]
  have hh := hd.mul_mul_conjTranspose_same hθ.1.eigenvectorUnitary.val
  rw [diagR_sub hθ.1.eigenvalues (fun _ => r),Matrix.mul_sub,Matrix.sub_mul,
    ← diagonalize hθ.1] at hh
  exact hh

theorem advantage [Nonempty A] {K : E → Matrix B A ℂ} {θ ξ : Matrix A A ℂ}
    (hθ : θ.PosDef) (hs : θ.trace=1) (hx : ξ.PosSemidef) (ht : ξ.trace=1)
    (hn : coherent K ξ < 0) :
    ∃ (p : Option A → ℝ) (ρ : Option A → Matrix A A ℂ),
      (∀ i,0 ≤ p i) ∧ (∑ i,p i)=1 ∧ (∀ i,(ρ i).PosSemidef) ∧
      (∀ i,(ρ i).trace=1) ∧ avg ρ p=θ ∧ coherent K θ < information K p ρ := by
  obtain ⟨r,hr,hf⟩ := floor hθ
  have hd : (θ-(r:ℂ) • ξ).PosSemidef := by
    rw [sub_eq_add_neg,← smul_neg]
    refine positive_step hf hx.1.neg hr ?_
    rw [norm_neg]
    exact mul_le_of_le_one_right hr.le ((norm_le_trace hx).trans_eq (by rw [ht];rfl))
  obtain ⟨q,X,hq,hm,hX,htr,havg,hv⟩ := resolution K hd
  let p : Option A → ℝ := fun i => i.elim r q
  let ρ : Option A → Matrix A A ℂ := fun i => i.elim ξ X
  have he : avg ρ p=θ := by
    rw [avg,Fintype.sum_option]
    change (r:ℂ) • ξ + avg X q=θ
    rw [havg,add_comm,sub_add_cancel]
  refine ⟨p,ρ,?_,?_,?_,?_,he,?_⟩
  · rintro (_|i)
    · exact hr.le
    exact hq i
  · rw [Fintype.sum_option]
    change r+(∑ i,q i)=1
    rw [hm,trace_sub,trace_smul,hs,ht,smul_eq_mul,mul_one,Complex.sub_re,
      Complex.one_re,Complex.ofReal_re]
    ring
  · rintro (_|i)
    · exact hx
    exact hX i
  · rintro (_|i)
    · exact ht
    exact htr i
  rw [identity,he,Fintype.sum_option]
  change _ < _-(r*coherent K ξ + ∑ i,q i*coherent K (X i))
  simp only [hv,mul_zero,Finset.sum_const_zero,add_zero]
  linarith [mul_neg_of_pos_of_neg hr hn]

end UnitaryCapacity.Ensemble

