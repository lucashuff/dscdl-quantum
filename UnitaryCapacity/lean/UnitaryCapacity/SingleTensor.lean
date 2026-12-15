module

public import UnitaryCapacity.Products

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Entropy and coherent information on arbitrary tensor products
of states, allowing zero eigenvalues. This also identifies the
one-site product indexed by Fin 1 without changing matrix types. -/
namespace UnitaryCapacity.SingleTensor
open Operators Channel Spectral Products Stationary
open scoped ComplexOrder

variable {S : Type*} [Fintype S] [DecidableEq S] {A : S → Type*}
    [∀ s,Fintype (A s)]

theorem scalar (p : ∀ s,A s → ℝ) (hp : ∀ s,∑ i,p s i=1) :
    (∑ i : ∀ s,A s,(∏ t,p t (i t))*Real.log (∏ t,p t (i t)))=
    ∑ s,∑ j,p s j*Real.log (p s j) := by
  have he (i : ∀ s,A s) :
      (∏ t,p t (i t))*Real.log (∏ t,p t (i t)) =
      ∑ s,(∏ t,p t (i t))*Real.log (p s (i s)) := by
    rw [← Finset.mul_sum]
    by_cases h : ∀ t,p t (i t) ≠ 0
    · rw [Real.log_prod (fun t _ => h t)]
    obtain ⟨t,ht⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (mem_univ t) (not_not.mp ht),zero_mul,zero_mul]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := marked_sum (A := A) (fun t i => (p t i:ℂ))
    (fun t i => (Real.log (p t i):ℂ)) s
  simpa only [← Complex.ofReal_prod,← Complex.ofReal_mul,← Complex.ofReal_sum,
    hp,Finset.prod_const_one,mul_one,Complex.ofReal_inj] using h

variable [∀ s,DecidableEq (A s)] [DecidableEq (∀ s,A s)]

theorem entropy_product {Y : ∀ t, Matrix (A t) (A t) ℂ}
    (hy : ∀ t, (Y t).IsHermitian) (ht : ∀ t,(Y t).trace=1) :
    entropy (tensor Y)=∑ s,entropy (Y s) := by
  let U t := (hy t).eigenvectorUnitary.val
  let p t := (hy t).eigenvalues
  have hu (t) : (U t)ᴴ*U t=1 := left_unitary _
  have hv (t) : U t*(U t)ᴴ=1 := right_unitary _
  have H1 : (tensor U)ᴴ*tensor U=1 := by rw [tensor_conj,tensor_mul]; simp_rw [hu,tensor_one]
  have H2 : tensor U*(tensor U)ᴴ=1 := by rw [tensor_conj,tensor_mul]; simp_rw [hv,tensor_one]
  have HD : tensor Y = tensor U * diagR (fun i => ∏ t, p t (i t)) * (tensor U)ᴴ := by
    have hd : diagR (fun i : ∀ t,A t => ∏ t, p t (i t)) =
        tensor (fun t => diagR (p t)) := by
      simp only [diagR,tensor_diag,Complex.ofReal_prod]
    rw [hd,tensor_conj,tensor_mul,tensor_mul]
    exact congrArg tensor (funext fun t => diagonalize (hy t))
  have hp (s) : ∑ i,p s i=1 := by rw [← spectrum_sum (hy s),ht,Complex.one_re]
  rw [entropy_formula H1 H2 HD,scalar p hp]
  simp_rw [fun s => entropy_eigen (hy s),Finset.sum_neg_distrib]
  rfl

theorem coherent_product {E : S → Type*} [∀ s,Fintype (E s)] [∀ s,DecidableEq (E s)]
    [DecidableEq (∀ s,E s)]
    {K : ∀ s,E s → Matrix (A s) (A s) ℂ} (hk : ∀ s,∑ e,(K s e)ᴴ*K s e=1)
    {X : ∀ s,Matrix (A s) (A s) ℂ} (hx : ∀ s,(X s).PosSemidef) (ht : ∀ s,(X s).trace=1) :
    coherent (prodK K) (tensor X)=∑ s,coherent (K s) (X s) := by
  simp only [coherent,recv_tensor,env_tensor,Finset.sum_sub_distrib]
  rw [entropy_product (fun s => (recv_pos (K s) (hx s)).isHermitian)
      (fun s => (recv_trace (hk s) _).trans (ht s)),
    entropy_product (fun s => (env_pos (K s) (hx s)).isHermitian)
      (fun s => (env_trace (hk s) _).trans (ht s))]

end UnitaryCapacity.SingleTensor

